import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s40038 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 8043735273822407524396) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405471) (lf 136352864600136) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 1103489672254357546) (lf 14832853197) (lf 14832853197))) (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 15637880997) (lf 7379535399074901999670) (lf 15637880997) (lf 15637880997)) (node (lf 125907840311429) (lf 14362165334) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099005867797004452) (lf 1130534363923857512) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 12013707411) (lf 119855223881735) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 1026920777712959542) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 1130525561388253192) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 8781316788803793485836) (lf 2007267) (lf 2007267))) (node (node (lf 101715094446217) (lf 954846691000483864) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 112163071557696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569923) (lf 1103489670912180246) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 6494019610548032061466) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597573) (lf 3244351) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 981879283881033772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691421881) (lf 123158993305676) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364451407) (lf 1130517867491098672) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 8265006136212335362102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117661570236610) (lf 125359358771296) (lf 117661570236610) (lf 117661570236610)) (node (lf 16040911015) (lf 6493929528659879837704) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876947) (lf 7084324427007554584600) (lf 10268876947) (lf 10268876947)) (node (lf 12953460881) (lf 7896071256936496496698) (lf 12953460881) (lf 12953460881)) (node (lf 5436465227) (lf 1103478675124649996) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 6272568606372032331796) (lf 2007253) (lf 2007253))) (node (node (lf 1269909) (lf 981868290106933272) (lf 1269909) (lf 1269909)) (node (lf 12416622745) (lf 981890278997311552) (lf 12416622745) (lf 12416622745)) (node (lf 14967038163) (lf 1103489671180615706) (lf 14967038163) (lf 14967038163)) (node (lf 3260681) (lf 828759099599880230) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 7084387492795500675124) (lf 125905692565637) (lf 125905692565637)) (node (lf 11880144581317376901187) (lf 9150566961834990714964) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1008928926440472734) (lf 134705745166440) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1695889) (lf 94567329153068) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 8265060179407863906358) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 136354877866086) (lf 14027399365) (lf 14027399365)) (node (lf 15638257865) (lf 8781343808202534502408) (lf 15638257865) (lf 15638257865))) (node (node (lf 30238650343447) (lf 7084369463003828371480) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 116560715481146) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 1103464382010146836) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 855785094202769428) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112407) (lf 7379508371979579588652) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 12885934144) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120885273) (lf 1130507971080994852) (lf 8120885273) (lf 8120885273)) (node (lf 3195157) (lf 936853188446388286) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 8265105214304626065460) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 116556689129556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 1103509465208782916) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187981) (lf 105560230330379) (lf 1187981) (lf 1187981)) (node (lf 4228259887) (lf 8412679167994082541622) (lf 4228259887) (lf 4228259887)) (node (lf 99739700883462732043010058) (lf 1103473177297993736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 630829) (lf 8191291192222633558024) (lf 630829) (lf 630829))) (node (node (lf 963857191877664914) (lf 7896107267041817853976) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 65424633159703) (lf 9150611983537613340730) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229322191048) (lf 1130517865612050452) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105589) (lf 7674611229068567592982) (lf 2105589) (lf 2105589))) (node (node (lf 12953313433) (lf 7822284272944942678060) (lf 12953313433) (lf 12953313433)) (node (lf 1548461) (lf 117661166649416) (lf 1548461) (lf 1548461)) (node (lf 1558297154224275530) (lf 1130507971215212582) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195173) (lf 7674755369545411149892) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3326257) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 954857686116761644) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309471) (lf 8043735291414593568844) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843421) (lf 1103509463463952426) (lf 1843421) (lf 1843421))) (node (node (lf 1400971) (lf 3473779) (lf 1400971) (lf 1400971)) (node (lf 15637815433) (lf 8043618185729653817398) (lf 15637815433) (lf 15637815433)) (node (lf 8412634141899923931268) (lf 1008926171754922074) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 15301959780) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605713) (lf 1035927976967716918) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448781) (lf 1130534357481406472) (lf 5436448781) (lf 5436448781)) (node (lf 2023651) (lf 7453160222693544607756) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 8043744270026546003992) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 8412670166292385923136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704933397) (lf 1103509462121775126) (lf 5704933397) (lf 5704933397)) (node (lf 3260675) (lf 882806692369694746) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 123156845821996) (lf 15369281699) (lf 15369281699)) (node (lf 141300197744825) (lf 126457528238156) (lf 141300197744825) (lf 141300197744825)) (node (lf 105785658228184424664121374) (lf 1130531061630828592) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 9150449851752004452406) (lf 102815948431523) (lf 102815948431523)) (node (lf 126458200178882) (lf 15033253984) (lf 126458200178882) (lf 126458200178882)) (node (lf 66527500755045) (lf 7453160220494521352200) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14295408787) (lf 8043555118842196099096) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 864793390150582330) (lf 3959857203) (lf 3959857203)) (node (lf 7449731147) (lf 1103486371706159116) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7231799298206673846292) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094669) (lf 1008889887871205400) (lf 10403094669) (lf 10403094669)) (node (lf 136902151184537) (lf 1008911876761583680) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967038103) (lf 1130525562596212762) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 936849888703545382) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 7822320306140008218676) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235326147) (lf 1008922871877861460) (lf 15235326147) (lf 15235326147)) (node (lf 15101321437) (lf 1103489673596534846) (lf 15101321437) (lf 15101321437))) (node (node (lf 1433759) (lf 837769595577647158) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 112162400469046) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399305) (lf 136347898544234) (lf 14027399305) (lf 14027399305)) (node (lf 16712016073) (lf 855785093397463048) (lf 16712016073) (lf 16712016073))) (node (node (lf 84023517438318590189256710) (lf 100065759117336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 963872581952913466) (lf 169328347856932) (lf 169328347856932)) (node (lf 101553310987325458780586000) (lf 1103473178103300116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905775456441) (lf 7674755343157132083220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302679) (lf 98967589650476) (lf 1302679) (lf 1302679)) (node (lf 9224227824150619963546) (lf 918844282260521032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120868937) (lf 1130525563267301412) (lf 8120868937) (lf 8120868937)) (node (lf 3162391) (lf 936856486981271620) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 981883683269722164) (lf 11208532105) (lf 11208532105)) (node (lf 125907571876035) (lf 8265123247394833252438) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 1130525565817438282) (lf 1876069) (lf 1876069))) (node (node (lf 11879456905) (lf 981896878281670732) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 963870384271835190) (lf 7449468971) (lf 7449468971)) (node (lf 113813212455107) (lf 1103478674856214536) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503516619794991923246) (lf 5682263784414951669772) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 1035930177333149754) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322158224) (lf 1130531059751780372) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007229) (lf 8560081966206000955414) (lf 2007229) (lf 2007229))) (node (node (lf 1581209) (lf 7822320301741961707564) (lf 1581209) (lf 1581209)) (node (lf 69823350956091) (lf 119860189937736) (lf 69823350956091) (lf 69823350956091)) (node (lf 121510733373595) (lf 1103496269055787046) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 8560289157077627813956) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 8043744281021662281772) (lf 15235080355) (lf 15235080355)) (node (lf 864796144299262110) (lf 9150539935839179931724) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 138001058758704) (lf 1826911) (lf 1826911))) (node (node (lf 9887797105876965343236) (lf 3375481) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044931881714614408) (lf 102266795671606) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430052547) (lf 126458467762266) (lf 14430052547) (lf 14430052547)) (node (lf 15638257891) (lf 5534689829625983565832) (lf 15638257891) (lf 15638257891))) (node (node (lf 1220629) (lf 868363) (lf 1220629) (lf 1220629)) (node (lf 1369129474381430800) (lf 1116992771199942710) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 112713566560397) (lf 1130485979237498892) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 6493947545257412608012) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897410068490) (lf 117657945423896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 954868682575216704) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 1130493676758532122) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 8560172040397571784730) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 126455380754476) (lf 12148121765) (lf 12148121765)) (node (lf 12953526449) (lf 13691240524) (lf 12953526449) (lf 12953526449)) (node (lf 123710025162959) (lf 138001461477438) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 253959) (lf 981868290979348504) (lf 253959) (lf 253959)) (node (lf 837765199746654346) (lf 7896107283534492270646) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535120437257) (lf 1117015861346893920) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760200) (lf 6125012661583527231496) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516071190661) (lf 94568200896536) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 900822188511789114) (lf 12282405043) (lf 12282405043)) (node (lf 14966989007) (lf 1130514566540247052) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 6125012668180596998164) (lf 8523800663) (lf 8523800663))) (node (node (lf 1548429) (lf 1026904286380720152) (lf 1548429) (lf 1548429)) (node (lf 34638576050203) (lf 125357211287616) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839167561) (lf 1103473179177041956) (lf 5839167561) (lf 5839167561)) (node (lf 3326221) (lf 855785095679164458) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 9150485879449511854132) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161633475) (lf 1026937270387376212) (lf 14161633475) (lf 14161633475)) (node (lf 17248821457) (lf 1130525565012131902) (lf 17248821457) (lf 17248821457))) (node (node (lf 1187857) (lf 100064887128118) (lf 1187857) (lf 1187857)) (node (lf 846773498580123812) (lf 8412670160794827784246) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128106595131529) (lf 1103463281693196296) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 999900281473581064) (lf 7181262891) (lf 7181262891))) (node (node (lf 100615582834835) (lf 837753100688637976) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 8412697184591615311930) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632368042000) (lf 1130500273425743892) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1153058410315284664) (lf 7453178242589612261398) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12819095707) (lf 819749697295401004) (lf 12819095707) (lf 12819095707)) (node (lf 12685107381) (lf 8265096218100487585864) (lf 12685107381) (lf 12685107381)) (node (lf 6510157849) (lf 1130534359360454692) (lf 6510157849) (lf 6510157849)) (node (lf 3293463) (lf 1044946176573243466) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10268778629) (lf 3309929) (lf 10268778629) (lf 10268778629)) (node (lf 15637815463) (lf 9150593965840568942644) (lf 15637815463) (lf 15637815463)) (node (lf 117111747322053) (lf 981902374967394390) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 1130525566220091472) (lf 7047258149) (lf 7047258149))) (node (node (lf 14027202705) (lf 963886877818667092) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 981884781439172662) (lf 11879702699) (lf 11879702699)) (node (lf 8043708269824413548682) (lf 1103486371437723656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040902830) (lf 6493920523659648335884) (lf 16040902830) (lf 16040902830))) (node (node (lf 1677893641) (lf 8265060162915189489688) (lf 1677893641) (lf 1677893641)) (node (lf 101717107859607) (lf 12483280954) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107619411) (lf 1130493676490096662) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640414) (lf 936849887629803542) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1843393) (lf 9150485875051465343020) (lf 1843393) (lf 1843393)) (node (lf 34638576148527) (lf 9150593976835685220424) (lf 34638576148527) (lf 34638576148527)) (node (lf 120410684874907) (lf 1130531060959739942) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 175926223028272) (lf 981896876067078220) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701903) (lf 1130511270421233712) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 11611021453) (lf 3473785) (lf 11611021453) (lf 11611021453)) (node (lf 1400875) (lf 7527136373262611120182) (lf 1400875) (lf 1400875)) (node (lf 15503909065) (lf 119855224012890) (lf 15503909065) (lf 15503909065)) (node (lf 15638257831) (lf 7453151213295266594824) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801155093) (lf 9329164394) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460911) (lf 1116992771602710582) (lf 12953460911) (lf 12953460911)) (node (lf 990906280989769868) (lf 1103473177566429196) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1728691) (lf 936849886958714892) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 8412697165899917639704) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 117660629778496) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003002017000365523092) (lf 1130500273828397082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 136350985551916) (lf 15369412773) (lf 15369412773)) (node (lf 1597507) (lf 117661971955796) (lf 1597507) (lf 1597507)) (node (lf 1008928926708973774) (lf 134704134553680) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 81605370723245044590002182) (lf 1035922481624170540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 109963377180726) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047094345) (lf 136354743648356) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659657) (lf 7231817306008113594376) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14295408773) (lf 8264952076524132401176) (lf 14295408773) (lf 14295408773)) (node (lf 12550856883) (lf 918836587021303866) (lf 12550856883) (lf 12550856883)) (node (lf 16040714443) (lf 1103509461450686476) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 7453178241490100633620) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 1116976278525526040) (lf 1302559) (lf 1302559)) (node (lf 1414162721943142426) (lf 12885770304) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120967255) (lf 1103478676735262756) (lf 8120967255) (lf 8120967255)) (node (lf 3260687) (lf 1071957878195994672) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 7896161325630509187124) (lf 12282355879) (lf 12282355879)) (node (lf 55530505183301) (lf 126458065109076) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323))) (node (node (lf 3288473609) (lf 102261695397899) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580074636) (lf 9150539923744552026166) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50032947060803) (lf 1103466580228128776) (lf 50032947060803) (lf 50032947060803)) (node (lf 876621) (lf 8191237149027105013768) (lf 876621) (lf 876621))) (node (node (lf 118209782161559) (lf 105563317338136) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 1008908578226700346) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 1130507970007253012) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056379) (lf 828753600967917590) (lf 2056379) (lf 2056379))) (node (node (lf 14966841503) (lf 7822257251347178405932) (lf 14966841503) (lf 14966841503)) (node (lf 12953559213) (lf 9150539933640156676168) (lf 12953559213) (lf 12953559213)) (node (lf 12691900401952093700120) (lf 1130500274633703462) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3244315) (lf 1071978769453793374) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13490135177) (lf 3260783) (lf 13490135177) (lf 13490135177)) (node (lf 12416589989) (lf 98964503085108) (lf 12416589989) (lf 12416589989)) (node (lf 117111478853765) (lf 9150593984532266614870) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425541) (lf 1103509466953613406) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1812127763) (lf 1008923973604081750) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 1008906379203444790) (lf 11745452199) (lf 11745452199)) (node (lf 981897982089117834) (lf 1130514566271811592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 10268893321) (lf 7896161310237346398232) (lf 10268893321) (lf 10268893321)) (node (lf 105015642841239) (lf 8265042170506912530496) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916691) (lf 1130500273559961622) (lf 14295916691) (lf 14295916691)) (node (lf 17249018049) (lf 6494001596149522546714) (lf 17249018049) (lf 17249018049))) (node (node (lf 1008911880251703440) (lf 112161729380396) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 96114251527134608588390430) (lf 9150611991234194735176) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9224362949183415074970) (lf 1130500274902138922) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260715))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 8265096202707324796972) (lf 3422871587) (lf 3422871587)) (node (lf 106115691372719) (lf 13422805064) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810651) (lf 1130514568553513002) (lf 1810651) (lf 1810651))) (node (node (lf 614411) (lf 3359091) (lf 614411) (lf 614411)) (node (lf 15637717129) (lf 7527109351664846848054) (lf 15637717129) (lf 15637717129)) (node (lf 125908377182341) (lf 136353804124246) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003056068993060733092) (lf 5460866824533992112136) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161191059) (lf 119856096591962) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (node (lf 42336231399437) (lf 1103509461182251016) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 6124994649384040972300) (lf 2007251) (lf 2007251))) (node (node (lf 12416393353) (lf 116558433779736) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925142) (lf 918839885556187200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569875) (lf 1130514567211335702) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 7231889373497756303386) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3277119) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 119858310889516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575613) (lf 9150593979034708475980) (lf 12953575613) (lf 12953575613)) (node (lf 69825364451359) (lf 1103503966308384816) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 13758734477) (lf 3359103) (lf 13758734477) (lf 13758734477)) (node (lf 90068884532267570048622602) (lf 8412580088802280210486) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 126457663258818) (lf 9150612004428334268512) (lf 126457663258818) (lf 126457663258818)) (node (lf 16577781927) (lf 828744803935240200) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 7379472332187444281368) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446912544912) (lf 8043645209526441345082) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376005711) (lf 1130500272888872972) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 6493929535256949604372) (lf 2007221) (lf 2007221))) (node (node (lf 1269901) (lf 8412724187497681911832) (lf 1269901) (lf 1269901)) (node (lf 16711622837) (lf 119859653066816) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 1130511268944838682) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 855785095410728998) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 837768493851426868) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 981901275455766612) (lf 1614019) (lf 1614019)) (node (lf 1004422578034032798) (lf 138004280049768) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1302667) (lf 918833289358835764) (lf 1302667) (lf 1302667)) (node (lf 3288703013) (lf 8412634131997808754742) (lf 3288703013) (lf 3288703013)) (node (lf 15638012101) (lf 15436071014) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899593) (lf 828753600028393480) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 47832447000599) (lf 7527091320773662916632) (lf 47832447000599) (lf 47832447000599)) (node (lf 6863008549520194945170) (lf 9150539925943575281722) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 1130485979774369812) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577650871) (lf 882806691967041556) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375596055) (lf 7527082324569524437036) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 1116998269160849472) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510256201) (lf 1103489671851704356) (lf 6510256201) (lf 6510256201)) (node (lf 3227925) (lf 1044939579503476798) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3293535) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652258) (lf 117659824472116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 136353669906516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007363) (lf 1103512763743715396) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456909) (lf 105562445267008) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 963870382929657910) (lf 7449485359) (lf 7449485359)) (node (lf 99740291179273090748661770) (lf 1130494775062216712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999))) (node (node (lf 963870386017198226) (lf 8043681219631762702360) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11437512784544503578662) (lf 1026922978078392378) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8265082710607389065360) (lf 1103503964429336596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105565) (lf 8781415873493153955862) (lf 2105565) (lf 2105565))) (node (node (lf 15100797081) (lf 864785693569187884) (lf 15100797081) (lf 15100797081)) (node (lf 1564735) (lf 9150548940839411433544) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 1103489671985922086) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227941) (lf 8560199085085080240196) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 116559775957036) (lf 15235063971) (lf 15235063971)) (node (lf 7084410014100092207262) (lf 8265096220299510841420) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832804045) (lf 1130531061228175402) (lf 14832804045) (lf 14832804045))) (node (node (lf 1663115) (lf 3506547) (lf 1663115) (lf 1663115)) (node (lf 15637880969) (lf 8264979114614571089974) (lf 15637880969) (lf 15637880969)) (node (lf 8412670170696942895236) (lf 1026940568922259546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 6493884492663606050824) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013756563) (lf 15435874315) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 126456051843126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082885) (lf 1103463281961631756) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 8781325796003048243212) (lf 2023635) (lf 2023635))) (node (node (lf 10404224882845061103626) (lf 8265105198911463276568) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115288719541) (lf 954868681233039424) (lf 106115288719541) (lf 106115288719541)) (node (lf 5704818709) (lf 1130531059885998102) (lf 5704818709) (lf 5704818709)) (node (lf 3285391) (lf 936849887898239002) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 9150593961442522431532) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575601) (lf 13691076684) (lf 12953575601) (lf 12953575601)) (node (lf 105785658228184424395685918) (lf 1103512762401538096) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 385041) (lf 3506559) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 864791192469504054) (lf 102816082649251) (lf 102816082649251)) (node (lf 1646665) (lf 123153758896224) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 7674521149379438624776) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10268876933) (lf 8264916047727113371672) (lf 10268876933) (lf 10268876933)) (node (lf 3959873587) (lf 105565599039546) (lf 3959873587) (lf 3959873587)) (node (lf 7449862223) (lf 1130507969470382092) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 7453160227091591118868) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220749) (lf 8486529178191163850776) (lf 1220749) (lf 1220749)) (node (lf 16711622809) (lf 123158187999296) (lf 16711622809) (lf 16711622809)) (node (lf 16577650839) (lf 1103509462390210586) (lf 16577650839) (lf 16577650839)) (node (lf 3244301) (lf 999900283486847014) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 8265042163909842763828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 15101321425) (lf 1130511271360757822) (lf 15101321425) (lf 15101321425))) (node (node (lf 1695903) (lf 918834388870463542) (lf 1695903) (lf 1695903)) (node (lf 103915460059301) (lf 918834387998048310) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012041) (lf 16644030584) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425608) (lf 882806691161735176) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 84023517546404981246148614) (lf 819738703521300504) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328347856916) (lf 117660227125306) (lf 169328347856916) (lf 169328347856916)) (node (lf 12396576851988690042896) (lf 1130494775867523092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303956185273) (lf 6125012669280108625942) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1564831) (lf 9150395803058917769260) (lf 1564831) (lf 1564831)) (node (lf 9224218816401005428890) (lf 112163608428616) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5704851481) (lf 1103509463061299236) (lf 5704851481) (lf 5704851481)) (node (lf 3211543) (lf 999906881764573252) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205138888510980100) (lf 3391845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733541) (lf 8412724202890844700724) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289283) (lf 8412697199984778100822) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139264549) (lf 1103509465611436106) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 14026940553) (lf 112159515033676) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 8265123229802647207990) (lf 4228243495) (lf 4228243495)) (node (lf 120410416455883) (lf 1130500272620437512) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584176538449985582) (lf 6051198665889813790732) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 13745439023113) (lf 9150485864056349065240) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 12483117114) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229187940496) (lf 1130534358286712852) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1810621) (lf 8781442895090918227990) (lf 1810621) (lf 1810621))) (node (node (lf 1843353) (lf 8265042159511796252716) (lf 1843353) (lf 1843353)) (node (lf 35738356211759) (lf 8412724213885960978504) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 1130517866820010022) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 8560226109981379395658) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 8265105209906579554348) (lf 12013887651) (lf 12013887651)) (node (lf 864796144030826654) (lf 8043744298613848326220) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 1103486374122078256) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936279761125512) (lf 9150422830154240180278) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15503794371) (lf 1035947769519194202) (lf 15503794371) (lf 15503794371)) (node (lf 16040927463) (lf 6272559592575707807752) (lf 16040927463) (lf 16040927463))) (node (node (lf 29138736029715) (lf 1138794) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369129474381414416) (lf 100064014712886) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 114912724033677) (lf 1130488178260787212) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 7453178237092054122508) (lf 2056371) (lf 2056371))) (node (node (lf 10671579283) (lf 9150548914451132366872) (lf 10671579283) (lf 10671579283)) (node (lf 136902151184567) (lf 8265105220901695832128) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269653364932) (lf 1130494776270176282) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3416479) (lf 8781532969282489057306) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3457347) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 11543593004) (lf 11611185285) (lf 11611185285)) (node (lf 17248559289) (lf 8265105231896812109908) (lf 17248559289) (lf 17248559289)) (node (lf 123710025162911) (lf 134703329247300) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 385055) (lf 1008889888743620632) (lf 385055) (lf 385055)) (node (lf 837764100167843978) (lf 8265042165009354391606) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7047028805) (lf 126459138850916) (lf 7047028805) (lf 7047028805)) (node (lf 1621361843598311496) (lf 6272586614173472079880) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 117108257235077) (lf 9150359763266782461976) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550840499) (lf 8043699252721969889338) (lf 12550840499) (lf 12550840499)) (node (lf 16040730831) (lf 1103496267310956556) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 6272586620770541846548) (lf 8523800631) (lf 8523800631))) (node (node (lf 1810573) (lf 126454038577176) (lf 1810573) (lf 1810573)) (node (lf 1414164371814629418) (lf 9150611986836148224064) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120885333) (lf 1130494776941264932) (lf 8120885333) (lf 8120885333)) (node (lf 3162383) (lf 1044936280029069354) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 900818889976905780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235375299) (lf 125358553464916) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942032) (lf 1103509464806129726) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1140957193) (lf 864793392365174842) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 8486457137089800208438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1044949476249731208) (lf 1130484879457419272) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076801067) (lf 7674701293364533772296) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 118207768879251) (lf 102264782405656) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 981886980462428218) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912858317001) (lf 134702523645972) (lf 114912858317001) (lf 114912858317001)) (node (lf 1121531563521933496) (lf 8781343815899115896854) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966579355) (lf 100067101294636) (lf 14966579355) (lf 14966579355)) (node (lf 12685107373) (lf 8412670170690432434248) (lf 12685107373) (lf 12685107373)) (node (lf 8120967193) (lf 1103475378334548006) (lf 8120967193) (lf 8120967193)) (node (lf 3326231) (lf 999913478834339920) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13490004101) (lf 3342697) (lf 13490004101) (lf 13490004101)) (node (lf 12416508041) (lf 125356405981236) (lf 12416508041) (lf 12416508041)) (node (lf 125907840344261) (lf 8412724221582542372950) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 1103509466014089296) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1204243) (lf 1008922871206674439) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 119858981978166) (lf 11879702695) (lf 11879702695)) (node (lf 927853687049044106) (lf 1130507969201946632) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040706222) (lf 828743704692031500) (lf 16040706222) (lf 16040706222))) (node (node (lf 10268893333) (lf 8486421091800106762264) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669479) (lf 1116994970625966138) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150867) (lf 1130494776001740822) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640382) (lf 999900282413105174) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15100747921) (lf 7822338316140471222316) (lf 15100747921) (lf 15100747921)) (node (lf 69823216705591) (lf 1008916276150272072) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675210) (lf 1103512761730449446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 9150548925446248644652) (lf 55528894275619) (lf 55528894275619)) (node (lf 175926223028272) (lf 981896877409255500) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701855) (lf 1103492971191943216) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 13758505101) (lf 3539321) (lf 13758505101) (lf 13758505101)) (node (lf 32438747504683) (lf 7822284278442500816950) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503843523) (lf 136354072559706) (lf 15503843523) (lf 15503843523)) (node (lf 16040911075) (lf 7674512142180183867400) (lf 16040911075) (lf 16040911075))) (node (node (lf 10182836929063844724740) (lf 16643981319) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953460909) (lf 7379562422871689527354) (lf 12953460909) (lf 12953460909)) (node (lf 990904631520952460) (lf 1130494775330652172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056518695862450) (lf 5682272796012252938260) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698373275) (lf 8486484142194890063896) (lf 14698373275) (lf 14698373275)) (node (lf 12953526453) (lf 963875881829974080) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653250196) (lf 134702523695130) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178761) (lf 882806693040783396) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 11543756844) (lf 15369281669) (lf 15369281669)) (node (lf 5033730115) (lf 9150548947436481200212) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 138002669437008) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1187979) (lf 94567328989228) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 9150485880549023481910) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416009) (lf 15301853284) (lf 5436416009) (lf 5436416009)) (node (lf 15638257893) (lf 7453178234893030866952) (lf 15638257893) (lf 15638257893))) (node (node (lf 14295670933) (lf 98966247473176) (lf 14295670933) (lf 14295670933)) (node (lf 12282388643) (lf 8043735281518988918842) (lf 12282388643) (lf 12282388643)) (node (lf 1827023) (lf 1130531059214909452) (lf 1827023) (lf 1827023)) (node (lf 16712130775) (lf 8781343814799604269076) (lf 16712130775) (lf 16712130775))) (node (node (lf 2080595991) (lf 83571340296216) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559987) (lf 1116998268758081600) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510272537) (lf 1130500274499485732) (lf 6510272537) (lf 6510272537)) (node (lf 3293455) (lf 8560226095687728234544) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 8265096207105371308084) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 1035944470984310868) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 1130514570298343492) (lf 6913024067) (lf 6913024067))) (node (node (lf 5435957257) (lf 102263910383674) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 954863185017077814) (lf 1433647) (lf 1433647)) (node (lf 58829979623499) (lf 1130488177992351752) (lf 58829979623499) (lf 58829979623499)) (node (lf 876589) (lf 8560172030501967134728) (lf 876589) (lf 876589))) (node (node (lf 118209782145171) (lf 864774699795087384) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 1103489670777962516) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105595) (lf 7674593214670058078230) (lf 2105595) (lf 2105595))) (node (node (lf 1302681) (lf 8043618180232095678508) (lf 1302681) (lf 1302681)) (node (lf 1581245) (lf 954873080621727816) (lf 1581245) (lf 1581245)) (node (lf 12691900407449651839000) (lf 134702523793446) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3277083) (lf 7674728344649111994430) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900803498022609028) (lf 3285391) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879620745) (lf 136351522422836) (lf 11879620745) (lf 11879620745)) (node (lf 125907571875973) (lf 125358687682646) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 1130531064717836382) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5570256915) (lf 1117010364661170262) (lf 5570256915) (lf 5570256915)) (node (lf 12819226795) (lf 123157516910646) (lf 12819226795) (lf 12819226795)) (node (lf 1679437) (lf 1103496267042521096) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 7674512144379207122956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416393367) (lf 8043735262827291246616) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698602707) (lf 134702523662358) (lf 14698602707) (lf 14698602707)) (node (lf 17248821441) (lf 828753601236353050) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 9150503889449974857772) (lf 1335331) (lf 1335331)) (node (lf 96114251522628260181950494) (lf 1026930674659786824) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224371956382669815962) (lf 134702523826218) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 106115691372703) (lf 1117002667207360584) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 1130517867088445482) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 12416589961) (lf 7822257256844736544822) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172896167502018) (lf 14362329174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099004218327990436) (lf 5534653800828964536328) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403111059) (lf 1117015862219309152) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 9150611981338590085174) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448837) (lf 1130531058946473992) (lf 5436448837) (lf 5436448837)) (node (lf 2007219) (lf 6272568601973985820684) (lf 2007219) (lf 2007219))) (node (node (lf 828746454143238280) (lf 9150539907251877609496) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 7896161332227578953792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8043744303020015894674) (lf 1130517865746268182) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3219847) (lf 7231916395095520575514) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3309887) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 9150566939844758159404) (lf 11611185315) (lf 11611185315)) (node (lf 106115691389105) (lf 125358016593996) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364418639) (lf 1130525564072607792) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 864791191127326774) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 126458200129730) (lf 126458870415456) (lf 126458200129730) (lf 126458200129730)) (node (lf 9076870068535266394278) (lf 7010438362724686807048) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117108257235091) (lf 7822194189957278826520) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 8265006138411358617658) (lf 1466419) (lf 1466419)) (node (lf 7449747535) (lf 134702523580428) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 828744804740546580) (lf 2023543) (lf 2023543))) (node (node (lf 1548443) (lf 123155503644696) (lf 1548443) (lf 1548443)) (node (lf 12953526425) (lf 981890280339488832) (lf 12953526425) (lf 12953526425)) (node (lf 14430134423) (lf 1130514567479771162) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 882806693175001126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 7822284277342989189172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 134706147819630) (lf 1843297) (lf 1843297))) (node (node (lf 1433739) (lf 963869285632622644) (lf 1433739) (lf 1433739)) (node (lf 3020201997) (lf 8486421108292781178934) (lf 3020201997) (lf 3020201997)) (node (lf 13490495625) (lf 16643981418) (lf 13490495625) (lf 13490495625)) (node (lf 16712016101) (lf 7674638242969750470664) (lf 16712016101) (lf 16712016101))) (node (node (lf 30238650327059) (lf 8412535036313332006936) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482805) (lf 954865384040333370) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 1130488178797658132) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 936849887495585812) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 7822230229749414133804) (lf 6375858207) (lf 6375858207)) (node (lf 9224227824150620029098) (lf 7822338331533634011208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120967253) (lf 1130514568150859812) (lf 8120967253) (lf 8120967253)) (node (lf 3277077) (lf 1071961177267748926) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879637157) (lf 981883681927544884) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115943860034904068) (lf 14228111444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940557) (lf 918844284475113544) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 117659958689846) (lf 3154468903) (lf 3154468903)) (node (lf 99740291233317385855918090) (lf 1103475376321282056) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 8560289124092278980616) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 963870386419859607) (lf 8265042148516679974936) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11437512784544503578646) (lf 1035930175990972474) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 941365585509941392) (lf 1130525562193559572) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105533) (lf 7231916392896497319958) (lf 2105533) (lf 2105533))) (node (node (lf 15101075615) (lf 105564659515436) (lf 15101075615) (lf 15101075615)) (node (lf 35738356244535) (lf 963880279876485192) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558295504352788506) (lf 1103492970520854566) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309861) (lf 8191291225207982391364) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 9150539918246993887276) (lf 11476983971) (lf 11476983971)) (node (lf 864796144299327662) (lf 954875278302806092) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1810645) (lf 1130534359763107882) (lf 1810645) (lf 1810645))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 8412553067204515938358) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172895966150788) (lf 125358956118106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365607) (lf 7674476113383164837896) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14161240211) (lf 15436177510) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430828) (lf 1035927978309894198) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912724082829) (lf 1130484879725854732) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 6125012663782550487052) (lf 2023603) (lf 2023603))) (node (node (lf 10404368998033136959498) (lf 8412679151501408124952) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416639157) (lf 116561118134336) (lf 12416639157) (lf 12416639157)) (node (lf 1531270608053633044) (lf 1103512760656707606) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293443) (lf 1044936278955327514) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3440961) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 17248559295) (lf 1117004865827848268) (lf 17248559295) (lf 17248559295)) (node (lf 105785658223678075989245982) (lf 1130534360165761072) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 647185) (lf 3539327) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 7527172402059630149686) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416069) (lf 136354475212896) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755017) (lf 8781325793804024987656) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12147957909) (lf 8486276976612030644248) (lf 12147957909) (lf 12147957909)) (node (lf 3959840803) (lf 9150449853951027707962) (lf 3959840803) (lf 3959840803)) (node (lf 14027448523) (lf 1103489670241091596) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 8559964871516177481748) (lf 8121147447) (lf 8121147447))) (node (node (lf 1548437) (lf 125354526933016) (lf 1548437) (lf 1548437)) (node (lf 9150449853405433594008) (lf 1008911878103760960) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1108007568553951382) (lf 1130531060154433562) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260685) (lf 1044936279760633894) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 900818888634728500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 9150593983432754987092) (lf 1728707) (lf 1728707)) (node (lf 17248821471) (lf 1130514569895690302) (lf 17248821471) (lf 17248821471))) (node (node (lf 1695919) (lf 981884783653765174) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 8043735279319965663286) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 1103458883646619656) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960523) (lf 909828288926007304) (lf 7449960523) (lf 7449960523))) (node (node (lf 84023517546408279848181766) (lf 7084387477402337886232) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347742228) (lf 963872583295090746) (lf 169328347742228) (lf 169328347742228)) (node (lf 12396644407632502292496) (lf 1130496974890811412) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153058410315284712) (lf 6272586621870053474326) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1826975) (lf 8043600165833586163756) (lf 1826975) (lf 1826975)) (node (lf 9224227823600260169882) (lf 9150503904843137646664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120868889) (lf 1130531060825522212) (lf 8120868889) (lf 8120868889)) (node (lf 3227927) (lf 1071964475802632260) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740205143286557491204) (lf 3457383) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589991) (lf 1008905279691817012) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311491) (lf 981902373625217110) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806309) (lf 1130531063375659082) (lf 6778806309) (lf 6778806309))) (node (node (lf 1450129) (lf 13690830859) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 8412697182392592056374) (lf 7449468967) (lf 7449468967)) (node (lf 120410282221763) (lf 134702523547656) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584176538181550126) (lf 6124985642184786214924) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1677910037) (lf 900803496814116888) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091751) (lf 1116994970223198266) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107603027) (lf 1130488178931875862) (lf 6107603027) (lf 6107603027)) (node (lf 1153058959936684220) (lf 855785094336987158) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1581201) (lf 900814490588217388) (lf 1581201) (lf 1581201)) (node (lf 69823350956087) (lf 1008916274808094792) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066907) (lf 1130525563401519142) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 8781587038866296668234) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 8412679162496524402732) (lf 15235113123) (lf 15235113123)) (node (lf 860289795624386718) (lf 117661435084876) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825498701915) (lf 1130507971886301232) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 9887797121270329483274) (lf 3424633) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1044936280432230536) (lf 837769594705231926) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14430101705) (lf 14630600794) (lf 14430101705) (lf 14430101705)) (node (lf 131407277777063) (lf 828743704423596040) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801122323) (lf 136348770959466) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 136351656640566) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769924) (lf 1103472078054785036) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859795) (lf 8781343810401557757964) (lf 1859795) (lf 1859795))) (node (node (lf 12550660251) (lf 963853891597418520) (lf 12550660251) (lf 12550660251)) (node (lf 12416639129) (lf 8412679173491640680512) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364884) (lf 1130496975293464602) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3449251) (lf 8781559990880253329434) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3490115) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 1116987273641803820) (lf 15369347237) (lf 15369347237)) (node (lf 17248559281) (lf 8412679184486756958292) (lf 17248559281) (lf 17248559281)) (node (lf 122610245099727) (lf 134703731900490) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 647199) (lf 837764092583575559) (lf 647199) (lf 647199)) (node (lf 837765199679471754) (lf 8412616117599299239990) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 4899512329) (lf 15301689444) (lf 4899512329) (lf 4899512329)) (node (lf 1621361843598295112) (lf 6493947543058389352456) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 117110136316053) (lf 774702707247513624) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 918836585679126586) (lf 12148170915) (lf 12148170915)) (node (lf 1695947) (lf 1130517865075179532) (lf 1695947) (lf 1695947)) (node (lf 7986798647) (lf 6493947549655459119124) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832279693) (lf 1035911485635477528) (lf 14832279693) (lf 14832279693)) (node (lf 1414164371814629402) (lf 1026926276613275712) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5839167513) (lf 1103475378200330276) (lf 5839167513) (lf 5839167513)) (node (lf 3211535) (lf 8560145027595900534826) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 918833287144243252) (lf 12282290339) (lf 12282290339)) (node (lf 1613893) (lf 9150611997831264501844) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1130531062570352702) (lf 1859683) (lf 1859683))) (node (node (lf 3288473613) (lf 918836587893719098) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580123788) (lf 954863183674900534) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1663051) (lf 1103464381204840456) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 7453367386077380771848) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 100615985504407) (lf 837753102030815256) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 119859250413626) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085573325) (lf 138001058529300) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410180968632) (lf 6125057705276382412822) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12819095703) (lf 7379535393577343860780) (lf 12819095703) (lf 12819095703)) (node (lf 1548475) (lf 954873079279550536) (lf 1548475) (lf 1548475)) (node (lf 8120770585) (lf 1130496976098770982) (lf 8120770585) (lf 8120770585)) (node (lf 3162395) (lf 1044949475108126800) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10268844169) (lf 3162479) (lf 10268844169) (lf 10268844169)) (node (lf 15637880999) (lf 126455917625396) (lf 15637880999) (lf 15637880999)) (node (lf 112713432342661) (lf 1008923971389489238) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 1103512764549021776) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 1008922874092453972) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 981884782781349942) (lf 12819243183) (lf 12819243183)) (node (lf 981897982156300426) (lf 1103489669972656136) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 7010429357724455305228) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669463) (lf 7822320312737077985344) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698586323) (lf 1130496975025029142) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563509310) (lf 1044936278686892054) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15101075609) (lf 8043699245025388494892) (lf 15101075609) (lf 15101075609)) (node (lf 69823216705567) (lf 8486529204579442917448) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956933029675162) (lf 1130534359494672422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 8265123224305089069100) (lf 55528894341157) (lf 55528894341157)) (node (lf 21475369022) (lf 8412724216084984234060) (lf 21475369022) (lf 21475369022)) (node (lf 52232909938767) (lf 1130514568956166192) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11610988677) (lf 3187075) (lf 11610988677) (lf 11610988677)) (node (lf 58827831877675) (lf 7896071254737473241142) (lf 58827831877675) (lf 58827831877675)) (node (lf 15503909059) (lf 14630764634) (lf 15503909059) (lf 15503909059)) (node (lf 15504007335) (lf 8781316786604770230280) (lf 15504007335) (lf 15504007335))) (node (node (lf 10182981044251920580612) (lf 16644137080) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879686289) (lf 7527136375461634375738) (lf 11879686289) (lf 11879686289)) (node (lf 990906280989720716) (lf 1103475376589717516) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2040053) (lf 6051207677487115059220) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 119856968712216) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288703129) (lf 8265123235300205346880) (lf 106115288703129) (lf 106115288703129)) (node (lf 1761367) (lf 138001058578458) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 936849888569327652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 1116987274044571692) (lf 99517413499013) (lf 99517413499013)) (node (lf 5570601027) (lf 963886876946251860) (lf 5570601027) (lf 5570601027)) (node (lf 1008928926708973726) (lf 134705074077790) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1302673) (lf 11543085067) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 900819989488533558) (lf 3288703019) (lf 3288703019)) (node (lf 57729796874249) (lf 1117018060370149476) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 7674539163777948139528) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7822230218758660702340) (lf 9150395792063801491480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 8412670162993851039802) (lf 12282388627) (lf 12282388627)) (node (lf 1958095) (lf 1103512759985618956) (lf 1958095) (lf 1958095)) (node (lf 16712130743) (lf 828753600833699860) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112411) (lf 136349643374616) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559979) (lf 105561572851776) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120885321) (lf 134702523777060) (lf 8120885321) (lf 8120885321)) (node (lf 3326223) (lf 882809992917844030) (lf 3326223) (lf 3326223)))) (node (node (node (lf 73735) (lf 3490139) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 116560312827956) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 14227947604) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 1103496271069052996) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436219409) (lf 12482723847) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 8043744286519220420662) (lf 3288719403) (lf 3288719403)) (node (lf 58829979639883) (lf 1103472077786349576) (lf 58829979639883) (lf 58829979639883)) (node (lf 827469) (lf 7674755336560062316552) (lf 827469) (lf 827469))) (node (node (lf 118209782210711) (lf 7527172385566955733016) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 1008908579568877626) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556881) (lf 1130514567077117972) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056413) (lf 8781397859094644441110) (lf 2056413) (lf 2056413))) (node (node (lf 1581215) (lf 837764095804915756) (lf 1581215) (lf 1581215)) (node (lf 12685058221) (lf 8265105225299742343240) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 138001058676774) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 8560199081786545356862) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 15637815461) (lf 12080627764) (lf 15637815461) (lf 15637815461)) (node (lf 125908377247941) (lf 9150611998930776129622) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474179749) (lf 1130534363252768862) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10134659219) (lf 119853881704455) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 9150593966940080570422) (lf 16040452267) (lf 16040452267)) (node (lf 44535388921925) (lf 1130517864806744072) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 8191020978444014092300) (lf 2023669) (lf 2023669))) (node (node (lf 10268876937) (lf 8265096191712208519192) (lf 10268876937) (lf 10268876937)) (node (lf 135802505322647) (lf 900825487046672448) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134467) (lf 138001058545686) (lf 14430134467) (lf 14430134467)) (node (lf 141303889002688) (lf 7231871359099246788634) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2617548835) (lf 918828890439909420) (lf 2617548835) (lf 2617548835)) (node (lf 106115691405495) (lf 126457259802696) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305051) (lf 138001058709546) (lf 15101305051) (lf 15101305051)) (lf 3326251))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 8486457131592242069548) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309487) (lf 7896161338824648720460) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 1130525563669954602) (lf 15101305037) (lf 15101305037))) (node (node (lf 1269899) (lf 3424627) (lf 1269899) (lf 1269899)) (node (lf 15637881009) (lf 7896044233139708969014) (lf 15637881009) (lf 15637881009)) (node (lf 7822338331541218279556) (lf 123159932829786) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099005867796758692) (lf 5682227753418909384712) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 12013723795) (lf 15301640203) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1026920779055136822) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 1103512759717183496) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 6493929530858903093260) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 954846692342661144) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 8265096213702441074752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 1130525562327777302) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 7453277323980437848090) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 1008900881645305900) (lf 12148056227) (lf 12148056227)) (node (lf 12953575609) (lf 9150611993433217990732) (lf 12953575609) (lf 12953575609)) (node (lf 105784551419033653416149022) (lf 1103509463866605616) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 139275) (lf 3408255) (lf 139275) (lf 139275)) (node (lf 102816082665643) (lf 105565330604086) (lf 102816082665643) (lf 102816082665643)) (node (lf 126458200178888) (lf 1035951068054077536) (lf 126458200178888) (lf 126458200178888)) (node (lf 1908841) (lf 7231799291609604079624) (lf 1908841) (lf 1908841))) (node (node (lf 12147925139) (lf 7895981166252251250712) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 8412580091001303466042) (lf 3691421747) (lf 3691421747)) (node (lf 6375989323) (lf 138001058463756) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 7010438369321756573716) (lf 8523817079) (lf 8523817079))) (node (node (lf 1810587) (lf 9150593950447406153752) (lf 1810587) (lf 1810587)) (node (lf 16711688377) (lf 8412724209487914467392) (lf 16711688377) (lf 16711688377)) (node (lf 16577716439) (lf 1130517866014703642) (lf 16577716439) (lf 16577716439)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 864790091615698996) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 8486511196778003169364) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 138004682702958) (lf 6510338129) (lf 6510338129))) (node (node (lf 1695883) (lf 837769590141796359) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 918834386655871030) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077641) (lf 1032298) (lf 15638077641) (lf 15638077641)) (node (lf 15638241481) (lf 8560081958509419560968) (lf 15638241481) (lf 15638241481))) (node (node (lf 84022336846697872777953286) (lf 819738702179123224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 8043744288718243676218) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 1103472078591655956) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161192) (lf 999900282278887444) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302683) (lf 810742498040643628) (lf 1302683) (lf 1302683)) (node (lf 9224227824150620029082) (lf 8265060189303468556360) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510256153) (lf 1103496268921569316) (lf 6510256153) (lf 6510256153)) (node (lf 3326229) (lf 909834889216999492) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9739988966106397196292) (lf 3342687) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 119858847760436) (lf 12416508069) (lf 12416508069)) (node (lf 117111478853827) (lf 1117009264277127252) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 1130517869235929162) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1187977) (lf 13422911560) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 9150548930943806783542) (lf 4228243499) (lf 4228243499)) (node (lf 99740291233317385788735498) (lf 1130496974085505032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 5534689831825006821388) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 963870386419851410) (lf 900803495471939608) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11437512780695877238806) (lf 126456320278586) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008921229322190992) (lf 1103509461987557396) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007261) (lf 7674638250666331865110) (lf 2007261) (lf 2007261))) (node (node (lf 1253521) (lf 7527172396562072010796) (lf 1253521) (lf 1253521)) (node (lf 35738356244511) (lf 981894677043822664) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610379350219) (lf 1130514568285077542) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 8560226106682844512324) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 954857687458938924) (lf 12013854883) (lf 12013854883)) (node (lf 864796144299327646) (lf 116561923440716) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810637) (lf 134702523875376) (lf 1810637) (lf 1810637))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1044936280432230564) (lf 837769593363054646) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670172896167501956) (lf 1035947768177016922) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012188368994) (lf 8781280757807751200776) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 7748434236364146507923) (lf 868359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369121227842879504) (lf 12214681654) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121509793849541) (lf 1103464381473275916) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056419) (lf 6272586616372495335436) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426501148682) (lf 8486466127796380549144) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 101717107974297) (lf 9150539929242110165056) (lf 101717107974297) (lf 101717107974297)) (node (lf 117112149942421) (lf 1130534358420930582) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 7674728324857902694426) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873787397950750852) (lf 3522881) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125906229436579) (lf 9150611975841031946284) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953559217) (lf 136353133035596) (lf 12953559217) (lf 12953559217)) (node (lf 123710025195735) (lf 134702926594110) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 253963) (lf 981868287690473479) (lf 253963) (lf 253963)) (node (lf 783720904639398026) (lf 7822320307239519846454) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 57729796874309) (lf 15033417824) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 6051225685288554807304) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295441557) (lf 774702705905336344) (lf 14295441557) (lf 14295441557)) (node (lf 3959840787) (lf 109963645616186) (lf 3959840787) (lf 3959840787)) (node (lf 1712335) (lf 1130511268005314572) (lf 1712335) (lf 1712335)) (node (lf 8523800679) (lf 8781325800401094754324) (lf 8523800679) (lf 8523800679))) (node (node (lf 1810581) (lf 9150611964845915668504) (lf 1810581) (lf 1810581)) (node (lf 1531963) (lf 1026926275271098432) (lf 1531963) (lf 1531963)) (node (lf 6510272597) (lf 1130534358689366042) (lf 6510272597) (lf 6510272597)) (node (lf 3293453) (lf 1071957877524906022) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 109963242962996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1859779) (lf 1008922873220038740) (lf 1859779) (lf 1859779)) (node (lf 15101305041) (lf 1130517868430622782) (lf 15101305041) (lf 15101305041))) (node (node (lf 927837191354318986) (lf 100062672109579) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 97318390243469) (lf 8265096208204882935862) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 1130480481410842632) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 936849886690279432) (lf 7449960491) (lf 7449960491))) (node (node (lf 84023517546408279781031942) (lf 8043618169236979400728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 8265123232001670463546) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502259728) (lf 1103478675661520916) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9445854497302812360888) (lf 6493947550754970746902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671579287) (lf 8412535047308448284716) (lf 10671579287) (lf 10671579287)) (node (lf 12953559227) (lf 7896161336625625464904) (lf 12953559227) (lf 12953559227)) (node (lf 8120967241) (lf 1103512761596231716) (lf 8120967241) (lf 8120967241)) (node (lf 3277079) (lf 936859785516154954) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205143287027277830) (lf 3228009) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637129) (lf 123157382692916) (lf 11879637129) (lf 11879637129)) (node (lf 125908377182403) (lf 119861129461846) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047258181) (lf 1130534361910591562) (lf 7047258181) (lf 7047258181))) (node (node (lf 1712273) (lf 13691347020) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 8486484158687564480566) (lf 7449600047) (lf 7449600047)) (node (lf 120410416439491) (lf 138001058430984) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040902862) (lf 6272559594774731063308) (lf 16040902862) (lf 16040902862))) (node (node (lf 1677910025) (lf 7822338305145354944536) (lf 1677910025) (lf 1677910025)) (node (lf 105015777091735) (lf 102263037968442) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704933443) (lf 1103472078725873686) (lf 5704933443) (lf 5704933443)) (node (lf 69826438225983) (lf 882806692101259286) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1843345) (lf 109962706092076) (lf 1843345) (lf 1843345)) (node (lf 69823350956063) (lf 123158724870216) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245001371) (lf 1103509463195516966) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 8560289163674697580624) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 8486466138791496826924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581121) (lf 8412697194487219961932) (lf 1581121) (lf 1581121)) (node (lf 69825498701911) (lf 1103489672657010736) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1044936280432214152) (lf 7379562420672666271798) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15503843529) (lf 1117012562409242714) (lf 15503843529) (lf 15503843529)) (node (lf 16577798375) (lf 7010429355525432049672) (lf 16577798375) (lf 16577798375))) (node (node (lf 29138736029701) (lf 8456585227) (lf 29138736029701) (lf 29138736029701)) (node (lf 106114751783085) (lf 12214845494) (lf 106114751783085) (lf 106114751783085)) (node (lf 936861435992506508) (lf 1130493675819008012) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 8265123213309972791320) (lf 12550627475) (lf 12550627475)) (node (lf 16711622839) (lf 963875880487796800) (lf 16711622839) (lf 16711622839)) (node (lf 1098995421161226388) (lf 1103478676064174106) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3547567) (lf 8560226083593100328986) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 94566456573996) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545776) (lf 963886875604074580) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 122610245099679) (lf 138002266783818) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 647215) (lf 918828891312324652) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 900819988146356278) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 125352782151780) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835916005) (lf 828747002958528520) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12147925125) (lf 7896017195049270280216) (lf 12147925125) (lf 12147925125)) (node (lf 12148170899) (lf 112162668904506) (lf 12148170899) (lf 12148170899)) (node (lf 14966972619) (lf 1130525561656688652) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 7231817312605183361044) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282450497676) (lf 10201415704) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1414164371814563866) (lf 126456722931776) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510272585) (lf 1130496975964553252) (lf 6510272585) (lf 6510272585)) (node (lf 3244303) (lf 936849889374634032) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 112162266251316) (lf 15503515811) (lf 15503515811)) (node (lf 46734412161093) (lf 1026937271729553492) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 1103512763341062206) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957261) (lf 981886982677020730) (lf 5435957261) (lf 5435957261)) (node (lf 846771849111306380) (lf 116560447045686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 50033081294923) (lf 1130485978969063432) (lf 50033081294923) (lf 50033081294923)) (node (lf 876645) (lf 7674728314962298044424) (lf 876645) (lf 876645))) (node (node (lf 118208171548823) (lf 8412580072309605793816) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 981886981804605498) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085573321) (lf 1103486372243030036) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056411) (lf 6494001593950499291158) (lf 2056411) (lf 2056411))) (node (node (lf 14966579351) (lf 7527109346167288709164) (lf 14966579351) (lf 14966579351)) (node (lf 12953559221) (lf 116561655005256) (lf 12953559221) (lf 12953559221)) (node (lf 12691792315561036808216) (lf 1103478676869480486) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3195163) (lf 1071971072872398928) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13490069641) (lf 3244399) (lf 13490069641) (lf 13490069641)) (node (lf 15637733513) (lf 12080463924) (lf 15637733513) (lf 15637733513)) (node (lf 125908377215173) (lf 123159664394326) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134550210374361710628) (lf 1130534362313244752) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1812111379) (lf 1117009265149542484) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 981896882577490058) (lf 1103492968507588616) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 7231790286609372577804) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 101715094462613) (lf 9150503878454858579992) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642841255) (lf 7896107289032050409536) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916739) (lf 1103478675795738646) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 1071957876451164182) (lf 17249018081) (lf 17249018081))) (node (node (lf 15101075601) (lf 8265060173910305767468) (lf 15101075601) (lf 15101075601)) (node (lf 96111964126363120197550110) (lf 125357748158536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956933029609626) (lf 1103478677137915946) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3211583) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 8412697176895033917484) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 21475369008) (lf 1008918473831350348) (lf 21475369008) (lf 21475369008)) (node (lf 69825364451415) (lf 1103496269726875696) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13758472325) (lf 3219847) (lf 13758472325) (lf 13758472325)) (node (lf 90067113590792198824411146) (lf 8043645207327418089526) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503909071) (lf 1026943867457142880) (lf 15503909071) (lf 15503909071)) (node (lf 16577847527) (lf 6272568599774962565128) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840614172431630340) (lf 1032199) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751766673) (lf 7822284280641524072506) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 1130496974353940492) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 6124994653782087483412) (lf 2007269) (lf 2007269))) (node (node (lf 8043618172539877081226) (lf 9150566928849641881624) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184565) (lf 8412697187890150195264) (lf 136902151184565) (lf 136902151184565)) (node (lf 6376054807) (lf 1130507970409906202) (lf 6376054807) (lf 6376054807)) (node (lf 3227913) (lf 828755801064947750) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 819754095341912116) (lf 125906229502117) (lf 125906229502117)) (node (lf 5570650179) (lf 119860995244116) (lf 5570650179) (lf 5570650179)) (node (lf 1008928926708908190) (lf 138003608961118) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1433745) (lf 11543863340) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 8043699250522946633782) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028745) (lf 15435907174) (lf 7047028745) (lf 7047028745)) (node (lf 16712016103) (lf 8559982879317617229832) (lf 16712016103) (lf 16712016103))) (node (node (lf 1237015) (lf 6863008534118911098904) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 954865382698156090) (lf 12550824099) (lf 12550824099)) (node (lf 16040845519) (lf 1130534357749841932) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 7674638249566820237332) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375596059) (lf 10201579544) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 136352327729216) (lf 105015911276715) (lf 105015911276715)) (node (lf 5839069209) (lf 138001058660388) (lf 5839069209) (lf 5839069209)) (node (lf 3178773) (lf 909831590682116158) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3211615) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 9150539922645040398388) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926090784102505085681668) (lf 1117009263874359380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 1130525565414785092) (lf 15369789635) (lf 15369789635))) (node (node (lf 9731940489) (lf 102263910547514) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 8265105215404137693238) (lf 3288719399) (lf 3288719399)) (node (lf 58829979607107) (lf 1130493675550572552) (lf 58829979607107) (lf 58829979607107)) (node (lf 827437) (lf 8560199052099731406856) (lf 827437) (lf 827437))) (node (node (lf 819742003801809042) (lf 7822320290746845429784) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 34638307581975) (lf 1026922976736215098) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085524113) (lf 1103496267847827476) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056381) (lf 6494019608349008805910) (lf 2056381) (lf 2056381))) (node (node (lf 1843359) (lf 837764097147093036) (lf 1843359) (lf 1843359)) (node (lf 1548469) (lf 963880278534307912) (lf 1548469) (lf 1548469)) (node (lf 52232909840411) (lf 1103486373450989606) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 8781695118660283990078) (lf 3326235) (lf 3326235)))) (node (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 7084387493895012302902) (lf 12416491657) (lf 12416491657)) (node (lf 117111747289221) (lf 126458199326806) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867797004484) (lf 1103512766159634536) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 10403094675) (lf 119856096428122) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 1008906380545622070) (lf 12819226791) (lf 12819226791)) (node (lf 5436448843) (lf 1103503963624030216) (lf 5436448843) (lf 5436448843)) (node (lf 2056437) (lf 8559955859918876213260) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 8412670144302153367576) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 8412634137495366893632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 1130507970141470742) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 7453232287984164061210) (lf 3162371) (lf 3162371))) (node (node (lf 2885984291) (lf 7896161321232462676012) (lf 2885984291) (lf 2885984291)) (node (lf 106115691405487) (lf 13422641224) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 1130507971483648042) (lf 14832853205) (lf 14832853205)) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p40038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2c82e824aa20f22743f351058162440e87990faa203227c3eb50ff8bbe063287dc75f0eb20b5416c808905f643ea87ec2d921f7081c15a50f983961d643ab86430c7203340f88410a1ef02e487ac7d7113e1ed2879c1cb0eb20bd421584108163391c05890eea1e31e043cd8066a1df1d640e590ed884e1042875c1d1215502c63ac80b12195439e07e815e8163434470680b105ea38b415c8dd1057634fc17f8df506b60dbc6c781a30356439a874c7cf10f61fb2873cdaf01f206ec0308d6b04fe34240b5803501b242be0a38067147b1f24512c89d0f35103e44f87c081631d64851840d081e1d5c51e81cb21461d6420882ff081a02c48688e0d0e261c1c6c78385215e0e5c1ca8a250b8224a286fc04702f24366264807aa1a713ec2704a3da1461d64206840f0eb2434470690d321b2104417f840d01621c4c3838d8f070a42bc1cb8395147a170449a50d58a5e033a868c75901124342869d0d5082e434c86c80b10eae020486f8e7d21d20b6c17f82f51bea38b403090e6a1d3020420b80b10eb210541ad837b1bea018410082e504961f9c3c087ff085638b4874830aa1bf020486a841721a643640588759216a437c20a835b06f637d4030820105ca092c3f587870f6e02e421590e981a2105c71690b901aa036473b8d3f1a120214023817900f6033c2a980a4a1bf42d43ab80c5019a0b6c17f82f5218237d47168daf00c242fc2ef90b901aa437c73750e38a1a13d286ad0d521a5437e27a8e770a1a34fa869d0d901621d643ab8d8f21a639f48718411019a0bec3218e0d0b3a42be86f80f301f242ba871d0d31cfa363c02f80b10eae105c87182db05ea0bec7168e0d0102439e85c90e5a02239da871d0d90eb2439281fc08b207d434e6c7805f21b202c43ac8757216a187c85980830bbe36bc043819f21a603cc70690df082e438c872c4150722391a871c0b105b60bd471690bf01aa43860d18d3ea1bf017c3ac840d08220d6c16d82ff029e37d486ec7d10402092c86dc78f0fdd42ce3ab90b2a1b31d5c0ec81d11cfa36bc2ef90b2a1af1fbc05c878f0f7543563ac840f081943063ac87572181434e3ac90d185f60ac2867d0111cf902c60588daf0376363c72390cd8eb20dbc865c427081902c605780a90342068c6b58d3f0076023c3d48785100206e405980a90eb202c4208841708560c2c71650c7810e4302861c201049502c60dc80b301621d643ab80c5019a0bfc17d90c31bea383473e82010c8618fc2ce81f1081a0d6c12587ed0f161f3c8638daf033e03cc08280ff1b1e35ac864c16d0295431e0dd840f1b1d43160f8863ea1871d643ab81c3037e363c6d790c1820a067a85fc30b217b02e43ff90bb913a1eca85cc75701ba0c2c3ff87810f6602e429090b2a16f072c20a50b58eae149c859d0671cdd42c63ac80bd017e1052857d0ab1b5d42b611c9064a1571d643ab90a9810e067a853c53b0c853fde3938ff6a14b1c4438384a3094a14ec2d6440f86de391a206c40f01921032851c4271c8d205e39084710c16164a3cbc797102d420e8418818a1431c843a8420f841e084438d509f8e3a1af43a6509d82b20e1284dc09b0a3942663938774a0fb41f440c509786964256449909391422032848c72321211e5644a8795105a106a848c33106a5423e39e871d0ef20e4c3a8508da08a00ba3ccc7991051422638e85732111422e3998774a11304ec2ca5087905220464528810a10b1c842b9860d025e1652407c80f083a1e5441648a39146420e452880aa1030c9c1a5507f82860d92443c8870df541f64528890a0f71e5440a8364a0f31d641e383c9067e0aba83bc897101d41d61ed876ca0e70bec156456b85f20aba2b0c561018215aa838c71f0cfd0826104820720b141be1e3905920db022410382fb055d0b2e10382cb055941ae2d485a1021d41a6225901ea0cf022c29a844b09f14196391839b07ae0d42831cc2520c330bc3548c288eab1ddc3aa505f861e41763f3905b913a1ffa1e5c75907a60f2a82cc7590795075e29d81d70b5218ea82bc3d90ed94156251873f0941414e073817d00f5414643d87cea09f14d4826c4a320971a4434b871aa0930f441998350a08f031c01750458412082c38d50438a6a1282820c08b1a0240fe29b84f8a07b1cec31c503b8a7e033a81cc6070a3140de38487150b5940d629881cd0c7540ce3bc8754a0631ce43a9502f8a421532816c6070a3940ae38e8754a053192c813c5310ad140963ac8b6ea04703b4191502185ee1bd280fc08b0a6a13c25a4c7070b5a2d2280ec6510c9e1db280dc5310ad202f431f501999f2177c6804b498eb22d2280bc6490ed940562d6873f2025402e04584452015404e29784c10c7b110c25146398c7a032c31c50078a5e401a808c1cd0c9614c431f500f8a5e1324251500d81d6133c03d500b8a1614b427850098a5e13242505007899215a2117c243045e00ba802c7110e06400e30783e10ed94006307876c9fff0834156486b914221aa7fec7190e160e5412e83849ff71a845bb4ff98aae157c0674ff78e8e1dcc4488ff5914a228a7f9cff3189616cc63b4ff38b72171461c4ff18aee15e40174b7986560f941d94b77841a0be413145e18c2615c42f04adf95be16e42de8b7895bf2ddc2e78b9295633fc455885cf15bd3fc62dc85bd1565) (ReplayFast.packedGroup 6 0x1b548af8d9311fa37b28afc08100c208043c58c8f85421fa4510c89f0fe923f605881f7014e075414e915d0daa14a414c808105c61d7c3ab870f0e0e06fc2ef88fd191e288435282d105020a0c8af80b90f6e1e1c6ee87eb0f15457e06c8ceea2bb02040ea91430eae419c8608da51bce39a40df82010a56443c06880dd01b203547338cf921be34c2893c04721b1243e89387ea853b450c86082e3053a14a436a86e910ee1e1c3f5890f1bda446e030878a921f1d5c4878c950f16177c6c9429d857602048a1875720ce43041718d311b4a379c73480610f1614ac0df87e90fd61e143c387d70f6e21dc05c86e901ba0a74733875720ce43046d2852f223639a40df915b831603dc0d58d5ca28b1d648a28cbea2b3379c67c878b01b2417a8abc7b3113a1e9a5f3c75901120bec1588be721f5454e06a82c1061d45468a6914f82f201ea8a6c75f0eba011c02481b6a19314b4864511f81721e443de50e38f6e02e25f3c08503aa1d6417d82b1082a0b341b7828c942f07ec15a478b84020932053c1f70162285c88f80d10f16075486091511b3237e4053804702f201ec5f38e251bb243343ab870f0e0e419c2658e1d0d4a1b542ef8c8ea19b1a2c2658e2897cf07548a140a79bb207548a88df9040243046cc80d1014e0bb4030875719d6036c71090cd20220a3414a8e2500a2438c3c287e9049a1a2483384c72026387470c86d50bbe12d45f350e3810a45343fa88410a5e432470e86d50bbe0a8427282b709f60292864c0850eae438a3c5d11f0152285c05881f71bb20bb40308d79039645446fc8201229e33ac0d190c91b32092c07c87ed0f161f3c0a3816b035635428a7c1f70162285c0e591511c2237646fc8201229a0bb4030875f0eb21c3c383828b04fe1a9471482d10d1609343f5878710ee28c43749145853a2d9a88fc1cb142e02140fb8dd90162453c8a88df922a603348ab911f2289455e3ab90c11b32419c70e86d5223638948aac5df1929454e0fb8dd90162285c8a88df9040202148a7914d05da01843ac87130e0e104420a839106b603841c2824b019e43043f58d990f0e1edc05c81bf0a7638928a8c0850eb21c4c38382fb05620b342088415056a0e4400f80e1070a0a341478179099601ea8a7c75900fe02046cc8df921560bec8a4c029056945168a682ed00c202e43db87870fd6432403087590496430c0fd8df905f60ad2864c75906b6432288fc1a3223d285e50b8759219310342138e10942f07dc6ec90fb21a237e41008d2300fa02c48a682ed00c21d5c387870706b6092c3f487eb0fda1e143c3878b0fea1edc3e791451c42072c8648a1701721a94069906719d6387414186d51b760afc1504a17a28a38846ec90fb21a237e410082ed00c20d6c12587ed0f161f3c3f587870f6e348c03e914d0eae1c4c3888707219202e40698ceb2022452471283851af209fc1458dbb1c520afc34585ad0b3e285a8a6c7570a52452e8338e1ca293348c03e87572022389429580b901a633ac860875f0eba06dc8a3c0490992414a864c757219243046cc81bf202238928a2cdd921f643446fc820105da01841ad824b0fda1e2c3e787eb0f0e1edc691807d01ae149405c81b9219243046cc81bf228a3892860c08721814516030807d0a4a0bb43f587870f6e035c05c81b9228714ec88dc75721f316a432150c983720d6c6ec80611af2447c0e190ab1c4a03cc07f90f91aa2167486441f781621d6417f911b21f6450c0fb81b9082210541c8825d1c22349c15d88c19462451451948b9936626fc37289b683ef02c48a1911b21f6434417f8759039643bc208841506f609747088d27082e1d5c15d800b0a3e149429588b9019e03bc0fb863f1ce122e646088bb0dca22e28a2c6e51475002e04082bb01aa002a8a1d11b21f6434417f87591bfa0db485b514181e603e48758d94a27f419c6d2513d80ce000c0a3513b81ba149485f5139811e0c2c89bc7a9226b227c4005133811644c629680cea2431d6454889d3053a2c3a88dd11b04ce072c890512f911e1f32896cbc117721b945db512b8f9a449e44787b6a2430bfc070911b010a444c058875908221054067841706f6068c89082b7224d1e3e3c78806a24f449c29d9129a25236a40e18d6ca25306ec0df8d86a24f3844892851f001614bc134912280170b8c3ab830b217e1ffc005805f0f0235d43f9906705421b546c1512580fe02046ca512381ba036467e5121840a0144042875f0e261c4438786ff014a06ac1a9810f048a411c135846d0cfd446e17f8085222602c43ac81cb0822105420b836d06f6038406781a3223637f46be8e111b3a0ba40dd807f0a3e017c85f80dd0a5e38ea88fcd99037635e288ecd95037635d288dce111b7e0ae46fe5119913a1f2288bc067217702e485d879aa22b21ec3ed51138eb2083415a511186da1032851c35b082e4172058c0b121e638b2058d0a301621d7c18382d105f643bc723510f85be01843ac80b9217e1edc20b8787081a1fac1ad824aa147072c851510d86b61032512ca250fcd442e3ab90b9217e39dc85a90cea21306ec0a3510585fe0e12851d10b06b6441405882cf1c5a442468480d900ba0b3470682dd0eb2428c20882ff035637d46b590c3006a1f9c3c0879b00ce391c0b5836f1b1d442e3ac90a30819442613f8e46a0bb)) (q (ReplayFast.packedGroup 6 0x464c66d8d9d23430a1413f8d99057236428cbcd9f19e6465c8cfc1a31a55465e15f82bb1b8209ec70a47c18eae1d648cb8d9f010e43046bf81c7033e068c07f8d2b1ab2034c0b587c0a183073c86047c1a3360174033879b0f3a227444f87e70f82430c6f0919d1a560afc15d8dc104ca38528cec1a9023635628cdc033006a34ac0d48d58a32f1d648c89193232e46660e584108f23149c3c851979b3a46561c8839b147d464e8c881d122ee43b48798e10a3230c0c17a800aa31f068c691517783a2430438987070eb20c1c005830321da10548bb8384a31b0c0c8c5c5330de546263e0889f0f39461e19483b5103222944488746a30b365436a8da4a033406466d46238a3e14e4299853f0c4642fc06e8e711cce177c6d346238312188c6d451838a7e1bca8c0c307001645fe181917d8a7a1bca8bdc533019d45e634486f0a2ef097437851758a4e45528b9c0cb0de543b63ac90eca2df07548b75171860e002a8b7c36f02bd23f619488fca1f722743f94df1a1f637c468f51678eae419c701510f81120bec3ac82b1056a0adc0fd910ea2b3223c3f551459aea3534673914182d6051a88ec0d901aa333a87dc2c1057636da865c88f0f3d24be030892ea1071b546f34dcd8eae14a48aa40a780be02e4895814e801707dc3ab800b22aa1d5c83380a68f03037405c40a7814e002c71b40a780c2002c05880a705c607dc38787070f020a0413f86a5053a39b434590ef05f6380c8a2915891fb0d2484183b48f27229440c47818016029c0fb80b10ebe1c3c38387810d4a1e4c6e28dcd21961a2c1688db7228a28c23c9c70f0dfe1a0414888fd0f25432e04587590eae0bec15a802d09f2032c87647938eae419c73687930d16230465990fb0ce6037c0238e5b20a7131403d4781801602c405382e30eae0a2c8338dc519f207f406c8793061e01843ac87ff0f021f9c125835b21951e4e15b82b921a2380a3c2d0671b050a763ab90668017002c2138793053a080405886d500c2020c05382e30eb210341ad90c30fd21e143fa82bd054123f63ac83a5072a10323c3d0950e8d0a7605880a7053a020c29487930016414c47e916f22ce43448a0806105c607dc3ac870f0e0e072c8778427019a10341ad83950f0e068c0d08d1f1a9a0b046db828104fe1a947058ce70d1605ac4d9478781061d5c88e8d9501721ed43db87850f0e1f5c3e6818d029e177c2ce86431c0d45be86880d101ba036406a8e0519ce347c0e584270306011c03d8085014a45b62ac81f8a2cf43448b69167223945b6030916b85c62f9a8b3d0d103a242ac07f8d4d05c6068c68f915d8076023c84bd0970f5123f6005879300c202c42948083053a029c171875f056e43ec47e82d104fe339c06c8be70346447247ec29d03ee23f2829c00b0f2602c414e80a703ee414c47e8d74a0a7020c17186d50402414c145828119ae35c406c82b9054244fe3fa9097a26a0c3a829c70f0e0e1a946c5868b197d002e14e8d7d03ee0a7418680cd03961d643838713070a103400581c30eae431471f400b83ee0a7418682fb0eb21c1c3898385081a105c0588529014e1d5c3888dfd0daa002c69381a31b3a414c8088e3f0bbe31b62d6859f18d9414e05881f7053a0c3417d8dfd0daa1e4c2948083014e0b8c71d80dd227d37c615c8d169b670124829479383ee1e4c6ee492f806a019a3c9c0b103ee029c14e88fd1baa1b546b9875f0eb20f8c213840d072a0e5c1c687930d4e0a2c1408ce305a236cc15c8a37146a277449789c70e4e05ac194880da12e1d1a3c9c7590e1e1c1c37f86a51be232fc5b58cc514ee44b43548329083a32d441586810f260864406834891fb0bec186c7590e261c1c0e590ef070a105214ec1f711fa07dc3ab830d053a45568338de6a17b227c3d44be7a17a0c3a14ec0b103ee0a741868be7014e1d5c345906722ba39b415c8dc5050238da89fc20100c21d643ab8c9516d6459c0c4878101721ffc3db83110f0e105c3f5840d21bf0d6c86147918eae44fa186cbe703aa4304892829d0d12029c0fb80b10eba1d6c3ab85290daa437c6c980610d1636b48a18da9061a0adc15c82bb1b22344c141805119b603643c88c95198e18543298ca88f23021426380e50a5e404c25180a51b4610e427d803909c612d4423806b0f221e92186c20100c20c3286fc0b117ce1b540ea81f721be45548a18deca2d31d5c06e90111bd545563ab9154a1bf02c45f381d52182449405382bd21bd459e3d987f3017206241525165a28639c28b1d1431a6d437e10080610daa0c36171875905421fcc3fa87810f0a1ffc3f490c306b6103420b830c97cf07548609125053a02c405382e303ee1d643ab8dd51b2a0184833914321be380c7038529037e177c05c87b30f6a1edc3c087850f0e1ffc42087eb17ce092c1ad840d22c3105c1884be78eae419c7018529002e139c3728c9c853b075486080b1014e0b8c0fb875720ce450c14e88fd1baa381c6ca8e030a562f9a86fc0d101ba036406a8e0519ce437c68f4be783aa450c70385df037e020c03090c117ce02e406880dd01b23814673914f899245425f3c08300c21ed43db87850f0e1f5c3f5824d0026063247ec1d50eb2022417d82b1056a2f9c20a822506de0a3c26590fb008e037c8a7429d83aa450c86080b1014e0b8c0fb829d22ba) (q (ReplayFast.packedGroup 6 0xbf46d78d9905c21d5c5888819177a0fd43b78da92022369c470913a90331d7437f871107d229e44dd832907722064452880b069604443f3c1190b2a31821f3c75913ba28dc1f489e2822f01846ca91250402323c8614113865a367c3cc829b0ebe1d6c3f38d930226045c21b839107cd1f9e6cf84d90ebe1d6c3ac911311b21f9c4ee8a3707d2278c1c884368fcf1d7c3f348d99b3e1d7c27b87e785a2099c6ce4623954a2ca227bc75913a2277208bc29b0f321364196875f0eb6091c0898417086e0e441d383a5022d13663af8089010a0b5445d43e78eae07240e681e51ada36a41af8b1315e2185457c411780c21e646cc832d1b3e0b8414d8757022e0f9c58988cf15e2285c3f3889d0ffe0c2c06880dd019e369c31190111b5e1dbc6d443e7822e1e646cc832d1b3e0b8414d875f0eb20fcc1af8a37199235b40af8029056a3654168915f050208d46d686a9196d045e3cc8d99065a367c170829b0ebe1d644ee8a8f16da0d7c6b6815f00520ad46ca82d122be0a0411a8dad0d522d7a089cd9300c21e646cc832d1b3e0b8414d875f0eae1d641f3902516a6277446d88d916520fb45478a171b3a1fbc3f5838d072a21944478a4312a21e343fb82a31b2a0ad401681fb040e0b640d580a31a8a13dc59a81170226369426c801887cf464c196918f1b261e646cc8d9f05361c4c3838aa507020e541f380d101b2037406a81f919b6369c6899151010a3fe21f3caa506b6018417088e307d20f9c48c8a170fde21943dd9195122e02e28cac51f019e1bcc0778daf0a4a369a50bc0610eb2285a471c0610eb2238c1858803111e1fac50bd0c30496285c6ca5193865a07248c7cd931b3e1c4c38387591ada0e241af8aa5151d0cb63cc832ca243099c16850ed884a36723ccc29b21e62c443cc8d9f22420fa4663479996221c4c38390c121da09b41c48799154a0c6c4e8ca3707e62742552caa507ca0fcc5de4aa596260fa455247998e1e1bfc8768279050e1a0486087130e0e09b41c48dc11caa44843cc867116011e66588830706561e641da5121a2422ee23ccc41b0f322062890c31b146543b68608b110e261c1c1c190ed063628dc89089d0a1db1c4c3838383162243b45528bbd22430fcc71850ed8e261c1c1c18b111c620fa41f28b12a16f45f435250ab87da2a3a132c26507010a6e14d8b118eb22daa422c2a50fee223c3f5878b0f831a24377432da3220cb48778d9c8eeb07541c2432da32207448bb90ed1c210a6e14d9193065a3672197c7310c2e1dd2196c29b232243ba14dc845065a0cbc40c88a510520a6c70a87c104f2370420d91a28f830cb4718429b908a0cb46cf90c11afe0adc1db8dff05360cbc40c88a510160ae415d8d2b0352356407a87c1148f0ca41a44845865a0cbc40c88a510160adc1ad832b108a291c1db8dff16223784718826704da370415c8e1496230d6c52382b7076e37fc58882bf233d2eee293829d1c992ebe72685291cb10ede0438759076d2c467188087056e1d646e0834904fe09e46798e15162234ac15d8dff040e0aca588c0d9233643046bf81a91ab203d40b5892f23124672523c759232228fe0e88414908b0d6c19687591b3e464485b432da31e0cb21dbc2b3056200a406490aa865b44841f1832f10322294448880b056e1d7c38987070eb61d6419683b707d228fc422808721820e0c552843706320ac46fe4845856e1d646ca88450112291a1dbd12107c60adc3ac8919076e43046ca8845148f07ec1594a3f8dfe1c3c51f8391072e0e345de8bbb148e1c9c3a383490d4e08643408bae947f1bfc3878b13154a46541d383491622086410e87270e8e2c043538680865b44841f187130e0e0cb451f432f8e261c1c19783e322420ee4196832b147f0ca442290c1076e0fa48cb8a3f04ce46541c48aa4947f4304043875f0dfe1d5c38987070eb20e0c51f8353038e03fc0cf51978e261c1c8cb919520ca0e0c51f51978ebe1bfc3898a47154a0e341a84845856e1d5c3ac8d9501120acc158801f005a081c10680bf019a0b6c17882fd09f236446c98d991b5e369416080610496020c2948d130fde029443284fb0f762114271843b1b46144c6d380dd01720fd46635121853644848cb8cc707d246946ce91a104ce09e466d8d931b32017406c90c30fce469e44e87ff062146966c882b91b3236748d1c6ff0e1e0a1c3408baf154a2c0410e9194975f0e441c68a47043a2eba8cbd121056e1bfc387835b07e60f9448c8bbd232e3674133828104f20e6c1d28d931b3229e44dd835f057635b468981c902be038402881ab005202946a28245023219fc23e8c60a32f1bfc389870f1b22419415c8a791b32087465b8681050e3672890d121231f0fcc6634cab874e0e9466489bb03e2174c6555121a1820f8c3898707076e0fa48c7912104ce0e2455283a7074a2c444a381f10ba62be2890d0c1056e1c4c3839120a31f430415b87130e0e463c890c3832241463e389918f071a4194552518fa1821bfc3879197147e2a941d383a51622251c8d182b9043a0afc5808681050e463a8d1c75d0dfe1c446b885cd02de175456a8cdf156e13142c951978dfe1c4c387870707120e4413a86810dbe2eba1dbc6ff0e261c3c3838b1307060e2413382750d021b7c65b432f876a0edc197832b06520a6c3e0c7c1232e) (ReplayFast.packedGroup 6 0x471454751af8372032c06480c30eae1d6415a82b1005a0adc27c90bf0a5239a2885c05d05d60d7c06c90ff142e01fc0e381b90192030c5d0910b0ede14ac8d85155a35e02e2885c7592216465c15b82b0942f0bac0e381b90196032406191dd142e1fac447882107f21dbc3798dae97431d5c3ac9155151113de0e391e31b3e2e9409f80c9039a47843f391df03ba13dc87f8e5889ef38c40e38d9f00fe13dc09f81b9019201743ab82ed0a5646cc8d291e7049a1fbc43287bb01720a740698e4d1a56177c8c78ba123d31b546ff51e78d160a1c72a51b385da017406c91a78172469c3d950ff8196032437948a18dc6002a3f3c13f038e03248d981cd0fce0c346cf47e7819204fc8d991e1174a032c8f187e701f201fc0dc805d0eae228472780db0a4602e43da889f0fae419c87f8e4ca3cb128c255806a914313dc07c813f00ba479412687ef10ca0a7472685df1141479606580c90e0e1c4434486f71cb21a2c72a84c70b5a129a450c07f03721f740c648859142221437d51df89ee06e402e91e504961fbc43291dea3cb032c06487e785da1f9a8f1c13f01920c328f0c30d1ca146ce5d2813f038e06e406480c300ba1d7c38987070eb20f8c175835f0712045c8d991dd00fe07348f08e2501b242bc0b58d65238a2a541d88e07056a0ac40d5820705b147160dc80cb0192478c12887ef10ca1eec05c86e72389478e06580c923c547861af82eb0372032c064805d0eb226ec54a91e110ca1fbc12891e38d121b9437b8e7ca3c301748efc7d102de32aa4ddc07f05d60324061805d0eb20ec470382b50562463c0fd82b71a6e092c0698033011e26ec3f751dd839a36a28d9c35f027e18448d987070e2245541f481df15fe184c2d68ae8a2ab184409f87070eb21c4454a861f0b5a2a1a5d2c13f038e03243ab87130e0e364c18681cd071237846f68ba522aa476e3ab875923660f941f68b56974b032406591dd23b52a7e3ab8759153e2e941f98b22a3bb07346f680c9027e0c346f081c71b261d5c3ac876f23ba37541d88b5722ab177c8aa51dd839a37b4064813f061a37843b782ef22ea071c6c9807f0372032c061805d0eae1d6415a82b1005a0adc27c8de70bbe2e946ee84311bb2036485f51db8de637d28ecc689094d474602e91d087ef0ec41fb51d7a196200a8e7c2b121770adc8e7406fa17601ba27bc0c901861d640fd820109ed475622184a0a3a7017403751d1806e019a8e7c033011d473634486f6a397383485b8dd0a393017488b51c785ce0b7470a50f180ba43c28e2c6f31cf947068e091c3a0ce39a28e0c0cb019214a48da8e7ca37f1b5473451bd806600d468d81a91a9546ee02e8039096e01a28bac75722e946e61778e0ca36f419c72651b58d421bda34ac6950ded42be02e913d10ca1fbc1258013000a42ba89ec05d0f461f4489e50b58a5642d2487c90f04a146ce3ab875915ea0fa454451b181720fe48d7c7b9235b21ec41151ab8de6363a878d0f10f6546a68c78d108f0b1d5c2938784a34b38541af8d78947f1d6417a8a3ea34744bc3ec51a1822e2ca28cfc7bb053e467643287faa32f465c6d750b7840e42da8cbc3b11c1920e64478838a32b081c16a519381fa45ba8c7c0850eb20b24158515f85ee1bca89dd157017144863da80b8a1eb0ec405c90f50315447e6fc83b11c2944463ac9110a227022447050b78eb2022416382b2a1572c2c1f98cc2a0b71c3c38390b699930174069808f00d232de86587aa995703e40a34c8f87620a7a5dec75903a22d9617a841096bf020414f4b1382e205bc6a14aa587d2106a53cc75f0eb20b6416b8a4385e20ad2470c75911c1206e450881a946f21ec3fc49e390a2209c3d849d18ff626ee43287ae923343cc6cc4917903220b2471d11f10a1238610682f905692366432878c919f1c9c3a34895914e216e450885a90a744bc3fb4819912e22523f9c7bb01711e666cf90c11afd0f9e8608d9c865b2284429429b86520d2a089c29b0f320cb41f381128fcf1bcc72c44d9851639521f3c4d907ce38543ab8759038e067c0d1802901fe34ac6ac807d01aa00ec04787a90f4e227c44e88010fe61f9c15a82db061d1f9e695807d1c2a37fc16e82a1040207fc6f08dc104ce38c2311ce150eae1d6420b81c7033e068c01480ff1a56356403e80d50076023c3d4889f10020c2c16d82dd09ef0ad46ff43e7a18213643af87570e1e1c1c3ad87590fce0f9c27b8623086e0e9c0e3819f034600a40f882d505b20ad41338281046a033417e86a50c7e32ac40c83f3161d20663ab8759204a2d4c5b68b5916be2d9430a86a91cf50f9e26c875f0e261c1c1c4838304b2444c133839105a20f9a3f3c4d90ebe1c4c383841707ce045c1c4838304b2444c8904117882e1d643f34113865a1d646cf81170226105c3f3caa521564092089c29b065a367c08b84f70f323664170875f0eb6188c21b81131b2a449446c82d11b2609fc1008cdb054203643f9905b0615044e3ad875f0f320cb46cf81170c4610dc1d2839b022603246cc829b0eba1bfc38882f905fa364c6d780611622206453c89bb16260d7c6b6815f01fa1f9c6a2481985c21d5c1f983f50ede233c6d4913b2022369a311c7590c45045e08987991b320cb46cf82e105361c4c383835b04b2364c1c0806107220e341ca81170532)))) (q (q (ReplayFast.packedGroup 6 0x79402e8c711c060ba490892171c9a45e405c87b50f6e227c44787f50fd6482c8e0517981b245e290bce030eb20ec43b788df242b03bc06752118a5e4822907c4311c6d31c642285df1cde42d40df807f241e31c44dd520f81b2034c70e918f1a61482642285df241e48447019209242746447265211a16a01fc0df8e6701b6017416d80b90f76219443e8e6f05f60bc47268e1d0ede1bac36d8be6a41f177c73380db108a39bc85a81bf00fe017490789bb1c060ba405c87b50f6e227c44787f50fd647043c28e4d241743cc0fb51c185d207943ac8de72382393420a835b241547066f3820105d201fc1d891c1053d26ee02e87590112238415a8de7005a07ec10382ed1b8a02e401b89baa41f177c73380db108a39bc85a81bf00fe079402e875918e2380c17480b90f6e223c3f5920923da10541ad920b1bce0db471b520b80ba430a904c5df0f0b1e147374c71818e21142ef8e6f216a06fc03f81e500ba1d6447082b51bce00a40fd820705da371405c80370f661edc44e888f0f361fac033824b02d20d6c0af841523ee0d7c72648458eae419c4224b71a1961fda422cb7118e201fc02e8e69241214cc90582db05ee0c0418182fd1c4a37b47288e0701b208040de920f09ba2112907c533241b0174900520ba31648265b88e6900fe017473880db0a4245f406682db06020c0c17e8ded1ca2381c10081bd2401481e2128e3e968f01743ac88e1056a37b410382eb168e37225b8d17d0bbe06fc638807f0eae419c5b8520581b2034c6914b7185fa0c0417b82db019a01747018e1d1bce036410087590dde1a2450b862116e1480e424854aa4031f0450b51c18db60a928bcd0f31c3940963af875901120ac415a80cf040e47025d2c05d174931c60c48c7122f20c0c8128e50a2f3409472890ef1c7d31c66389179060647b28bcd1df18e2177c726830321de38da812c07f0eb20ec4703808911c20bf481282b51bda39a40fd82eb22f2462c738517980ba036c2909179142d479e29e86f6a3bf14e437951c586061bca638c5df031201fc3ac83b123d6022447082fd056a07ec812918b18e1470607282d8a04b1d6404482fd056a00b43ab853909f131c602e8e671bce14f406d852305d61bdc636c689142d2db616d86f296b314cc5a4c2fd0de52d1e05c803723bd079606480cb038e409406980db03ca344c6d390c90de647120f2c0cb01921d5c3ac81cb039a0a745a486f303ca2d1c7288e691cfa0ec427b4b4783ca2d2414e81cb0eae1d645b68b5316ae2d1c3b791e6968f2d243ac875716da032406586f30392363c5ac859f168d2db60f280c901961bcc5a4829d039a072c0e487570e0e1c441d88d7f1cb2393436a8c6c83cb032406581e50de62d240e681cb0392444c3ab8dff1aea381c706876f16b2167c6384b59839a072438387110b592d2681280d301b6032c14e81cd039607240f2911301921c1c3ac871123da47ac8e083b10de647d45a48e690ede16b42cf8b4c9693073406480cb03ca409406980db0de647d488991eb039647b41d881c923821c4c38387590e221b545a4816f12a207840f18b2916b2045c2dc838307322db28e0d1f71a2243246c2502583ca032c0648757204a419c8da91c4a04b071c0f29113224a06e406580c900ba40940e481cb039a47c48e080b90f6a227c3eb87f5108246d43ab9067240247fc8fe80f903220ec472686d52366139400b86e1054147fe6c791ff1cb148063ab8dff22ce381c706876f0d9a32628ffc0f9076206428fecd7f1b06137e26f91b2a37f1dbc8df51fb8f7a02e2812c1c703ca444c89281b90196032402e8757039607348f691f123d6470405c87b5113e1f5c3fa884121fe419c8fa83b123f239a43b786cf204947e61d891ab8daa137c8d551f79b0e177c6c151f59cfa177c85951f39b1e14a46c151efa22646d48f751f1a3e20b9c17491b51cb147c68898dff236a46c28f7d1670a5238328f2d1b123c9470606580c90eae1bcc85a91c0a3db1d5c72890670bbe39328f5d1670bbe381a8f3c6d51c9947966ff82e91cb1478e3b783faa3c302e48efc7b3113a1e6c03551c583ca444c0e391b9822646146d751b38daa139a8d8c2e7237146be865884ca3570a8c37084e289bf0b9c1d88015002e064426f82a4a3531d5c8e1510b8d9a459a86bc7b301712e96002806a9743471c1708dfe95572aac17682ef1bc12aae6fa82eb1cb129fe29491c29377285c3d98689113a1e6c8f247e78daa1f9a3c2c7590ede0ec43678b6e89ef1b545a941e5839207340f281c703720324061805d0eb235b46b98d8700fe13dc3c289bb1aea0ad401690ff1b1e0bb453f8a1701b2034c8d48d7894ff032c38387110d1216b42544a17a1ae09324ddc1e5019603248d581e5039a361c0e38d6d01921d5c14e8d830bbe1b5464c876f061a35fa3f3c2a10dc2139227bc0c901861d640fd8201056a35d20f2c7130e0e04fc5d287e709ee0f8c1af8389142e442c0e6835f137603e41af82eb01960324061805d0eb22e841d881e504a2092c34481fb0dee0ad4706876f03ba2aaa0f2c1b90eae1fbc3f58865111e1f44410814f07f2185c30f8a9f03ca2baa4ddc7591c7e389421889bb14fd442e5d287e709ee0d7c09f87130e0e0f8c1c48a1700ba036487f910b039a39f403f82eb0eb246bc70383b1152a) (q (ReplayFast.packedGroup 6 0x1fc02e8757168e470c8c18e511bc206fc8338e4d22be2aac05880b90f661ed444e889f0f3621049338439002e48bc2558c6ca3871d5c29185212385460e5a3915f155601fc0de805d017212ec8c14c6d98da128a8c1c7b5113e1f5c0de806f00fe460c92c875720ce1ee443d88610f6a227c42081bd00de01fc8e592650ede191c314526980ba02e43d9889d0f3601ac0028a16968f01bc03f805d0eae031c066851f168e39440df90670a7a393455580b101721ecc3da889d113e1e9c3fa884124ce001c00b92690fce37fa934c759231e0ac469582b70a02024a933d1b309c237fc280918f1a5549967348e0709c2463c2808d36968f017429e851f00fe06f455580b909761d5c83387b5113e2104037918324c22d1c931c76f19392d1e0de851f019a031c037807f168d49863da889f0fae06f4037807f24b7472c92cc3b1031d2d1e5a38e692366381a925c76f0c59460e3d9889d0f3648ba6b8cd2b231e37fa3c2c015031901be3c28d7100de036406d925521e64912450c531019d01be3c288a100de496417f918303ed2286925925b114201be03787851ae2494a92dd24b0dc635c43ab925b24bf419c5d7524ba49635c405891c524b149763ab9010a4b31e146b8925500df492c6b8806f243602c4292925d03ee38541719258a4bb01bc17990f31ae2492c037921b016214948f8925880df35c403780b10a4a496c879800aa4b72aac92cc7850eae079492586430b3a35c403f805d24af450c6bf80f9037605bc5b6c0b922560522037d24b16da35c49258757238a01bc83385211c9901be3c281e51ae201fc02e91431afe06ec0b784bb00dd49563ab90111c9d494e3ab901121e6393a928c757249f022c27c524b8a761e12923c75916cd35c63c281e50eae35c406880d901a6036c92292430762491c042853b24920a74808924aa49b0d7c36a8a8ea49714ec1f186110e261c1c3ac8e6722ca48d46f5838906be457c54786d51ced492617980cea48f1d5c8088d34a48b1d5c8088e20a4871d5c80892419a6a463c702523f9c1a463c69f4d718eae419c6b8523d8a4a48ee90d90b2a45312c42a451ab81161d5c27c844509ea0bcc72c80cf01c640b26b8cd71076206f43c2807f03ca01743ab91ab0a3e190c2ce92292286360c07c816f029248de3e6888f0fb2062a914c7851ae246ac3ab851f076214a429084dd2452486c87252298eae079428f863f07c618440f287570e261c1c3ac91430712045c59481f5202225440b79234a35735c417381bd0f0a01fc0f2805d0eae02e43da87b7113e223c3eb87f510821f3491b91ab228614ec9148d82a46f35c4173807f037a017405c87b7111e1f343c2853b2462486c91b52318eae079429d86430b3a0174918921381f2484a91cc2f30de548de3ab878503ca14ec321859d1ae20b9c03f81bd00ba02e43db888f0f9a48b41008b11241a48c291ad1651b0948ce02e8c6ca463450c6c74b11837a01fc588522f80ba001c03551ab87620b9c0de807f2355489629f921aa43f14c429f8e769ae31d5c83387850eae487c6b885250a5240447334d71a43e0bbc0de878500fe079402e875701721edc44787cd1ae2444c8a1853b245235d26b8d21f0f0a48749128785037a0bbc03f805d01721edc44787cd1ae248b60f2805d0eae450c29d8d732453190c07c859d242705bc0a44d7181120bbc02e80b90f6e223c3e687b3113a1ffc1f181e50eae1d6491480cd0c8616748a1922b1ae20acc15b830e9ae31edc44787eb0f6622743cd805d005a07ec103824d04961a241af90a51ae212ac909522b80ba46946bc816f029948a604481e50ebe1d6415882b5040e0b6429d922781c2033a912c0890f0a079417892238a76488607680cea43b0bbc03f81bd03ca1d5c6ea91430a7648746ba521f8f0a48643ab8e6f243e1484872521f9c1a02244708df507c62aac0de807f03ca1d5c8a1853b1b1e487632180f906be167405351cb8f6e223c3f587b3113a1e6c706808911c237d41f18aab03ca01743ac91cb05e207f48e882b5049605a4014835b06be057c6c752198a7e486490dc3010de548660f2853f037a42ec9039143169237546ba816f242f0d7c857520785c20bac6ec51f98eae14fc321859d037a01fc8a18b491baa2c446ba50bb8a7e457a588c0f906be029a3c2c75720ce1e12422c6e516d51e1642287851cfa39a485d80d901a6389469b90f31ca2463c70386d507622c428c7c2f1231d42ee3c28e69217639444228785001607943ac82f5240e104285dc8450f0a39f4294807f00ba06f417780b90f6a227c3eb87f5108242ec88991f91c0d42ee42287851cfa14a403f81bd00ba0bbc05c87b5113e1fd46f690bb1c0e1b541d88201054942ee3c288451cfa14a403f81bd00ba0bbc05c90bb1c4a0224177875917ce0adc15982070586372285dc0890f6622743d3878500fe1d64178918f056242ec69b5213806e01aa72cc08b1cb1484622280e30a39396629680f1019d02c60588e58a413028c28e47858eae419c3c24c718066024a3c2c5df18e2484c2ef92091c0621143c2520b8c8a18aa904c845216a01fc0df8c7105b601742ef82f11c3a036405c87b3113a1e6c73782fb1c9a1dbc90491790d12404c72d91c1807212d4035517981721eec432887d0dd931c690488450bbe39bc85a81bf00fe) (ReplayFast.packedGroup 6 0x434e1598c6d856e2f9a3e0cb5519321f9c03f853d0f82471c63691ab1bc131b603f805d01721ed444f87d700de49623e0c53d0f822d246ff47c198da2d5464c853d09be0b845a491671baa1f04255807f00ba02e43da889f108214f403786f30dde02fc91990b38aca005c8694c99837a49545a34c6d89be2d543ac8deb1c0a393c175808905fa0ad415881bd03f60adc91d44df8fce137c00584df16aa1f9c8c68e2089bf2d543f38e2100de01fc02e8e15037a31b471682ef01721ed43db889f111e1f5c3fa88410f9a3264859911309be37e2859c52f1c2a38b40de806f1bb248348f98e2499271a946494c6d96aa1f9c710853300de1d5c3ac8c99169237e488f8c6c96ab2d5428f85250a4242cc91e91c50a4a148485991c30a3e01bc0f287570e261c1c3ac86f305fa459c83391431c9a379c1c48d8321f30ec41af8a8899331d5c8a54b558fce46fc00591bf00de01fc0f2805d0eae1d6464c90f92226479491581bd01721edc44787cd242647cc5aa84f7076247a43215213a37e43e4889806f2456061c3ab8759242543e664c81e50eae43e4932526787d20c42932d1bf155601fc02e80b90f6622743cd8dcd097601aa6e6c07f00ba02e43da889f0fae01bc001818c993346fc0378dcd22263264915c757016237fc833910a9933444c8df806f030e1d5c3ac853b09ee32649094dcd8a762d1c3ab806f237e37348338aab019a031c03f805d0eb248ac0588e4d192a2f9c36a82b7056237fa915c06f237e14ec06680c70eb248ac15a82b103f60adc91d8df524a747cc6f6523b80fe017405c87b7111e1fac03790bf04960d6c8ed522ba37e01bc0c387570eb213dc8f99213a32e2d528f9c75724c537363f391bf00de01fc02e87571c2a38b46e681bd05de022447080b91bb21edc44787cd23e647c4906c1e50eae190c2d4859d245547f63b786eca3e71f9c03787570a7647c69318e24a37f45fc8df91ef8a7a486a8dfc1e50eae14f48df90f9837a06ec87c51bfa3de14f403f91bf1bc22d2416f91ab1bfd46fe8f782e100de1d5c3ac91bf0a7a1bbc37982fd0f821a4c25e8e0aa3df1f9c03f8e15037a14f45a4921b1bf2376490391ab840248323e0c07f1baa1f04934510b9c9a1b5464a4dcd8eae1d6488f8b5491ff1d5c64e8c950dca32423f3c06f03ca1d5c3f3911305e6373428f910b23de1bcc85a91f1016214a48d580f1019e240c37388fea3e342d403781e50eae1d648f984f6a3571d5c7388e67235618fa885c51f0a4a148491d4dcda21637340de90f324a62d1a6e6d0f322161f9c179911300de01fc0f2805d24c21bcc8f880b90f6e223c3e68dcd23fa484c9324dcd9c9e02c40788e591b9a033a909c7570eb2484a932c7571c1a37fc702876f01e2240c06752618a7614f4917923914fe13dc92dc7570eb20ec43b78b56a47314f42978e76a45f14bc702521387622d5c46b876f019e03c473b51cf8a7e14cc738510b83ca1d5c88591cf037a06ec87990f9968e43e46bf51cfa1e6442c3f382f300de01fc0f2805d0eae47c405c87b7111e1f348e7921b23fa02c47289067244637366e68e4ca3fb0bcc889806f03ca1d5c3ac84f70c8647a48f9c3b111ae488a8f4c59d00ba16a49098d7489ef1d5c3ac8e071cfa419c1d884f71cd1473e03f805d22161f9c17991f101721ed444f8841222601bc3ab91e9239e442c3f382f3222601bc0c381e50eae1d6407680cf11ae240c3b79196a3d3442c91c87e691d31404474510ba1e6442c29d8b46a2171f9c889853d23ca01bc03f805d0eae02e43da889f1082442c8e7cdff0162419c72686d509fe1392885c7e7222614f48f2807f00ba02e403787570eb2498464c910b237f0ec45aa510b8a76381a64cd1130eae1d643b78b5719320ec48854b47837a06fc72847e7a1e61f9a487c90f017126ee17290c28fcf1d5c4dd87e70a3e457c92f47e7968e26ec3f38af1a4aa39423f3cb471376393c0788de100de01fc0f2805d0eae06fc578915f155602c405c87b5113e1fd442090671c9a373406782f11bfe08043f34dcd8eae02248f488fe95e32d1c4dd8a7f8a5e393a4ddcb4700de07943ab87130e0e26ec28f8a7f22be419c8a1838923e646fc6e6835f15ea1b9c57851bf8eae439253fc757237e42d453f8e7ca37f147c8af49bb837a01fc02e89bb0a76457c55580b90f6e223c3e6922d13762d1c29d81e522be2aac3ab86430b3a18445889011246926ee0de807f00ba2d1c8e7915f155602e43dc887b10c21ed444f88410f6622743cd806f0eae1d6483391fd13760ec45a991bf16ad26ee3ab9067037a01fc0f29257245e459c17889baa4af39c470380f1239548be0de806f03ca1d5c3b789030c52191407680cf05e2381491784ab0ad148be322806f00fe48bc27084fb0acd47f60de807f00ba02e43da889f0fae01bc92d51cf837a2d1c037807f00ba1d5c3ac80c7019a14f455580b90f6622743d3852f1ce239dc3b78b57076238148e7924098db1b445a94b47a3fa31b45a3807f03ca01743ab853b0c86457c2ce8aab24ad48c644f884098db31b48fec51f0a4a14848af90b298db06f45a3806f00fe079402e875718da190c2ce915f155602e43da87b7113e223c3eb87f510821f34918922d20ce450c58891fd243a03b48e5c08905e2033a8c1c08b09e931b629d8b4780de))) (q (ReplayFast.packedGroup 6 0x1bc089805d010614a436a8dd51a9a35d40b5835f028e1f3c43d87b90172034c0d18d1ea0bb01bc05587570eb2021c0f2819f01fe03cc860805d1c1a39f48418081216a1f3c43d87b920ba02e2864c1e50eb22d5c04482f1056242ce18e80cea0bb034c8704b5780de46e226fc06f02261d5c5ab84df222648e491786d520ce14bc7334e0b80de044c0f28da71b5e39648c244df80de2d5c70580ab019a031c47081e50eae1d64555905d2182067c01480f301fe0ad483384df0a5e210282ec52f1b4d382e06680c700de044c0f287570eb214c490f85371b4e399c0cf86d500520ad47024b57819a031c470806f03ca1d5c3ac853b015642cc88991b120ba43040cf802901fe2d5c3449113236201bc05580db0a3e044c02e8699092e382c04080b90f661eec44e88650f3621f486486d523fa46a2864c0db00ba363c6b58e81006a05ac25e80689c1738347038e0b0ede12f460150b380de14ec05588e11556036c06680c703ca1d5c3ac905d2182067c01480f301fe0ad483384df8a3e01bc089805d09be020405c87b7111e1f3484186d51bce360c5dd8d5ca10701746c78d6b177637d226fc51f019a031c02e806309be37546ba808306be02e48959144a0bb036c28f80cd018e01bc089805d0eae1d646d79067230a369485b918f0562020c6c88d13056e02e401b850122ae024a6e6c1c11b1e360c6b8c6d51ae92eee1af914096af1c4c383826316ab09b41c14af185d637524a7c0872441238617b917c908301bc06980db1a6a068c6d347e7806a05ac03347858a66457a0c7c06f03ca1d5c3ac8d9f1bfe021c0c744df80de07943ab87591b4a380c0c7d149033d02ae0e081c51b0e43046d4406f83ca137c06880d901b601bc05592051c420214005830322f502ae879806f8f0a01bc26f80d901a6036c055818f0eae1f9c69580b12192442a3f3c785053201bc26f80d901a6036c055818f0eae1f9c92d901109ed1f9e3ab90670eb201bc3c283b101562d4c3688e6e8f0b01bc26f80d901b602ac3ab8785248a38548f88e2c8f0b137c0698d7109be034c06d9243015648fc0f2806f0eae1e1493192568f0b01bc26f80d901a6036c055852f031f1d5c3ac8e211c9e39dc92083b116a61b5442040ab89be036c06c80d100de07943af87570eb61d643f3853322be1e149028e15010a0ec406783011bb202ac54f8a89086e46941d2894f02be03f40b88d50815707943f3853322be137c06d80d90f0a38541d8806f01a2481404280cf0602376405480ab031d1f9e26f80db01a6036406881e51c4234d417b80850f8314f406744df8fce1f0400587c109be147c8e247c189be01bc3ab87590f822bc485a88e116aa0ec45a98b570dce433a5aac4df15e21d5c92f4af189be2bc45a7c3010a3e1bca578c4df16aa2d3c5dd8af0969f37343ab9011169d40968a18388969f2d3c3ac875700de1f041d884df0fce07943af875b1bda40945448a9f06be10dc6c383a5129e057c07e81711ac940961d8806f204a37b25a7c7c107621d64037875716ae137c30c8b4f22ea41740f88a9ea0bb01bc812c0b5016e063e03f805d06b6430c3f788650fba063a732c2bb13b537363e084df0a3e2d5403781e50eae1c4c38387591c9e486c1d88deb20ce399c293923522ca0d7c1c48a88953f476c54f47c189be1d5c3e090b511c232642949011235132663ab90ce94ff0e541c048e189be2d543ab8e770a5221068338e668f83137c3e08dff22ce149c90c8e068f83147c5a447859c4237e417e902489bf1f9c3c2800b0f0a0c0c5aa84df231647bc6f544df89be1f0416e81e50f0a1d64181841506b62d5403f805d21861fbc43287bb017206fc8e786f28f83137c5aa8785060646340f28759082a0d6c208841700ba381404488e121a20ad46f582b703f60b7c82e478589be2d543f3806f00fe01743ab8c990f82444c5d080b90f6a227c3eb884114fe39946e680b120ce39343c291b29b9b32646e64e6594fe2d5464c807f00ba137c3f387c122262e8405c87b910f621843db888f0f9a01bc0f287571c1a37fc9308e650c86498c27b4e659c1a01bc2ce91e9249613da53fcb55193201fc02e84df0fce1f048898ba101721ed444f87d714fe39944818e4e9ccb01bc6e6c07f24b129fe8898e05120714cc90d47c196aa326426f806f00fe01743ab87c1155602e43d987b50f6e227444f888f0f361ffc3eb88410fd6240c53f8e4f1bc202c48338e4d0f1646cc344843b2026392a53fc06f15561d5c3ac83b116a60a7453f90831be929fe5aa8c9900fe01bc1d88191000603cc3ac875716ae079402e90c30f16019c1ad8e6502d2057c8ff490396aa326403f805d0f822aac05c87b3113a1e6c3f3806f03ca1d5c4818e4f14fe37846ff9067204a393405f8dcd202647047254dcd81721ed444f88410e1e1c1c34486a5142e131c859490396aa326403f805d0f822aac05c87b7111e1f3403789031bea48b4929490396aa326403f805d0f822aac05c87b3113a1ffc26f806f0eae46ac481914b0d12373464e8e658eae1d64372926716a5373603f805d01721ecc44e879b1b9a404c03584b51cc9240e3e08b550fce01bc0f28757060a3834930921d09ee1dbc4819214a357381473b914b0d1223fa8a5c08901721ecc44e87ff0eb2243c50b835b03f6476c15982b70615) (q (ReplayFast.packedGroup 6 0xec446488d711b623548fb84db06be379a3e2c2851c611ede3898707071201bc3ab875919c6335c679901921f118b63c282f70e261c1c1c4806f0eba1d5c6738dff1c0637546ba80e906be14f4067808511a2233428c84db11950c363ae875b061a23848dc86d10c5a03a48a181790f6e07e48a786528f6f05e407487130e0e10c41c0815f00461e6618c80ce8c5b0304470830d0da218b424a91508da301bc3ab875919e633e468483b10daa2d4c8a190188c5b05e4389870702ca0a141c044f98fea01bc6718cf304020ec436882a487cf1ee443d886107ce450c70343e780de339c0bc8e031c1a14a46ca8dff0eae1dbc2ef86290c5a16ec4d0430d80de339c1428dfc853b0a7417382e51bc10a765788dfe83cb336c1428d9c831f416c378406f831e43cc186818f07ce45dc037818f09f207dc0f283e7010e0bfc3ac8411082a07b4067853f06f60a746bc81c31c490f9e0c7806f03ca1d6417f841506f6444c14e9129244a2d5a037c3e700de0c360c7800b031e0c0c8ef406f80de0f9c0c7830d0015137e43d87c4861b063c8608303061901be1f3829d015202cc0c7806f03ca01743ac8d931b32137c04490d105f60ad415b8411082a07ec85144df831e45fc5ab429d853a063c26f84f903ee45fc0c744f9a1e6063a26fc18f0e261c1c26f8799218213e45de8a3f084a0e123ccc0d9031e01bc48c44df831e137c16d879921820c323ccc759031e079416d841100de364c16f90ed1b31137e0c784df23224304186818e89bf0f9c0378d991b4a364c26f85270a4236a492e8da689bf01bc6d28083031e079402e87590172443c3db8b571b2a223c18187eb21be10521f3c18f00de079438987070eb20bd42088415084a0f9c1c2418f8eae137c8db806f09be1e646cf87570eb2021c0f2819f01fe35640b5818f09f2466c08980830f9237848898dff09ea1b540588b4f2392070c9128e508f93020c03784df0f32367c3ab8759010e07940cf80ff1ab205ac0c784f9233624bc3ce889f0f521f240e18e5124aa068c695850101211f260c784df1c2a01bc3cc8d9f0eae1d6404381e5033e03fc6ac816b09f224bc3cd889d0f921ecc16f808301e6017405c81490a3e149c2ce86431ca1137e3ab906700de044c26f87cd22262d5c8608dcd09be1f348898b570eae1d6404381e5033e03fc0c784f9218246c402e87e71b063574701803502d6020487880b90a3e48f485a8e67202239a23f3c4df0f9a444c5ab87570eb2021c0f2819f01fe063c27c90c12362017404187e70172149c294852121ca39f23f3c06f0226444c420805d0f6622743cd894f0daa1f9c6a6494f8f6622743cd805d0fce35aa3e6c4df031e01bc0f2875d0eae1d64555894f010e43040cf80ff0f9a07040558d830a7618fc80881a303d6361428c8d110a022c4c4ba47cd831e137c555894f0eae1d6404381e5033e03fc27c90c11742137c555818f129e352c3e685270a52148464c8e768f9b0edc04187570eb2021c0f2819f01fe03cc27c90c100ba02e43db888f0f9a2eec041805d18d92eee02e8d791aa22eec6ec4d4b8eae1d6404381e5033e03fc07990c1219e420a4a7c06f03ca36bc5ab8d991b4a364c0418529129e07040558d45a28635b24a7c0d9011201bc02e875901721ecc3db87b9113a223c43d879b0fd621844a78d6d06be092c0fd90d2929f036403781e5228636a43b7894f01fa35140b8892e929f0224037805d129e47440338d91006200e4103802f0886368a4a7c06f03ca450c6d4805d02d2057c0b0835b0b3a092c31580050ba201aa420cd711b1d1e2e70e8df90daa38b226fc53d243614f40c7806f03ca1d5c3ac8e0b010e43040cf80ff0de60bf426f80af038207140558d791a8635d401a81a32022344491a8b13057612ec66444df831e14f470580872182079427c87570eb2067c07f86f305fa03cc903805d129e190c2ce878b1baa35cc6a58de7010205ac0a487c90f9e227443d879b0f72137c05c478b8a7a1bbc29e875703ca253c321859d031e382c04390c109f21d640cf80ff0de60bf4079920700ba1a24420878b010208043f7923310ca1e8c3e884df1b060d7c0a744df8eae148480884de929f063c29e8e0b010e43040f284f90eae1d640cf80ff0de60bf4903805d129e37548de8d731a9637b4040816b22ea445a4a7c18f0a7a382c04390c103ca13e43ab8759033e03fc37982fd240e2104377894f0402020402e868924661e2c29387ef1b0e3594432835f02d644f2420cd4d108235d2705c06f1b4a01bc5a48d619b2a1b440894ba19bce253e6c18d5d10830d7c0b590ae89f3068c90244f5a38e2e846fc44df908237ac6c28d6102d624ba0c7c06f02261d5c47084df0162063c36a91b6831f137c0c782f11bfd137e47081e50eba1d5c26f905d22260bcc4a78e0b16ae150404584f509f24844924505d8eae419c4708aab09be01bc08981e500ba1d5c38987070eb2432404390c1033e253c1c4802b01e603fc178905d0c86167484190dd0daa379c6c18d5d04020d7c01a816b02961f243e7889d10f61efc3f6811d04a6162c344868b1cb6128c2618e6ca1bb43047018d750382433a841c05d1b1e38346fa81c106be4374841505d85e2430403780ab20ba433c8d48de71b061dbc1af8b16a19f1d5c3ac808703ca067c07f80f32182) (ReplayFast.packedGroup 6 0x19fc4a743f7808e2a541d887572022481c0de807f0ebe1d642ef8ded00c213dc44f87b50fd2207c26b80b913ba0fdc1848e3f1512430a1fbc3b101de1d5c80881bd0eb22ca41fb84db119a2c740bc916d00f52776077875f0eb610dc33fc18321b1135e3ab90110eba1bfc3ac871109ba135c59a84c90a2636cc72f85991aca162c59f44f780fe13da27cc0ef0eae40440f2920700fe01bc67187b720320184100894f09f205ec44f87e9103e19fc86f8a9e8cff02141d881bd00fe01bc37f870f082e0fdc1ad815f0052007407981910fb621ec3fc829f056e0ae40528cdf0a260a041cd867f048922d61d881e5240e06f403f875f0eae1d6416a8abf13ea0aec06a89db116a27742ef84dd1bda02e4100919e957f01bc3ab8759203239946674a95876203bc3ab901100de1d7c3ac871119d638942ef894f11ae060c13f82d11b76276c15f8d23008e02940d5807b201a205c6a88e190b162cea547c0ef0eae404490381bd00de339c6fc8dd51c0e018429385df129e060c893806f19ce01fc68f80d501721ecc3da889d113e1e9c3eb80d500fe063413f80031be2023a544c3ed13be09fc16848cb8f7202e23fdc1e50ebe1d5c46587fb1baa0ec4468853f0c7e2a2455582d104fe3772544cdd91baa37ac3af875d0eb20b5428c8d1b0a020aec4eb48d191a237b23fdc1e51196481c0de807f0ebe1d5c0308a3f0a7e18fc5478a890762080455582b705a22a5414f827f0ff621943dd8e3b0f0314843c04aab808e0214073875d014a07ac8298514952b1d7c168827f1c212a269038df91c0a03745444a8f8a7e1d5c321859d0c7e191430892070ebe1d743ac82d50a322a3c1d88a951c4234d415d89dd13b6136c4eb4a958a422a5469180dd1622458c6884a958a420ec40738061037a01fc3ac80d70a0202e458889d70f660aec15f889d1af236ec424817900961524255807a951f481c6fc8d1f1c0a0354544c52123f128fe0309207037a23a451f83b111a239c42908a8891a323a4023808501ce1d7c3ae85df129e060c13f807b05a223440524a8980fe389406e80b90f6a227c27bc7d7035613dc6b24a3f808e02140739207037a01fc3af8df91c0e381406e85270bbe02e44a787b3030609fc44e807b05a2212425580a5123313ec2a548e98ebe1d743ab875905aa146447483b113ea24647108e710576177c4ed49f58ebe0b543ab87591a4634dc2ef89db1be209fc4a7c75f0e261c1c3ad8381086e2a7a48cc7570eb214044eb8b330576177c71248e98ebe0b543ab87130e0e1d646fc8d1f1c0e38142ef850113ea2ccc60d8df107e609fc1c08abe91a3131428a48cba40e06f403f806f19c633f46738ceb00c2037429083b1040202e43da889f0fae1fd414f82bb199e06ac66984f781ee062a0f2c7130e0e1c440f284f71b3e364c4658daf23ba18443b781c9071235b42d6835f0b3e2ba2465c0cb22bd13de18684f700de33e41428e3689ef07940e684f6919339dc69f8e810a02418a3e6c6d5234113de389870712320e2446881e503720324061870f0eb213dc14c90b7231e0ac415a82b7005a1f343e482890d4a403a3e4c06f0eae338c66b8d09203234041af87c88f9b01fc387870711920a2435288ca89ef1f341d884f711d11f367068dd51aea0d7c3e6491983920792474c7570eb22a3c54488df8daa47d2468d0ff03c91f9e3ab8759151e2a2426d8a82861b01bc3e241e5861a01bc0f2430d91a20c3404482f100de237c67980b124461f9c8f688fe91bf01fc4688759061a022417882b1056e463c85b82990e261c1c0de922311ca23a446f83890fce0a244658e6d1bce39bc8d4868b0ede330a465c75d0a32232c48c88e1119a23fa470c8e1161e1b9458b49199bea0d7c48c47e78e1e1c1c3f349198eae39dc91f91f50a022afa474c06f119233e2472c0f121a9237e18680890eb20bc415a8029231e1d7c3ae87130e0e237a464c06f1a1214a46718061119123863ab8aef1612136c56248df850a0e040af8175036d234e07888a091a30c3429e82f10de5232e3ae85190eae1d648fb8d851a2214045998c1b07e62afa464c06f19c633f466f8ccf05d600f428080d70c5b44ec049430d861a18b48dc81bd03762d1c463d1431afd18b63168d9f217602aa316d0bb168d0c36892806f061a18b48dc88c90f8a1c4c3838389053a1d5c3ac83b1118e379c6c18e6f00c2080407c835f152a2a3c3b786e51cd2094c29d86430fde167443287d1029d231e389870707120ec446588c70eb223446fa86d5022e37742188b2891a30d7c1428d7c89ef233427b8a9f24b610c472348cd8bbe47dc1af8dec918f0ec43ab8759118e2a2454785df10821b5407c8e7d0a76190c2ce9237029d1f163e28cf2919701bc3ac8ce319ae493468448c98c5a46e43898707061a0e2414e806f0eae339c6ff8dd51aea383403080f906be1f3429d86430b3a053c3e7887b0fda09ec6db81fd04951f9e14486a48f9b1d5c70391eb0f931dbc57a462d8c5a35846d2462d8f0a0bdc3898707061a0e243ae87570c5a14f437b86930f92488c3218085093214643e68e4d24aa39546958501097223923e6c7570eb20ec446488df11ae236c46a83ed09b6483c46947c98f0a0bdc389870707121d743ab87b701d2033c04285190f9239348f68e4f11d234aa3e4c7570eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x385406e8dc11bfe0ae45f3430580de33cc72885df060a0a2c718430581621c3c38386a511fd0a7e17e86f6822f01fc0f2806f0eae06f4903829f07ce0734808811719f2379c70e8e6f1cce018429280dd01721ecc44e87ff10920c1433f830981ce1b42182d1611c39045e14f81e50eae0f9c80881cd0e261c1c1fb87c9060a0e0418486cd022d0c263ac8b2b17820fcc553430583ca0a7c1f381cd0eae40441fb87c909ae14a490381bd00fe01bc3ac8629060a338c8b48deb01ce060c0fc914d0c8a01ec255854f10a2209c3de878111ba0fa448f430580fe06f40f29207053e1d5c1f390110eb60fdc0e687c90a520c1426b86290ebe1bfc389870f0e0e1f9c0c1827f05161a943a6830903560d5c81283ac8613018404481bd00fe1d7c3ab87590fae0b6406682b31182190c0fd83090b3a285c588868b0f6d1f9e03787130e0e1d643c5838919ae0d7c54883e9162d1e2e0e691428c531c3c383862905161a9489644d789ae384227bc7e707d22b2a182c1e5053e0f9c0e6875720220fdc3e487130e0e0c1427b878b070237f43e6c75907621f323c5c757202207343e483f901ce1d7c387870704fe0b4414586a5118237c4042878a8f93481c0de807f1c5a37d473b80610a42037405c87b3113a212472380dd00de34243ddc0e703061b460fc914d0c8a01ec255854e87ef1d6c3ab9011039a481c0de807f0ebe1c3c3838417086e0fdc29484d70c520a2c35286d122d237ac188880710ca1eec40f87808da31c3c37f827f05161a040e683a707221b446658cbb19862c5c354835f0f6f450c6c546d18eb21b441f98845248d1b4658586e5161d18a60378ce3224601848d344d780de1bfc387870719d6376413f828b1b761a943408e290d1619c465943f980de1d6467383b10daa2daa1fbc4170eae40440e6806f1a1238b46fa8e7704fe148406e8dd111be0ae470681f10ff618fa1f3c29f00de0f9c67c8e6f1cd21dbc3db8e6f1bce1c3c38384d687cf0fe414f81e500de208c36883e707ee3404314828b1c7d18a66f6870f0e0e1a9473d868b225a491c1f48cc287ef14a490381bd0e261c3c38385df0ede253c54f8389039205ec3e4807f00de0fdc07081f903561914669862901ee219c0c688270fbd0fde3ab89010fae447405f80b903f21ee4322887b10c218a21f3c1e5053e1b441fc88230eae1c4c383875910c60f9c6f68e07147e0ec436a88b5119a2d4c08b88d107ed0f9e0f2829f07f2208c38987070bbe496c4a78a9f1baa0f9c468c1c90711218e0378ce72032496c68046d19c4a23a42ef86d1129d208e90381bd00fe01bc38987071a1237d473e80e700c242d42ef894f153e060c13f835b071237440e481fd03f2092c32287ef10ca1f74431818d0c4e03cc2ce816087f30a7c0f2806f0ebe1c3c383875b086e0fe467c8de71cde39a43b7828b09af1a94736868b19850fe63ad81e50ebe10dc14f806f0e1e1c1c26b88d107f2338c6f687c985161a9441143f991a2105c387870700c20fe43e4828b07221a944118e7b0d1642ac92347c980de4064680876f07221f240bd81c90eae2684044806f0ebe1d7437f87130eb21c440af802901fa0acc6698595059a310c1ab811914d10fe629486d1240e06f403f870f0e0e1f5c06483f904fe0a2c35288231b9234dc16080d5217d208e2ef88fe87f301bc80c8d01223a1dbc05c87b910f6208c43083f924960d6c2ce87c902f60592468c6d1082e481c0de807f00de1d5c6848df51cfa060c13f8061216a177c4688d3f008e0e44579835f1b1e07240378d0901ce01ec044875902be00a415982b72172132473b48d19ba2035416088de8da30224037875919d638b471280e7030609fc2ef876f0da2007c0238a7905651b460378ceb1c5a37643ab870f0e0e01ec14590cd1925135e3ad81e50ebe10dc14f806f11d2275c0ee83e719c637546f688d1116a0fdc92d43e783ca0a7c47489d70a520c14389870707ce021407084d707121f2486a8a3e89af14a41f380e1010a0a7c0f283050eae1d6406784d70da20ec436a8a3f07ee2d4a26bc06f19ce14bc51f43e780c20794474829f240e06f403f84d7116a347c06a83e70171275e037875f0eae1d646848e0d232e39f413f85df05a237444eac2b913b523a60378ceb1bb237e454a8a3e91bf37d403090be919b1d5c3ac8b2311be2ca240fc05f228635ca3fdc06101121d64066921f05620adc85c424d80c209323ebc0890ebe1d6487e82b08f1714ec06744f78e261c1c3ac878b223e38b45b78b290ede045c8128e24853f07943af8759053e022417e82b1056a081c16c80e109ee1f023dbc28b1c6d13de14f82fd22e50a7e87f829e89af079426b88b50f6e2a5447444d78ebe0b543898707071201bc3ab8ce71bf237547038d750bbe0d7c4a789cd04fe37c214fc1e5240e06f403f806f0ebe1d5c26b8cf91bce380c030820107620a7c27b853f0c7e404455582d104fe38da27bc06f19f2011c1d88de700c2387490381bd00fe39a427b889f0f6a13e473385430cff060c71b454381ce436227cc0dd0a4602e227bc07f0fae456a14fce031c3a01bc67c875f0eba1d5c3ac82d51a620aec06a89db053e277c3fa889f0f6a02e43108e692022399c28c89d70a86141c4ea84c51cb5135e0f287570ff640440778a8f152a22d427c804707ee) (q (ReplayFast.packedGroup 6 0xd521abc72306ad13ce04584f2856b022415a42ad81120ab2157c089055d0ac604482b08f7302247ff42b381120aca1e3c759078d1d3638e874c8b2b1c842ca45f58eae17d22fbc7570bed17e63ab85f88be71d5c2f946878e3e1a1a341c71f0d051a1638f86848b371c842cd45978e42165a2c9c7210b251666390859886a71c8c1a943598e460d621a8c72306a11d3e38e874e8ea71c743a947518e3a1d421e6c75907990f263ac83c8878b1d641e245fb8eae17ea366c0890d991ede0bb91928f6b1c8c82447b38896410a3d4c06f19d51e7e0378d048f2307240bd815e8f1707240b990e68f0b1df43b647818f3e223c40183108ed7036449746d1839205e40af462d87ba0b42311c73b0e99188689a87f489eb06f4030835f195513663259034861301fc18444318862029c0a786210fa2063c1fd44318c3e18748aa83fa87f30734321430983220c2415243b78c7e19042bd85f8861328dc3ed419f81de15920c7c8651049045e3b1876b086d02e617581bd0762430c1fd87eb111e2082058c827108d02ae44e87d4812f025c71b80ab012e38c2055c0b10342068c04181870e261c1c86080970706044c3ad818f0ebe10dc2188a9f09ba136c055911309ea35f402f81c1017209a46f88dbf1aaa349c02080d50c5902e60c780971c2102ae05881870e261c1c86080970706044c3ad818f0ebe10dc54f84dd08621d5c3ac8087038e067c07981a301061d7437f8711022e0c2490383f90a32146c80883f7099e02ac3a885ad02d207ac6be81470f9e21ec3dc80b9076e035469343b79c4a167c5588ae6812f063c05890c100de025c67c8e4d1c3a360c139827f240e017c6f38dc506be07f412587ef10ca1ebc0d18d31053b01f406a82c1007a023a04bc18702264304043875f0dfe1c4c383808309b209cc145827f0712045c0e381a303060b640d083b706ae0a7436880971be21e0420b81f10c46020c3ab81c10f0a42fc28f852709ba18fc6f6835f13991e1638786ff0d02037406a8d1b1a6a34ec68b835f07ee273c3398d2e8f031bfc383875b0e9a0eb204bc29d0ebe0b6408b87130e0e0e2404187571bb235446918dbb1bf2469402082bf03fa092c4e687ef09b621943d780968da335e46888d431be203548ae467f803223643f744d980de33cc218c0830342068c860806f0eae33ac66b911d199e334c170805f038200ec218808f0f52227c3da8781017233f429390111a0110c603782b705760edc673418f80de063c136826f19dd0c16015848c831f02c4860806f0e261c1c1c487c5010e1d5c3ac81c7033e00a4366802b01da068c0c3811321821c3c383830509ee0a240c7867f0d4a403c3ae851909b1063e37f875b2182061c08981c70346021c3ab8759033e00a436683050e0e13dc144874f0e1e09ec3408309003a03b418c81e9019e063c82d807b1c6e10c42a988e11c8d10c63ae851911c22322182c431050a0c12366c759148519fe04384f985ee1f021fcc3f9153d0c261848d7c89ef01bc6774305953e01bc3ae8ce319f2335c673835f09b61b541828d090f0a146226cce37153e210426d830506be375436a8df487f3136c182430986be3772182c4f71531045e02f80611ae502c603780b1022e336c1398d9c822f02c403783050162444c3af87130e0e1d6c18484d907f209cc134843705a238dc27c92250f160e0c08b44f987621d5c3ac8e111c7e177c4ed82b91b7d0fe626c83b1061202c4889806f07f213e433f826719dd19fe0378ceb0ebe1d5c3ac8cdf05a22752314c1c90a870dc40af44f980de489480c43f980de33e41fc8d0889b302c4889806f19ce09cc6fe4309816209bc18444d78392033a1fac02d09190c26037826d19dd0c1667982731c6107960a8810e822f1f3472340b18eae07940588d9f1b4a36649038083022e40446d3852101ba0c146ce8daf1b2601840378cdb0e1e1c1c13f828b1b221a946d681fd0d16330c50b83f5248d0c166cc87572022369c0e68d9300c2020c6cf9207060a0c243c081c11a890c263ab90111b4e037429081cd00de336c3d9889d10921eec6ce43058eae073429f90c4822f02c46c980611b4a020c0f28d9f240e02ac6d481171b5e1dbc1848d9d00de336c37f870f030609fc18283f71b2236b43408da30ce632ea184cdaf1b4a020c6cc81131b4e47cc06e84f909b61ecc44e88490c8e40ba08bcd9f022e36746c98d990a6636a43c880ab00de336c903818304fe364418480d51a260f9e0238542861307f40308a1717ce1a2415c83e70ded045e6d487911b3e02ac6c98061240e36640378cdb1b4e037427c87b3113a212408b8d9d030609fc6c881fd142e0c2434480c90de10f9e17e8d94860b01bc1458cda822f367c0558d9900c236a427c87b3113a1ffc06e91608163079403f81171c9a378470a83e701622ebc18281cd24aa03743148e3100de33cc13f8dc103fa0b7c0308a170d161362182c30507cf378470a806f19e60f9c0e6925509ae370413f8e3089af14fc03f84d70c5306ec46344d783fa037429082df00c248021f3cde100fe2d1c72885270bbe38c40378cf30dfe1c3c0c1827f07ce0fdc725868516b2370470a806f19e61d7c3ab8dff05a20ae450f867309b10fde026900c87cf38540378cf304fe37040fe82df00c2393c06e8a170d120f9c17e86f087cf) (ReplayFast.packedGroup 6 0x37361d6873b0eee0a2c3a6462185ba0c2c3108b5e9b930b740ff82b90541371628082c1212e024a6e0c1cf020a059a6c1c5351b0536fe19883df06a536ee0e883c305f6102a6dbc3c30f9936be07180a49b5b41dc4164da9874e1f126d3c12d06a5369611883509b471de43b64d9f8c0a164a6cec57b0be9366623990709b2b164c6c9c71520e136462ba88169b1f0bec2094d8b8aea164a6c3c0e50acd36163bc83a90ea1360e22584a2891f028c16c4485890a00842474d7f81ca02926bec445090d35e638b86849aeb17fc2ba85949ae71804051819b036d35c618086f69adb1d0c1c14d6b8ae6165a6b2c4770b3535861eb823906b135763bd86529ab30c9c1f68364888f1c54340907100b2111c2434d518ae616526a6c47d0b35352e23e8684903b207483b829a9a8b0f8c1e34d438cbe41c269fc74302b216b269dc19b0be934de23b90709a6b19840174d318c1a164a697c07909a534ae17d84109a4f198432f802e9a4715d42f94d1f8e3e1db268dc3d30ed9345e48b841c9a2707bc0ef80ce9a2304ec1ab4d09825e1652682c3e308390ee619483b89a03081c1574cfd827616522f2c56d0bc933e6041852910ad33ce042922699df460c9278445205917b629d81c70b4217b40f7863a9143073407788a099d744643d34ce78072036425b806a99c70354281803f012518d631a857b0be5337e06080bf0de5336e0e0835f028d23f646682e50402017404080350ed603d43cd879d0efe441c87d840f0fd6446c152873506ba0d7c32d88fd076a047c40e856f10b9335e2bd85fd0c5e17ca55fc4430b522afa470c2b903fe2382669c1c9085607e2667c1cb03f133260d8876c9957167c0a74c99806e01aa649c02b0202040c2548c8f8d361a7c38d4c718cce1c6a636c721085d310e306876c98370bd4191444f889e113438d4bc181020b9c87a4bbd87be0d425ddca25049913d61af84f521d2092a217c435085e1db25d7c52f09452e862b9859290a7214c1524b1183962c425b8c7090e9d2dbe198835096b314ec2544b578986128a5a7c64b03f12d1e01984b10a0e2cee0348b35996e0242599c7a5106e153a595c2f706452c2e208841307aa2c2a4ebc2e50402020403090e30fe645648ce89d69653034c019806696470ba48714b178c161db2589c3b1037a062a588c35b08252c2e19c905896130f8416b4af58802033a469c2f503b2234a562c1d9158922360ff82a1111a0882578c573102d2bbe224848a95cf14fc480437d86fa0de438d47f585be1a2c374444188821fd2562c30320752afe29d84a095630ca41d94aab8a0e0242553c35b08152a7e29784a0952b0d24849882b08351e260a490510f112a462978562910303844404a8f817e02f42084a8988521db253cc02d091129a625f91d2948712ec8e94a3f85be1a2c82f824c946f215c9014a1f8052091250bc127044e00ba4fac58b0239277e0ec889e93bb05248d1818c93b7110c254487f81b20aec43f49d784960a941ad83af081527561ea840c939f167434484a893774114122494fa19601aa497c53d0c79247e06c84bb1149233606c82dd05722332487c7230e3a0eb2480c3030de9225e1b7889691ff14bc25448e983aa439a3e0c3030f81238616e913f0541237e22184c3091523761d78417081523661b187970df52346221848a919b07fc01b82a116e2019a464c3af08190af615e830e918f2dc403548c1905e1072224c449088e1c6a45ac067147a1f9a452c5250a95227e1818412913b19343b64897a2de041c82c840c911f2044405488d8fc61fda43ec0d5007a0b0443e488b81de158a444c38702c1221e06a82df007a07f4160824b0fd2220e85e808e910340742b443878e860e021bfc37f0e1a0e1a43fc033011d10c60e2843090fb01f489c487b80c2285a43ac061121d21ce396918690e3112c82740b980c202e2437c081191d21b606d922890d314ac925486780fa3322432c75920dd218e03e8c7090c31d5c820406b80ba01aa033c05d00cd01b602e806c80d30174034418b80fe062a125c0610495024e03e809285430204150418d80fe06320c8c07f0321023e03e808e89c7020c271424f80c2093a129c06104a509460308250829f017c0a7414980be05220a5c05f0295053602f814c828f017c0a344e181061382272c08309c9024603e8090812b01f404a42a581020a92273c08309cd0a8e04082a28c471c74311462982f618a242ec897110d205644b881490b3223c43747e3911e1f8a3e1c88f0f85215e44e90d68eff22743bf483f913a21d2418c89d107d20be418882e8f1b21a43c6485590d22172428c86910a911064408440908f220443647ef914a1fba413c82710fd211641388729083209c433483d904e216241bc82710a120d6413883c9067219443e482590ca21c23f2c8650fc9208e43d8860903f21ec42b4783913e1e0a403c89f106d1f8644f87e08df7223437d47fb91161bea3fac8890df51fbe44186fa888320cc220478d906a110200cc78d00311e263c480188f071e0c00c477f8efe00623f5c06113751f9e07c805f22111f6e39c909e8fab183484447cf8e7642822b5c0890ad51f3604490728eab1c743aa47c98e3a40c2165c08905951f1638e90328f7b03ac80347bb81de40a2278c08b09e1029604280a48d031c7c34043558e46))) (q (ReplayFast.packedGroup 6 0x72c1ad83e30e320c9438680fb081a0ebc1df83bb06660f041a083ad0f221f7c04a82a31b9a07e430487770b5a1d3429d889f0c5e192c833828104ea1b2435f841309460b6c01084390886367c09e81b7011a10f46ea80d902363c847978f1d1e5610fe36a88e0823701fc07b8171006a0364325805d1c162324599879b02361dfc0ff8f54887b0f8c46680db1baa3d7c21f8f571ed600d407b81710879375607c816f1bc123367b388cd1e7d37362138dc5839637b24eac0330a020242324c2bb0c911ff641387fc919b03dc0b58de08ed7015409e42a386b6109c07d81cb05462332324c08f13a22d7a220c6a104c50a8e04a835b084e1c6438680fb081a0ccc1d683410f221f7c19f83c107760efc6e6832503960f8c3bb85ad0e9a14ec44f862f0c9209d436486bf20ce104c25182db0042110c6cf813d036e0a8c78d8f4d1e9e3d2c0b8811a85470a8c79a816f08810a8e0b5803508821daa04ac35b084e03ec2068333075a0d043c887df07820eec6e687050e26072c04a82a31d0e03840fc860911fb1ddc3b647df83961a32151c07f1b9a1c3438c842703960ebc1df83bb06660d0415181f901a203bc0708e851d163a24746805f037620c416e91151196149444f8e8e8547109c1d681870b3a072c3bb85ad0e9a14ec44f862f0c96192436486bf20ce104c25180bf05b6008421c84431b3e04f40db88fd01f2378441887df0fba13ec8ce80a5056e05b47498e9d1d321b5415148fd9d3e3aac7538ead1d523a442c584ad0daa2f523efc0f91bc220c43ef80b102da3a4c74e8e991d36149444bc6d509c5025607d870d0e0a1c4c38c842706b602540c388fd081a0efc1dd8333112e0eb43bb90170b5923f61ad80fb084e072c466cded03f120c60dd80f9031502566e684270396025441881f9017602fc06880ef01da102c1d783bf07820d0419f8eb31d7a3ad4280850705760b7475d8eb91baa11148ce802f0f5e00c404748319b9a20c204ac831084e072c0fc80bf01a203b420583af077e0f047598eb505760b7404a89d11ba920c63868719084e072c20683bf07760ccc1e08eb3112e0eb43bb85ad0e9a227c317864b050e0a0476090671d7a3ad475782e91d76035c01e8dc4801b14a436a82e901ae140404887a721f620c427184e5001a005c67c8189054923267b18f2f02363d7237dd0bd012103ee1ad817f0e321c340bd85ad01f6072c213853b0df6023446481eb0c7d23264ea88fc81f70d6c21388cd119203ea4fac04313e937c636a86ea9bcf022417d80ce919305a42ce80f911923782588c0d900cd233607d84270e321c340bd85ad02fe060c46682ff1621233688683bb077e0d6c0e586fb113e05a446688fd1bce0bd458848fd8c0606da466c33f06820eec0e586fb0a761c1438980851c091dae042805f1f023ad47bc8f351f0a020410080f5096a01b43cd877f087637e47c3444181b2017c2208f371e763ccc79c8f31007212d421d8081040201a43cd8cf9028a1dfa220c0d901ea00d4466876b0f3a103c22089f51f05110606c80f5119a1dac3cd803500be020410088fd08821dfc7ca843b1f25233601a8f7d0da712d42c588cd00d11106040803501ea017c36986d51efe1dac1b082010f361e743bf840f023a162c2c484409bcf3c3c7888ee91d0e3c547868de711f91bee1e0840c8cb303d407c8ee881f70d6c0e584270e321c340bd85ad0a7605fc07d843f0cb23c1c346c2f508251966386871902f616b429d818302d2109c0e5835b19e60bd417d8ea1006a196406d8f6703463d3c07b868d0df6014c7b284b50b1601b4466d18902391bee0e581b10346192c38982d11afe14346fe468d834606c402887050e261c643869045010a072c20683411c0519660bd81830e1a1c640e585ad0a7633cc17a8ea1006a0d6c213889f1ed60bec7af82ff1eae0b6c0b4832507c610341e08f4f01ee10f6040820100c2019c3cd91070efe446c21c865b0d121cd434584a306ca3da440984c3110a10f47b2443f83963c8c77382f519e503ee1ad87190e1a05ec2d6817f030605a46f880c505b60bfc17d843f1e3e3b9c7908e9101b20d6c0e58427113e3cbc29d870d0e0a0c94389871907c6068c78d80fb006200dc01c8f1d1e524114221802f0682103207dc0670f3a0204100806100ce1e6c883911b0d121cd4346868b06ca3cb4409888501f61e0c21c843d0946130c794443f86b6109c6fa840c823700d402e876b04021e6c3ce90fb220e103c88d873506ca204c3cb9093103610fc46682a5148e046c07b83b4887f020432c90671c0e1b547a986fb01ee10fc3bf4e079ea21bec07b8589023937d60e58427113e0cfc1a083c107760efc1d7870d0e3205ec2d6817f030605a40e58df1018a0b6c17f8e071be92cce322864b1ec212ec2928b331c15380e29d87050e2600bc2258e029c171dac03484bb1eb5381e38687190b5a14ec38287131c0b37e4701cdfd0c9a405a6ffc7830f3937f60d983b69bf314ec22584f3013e00ba6face851e163c14781876b04021e6c87d82a50daa3c2483385e7036d37c621381cb082537b605f84129bd7019c441c8830f39379e36a90671e2537566ea8b5f1d5e08041338eb096db017c5b64de18376062c8d181489bb301640174dd583fe0afc5af4dcd884e072c073818303f237346e8c3330819) (q (ReplayFast.packedGroup 6 0x25e285dc6d7176142e618e82d8a16f1b5c62950b594ea1b9453e50ab8b86171452850a794e61b5c53b4f1181b63c420c5c2e10315285e11b8a16978306f45e0411f8086047a702c5391c093c3621d8f0ca14703741884dfd80c237f2315c5230c5513d617584f4992714f46494cd381da334a471c03d11c53dfe0308f7e9e0f06fc7834e8d8e423a32655c1c3195537d63548df49557035c5554ded85ea37b26b9c3d51ae52d1e06b8b4690df0b9c4374869838a21a2433c03310cd138629084e0a01b074c8064da787be369a850c60f24113ace0e48eb288830c042204d6187da422a466c6031199218e1cd8d6090c3034c431406f80de2182827c333209d0b2e17d82ca9cd30f7473450898eee38521c7c12d071d1ee617c87b89c9b1d647265083a0de41ec052507f80a2091269dd18309e600b42288d3b056541ee00f802120ef0abc06684f2a0e7066c2fa871920b141be05f80c1055e00b4279505d8a7e0bf4067505b8d6e1d3282bc339070136a63648da8a09f0f441e2411f8b16047a824ca2500cd0a8e21382a2a0870ccc1e883c6853f14e414f504183b218fa757c2011d5d30ae81a8cb50dba30aa81ac6d90dae30926eac6050b292fd65fc8dd517e937ae0198deaa06716848535031a1d20532817c1fd05d6092a816c5750be940a638d8449204b1994017501988862a7a270c43b09fa138280bc6930fb915ae106856a9bd7034c6f545f1821a17c48544461808a12bc3398460a01b14dc2f7863ea00f04148b74f2387ba3c8a588c03516213aee01084451d760cc478946f1840a098a377c6ef019a1bc2800c6e10a953ffe2da85bb0b8231327cac04d09a201ea7abc6570d523d5c3a34f938f561f8c11043bd8c161662165c3bd05953e1e1ad8dba9f0b1c7c7444f838a16402c7c0cd75090d3dfe04082010f053df63068d509ef31c542cc48e38582024a2a6c8e30a993dce0fe824a9ed739442b44f6981b20b7c42b8b6d0f36000c0334f67a1de025a7b2d1710f513d8e100887a9ec30b9488d48018fc220027afd15904993d763c390809eb7066c19c83c69eaf1fbc4484f558cba1a027a9c2eb242d3d46849834c9e9f182c6a84f4d8e4e1dc27a5c1fd1e413d1e1f490989c0f06ec7034f3f8e7a0e4c7364249a3a21e6c1248856952b0c9c54a4f3ba3ae0c3a79cc6c90ea53cde12990e9029d3cd61ed81f89e673b447b9816b1e8d3cc620d8f2f905e22b2796d09306953cae10c830705213ca6301876c9e4708fc6bccd7906a13c8616f887a9e3f1c5438c82169e3b0ce478dc3d3078d3c560fe82ed04993c4e698813c9e2315244a7c94f10993c3e02380df00f53c3629084fd09c2117c41c88429e17411c25147dd8a7a128a37bc0c1017e1bda324c44509e1062e1d882bb0fba062c00180130c911f763ee9115233a1eb44378005011d3c261ea90009e0f177c0c84f05838a0bbc8f1464985ba1922781c1bb01f2053a760c05f03861fca75dc57d1d6b114c38d4eb382e60582758c5ef20d13abe17282529d5b04242d281669d5707040a746358c0213ac31a4ea98daa080412687f1104e1ba2753c48300aa1a12750c6d915913a7e7fc86529d3b30ac3708a3298531b646144e9b8db227e274cc6d9181d3a4e36c89749d231b6460a4e8f8eb20f3c3b64e8d8ae63a2e3a1871a9d131dec82b48ff91fe134a743c73d072e1d42742c7430b590e3e1c78dbe9d03072c6f346b98cba1ae26bec68120e201646be4e7d87c2028c16a4e7b88d211ec0174305803a0c1273bc3ed083939c67cf8fa70daa3eba737c7391cdb1de43a742d385a622fa734c085011208fc16b42d3810a022418d823105a5399e118835897772eec0354e658e161d4235cc6b920e1397e1eb83509c53031c05d808b010a38a272dc7790d921d3a428c8510ff5178626d85e091d7183c28c48bb8dc223aa45bc8b70db222ea72ac23505a539463028d509c9f14a48bc4e4d818a030c0458415012d23ae36d88ea8e6f1cdc83f4e4b810a022416a4e47810a022416b4e3f84f20b52718c3dd1c6122fe48986db117d38ee18d82d49c6f242436b89129c6308c416b4e2da0f622a23cbc3650f2e226a714c5690a31389630a85e29c4315ec2fc4e1d806601a465b88629c331cb4195834b111e0d9270ac73b0ea1384602980a49c1b084c10a871a9c17020416e87f296af110c5ab4e0781f22db2702c4f3249e18046ce4e038106149c42b4dfd85d60714871462b8c8e18aa6fcc72f0ee537b60768dd18396033a67ec0ed13cb0734067489f8a5e15923bfc2f1058e081c15643bb809601ea151c2a30776227c3bf81cb081a0eb46e883df07c6104c06282ff05f641640d0819706ae08dc1138231047200bc67e8dcd13ca330c6f68cb31beb1abc5fe4ded919e226c417841d176d27966ea89e49bc31b7c65d49e58e521d1c44d882f13ca10745d849e58dbe10744f24dd58d5a1aa45fb4dcd99721b7c51c4cfd8e7e198c352477f85460eb46e881cb081a1dfc06684128eff0f7c0e5877f1bce031482c81a1032e0d5c11b82271667124401748cd8af634ea464c57319f9227e0e5889e8eff379c067808720b110f628084fd1ded0eee15183ad1ba2072c1ef840d05020d5c0d08d8f20b10a8e0e581f90c121c743bb840d0eb20f543b6411b82de3b9a07dc0ef01c23bea04ac59d084e) (ReplayFast.packedGroup 6 0x29b4855809b041211cc52fca3514be17148dc914094bf297c2e78bd694bf46e46244a5b8b8e172c5f843c1989e173c5ed4209810e183c34286c7045248040d1907914c1026e85586a7242629b404d846d08e619f435d8a4907fa0f041e183e321360822274cafd0b862aea104ca5f010e2c3452d87472402173c4488217155e204412383270e5a0d8a04dd21307fe42ac0ca819b010e1a143638229240213a480d809b0412426e89f8a34813713a4307851b01364352274c60f2136145427480cea157021c62fc6610cbe4802623c78b202929c638b86612335296e52d8c4f188e1b946244a5fa2fa317a52dcc4f188e2f443568ff6949329245288a710b86297a524ca5b2156173c5244a5b9496172452d4acf959e172455951bd934e25ac2e18984a24f030c8de511f810e0f22862d11f218a449c8f15219842a480290ad1fd07890aae10b82ab019d447e90c9215223d48666198c4d0b7a2f4290ac5b30b922f72909c77d236d484604380252335483e1149200a0f303bc84d4a61a0f2298428e51e3987616dc5ec50798c1e0f5428d8515034615a40669078961b1c9c3968729161946a633082290d0929b68f18a6c9b1746dc74e4a6d8c1a362c8d44a6189d215a249cd1b914d924de49b89390b82298249bc5d30b7224da906c3d523ee072c1e352098c1a166a1e4c3c7079202248fe5207926616ec50d52058ba616e42e78960a40702ec06181f8a4030f548fe802f032e466a8ffd1ff0b8217545ee51ff92ca16f44c551fd867e0d0401751f9810e02140db51a98c1a46a42c951f7836e03840fc51a99d3a15dc38c871507aa18346a58865235245968b2851aa3eb146c0728568a3e70bc415751f184761a0a8f6c6c720e147ae22284f2a3d31c7c3ac833f0cc21c6a8f2ccc70db628ea8f1c47d1d3b3a7436c86db13f1477e64a86db144528d666286db147127ee4fd8a34a3bb1adc3a949d38db6274a8d2c60d2349476e3a0825d239f197435d86a4a0e71d0483951c7a37232a2798cf310ee5420e83890830d0d470e30f8f4c93ef1b6c36c89f6a3831a9c6ca51bf8d4a14f425051bd8192076483c4209841246f450551b78e3e3c2274dd14d07da3cc2104c209237a46dc74d51bd8db608228dbc60d07aa11f48b485930b3614740d491b6a3731b6c5144e6f8d7e1d3a69dc6bf1cdd084e35f87c8841346ac1049067033b180c69d819d042546de38a871910ca1a12104d1ab041211f474e4209841246ce2ff8d8a841346ac104847d2363111480f42099d3a182c2c9860b01161c542bb8685249e14b428e80511fe20f548d48208a35732d436f8a32a35306a42cd51a5825e166a60fc6e113d9289e60f86e1144d46862dc85cf17bd465e3ac9196a33f1d04332871aa33741641e382fb055d465e19c8e8ca32716f4639518f80ae12228c6c1112101462e33082290d01462639f871aa30f0ce420383c4a30b1b6456150298e8240a28bfc05900aa16626a2d099030e3512886d10d055d1e563ca8746a2fb1b6c5064a9587da2a528bcc307083d426e307909aa21b19848864f098eb23c22455c05909151dc645586e50e5e1dc260bc6d9182d2bde2e28af6a2ef1cf41c98380a2930c9c39a87ee93c31b6c4f04d358d0e1a042408d34a0f741ec8a486df18a1452636d907b940a1b5c504419d87aa18040ce84eb033634ec2fa87150e3221941e38685090241ec74050838e2e219283dc09b229206da83bc3970e9d41ce12e8a7e9d6b0c9c1a44d3b8c060f548394a5588a23ad24fdc6d90db627ea4e1c5b30b8a31ca277c6db0db2270a109ca5520f6420c2b5808b1a760f540cd88cd019a032c27790470bea06dc83c82130e1604f4759817f03d20e142094c2d879e0ce41fe83c6946b28d43708c2c94ab00a40159076938f271c3708a54a2eb0c9c8ba4c9f860e0b4260ecc1d193e1b7460f4c1d8db21b5c60e517584320d220cec583033a17d28b9c44b0a6a13ca8b8c6d718e5230646088aca2db08d416849078dae241a8b4c60b0a1614b42c985770aea493a68dc7591a3544261ec9108a2cf04a40175165a49e14b428e51638196104a6d1c3d91b4545865ff86d717ed457e2e785bd18e943e687c8cc4a2bb061c1dc515b8056008409e51578dae32328aac3e306c5454623990a08ab7156c06750d187c2028c86848fd8e3a23f28a7c57d005d453639983ed0ee5452e0ed80cea293079c09e51458222061c0db507d87d2233c83e8ab0a2870a6c84a88ce842b085410386809033206445451418b8a17245f6513f8b8a17245f746b988e61ae289ec0ef0ad144ee4498746a1a30c6c868513988120e0a89ac295058e0a4a896c6e517f944ae3728c58a187171c86151298dca29d2893c5b90b9e2f3a892c02f0682448e2bf871aa23f2fc42d88c78a23b037451b511b8dae2e9a535c6d714d5254608c8950a2270c7c16c4da38e3a368a887c0c903f12d861f48b60a21b081c342510b8d4a1af4250510986360b6287ec6bb0d0143e636b8cb8a1eb1b5c63d50f18b8616bc5ef50ef88ea1472876c48121cb090434248199032233a870c1c7019d437e240851ca1bb08d434250d9846a1a1a86bc5c30b8a2fe2869c2350d01434611a82d8937326bc36b89b8a19f16dc61b50cd8d8e1a1a864c20d05f20ad2862c5c30b8a16bc5f150c38b8616bc4b050bf8b72)))) (q (q (ReplayFast.packedGroup 6 0x2ace2c1819915662aee60685f89567180c61e85f509e60664823488f9d6a223c6ac4aaf955e2acc2e28aba824f08bc8de812695271d04754871a94e32a4c5384127824e0d4a540c3e9150148162218f0aa3ff48148ff525d971e0fa45a1525b870a4966084871aa4af1d0c89152558d021c5c32f866106ae494e093802ea49b27ac2e289e8a37b0cd419b802e9d530cec75449f193e228ac2e18a0c9ed3032c2514ea9867a00ba2b1c5310ac53136626895f0ba62f42626c5cd0b8a2592596c2ed1d512aa60308f6894e32cb41f98aa894b7296c8de8a711899492e0cc85f8a48f3f5c3b78fc099631d0c2bf833d0e352fce3068ff1005e04a42ca43c199622fcc1e052458e864272921c0a311d549060ac837ea18704b41ac4ad98e320e02543c3e907da2a1a274c4e915b132c66028c670b8632c25f9c5c90b8a2fca4aac3e512a92bf657e89970c3e262a0ced0c3033926864d089958c26265254dcb1f07e62a6a549c3ed07d22a4a91fcc030a8e30c291ec815115123f630488fca4770404081871aa473030406581f8a46f0734320514b83ce452a7a6c60f0a3530f630185f295eb160c2fa481990323d321ffc3ff15e92f9661e8be50b9616c44ca4c3d987a261c2df8bda97cb2f942da896ca46b17044c1522b89aa40e2914d22b2452172c2da8be2a467318c4de85b51905248e91985c90b9a248a919c9e90baa24924c0c9810b9217344b3498197aa17544c049798b9217544bc520f8046483a917d22f0b661734493522f93fe1704492522d8e7e1a92915cc3b130a16fc5ec522992d616c44c94a1b941a286c2da8932a44f1c9c3958c8494eb1aa453a52258c12488e23885590b3606ac28e521f858237aa90ec1df0342215290dc7771d0d486622184a4a4270a541dd828e8d571aac6605211a24e0d425e6c45d1799483e00d813d23f1233631788cca40328e410e8a7aa3e73cbc3b951ed87da23048a6509f8e721ddc84f51e58182190a5e6c45b1799478e2ae8555019d46ae306859498e7268c2e08c72a2fb16e42e9898ca04b16e461a4d458e7e1c6c331c6632049178e449889110b63fd46a285e2a2d70f540cd88cd0c6e2152893c227046e00ba42ec3270e662172504c743141128ce36f86d7146542ae06e916aa13717342d9898aa107117422d8bcaa0f3232c411862699132bac1f68c8886970c9c08c834a9b0b18346c24a1f80aa287a712c3a71a7536166c2870b1a1136b63068ba08137026c62f4d8f87563ce26c5c3ab0ea5317e8d586db0dae28b260fc6150c2e31ba451cd6111463ad257ec6150c2e2622536c3990ea1289e20e89c19b5a0d2a49cc4712349219600f80290279156e2a9855a8f0b1b243114771889e12a2223c5ad0a7618fa214c04f0279026e04d9078833b289c5e785bb12bd026e04d8429033a24e2214c77103360f5419988650f6a111c8db89c10e96410c214877c888f111c3b844ef983e2f742da8964888f0f545368333033621943da90430c061c7c3ac8c5f088e1e1204dc7710336362c04d8afd1b1613ba223c3d50666111c3618e249b173a743b8819b07aa0ccc43287b50b8a46dc4e0874b1469317e30184291d1d29c62e88bd889df067427749c781de07e406585668ee31dc474e84730412271c04d86c713810e761ce8da6938f0f543619083215641c2341c2390d051dc63b8809b066642b44e34a4d8afa1c6a4e3c77124263a724e0c3d5066638940cb84812422317c838868108da08ba3b8c6c50ee1111e19983d5088d1dc60ce87710c1e08247148a7108da271c49c8a6d15a61dc4104860f1c5229c423689c70b8606744e086db1499271e90c83d5066641640cb822f1a691dc64fb8a6d138e1dc42e189e70db62f223b8c77109f627da60fc5b10b96262a3b8c4fb14da1dc44e34a278b6e17444bc47718b861b6460f4481826e090c1ab419d868a026c240819c87530ea43e244818ef2362a1a0d17d067f014c0db419d94da0f548f187710c06066c0ce912709020d0442a87190bf2022c19f434183360f541a04771a3c6289c3b88e9c912b0e5c3a94771912a478c8e38a6d0902061c3b84a71841247b244ad1e3238e225404d4a279d3a197430782090d7241c4714909a912b363c74e8a6d0902061c56991e523be1854513889514e1363e74e83d5067248441048d8f08e647b662f90709b1f1cf45368ad30b86171c3a9839912cd215682c8d8f078d1dc656991e523be1b6c5138615146221543b84a71961e35845dc43418672389219fca71067e0d028f1c6c501352bf636284818c1e0f548418473090238a457e510d82320d326bec2f10789303629b84f2888f41641e382fb221906760cd8603033a17da1a0cd7d088e17e219fce2521060cfc1a08e7a94130e5484e49f3840e47ca4e3c9c70dc21b6450449c7981a1b6c4f944ef89de271a8bec1b701c20292886d10d055e450600f802d090d389653888650d01026e04d8e9c944f15b471249f793ee289a86fc23b0d0d426e236909aa1ab11b4342509b8d76483c340507994da2b4a52dca5b2379406e2e285c90b9a2592569cc5d0db6282a52fc72d0e522b4a04dc3d5013629c452f847323d9297e5368a5e95fb0f5453890710d0211b48fe886494c3183c04f90de8137021c0cd82092156026c340907108da483a104c60f0042027c24091648137) (q (ReplayFast.packedGroup 6 0x10621b3c73500f24d6408886a70e3a0d9c20cc185027e10646ed82f3052e332c5df8219111d106635382470d160a5417b8e4486cf01e49b0865708320c9c39a84ab00f24d640889357256a4d8432b81690ed21c743f788851016204c6c6836720a21e840368ce105e60be41338ce919ca0b4466e82b91471363635382470d160d7c0bd8d8c91b31c7439188d89b1b1c743918d8d11b30bdc8ba927e88330c9c39a88d9064e1cd4353871d048e1fbc5df880b10523ad47958418a56b0e5495a53618e3e1c7465c535f8d524d7438f85c503d632829acd35926ad4d7638f872126b7314c3548c58a6b31254088914b0ece1da48fc53578e3a320c9ab85cd132217140f58c76a6af1c8461c53558b9a26329a9c11913792bf638e87211fe6320a4d0cafd134226a28d3c0dd234d4d463a08388993f0f945bc841b0532327a621c72107c2310a9a7c2a9079529e600f8a78a69b03648e8534b822235429a4c60b08fa164a92bd257005d4ade29f92b6a0ef1cf483b527f851e0a4403c83ac83a7074c93f53478e3e332290ac02d004a007c1ea9214a3af475c8e852f58c1a4bd2052c04701494d169368445012d4d0e72886050a0b015c2c943b387e60cac1d94007800e036c03587a5106e149428292e8a0bf0b0406a905e96df0e345b752b981120bf495c534185d6094256cc70b15b14cfe069806aa67b14bc253533b8c16166a99ccf2f1ced3e4e01e82c11f26238a99bc02709114cd607c8148a66703e40c653318a6e1922997c6f30d49475e8eb830aa65b14b42b2532b89824062994c03300d147ae29691eaa64f007499343b586560ed28d3c2e3234d18860ff82b90c414c9e0158488a64b00b4015834308914c8e34481fd04994c862858564a63f20d43d84f398e7a0e5c79c531d81ce07240fc531b8cba1adc34051f7839247da93ec10524f94c66024813ca62f039c0fc53158a6a112c25453138d163c543f888450d614c462228c0ca1fb197487e530f9e1e0a32986c0fd02c54c2e0ea81649e5b046479643ff879e17d42fc8537088a0ffc1e44f3b81b23cec035530983e20eb2983c05907ea0912982c5210a954c0e3bb8622a6031cec3a94b71874608e498083510eca2dc434053018e2e1a0297fc25b019d4bf68de802f02460d4a97dc13b1b7d4be638a85f50bf2114c606436786c60d9c0e08148a5ef14dc278522f8e321c342d64925a45e24ac2e289249457283451585c7126548be2e985cd1405286e9178a1a90bf189c0c6910110bd4bd67f88592a5e70f5c979509187164242979c38b16dd4bc602c92749b0f14346c352ef8eee1d327f6c5270a4614ac7f652ed8e66223a975c2a7013544c60e3808701de44c2664c1b319914ba606e854aa3c301748f052e78d322d5a404c0dd061e152c41b8808a5cb13f423052e38386167c93852e181120be406752df89822afa59dc4b50a062cea369c0350da54b760dd8148884710b4211876ca59b4b34415502d8bfe40b296dc3db0e42310a96cc0d900d54b5e15b808ea5ab1e840344e2d8e6238b419752d39e5e4982968c39506fd4b3e1ea83c6a59b206c965c32907694b263058592a58f1c5c38483849bff37fc03552799ef21a1233fc1fd0cfe40ba851c2e321453d360518f4ca1870f7c8614d098c1a3422240c3df0901238e06a88e2a40f17f49034af58c062bd21e8c3d124f13ace07e8eb2a1d71d648754a6d8e7a1ddc5364ebb88a23aea124c061049110c602f84309c9f020c727505b8e72416a962c4b1007201a2703c7ed0f42019c002824c863f01fc7034317863e0c5c06752c387c223f27aac2351ea94b06024807a9b4b0f746d252bf84b61a9295ed071231639ea95dc33706a54ae6077917a9a2f345c3a352b785ee33f24e0c9c124c14ad603c92b382b206128f8c33d067619742498e7b23e23aa2958ccc50db230ba889c09922254abe042808b0a354ab6043808b0bf14aae0ad92630b594aa60ad8384a54f0e0c1338388a4af3aa492b415182a20e12952c1591a7e1c646b652a38e1a111a950c47d20e1447e1ea80870112030c0628b0b223d46fe3a0825d237d029606f80a4a53f197c2379070831703540c550f38d0e1a0432f8486955f43cc04b421784aa085a2c6c56d0b1924fe1f4893e89d32abc274529d8c1a47e40979202a53719841168680842b085415a5299a206025a94bc0bf221d4a560e390a8a527015c09e4bc3833204840db4b1996322f0a948c02f032e0f22526c3392489178e3a18a4c848718542f141278486049a6e0cdc103094a3e0e588549817174c605528d834a481e3178d9ca303481c51547a9a3021ea2945c12f1ae94a2615c841aa50f11bc942c5770b31448e39f9122a507072c54781f8a503021c04490589f9b3ef47e5876f1f9949d60459274a4ff07641e34af583322bd2158c2f105613a2e2bd8e8aa45b48b425042ad85e20ab293ec1cf02c12aae01f8aaaa4f7081c159527986660d4a93bc1cf020a057a93ac445005d49ce80f865f088a1a12938c0f5029149be17d82b4a1d700b40148757215243ac065926da4a2025a935c45109e1499e1c28381159f07540b04aaf959e173c5575265901e0d228f2c0bd23c9049e1ef8126a4c714ec2514b738e66356258ccb7307ca2c62930c3e90839497e1c78331111322241bf4ab38c062aca61ec57f021d) (ReplayFast.packedGroup 6 0x21ce00c872113051fee95980190ff621cc38e8721130a1c7c4bf86d7130121ce00c836702221c143b4871d0e4205b40b88b1118ce29647878ced19aa21cc1c881a306de0f1c92e8cf094b31d9c3b4871d0e4607c40db8afd06b62962588c17102da00641b381110e4217545ed8727119e22444088b1103e22bf46ac8b7496231c8438f8bd30dbe27a405186dd17892bf63b38769036e2bf45888d0319aa333413a8281050e401c6708cdd19d233c4175905f205d2c46142827f051609cc7138dcb1a72221c6f74afd9c8233b46928289050609dc7078dbd110e376a52cc3ad24ee35ea439c71d0e464c2467647fb8e4230e439087fb18c921ae6c681ef05551fee390871d18c61c7c3908c5306ce1c8424c8c59119e226442387270e42195c3478677a25631721b0c6fd0e0618dc0ae85ac868f195c39487471eae224c1a3886b0ced0aae3b387611686033a059c723127500660f48361016601c474f836103060d9c720871d01660d8403a80710ff61c7c365828304ee0a246de80191c661c7c3b487210e46162c61a8a5908b20874603848f13fd006602086890ece1c043828e33095a38e46ed8e0f093e12743de856500c207f416f81e309f64abc12687e921b642f44718d250a1a38d466b80830876006407980f501ee00bc6bd8d9b0556431a3fdc36106ce1fec730828b1c651fee059872115f91e3625a84bb1cb90d86059878d0ff621cc0b483670e3e1c741b084b51cc21b2c34c869305020a1c3448de31cc6370c70b8f15144a2c421b0c0b30f1a1fec43983670e420d8457e8e6086c305a43c680b306c201b43cd91070ff621cc38f871d0e421b2c34c869305020a1c3448cd915fa378a66cc72114be09340fe8dc315fb162c5eb4a5f85da0b7c7154a5183fa281616f824c90e71bf4381887302f61eec2d6901890e71c8438f848509f60d843b38e9f003e006c02980590a321ecc6c1839502d20d9c37e870302f616b443984bb00da1e6c3ce87a52232441c85e8837140a35bc6e59271050e02d49748db8940b29441368699088228147134a518e021bf45288291256e1a92528c6890d260a1c5028dd71e2a38aa502c8e3123e34f2439c6891ce6371c69986990d260a1c6f48e751c3e0bb482f8f148ff71e34059836102d20d9c3fd871f0e3a390471986cb0d123a7c349869900a601647228ddb1a4a36f478a80d320911fee3c680b30e42162c25a8bd68f1b02cc3c687fb19da33d42c58cdd0e3e1c741b38d030d961a241b087690e4209d41438ce119d2018416f81fd049a1fa485e8a51095a33ec4398ccd05b20b044718459140921ce29780e50aca143467b808308761e0c07a817b19a91fee3c68cdd01661c7c38e83671a061b2c3448721090a13ec6768275050e338467482df03fa09343f490bd11c6333402988de8f1b0d9c6818621850233b21b0c3670e3e1c8401880350086340c46f8cf486bb144424642bd8982131c730411f8ece1c7c3b48721088a192424685ef067d02ce71e811115fa4ad403c84ab02d20d9c29d85a9030a047c2c585890c4200d4036879b0f4644643c7835d1b1203d493892dd100a02cc0548dab1ca6021c6dd8ded1c120af4713435d895600d4036879b220e446487d805d0986131c13a8281050e360472e8de31b86385c07a927125ba052c40280db06ba07f416f80af1b420d847248dff049a36ec4ef865b1c02398c3fd8dc90daa1e32310cd03098633d208fc11f006a1c843918a5d00f2044457e8e3d0b5206143908499256a12ac0b4811f00da1e8440f85d914be0d9c3a3889110221e74207879b223221cc07a814b100a1882439c71f0e42362426182811b0235bc33a8c52900b07049384621864e0d9407a811c823f01e40888afd1c7a16a40c292b5095605a41b38d0319aa130c263827505020a1c07a8cf519f6338466e8ce901ba201426f9051103e047c66d92dd02961764678887319b2345c6dd862119c9201606e82df0e3e1c84391880518a6297410e830ea5671c846254e3d95fa01e4255816906ce1bf438185ad02f64acc7208ced1c7a131c01a806d1c721e84323881f0bad4ace2c58e41098638ca57ec1eb15f949fe06d92c49a2f1cb468b4a498e461c743908a490e3e27c410e90d798aa435c65151758b9245d25f5c39525651cd65f590d717a50d9e1b38734a2eb173c6224f2b809a234274fc71f0e42234239acf2b0e6a1c7460047359e563a7c39a85c30e3a07ac6564f2b8e3e1c847958a510d5e314a795c7350b9217140f58bee8e6b1cd479585c90b9a25a2795c71f0e4229442ea86af12fd29463908bd68e6b1c74390893d18c6046439a493d8e3a26f239ac71d0e4624f42e58a5086cf4d5c38e872306ce126446c87351d3f1c743908c629b1b1bf438181cd039216b25a1c6311d3d236638f935d0b9a23644d647358e6a29ea4d7c93d043a26ba46cd35d0d5210623f7c5c50b9a269239ac71d26a510662e689b286cf4d5c24c871d06ce33049ae85c503d632921b3c11126ae4ad438e935f162a1c743918a7b022201e40f4873526b24d5c95a93610cae1a9c38287690e3a1c8419384191b1a0d9c670868b1a0e0bf418188d9078a33c440587ef0b122e3c1f28b4286cf07a40b484ab006a01b43d0881f0bb2162408a83669b1b1c7c3b482f305f2099c447c2d118bd106639a86a70e3a))) (q (ReplayFast.packedGroup 6 0x41c92c536183fe0b9412647718b3a1dc29afcd0d1a1614842918ef91dfa256c98a51d782be3b9a46ec2dd0572475c46e8b5ea6bb16a477e45f98bf2190a9accef304ce3baa9abd1e51dd54d4e04082e721c54ce60bd8ef2a66302b405a85210a46149477c8efd1e02022c98a92b7012a3bc2996c24b144a474a984c44b201137662248dd8a5bb00dc959c0db00d549760c18ef2a42f03742a747fd85720c3a174c3711de50a8617482a10ffa1ba28f5c36d1de5466e06082fb058e0c8a7b1c0811ec5431e6dd8ee8947f142c8f547cd8bde419a1dfc0a90d163d843f88827077e1b5490b8ef8877f24343fa85250a563bec77e83bf04023bbc17d88a0877f1a2c16f8a3f049a1fc442290c685970b7c030887b1e962f9c0fd82011dd60adc77782cb1b6e1f341df919a9d3f1a2c34d8e9ea42f06e42f3854101f647ce29a868b1bce3bbc1008f61147e441c15c879b1dd645cc2858ef719ce3a0c8f2c27f1de5179e34580b503723bec29a844b20ce401c77a85e71bce3bbc7b087f1106e4ba427d84f2a00f07140de8efd0bde3ba22f3cefb089614d418386a70d1602d40dc890d05be091c6868d0b200e3ba40dd81bf1dce3bf42d485eb0bce4c548f2816102ca00741ad8a9304a21fc497c883709f64ba28f2c0e702f60a52803c5ef1dfa070c77380bf121a452c5ddd0071de51a6e00080111775025634481cd0a761a843498eed1dfe0b7c48692171142033c77d80e71d0612f434f8ef90d36025234fc0830a4249a234dc6931dfe3bec0738e83097a1a847768689039a343468591e51dea1a6c773869f06be3bdc9a08a2519cd1a6e2498499121a1a6c34491f306b64d04883879b23a601ac0b4803102c2042454951e58932039c34981cd0a76343468591e50c82134c2f581f30d3e323c1bc8164812b14ec0e686931dfe243490b80cf01ce3a0c3508eed05be343468587b30b52168477391a30236323c8578ef5012a3bca90bc6a11dda0b7c344830305fa3bd4777808104023d8443d87f122b220dc40192170f763bec290830f1df23bcc15c87b31dd616a413f91a31d05485e0e6853b0956126432086450c963bec29085511df2482e27d9172a06702a40e08ee70b5249f40b4817923a63a0a34fc4431dce303471d86a11dda1a4c77f890d256e3bc416f869b0d3e1a246868d0b0a163bec06e90331dea07049055033839a0c0c211841308220ce438d85eb2065482e222853724163ba42f7924ea4173bd43508eed088a073429b8d0d1a16485c9058c0ca42f3b9c8d180f906be3a0c9a0804d01ce13143f684a100f641442ce81690291482e55f869b088a022c23a8471093247cc54981090bd616128f9c1671d5a041c64751a39dce046c90b51698a6e022c689900ca257313477950e58c8e153a863c6df0d61427e1338ef2a03709d47794c4d83721e440bd810502ca3ba40de8ef5084e2ed66e282a297130a2c779487985de149425084a30b3a16a43448efd0ede0714376862b104621e25b1c59d0b523bf42b4852b0ede0714905481d903a4b2a5b0cf03234620c259ec4c3202d296e52d8b27989a406c2ea85cf12f92c962e685d318892c665b08bb2960f2e241f48b3c95472c1c5da83e516c52a365468aa307e62c9a546c3ed07d22a324adc5a10b4e083a4aac93f12aa256a4a5c6f1052d24fe49f894a954329c458c4a2b95420fcc5924925924a28aa824cea91ad93de60ae8e849e933de47a485031df53de628384fd1df1253e06d894f1ea93d5e02c848c9c3b034c70e435d80a61c7c390844506b93d5627e930487eb1c7c390801f07e93a7e17692689cab036c25d854f235e01a24f1c9e30a95392628691729be3014c74f494185d237c249fc93f12812a2e1f483ed15152e6e07592c095030fb45404b4595b62d141f28b90969b2d3457483e5173538f689383549c77143c2f393309b43007c016848a91f304ec47c490d9c6e243445f491384ba0a52486c6a7121a08d4343847311dd24364738da10d4e1ab47aa890c91f30f7c30691f891eb04b48fc48ef91de1b6448948f191e216cc2e288f891e323c42dc88f49c6302140448e309c6b11dc6c98d9e91b7182c23e92ae91af11dc5d048d58c0a359226dc8d711aa136c46d4d61a6723582700c08b010a14626d0c91d0d4e009c71a80c70952188c6d087790e76380271acda11c4a1a9c39c8e01a4061d343a987630eca05fc8fc4dff810a02243b282d69b43031c01386a7123a4c0c250909f0951366e0b58f4093830ca44e048958e7a22526c0ce2908e64aba6bdc33925010f2e044808706720f2a6b7c0c501760c8a6acc0850112395269ec2b91de1336677586731ded17e632085fd0bf1335e3b18622996f021404488bf07b238ea603cd83175e14621a1c02d00560d0a5e9c23121852f16305847d1ef2352a5bac2d723960b625a1c48321c92c46330822d1a952bf685091691e9929ce1f491f324c1296665b886093bf1c74390872314f64d4c631498181ce0eea49ec6a913651fee51e814a8f0f29d45394589884e277a1b3c0db01b2387a1a3d2490d49080e0fe8203069102ce39687871d6900663fd8367003202cc08c893d1322172408c85890b160d1c4d9849912d10d1e1a3871f135921ce28680e5265902ce38e872314f6173405947fb8e421c8c52e87fb0e3a1c8443985d318c5) (q (ReplayFast.packedGroup 6 0x139421d84fb1dee122425584c51d062ed48e944e1820a3ba408380f300520f8c2709377222a4dec29f85391dfa3be478383b10ff14dee2708109020e34346858c8f26f54df62ee924f1df14dee37a84e099b3381466c53798b5233629bbc10709c2041477481bd00fe32ac9628eed00c24ddc465851f0fda0f8c01486f50d123d843fc5377804606e406882e5019e14cc77d44e1804606e4270937581a20b9406793718a5e3bea3fcd3611ddd138678081051dd206f49628eed00c201fc655937126e6232c41184e10b3a041477481bd0056008c0dc85a91dfa1dbc434862b0bba177c77d8ef9175e156c83444e1820a3ba403f8cab037a4b14776806126e647ec058802b26ea3bf43fc868b1dfe4c54252917b1df2130c77d85df09c23bda9bac02b16b14dce08381050a5614a477e8ef920d64c529b8c6891e021fe60828ee9037a0f8c9628eed00c2041c655802926c23bbc10083b10ff20a9436a8ef91ec6041c082802b004606e428f852b0a4a13cc77e8efb0ab641ac54f47f980fe32ac07987f91442445489081910a5217749b2d0671df14d8615a8f1b055d4b161748109020e00a46868d0b04c6497634e86a30e3532ae92e92c51e020b8c65553419dfa3c1c77c52c58a7a497416d91b4a4bb0b6c77682ed1e021bcc77682ed0a7a3c025dac1690372046c779836f084e2ed40b251f3838a31341b78ef4a39b12ac3238523106e485a8d7d1af242d2eee0e181bf038a3b9c7748ef5239a05a45dd51cd8072191c2918e549e9306e499c81608d230174323852305ca06e46868d0b21c6215c8658849258a21b47a48169023613ec045844b0a6a41a42ee90790b3a12a48e681650d2200742c18a92a39b017432382e50372438c83c90cb0b3e4b14773816902c1209e34582ed049a1fc441b8827239945ee2638a9e9d5b199434486e3005a00a40dc8d0d1a160b948bd8ee702ce057c756849f0e7e12640b48e0d208a083c9168eef1dd63bb41448e8324ba4d828bdc68922f6095c776517ba2f600940dc91f30102020c7778ef905e214d4910525da20e1e6c8e851f385da149417281fb10f545ee01281c303823bf477a853b1bd9396629285291df6396477c42ef8a4a0bbc8714f4985ca150477c8f490a42152245ac2f722f513d61af903126810c2e010807a85cb036c1f541b987d6497418591f305ca3bb41af88b50fa2436c1728eed06be13d477f81b91ea640bc06c8eeb04fa3bc227ac2e51dda07240e381cb1dce3ba477a835f23e622d427a87d120a2001486d87a126ca1a249a0536f947a474a9b6c2ed1d3d4da670682b4a4bb072c77a4ec182363a0a69ec4bd24b90b968f291f319560b9430ec0d907d7088474142e585ca0c2e0e48ee685cb3bcc139861d1dea0b8474193690f461e3c0e68efd2196017417282671dd64db405591191d823c041f5830b05723fec777461da6da446417281b903aa074477386591d8205247808d3d08810fae0dc81c9038e072c45a8ee71dd2196477a83eb07ca052403f81910c3a438a9b6c79b26d247929b5c2e306214da69b48eff04e209ac778934d1dd54da665580d914d10b9684f82e4a6cb019c03680db096e3bec790d0131ded0b9677582e5195522d60e481c71dce1f9c77442e585ca3a0c01b835b01b23bcc1b88ee7116a3c8292ec52323c147ce0e4811a9d83072c76051e585ca3a0a760c2e51d8201fc790c1c71dd13b067418ef505de06e4779826d04ea099c0e68ef11dfe3bac77e80d9006e14ac3b78ec123c220cc25b84bd0dda3bdc77d8689202532ae77887f584da3bca3e0ccab23910efe48680cf1bce0b6c17f82f51dde3bb4778808104021f0412680d91e421fc41df8827097a1fd477d86d523e63be28e6c2ed0a3e14ec29785350dda3bf477d8ef9097a036c34f861b0a9d34f6350859d005a336629e84a8995700dc9ac4b8981da135a400c4cb1dfd088611082e584e63bca110c2211df6132469e4221a6d64da47768b891dfe2434073853d19563bbc17282010442033c26b81cd0396071c7738efd1dea3ba42cf835f239a4d92110d3691dda2e2477f82f71de203748f2820105ca3bdc7758cd9008a0ae43fe8801044134f6776936919563bbc1008b891dfe4dac073925d077601ec7758cd9004200c43ee86891ec21fa43f08ef304420a1469e5369a6d24dae92e804d01ce414a9b4cb891dfe3bb47808ef709664794989ceeb19b24c4a9b3c2871de54b9625584b70946110c77b4f3788764b92655c53d01ce022474082fd1dea033c26b82eb039a071c7738efd06be196465587d121b63dcc9ab47c1921a1a2c3e08f0090f30be4777808105e63bc41808f0100be0b6c06680c901ba14948fd9121104e440437486ed0daa1dbc77c8efd0c8617742f78ee90cb20ec40c8454d9e02149406e868905b603342ce849910f23b9c02f81c1181a3bb417c8eef1c1620cc37486ed0daa1dbc77c8efd0a9a419a606c1c100be0d7c60690e3014e45640098252981b003c0088f3690f3127443c454d893a4d8c2ce85a90c5e3b9c60686890bde3ba49b38ef101020b6c05f84fb0a9a409c77d536785b60bcc17a8eed1dea08041af93648a9b06ec02f80dd223a15342e8831ea6cb094c8748f02a6c73c0405f85250a5614a477d8efd1df21264833862f204d2cb62948b2c86f73b9c1bd8ef4a4b3) (ReplayFast.packedGroup 6 0x63e25580b11dce00ac0dc8d0d1a16138477a84dd015202d40e181bb1dfa3ba4110810b021a3a0c0c78eed029612a42fd8c8f1df603ec78084c7077e3bfa0a5c0b11dce03cc2ce811b029517ee655802b037212a434482510fe220dc2a786450c81063e05482ff031d13760588ee701e61372270c0b11dce03cc0e084dd828e10c61108ec0829f02c4773805f195603cc015843105ee0bcc17a82f11e023bb477a8eef038202040a790e305ca3bec26e84c71dfe1a2c75790db09921f44741811b19b5137625084a30b3a1a2475590e91d5d10c601181b92441063e01181b9019e02c477380f30056343468581c303763bf477482210bda042c741925d0952128c2ce84ab02361fec8e94095812a3bc40c783fb8fea3bb2184d1b51e01063e0588ee70382020402f8cab06be063c28f853b0a7a232c77e8f01235a3c120c7c0b11dce0d7c10080951de20704040805f195603cc01580230372053c3fb882121c60a941fd86e71e020bdc910409581623b9c0e0808100be32ac079802b012a3ba41848ef908623bb41af818f029e438c29085271df63bf40cc9010831f147c29d853d1c163bf40c78f0088630254774810d021602c477381c100be00a46868d0b24ba10c4066851f0a7614f41318e0b1dfa3c041ad818f831e3c12218cd0b1a1a0254774810b021a49741848ef9010200ac01484a9094617ec2ce84ab0a5210c4780835b08810c2604a8ee9021a042c040802b00523434685853506123bb492e84a9094617ec2ce84ab08620d6c2208f010a561f3477e443181623b9c0e08cab01e63aac3e587d120a228840c787a107f608847418431174a0a92218c6e71ae23c02184c535012a3ba40588ee70382020402f8cab01e600ac1af814f1042438c1fd87cd0fd63bf43f6862520a23aaa0a7d12f22b2053c4e78eae812b02c477381c101e60c240c885dd26ca03cc0588ee703820c240c88cab010217742fc84e11dda0d7c2188efd040200ac04a84a90b3a029c78184dd10a502563448b2d012a3c022fcc53b0a6a3bf42ef8ef889c3020465580b11dce070402f818709c2232c8288e0b106600ac01485f91e0217ec34490671df21b5437445fb81623b9c0e0805f1956438c865802b094612ac779827304ce3a0c64c8eea8bf30c0435083cc89c302c401580290a3e138422086a1067a30f425444e19e0214a49b2430981623b9c0e0808100be32ac01587d9222a432c89788cb0a3e0c2477684e106023c042928efb0bf2128c809900f098e3bdc7418ce71dfd17e61808f010a4a3bec28f80b100564d8c80484a11d0612ac08d91d289c3147c0588ee70056008c01481b9019e0f343508f010a4a03ea1e6c26309520d6c2ce8f0286131f648ac8201020f0d7c12540b1995603cc01581051dd201fc0588309079a3c0417b830305fa0c047788ef51dde3bb430e83b100c2041c9bc8efd19b23be4783852721ed041e1e68f010212041c6868d0b191d0f3605884e11de20bc41798eef1dda17e43f483cd0d123d821e6c0b109c23bc41798eed00c20c240828ee900fe32ac2fc937322420b9477d82f51dea0bc477783b1020e0f34066802b0952128c83584c71dfa3bfc3b7868b16d117e60828ee90162138477882f51dea0bc477783b105e63bb41008309019a32ac079802b1442440415281910daa4df2270c4e11dda0884741805d020a3ba405882ff1dea0be4777861d01e6096c9b98bc089c3187418480b1019a0414774807f0056138477e852b0bf23a0c2fd86890d16200425145fb8c3a3d2c9ab45f986120414774807f195602c40668109020e00ac6868d0b09ce179e255904d0a7f12fc77f44e7a4d247849b6868900723bfc5ab8ef689c31874655802b003a00a40dc84e10a4a14a49b98efb1df21a242d48a9f25be4c248bd84ab1dee3a0c77f8ce726261e6c3d191070f1e2094128830f0d620d6c15b866902ca3bcc1d0824489c318741f58309020a3ba403f8cab0162033401585a90952128434484ab24d10c2605880cd017e04147748109020e00ac01180b5037e06f477e8ef5158a08847808e830372343468583bf0b523bfc82584a8816304147748109020e00ac01181b91a1a342c9628eed0162033c2738f0106123be40778b891de213840df8efd0b5212a425084ab0bce412c77f44e1804606e405880cf01f6139c7808b891de2149406884e11dea4b1477681051dd201fc16583091df2139c78080b1258a3bb40828ee900fe041c655802b0d121a2c98a84a31dfe41ac2558b57098e132c77e8ef71df61a44741430989ce3c042948023037202c406780d109c23bd49628eed00c20414774807f020e32ac079830902b641ac20a8efd075e06fc87b8f068613139c780852909aa008c0dc80b1019e03442708ef5258a3bb40828ee9021232ac079802b09521a2418485f91df9139e05886f28613018403f81bf10ea232c1ad9115082a0ebc78340b1a58a3bb43fc853f1dde080428f84e11dea01840828ee900fe042409f8cab01e606e429d85350a7a3bf42fd8ef91e0206fc2ef8cf90daa1fcc8fd887b0f360c244eb90db01621a2c3f584e71dfe218c3628a651c32325a3fcc2e526e114fe2708ef50a7e3bcc1b78c4c8a7f14d40828ee900fe32ac28f92c51dda0184465911501e600a477c82b5075e3c1c29d8efc89cf147c015801d09ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bf429e8f010c3a0254131837b23ca0f3625e83cc86f7070c0e2837a879b017404182e30a3e44748f0843d0062110c823414b8fea12ec29d805d037234346858ef10a7e12a42d4895b1dce046c373879b219644642a183cd1dd2021c0a580ce8a870b9417f82f906023bd47778f0103820204177453f88863bdc01c844b1df2053625d894e829714fc04a81b91de23bcc0a581690a86046a0a5c095029618a4773414b8f3643ec2af8ef5223203046868d0b0382052c1ad837306d21dc40a6414b81a202fc0a5826326be03ea2afc0bf04ce3bac06881b906da098c5bb81fb11ba3bba29fd359006e0344035414585be187404a81b9219645648e984e102d2046c1ad815e80c718742a740079dee00e425d854100c6253c77c800709a6360a003c7a5106e1e6c88c84bb05be187429a8d83262a2d5c2ce8ef7239a3bf42d48ee70236137477a8007028a05248b48658828b02d40dd83091dd1001e01c879b220e1e7425d82df0c3a017417d83031dde3c0404087eb0a4a215c00381451efd137677381c12345109625a8ef70a5e2d5a1baceff04a63bc4779861d0a6610941ba8eef0f36137477683010d290dd61108e8301de14cc04a81b91a1a342c29f91d300d605a408d8031007200dc3c881611dee3bac1ba836b099a19f47b58aee8a7f12d477b869316ad137604a91071ec21fac344835b0f223b9c1af89011de910960dc92b8882b110c59e4253a6ce3bfa0a7c90d0c3a3bc41728efb0372018c47280039d06187477882f31dda0bdc780868b05e23bbc7b087ed104646b417a8ef500064ce405cc095037205840af859d0b520d6c77e876f1e0a21a405c83af0bba0432001cee70236187477882f31dda0bd477a835f05ee3c0434582f11dde3d84883879b0fda41441728efb015213d40a3859d000601b425584b720323bda0a5c05d16ee1bc47778eeb01020b9c01b9116821b42a477440b183724b8477787a30f1e1e6c41f805d121a033c924830105fe3bc47808ef50c3a14a467c936b07de2502056c0f11169029e04a80250036009c4868eff0d26131c785409581623b9c02f8cab1a1a342c053814b0d1202540568eed0d423c040868ee900fe06ec0a787f30f1e20cc1298ef50fea3bc49b583eb87da1bb2129c0b11dce017c04a8d0b1a1a052c0568eed021a3ba40dd8cab00fe053c890910104b61a8c34e80a706b603cc015801d004600a40dc8415075e47f4892925d0b0606442fc90670c864d020a7c14b015a3bb412d802303724dd2086c10b021a4972056c2211d06052c34480a706b602c4773802b1a1a342c1af80ad1dea3bcc05481c30376050477e8ee90a76109c085810d1b763bbc7b091070f36179c8e940ad8056008c00e80b11dce029c1af8ef51956052c344809504423a0c056835b03723bcc0a78ef1084a102c8fe88e51df60b947b18eef1b763ba4087807f0afe21ec93481fd09563bac8cd84a0829f32ac30e809502961a247b18eef01623b9c053835f1dea0d6c165814f00fe105c863414f8c3a0b2c18880111ebe200a056c2f505f63bc4777861d1ec502561f580b10236025405680b50a3e052c34480b11dce32ac079802b23a612ac250859d029241447038eed0d3214fa04ac0b501623b9c079879b223205242ce809526623bea04ac02b0a3e03cc05a80b11dce1e6c88c81490b3a128405381b90b3e3bf40a78ef1012a157c32040958f461e3c3cd9107015a147c0a580a7004606e406782531dda1a8417f92e11e023bd4777936b07ca0252129c14b0d12029c0588ee703720d7c7b0818f9dea379c777414f81623b9c01181b904a5052e0588ee701e600ac0a584a9094616740c78efb09923a0c08d814f016a02b40a48a3d0bf5053e015814b0946063c77d84c91d06130477b80390162046c25584a90b3a3b9c079814f1dfa070c0a490510f4201b20a7c18f1df6052c05380b11dce008c0dc814f1de2094e46980f11dea49241af8eec829f00ac0a584a3031e3bec2648e83098e3bfc0588ee7004606e430e814f03823bd407d8ac5077e3c020c7c02b0296128c0588ee71956008c1108e830236063c05a81c11dea37b41298ef0861300e4172894f0a963be427d8eb084a73a0c17284ab23a61e8c3d2878f106e4004187418f8056052c25480b104423a0c08d82e5094612ac2ce8ee701e64dbc0a4414f8056052c25184ab095216740588ee7195603cc0a7814916da414400092d4829f02c408d414b81623b9c65580f30a3e14ec29a852f1dfa3be477d81c301060b940a5843116d9052e0588ee70a76167c77e40a781623b9c65580f30296147c29d85350a5e3bf477c8efb0386020c172859f014d052e1f5814f1de21874015818f09461a2425080b11956046c0a590510f42381c776869914d23bfa0a7c2531df600ac0c784a30942008c0dc814f01e2239445a936284a700ac0c784a30d1212840588cab05ca088474184dd0296046c25d8ef10fa2414418490db0f423bb4034800504a51376015818f094202c40a59051023612ec3d086e6831f02c4255818f20a21e841108e8309ba3bb41848ef102361b9e30e91d28c4b4b9c77f45fb898e130408d8eff23763bda184c1b9029e0bcc72c830889bb0884741818f20a21e843e890db095632ac27084dd1de202b40a744dd895632ac26e806a89c34b6426ec0050495) (ReplayFast.packedGroup 6 0x14d477c80830322129434482e505963bd20c8c2211d060174001861d014e02c477682df0a6a3be40419121220214ec77e8e030ffe0c4420b80cd031e3bbc0dc859d04023bd42098d2b06b60ebc1e1824b1dd2004c2fc81908403000c0588eed05be18741108e8300ba029c29a8ef9010647ec420853b1dfa043477d853d1e021dbc315418f821a3bec053800301623bb416f82211d06187402e81b9010208047b18e0b21c61a248ce88332196053c77b84430312360c3ee84a31df23c0406686d5234e0a94375841707d2275c77a418984423a0c00180b11dda12ac0a2414f807212c4959410d814e000c0588eed05be0884741861d00ba06e4297810d06ea243406782fd1dde02040a790e31ec6432c3448ce71e41053e086852f03720dd448680cf06063bd417e8eef01623bb41bd81c5037a053c2558efd1dd21fac5129032821b14bc1108e83000602c4776861d037209840c7837b1bce3bbc086868920263bdc01c81891086432c8ac806702821faa0c4c2610a5e043434484a30872094c77c8f010372063c1bd8de71dde1b540538d0d1a16138c27d8a910c963bf40df8ee9034a4072086c2531df23c0429781b904c2063c1bd8de71dde1b540588eed0402029c00182df012a3d843f48a2124620a941d7856509f613942ee81890219063e1298ef9010614bc053800301623bb416f861d03720fbc7b182e5031d0fbe00180b11dda0b7c30e82531df2020c1108e83014e3c0429784e707de3bfc344842485cb029c00180b11dda0b7c1108e830c3a017404a81b910f621d4002835b06be445c1728ee687df09841298ef901063c0429780a7000602c477682df04423a0c30e805d03721a2c1df8ef506f6393c67c887507da1ffc9b5437b9dea07143dd8efc84c3094c77c80831e0214bc053800301623bb416f82211d0618740dc84ab098e05142738eff100621dc34583bf26d61bb41f78ef484a73c04053800301623bb416f82211d0618741298ef504c24c546c184ab098e3bfc26e8e9f0b52071477e42618162000c78082531dea14bc0538eed05be0884741861d0d120984255869b09ce401c83342618162000c78082531dea029c77682df04423a0c30e87b30b3a303477385a91dfa07141308eff097e3a7a130c2531dea1ecc05380030c3a02c477682df0b3a303477385a5089614bc1108e831a1a342c82682611c0e208c5b14261812a06e40b4815f06d63bca129c52f014e0884741800301623bb40dc8de7077e3bbc77f84c71b061a241298f611dee441c01c879b096a4b62053c00301623bb416f82211d0618740dc851f04c2137408d8ef51bce3bbc1bd8efb014e126c78090130a523bdc77c80391b06019c263879b1dfe441c3458f6086f70dec77e800301623bb416f861d04423a0c13084dd1dea14942908f011df2022c562449b8372029c78085291df244cc28f800301623bb416f861d04423a0c13084dd1dea379c777868926c63d843d991070f3617ea053c37b1dfa000c0588eed05be18741108e8304c2137477a80a715890dee00180b11dda0b7c30e82211d06098426e8ef50372148c29585271df63c0477c8303226509861108e83000602c4776809503723434685933902be05841ad85a50b523bf4291852b0a4e3bec7808ef906ea029c2259133097e0bf477787eb220e1e6c96c8ce700623bdc7549029202505061ad8095037205a40a091d6829f0704773835b225502c680d814f06f6000c24d8efb05f23bbc30e82211d063bfc25e84cd04b63bac6c180b0829f0dec1808f010006126c77d852505f23bbc04082ff1dea0b6c062861d04423a0c04a81b9095613347758205029e3bfc27c8efd02961a2424c826102ce3b9c0e0887889f30884741805d012a071469e88570062212429f414f84423a0c34c814f02963bf2266c03700d61e8c3c784cc89370dec17c8eef06023c04001861d04423a0c80d8eff213e3bac47084cd0daa200c77c90cb147e339c77b40b1840a000c1108e8306f60b6c06680c5012a3be40588ce71dee01641fdc443005d0dee1bd8efb037214bc0678027121a3bfc34c84c7175d0f3624d8ef286f7000c18381b920363bfc48680cf06f608847418eff0006187404a81b90d4214ec29a849f1e023bf477c825d04ae059c1fd83cc899b0b743fe449ba3e60fee0e18ee68007000c7784253899a4c82001c00304a5097e25d8628829f130c77b84ab04423a0c5dd869081731f943d1400387f6000c48681b90d1613e478040038abe3c0448682211d0606e412f8eed029e472c0678eef00060bd47b08ef50fda441c8d688230f3602e411084bf1d05097e2f3855f1e0224340dc825f24910b960b4815e84bf147c179890d012a06e4472853b09363bec77e82e50062411c12f8eac85cb088474182f3121a06e44728efb097a0b94314d2b30f4a20dc87245e787f6157c780890d044206e40a791cb019e3bbc00182f51ec23bd43f69107235a208c3cd82211d064b941108e830173474c0b480b90235053e176890d04423a0c0dc80cd029e239429d85351df63bf477c84bd0d3e209c0df81c504023ba477a8eef07861dfc0fe8eea829f08840a78e828abf24340dc84f88a874d74773453f805e110c2258ef71df210f62578f5486f73bc430e853d0a6a3c0477c837b040a0834775843f1ddd0dee29a8ef90a76)) (q (ReplayFast.packedGroup 6 0x26142d789928493092479281711d4509260b7816d1d290886110909b12f908862e290be841b1c2c38c838284030b8c43e41b98ef23cfc8bb8271086d06462b99348831f1d648c88410831311c499d414b8e1234da0a3c3df1a21050636d8a1282370d942cf908a821b03e44ee40fb88d6165a05ac7170e120e02058c23521f902be29181c510ad029e1818dd0812b14448d84031927e25541f683f31299004607a835f0cfd003e1eb9090800f10ec44b400397ea37d46004001800603b4778800105c23bd416e8eef05c63c0416f8eed23d63fea000c007000603441108e830002004407d85230a4a003c77e8f011dda137477985891de90046000835b00223bb405a80071dce000c06882211d06046c8574011800603ec007c2211d06148c2928efd1e021a840a540018162000401880111dda003c1bb800301f6001c77381c31dfa06ec77482211d063434685814b0bda4972007c0030002063c3cd90fb000e3b9c0dd8ee90062004477680a71de2034405f82211d0606e404a8eef001e4d6204ac1ed1b75003e0ff88dc800300c40088eed0002000c06882210f823a0a000c0071dce000c06880bf04423a0c04a81b91a1a342c040808300fe02bc000800f1dde3be4774806707861e6c85491190bd2051c2118aa6802300c4779842704423a0c0dc81891dd607f400180d1017e00c40c8879b220e092c1ad801121f6029c77888dd1dde09340038ee7021a36ec12481bb1dd100460c48eeb03fa06443cd910704963bcc018800301a20884741805d0282215c21380108323062477582211d0600dc003800301a2046c0334189800e0884741811b03110046040807f00223bbc7748f870495062600180d1014e3bc40c484170f02063a0c4c031021a06240c7879b0f4a441c41b8003000e3b9c07d81c31dfa06ec77480c10176088474180951a1a342c2f6819104020c2477b420180b2110c01781fb208a09342d3868913b5064600180fb044212ec741418f800603ec068822114863a0a0c4c0a71de2001c773800301a203041108e8300ba215c871911715521e6c8ac80050b3a474c12684ab23b104360038ee7000603441108e83010201fc0578eef1dd23e1c85740a781da000a018c003014e000c06882211d0601740038ee71dea070408690e322b244bc42b879b0182063c77b80311dda0d7c43a81070d12004c755859d13b500c60038ee71dea07041108e8300ba000c068810d10ae1e6c0c78ef7031200c401b8eeb040a000c05d809507f506260038ee71dea07041108e8300ba000c068810d10ae1e6c0c78ef7031203ea086cef5000e3b9c04a8081010600447778ef9021a3bac10392f11dee063c3cd9107020e427c776418f80060884741814f01f504360038ef5000603441108e83021a1374776410d80063bd408680fb04423a0c0408eef000e3b9c5bb816f0d120884741800f000e3b9c0e0800301a24744100879b0f4620fc3c786a11e020fac851410d9dea0434776818f03223bdc04a80811dde08340418ef900064bc4775800f06b6001c77381c101a20884741811b040106261108e8300060344060818900d508060a38a3d23a1064600180a7031e020c77c80811dde000c07d800301a2088474184b103221e8c3d2878f106e152c18784fb056e41ba0c8c221029e3a0a0c7c0071dce070400180d104423a0c02e88570f3606440c7814f1ded064607d8002831f001c77381c104423a0c00180d1018202ec04a8d0d1a163bcc1b48373028a3bac01b91e1031312f43124145840a3762086c0071dce3bd40e0800301a208847418f53016310c4003c00301da08847418003000e12ec07d4007800e16a477e82211d063bc40588eed000603440a2884d021a3bec0a6c52321c904360778002816302540dc80b105d2057a058c0070006034405f80bb04423a0c04a8d0d1a1605642d285ab0b52083c77e826308821274780802f0a5600c412f80fa814f03b477840638b7217145c24007812a3d22001c189000614ec1e68efc80070884741800702360884741800301623bb40c480071dce070477a80a7037206ec774808703863bf45628f01077e3bfc6f38eef05be187403187a30f1e1ff477982811dd5001e003810d1df6000c0588eed05be088474180950372059c0b0835b02d2018c3cd9107049609440028689262a276c77c814d1ded018e003810d1df6088474180030c3a053c8e98ef709564752003c10d1df60884741800301623bb430e81b9031e3bd46f38eef000e1a247b091070f362ed45214007831e3bd40c4810d1df6029c1108e83000602c4776861d0372018c77381bb03863ba477e8087158a046c78084bb077e474c77f8b57000d018e0868efb014e02c4776800304423a0c2d48efd0976191c0a2884d00c5063e0c481c1038a150a0c4c10d1df6029c00180b11dda0b7c1108e830c3a02540dc818f1dde062477b80390962053c8f0879b010600448838ef9049614d41ad8de71dea0d7c77987911dcd06260c78eef0112043477d80a7000602c477682df04423a0c30e805d0372110c0c490e301063be429a8de7019e3bd417e8f0103221a242a6869b09561eca0c8c0831df214d40588eed16ae242c3458efe8313063c7778089021a3bec00181b9031206442518de7019e128477a82fd0a9906460c49159014e000c0588eed0c3a) (q (ReplayFast.packedGroup 6 0x23e43cc487d873621d41ee8231063604dc14b887d00f50fae5348a9714d20fac58d4a6994d20f945408abc9c0f15cc6a24e03862a42ca6fac0bf060201ec1484dd9839205926e8c60d1aea16542bc8dbfa52a06da6ddceb50432362a6cdcbef0b722f826cac9690ba62fba6c5d179091d059e0c281db02cd2f661f08bd89b0f0a4c147804d01d201ea6b8d27d23ed2cb693b91f68f33183409d8b2d0b290d0e1a1844086430c843cc4383a4fa0e0a6b6c3330742369269ec36f26152fe610c910897b3028c16b4bcd88360a641838e7c960f3fa47f185df1f212746071832292d72f645e68bf890df25ac58341ff88d64b22047c03d057e07fc04789d110dd34de09b92529a5700a415492949a4703f40b04d11a4b205820a3c13b028e1c642ca4d0da5de1c2c6ea4d0b87aa3d6a67cd1070f364b62673c3e525122de2247c3e1091d336e09d83df0b2e1c641a9433f80ae0cfa516ca2d0dc2309259bcb2f0a8e2cda66cc6c308ee1d343b18d948d3f1cec34f4cc59fbe3f7436a8fb499571c7c3ac91e92249328e390923b0b1e1dfa64bc02b1662285c5b74c8fa1920b42641c08721c131363b087670ca5311e656913f189530f61f082d88bd717ac29b926a9867328c63e85af18a930661e983c48bc73fc42cc42618bc6495a110c2610441303e86482d4981b1d5c38d8c0b8b061604017410f8e2a043a5fac0ed08560c8a5f8c1cd0ca52f8e362907697a32f445bd4bd38baa16f44c84bd19802300c527907d165d2f3e7f98cad190616bc6314bc1935a24f44de4bbb9b363b221eec3dd1ccd2ed62d9923489e714e4279443d81ba10f25d2c1c106be40c40834b85811241725bec59f0ee12c5e3908b1696e3498c81b49eb8b9217144f54b698af616b242ac40d23fa21525b1c40d1f812d5e6c1873f0b592d3e078856892d716748ff8bf10b7625aa59ec62519952cc61c68dbe965b1c642bb8579224e051a583d1ff13262f8c2e88c7895671c3438b86a49553028c8b2407580ea0a3251fc187147d150e2a1841c954f05641ca8d6c9547238c89b9152953f110c9314a9d8ae635440928a8d8886164a534ca811661299600d9336922f0fa448b4a579d323172521c65d0d0928fe966841c8c6718cc7bc4a3d9d2e05bc793441188224a9248bc41d122e233a512c6d914ad28865b589e58db22cda4bec0c51d5225f24eec0590cfa237a4ebc07f0bbe149c83c49cf844a08cc017497d8e8644148244979818a10424b0c5731b3d043e0878662876b0f941da44f5838213d24adc5cd1815255665685c718c5253e1cb8e14929b2c1c62b494b8d8a434a4a0cb030dae2c3a49fc9ad12171b5c4db42e785d60b9c7cf488d85ba2232470ca8d1545237687a8c808267455c64a4125824a04cc017410785d6041a465c0d923a522d60e68b4e912f149497447eb80521faa43ec3db222521ee304928c831706f40c54879897a4b721bac60706e921de1d5821290eb0e845e9486981a64ca2429c033267d210e0bc931c907f14b46c348338a722d22413c16d25c51f9601387e4904717fc69148218ae64d0a400c6c516e11ff629e875720ce471404b47fb8c0a166a3fcc7431d751fde1ef92548feb0f5494847f3867a496a3f8c52521551fb639c910a8fd7007455947e58036447a3eec7571d1513be27792288fb30cec8cf47d188864a123e6c7b3203214623e0c94b05291e062608a908eff0154846477183764cd20c0c18117350ab61ea83e105591bc629693208ddb0bf468040d581aa425c04746eb8c0a1ddc32946e9827204a433146e78c0e156423985148b131de42c446bd902a0d8a355c9db09a51a8e23c85968d3f1b146c5469d8eee1d421b2c6c706c91a6e23986958d8e4362348c6c709b919fe6a58715269119662ac91508c87181c68d462b87561d522fdc5fb1b3d18a635e87c887b30f6418d916c8c4b33043728cc489db1804276846d0a35187629985688c27199415a44ef89de16f44bc44ef89de17042e68bce89df257c2d98960833b06742778bd112fa16fc61945fb988e194a2fcc65d231117b607681f88bcf0d0c22745a78eae3ca22d2c28d04c70bfc131458987ae0e7c1a8870d0ea1157e2b98d510b26153602b84430911150e84383628a7f00fc22f931f012113e61cc8e1489cf02d435244e587d20cba271d08317ae116460744dd88e61a1a266ce8502b62cca003c529000d126e02b915b0915110622784a0886300a401691411a6a122a212c05715dd0fee1a7876a87df1dec74743eb87ca0fcc5be43cd8a5a13c21e1c0f70da50efe12a9244877b040c8a743b1872a0964201924087170e540ac874304ba0ba47fe9241080a07d422341358742181409a85950e3215dc2bc8e3c86f7349c11f868485d31cfc12e909d2482056452687190e261c1438b85ad151e14ec0ec849d019e2a4c17a807105d20a321bbca871539000e00183770d5e1ab465943778d5632e21bac6fd0e0e3a221b9c3a121850da636e86d718310d9695e918b1a4e39ec86f415582aa0ce489c430987ba46f41ab430388fe0ef2174c05500960612172cfc31f660ec47c642cb87ba08c45b7426587ae0cc4979838b04ca10da130cfff04c217342e98c32854b022c29b89e484c33ffc63c8fff0b8e30ea12fcf711e8a05ac76742538c263212128cc87183e3272110c221134e) (ReplayFast.packedGroup 6 0x8ba4e4c6d9155908be4e49160828f183409d9287028e16542bc822e93cf2f244f386d913d92f2636d86e1179127264e486af184a16f42ea80b118f642144d6473f8cba1cfc2b9882112c211bc6554c259d3a1a9c4e48c5f0cba4a821b9c23906e52d2e3908e0696633c3c14849c9939202c456985c9118129fe22b8c24939329fc4e4916094ff1abc8b049c98b92314a3fec5d50b9225fa331c6630d491dee1f08d1e8e830bdc14a436d944a29da12cc29706da0a4211dc47d0ef608a66148cbe82a315fc5b34135845204d40a8823b0e821a9c0b48e35163508a60a88135045211f412c877b8d5a1ff2114c2290e83054409a877b04b21ab43a08bfe8ffb2d2c5ff474182a204d40c88b4a84b308ec12c85d517f908ee12c8151026a24343538741047611dc3fe89910b7226946cf86870aee22b62bc8d108ffb11dc03c8d4311fd08ee12c874104b24864114c7fd0d5a2f840a88135121a325c11d82291fe216e46cf8bee8ffb09640a88135197e1ff423e8c288ffb096409a8c97046a28c23a0c151026a1d043bdc60d11ad1d060a881350d4e1d044d986ad12d11d0694f8b3084b3054409a86a70cba32c412c929f237d1b9e36d89c884b3476c353874104ba14f48e287fd121a47c453f8c4682a305440b482590b82382a20cc6090ef505460a88259026a10644568c590d5a2f5c3738a56915b04d445686ad0b662f846408e910dcf4c543734b4b8db22f2a3bdc77b20e9106612c8ff282a3096409a890d23b6337c87f853d019e0bdc0a889910b66260a0a8c6a70e82097432e890d072a05441478b4b1a21096609a8259046a34d212cc13504b232c435384190d5a34fc2e68bd709ba295a69fc9b712d21b6426e89748833106462c4d3584b2341656985cd12fb26dc36d89308fdf25d436c89b68fbb1fbc62585d3130509660ac83950e8604d438f890d0d4e096411d82291a0a2a5c03c92b5077a16b424a8491039a3aa44be863f0fba228433d84d29a0b04d412c8235196228c435688c197fe1b6c4f74259872a1a9c6828079052609644604d0582b204d4353868114ea32c638f865d23b612743fe8cb11a09344611d8229005d341648686a721fa462c11d802e998f419c3734c478cba1d0438f86a5092e311a081c1032525325e3538686946332fc36d8a30992302fc0668566988f1d0487f91c51a224d42544ccc70db230c2210c421151131162e78c46986b15cc3194b9380f20e5414b4b8788ee4692031c063172616cc5c34b678e864aaa5a5c44320e12cc62b992631a7d2b3e23e8d9326912a4e236907095031a1c2368d3494eb197c5b84a7396624d5461a4a179a0a342a4d1c9a30b8a25fa4b9c46717e5244e36e89729183243424a914a914f404c5d04885a3422fb2395d2932632134a335c7210e361d742ca462f809216622b8c47909a601242cd4505a04a3112203c4070812033a092c60b0aee3fc4092847f0b3510163068c96876314142ca438b904212244b041558a5e110209ac745152604d40aa800307161aa43a283b10d522a5c20c438b82aa2a4c09a874500061aa43a2838b076331645788d9a87171aa42e28ca482ab04d454986af02aa0e2c12e849912d217343178bd682ab055409a8a930d5e12646ca839104ba243435383b1141249045598405093e337c0674155826a2a4c357890d02aa3654174c39505d1055624c8135922607c4549872b0d5231fc09a85c1136504d6549872b0d522edc63f87450006244c48688c118b204d453a857116ce285c6488cc30c3e055438586dd150115c63548c7f244e1d1450b8c910ae219ac45388851985285e6c88d9a91831cac54986a9115b16cc63f48858c3e3d1a395c72b03e2244a395c25d0e82244c39581eb1322173461c8d450dc62e649138c85110a2b3c1f188c10ee522166428b9914e62d2a395ce19142e1cac2e0893a8e572a4c357872b0fb317044b4472b8e5609743a0890d09262ed42e087d91a8a25644ce86e30ae222148e189be910b229c456882f0cd6254c6828ace8cd7424c1948a470cd6221270cc1eb1225366e36e906092272a4c3548913194a16e463f491395261abc4898d9a9c1730e42e689909a8b183412e8741121a1a9c3528c978e2a1ba42ca491392262c6e58d8c770b82269258dc5d30b722642489c1e9072a1a9c03c891304ba139c149874102a2243424989cf20452a5e3538159072a01e40fa81f303c62a5c12c837f149a2d9414a4a97921a12540674a9396362a5c3a28a93000607ac4d685cd18a62bc46154a9384ba2c6c54b862f18a60e2c2e689ac8c5f1a9c24e8743121a1c842b98e5110421ba454987fd0d490e2e3a181590c5e24341c5415580f20e5448686a702aa325c12c82551ff234bc23c84671fe204946ea4c97852a415c18383e308363cbc84c4b318b8216cc4bf44e78e820bd417b84e682a30cf40a84b1b98f62cc42e089ac8fb31c843ab857516361f645b7c13917e52b3e19c8acf259d2cc60f58a97952e3282567d27d0711285e3a0838f07be0cc44868b31192e0e345b7825d142e0e041c2849d159d2c6e39087570aea1f642cb847908e2119c3f5802e952f2a5c2e989ac952f17142dc8c53210a31ea2f1c1290bc51fce3f992669503205c831457d8afa3512534d08114ed17ee2b986050bf63942317c62f16d1050e0a18e2c8f33)))) (q (q (ReplayFast.packedGroup 6 0xc9c44888111a12482494e84830e7e2792341c72d04521d1c4488ff50d051e6662f90a700c608a439687471126424c44d882f1b7640d2092c8db162204949a4479791b611f49a491a90249178668890fc80c7018c124c1eb0281018e12480628aeb0dcc0a042498e5a05041148adf049244ea268c575157640b2124d28b10b61b5c49c8b8716fe2e9c5ca85e1173d05060a08249128e17042ea85cd0ba62b8c55b8ad515f22bc43028ac711ae1b745804249828226dc2e68141045209245c58c6107d70fb468b42498492050439682290ae618343cc859514ee04447ae42498ba617342ea85c102821cb4114874518ea30dc5ef8c970e8e224c8498799075a29dc840811102da482412484d11ee905060a08c8f02820fac3cb87f703221b644a147f7828230a23cbc141128a0fae0a08c8f0ba617540a083eb185206443cb860511ae27223cbc1910db22b021f5c5d502820fac3fb8af10dae46121f5c6d715c10506462814107d61cb411487970e8e22447fa89210db6248c49a914d0dca1264496492182820fac3a286db14351e5e3cb88c582820fac39682290b9a23143a388911fea248436d89369243173449049379246283c8a686e50932281a490c5c10db627fa462c5cd02820fac4f0414187d605044be479787d61b6c490414187d617042ea85d30f2e050430288c50322235c4f348c587d6170436d8a18828305040c889f68f2f1e64520448198b625a21f5c3eb0f321e5c4628983090217244b448c5927e1e5e1f587990baa17343cb848117ad1e5e1f585cd0f3242da1f5c3eb127608a43cb83eb0e5a1d1c4499093113620bc6dd8e928e7f3fc438c8a930552091c8aa8c1887d71e5c1f585cd14ba173439682290e8e226c4178893212636ec52b43eb8baa170439682290f2e1d1c4488ff51126424c3068a41126e1cfc46283eb1a2d231630688d511ae2914088908111891cfe30689370baa1f945228a4b1aa21cfc088908114a644a48a64a4b8baa17045f04a4588ee23546cf81390e2a4bd41168684926f174c2ea85c1126e292c53e8bdc926f235c6b2918d126d2906114860d1482175465391609483174c39687471126424c5208d51022242045354a418ba617048b8479792b21cb411485cd14ea290459d8a45163e2e44406874707e605b43cb4b3b8baa42ec5e48b7a94830c9c5204a758b9a2e343ac85d30baa2cec62182351bfe29d423b8b7a9677446c8b09225170121560cb81cb10a92ad68509275248527c6058823505a22ddc4f886c7051d1e56394879494fb4d2c84046838d06453453e4a4186562902248c49123791fde36b8ab4845f39a411744dd8d8e08e426e448184721b1c734833509021fda4abc9570dbe2482549cff105523c7a53ac2351407183434292792352197c5b749f185a20b645bb930e928b1b5c4a249eb894a1136226859290bf034c42f48f98d8e315a1aac6c706a90cd636383348d5b23e435646c38cba29d2273c2f309cd10c60128430828f23e40a341038b1e040a0a5c6c3029522d617a8bf48fd703bc45a473180561faa366c65f152503ee2bb80fa85af1d7c16c86cd05ad046e398811a87270b7c82f41b9872606e2008c06100210ffe95683fe8ff300ac3fc485f807e2cea369c1bf10bd10c600f8430878705c41e144e185be138208fc537023d18b60b886d287bb0f744f8437b9cd20dea093c127026d0f7692689eb0b9e280a1d0c3a107ba35b4118831b0c5a43240be828c99bf0b6466f82d69a5f2f642478cdf862a0ad2658c0570919261e2e485d5130d31ce3a286af0dbe2492158c2b1051d31163a28c4498b717242ea8982988f0e848de8cb09843472c1e248c9a2fa31ca3f7c60d119108a662d87ef0452308461589391fe6126462385c526b5308611487ef170e316c610869b19b72b4c2e291c6984308a45c38c2099634bf4014921099571d941684b818db22e0262dc1eb0fdd315e2ac8c5686ab08e419a83a106aa048c1b2493d99761aa466147ef98b61fbc1148b1b0932311c2e9893c8fdf1fbc1148ca718b708a43f7860d08ee47023f7c7ef18b61fbc2e6893e8fdf1f74114890d176a0d946558cc70fdd32ae0cc92068fdf295c2e687ee8d0742d453b43358e2e0cd419b8e7b0d050b3e1678dae994f18149118c2a992f058c98685791ba924f649e89ac991f2b5c2e6894898b742dc62e4bb5976a382a62bc4731a5d308652b85c51841311e65086a919492b8657085c1128930a657285c11291308661086d91951309662985b318f52f2623b86949707305436c8c8096733db40b78ec895b70b7c79d4aada086413c0ca92eb019d28c62698493091927b6647829093872094358498d8d522632282c9c30a091ab61cd86ac9363315c2e689b09347316c2e28ca68d5f2c944d146ad82760f7c66d835308f2119c8de423ba10a04bc684857902cd08de5c183e51671089e09b8237044e08ea343caff0b8a2b6a09bc3df177a0d6409b91bc84770f7c69b91bd06a508be3fb86810e2e1202114c22f0d4e27b41149161155a08d411d8686845308bc35686af196627b43538a31046a1a1c23e822893db08bc3538aad184a45844f6823517920c1c18d8bff16f6300c8968e9a97930f845e44c25845e1ab42e48c589793123c16c809d21e52ab64608a318d5a08bc51849ed826a2ae2117cc250162) (q (ReplayFast.packedGroup 6 0x369462f4147828e058c38988fc82c7058c377826500c610341d04163828e09940b18333243a0f420b1c265028e08f4118822702c60d4c09d84e31b4e051c11e83368463058c1a9813b09c6369c0a3823d0d8213ba0b1c14703d6058c0a3823d04ca0d64113c227018e031403186f304610d662718147047a18241ac84930fa213ba1acc4e3028e08f409d8337892613ba11ec7770479058e0a381eb09c61afc35d85a506b20a0c132806315420cdc0b1840d128626e22d2c6c10d7e138c09d84ee89c7051c8448265093a089c031891c89bb138c49c4373819a458a0a3c1470666369404d414784ca051c113887d0c1e1ab2118c90d011602242068915154233120a3c02d115208c40a386cd18bd051e454802d0462051c26e8c5e828f22a4016823106e616940a346778cee3192118c2311a5d0dce249849d1152183c431844310ea14520a3c6cb028e0dcc52d48a99152200461548a984ca018c95846ad9c621ab243ec8f52405218e045844b044d1dce5ae8bad07ca2bfa1bbc37716991cd6010802d011630348c146bd8e661dcc35e88a886ef0ddc1f98a871641116639a917521ad115e22c845718a91fbe9ad8c628e7f2d1454d83e907da2a12356c8bb116d115e22b845b184d116622c845b182108fe11f89308b1324f4665457580c628d2248c9750dba26b21d0caa1167a3f121aac6dd159103a607482d885a7032405e832284cb09941d0800f04ca0b4c1aa8c5e873f23c447b89050b5e23ea132c39f04ca1c8c83287130831106e377800b04fa09ec3cf43eb8d923cfa1ebc1ab0a350996132839f846208e462f439d92aa26f21cdc7dd13790d4651686dd0dbe27e219ac6df1971099600786ad0736397c3868e5b0442003c1cd8e5f05a60994039849084cb003c1cd8e5f25e60b4c19a83d704ca0a5c14686c116ee223a132c00f0736397c16983350636317a11fc6df135904de0ec85ac824f2c343a3400f8736003c1b9873e801f003c1eb8588801f07c41cf812707360e3c979800f0fde3cfc13e875b07ae0faa007c127073e1d0c1cd92fb0e46003c1c78a5b0ef209940d78422824f07c41cf839b024e1c4c1ce83d70fde25141a8875b04fa0faa093c39b024e106c11f8f231cd2110c09b441b85a6049c1cd83d7044e08c418d887d005a106a093c8bf0736317c09383d7073e07740f48923047242b44318575245e06bc0d0853b22e60eda20dc41b051a1a6436549458e7639b24a1cbbb1ed924e653f8c5282a300ac0a84937852e1a64146488da4c6128c44685ac92471e2c95d815e8fdf1fbc52d49218bbe3b7a46bc8d7097e12cc25c8ed68afb448c2be802e91af235c25a84ad1dc5235e76d84bb1fcd23164918a0d0b9624ca446c0cb21cd1ea6015848a8b1326043d4439f911a1de41cf87510e0e1f142c4827d07ae1c341a981af0e46108c21b488d83d207c41c948758ac21ecc29791f490df1834307848490ab26b42e08c7a8a8f151c4d24393872621ba1dac3b517fd151e2a38974872747fc1c9480d82de3d6220dc7791c4a106a3d4cdb306b11ae602b848a8d073e6478b82bf1f3d16964008c5e8aeb11b46bc40b98172088a163c2c713e513a62978b4e8837169421b43eb8f5210da1c9c3930ba216dc4c94393934e16fc63c425383fa0e4c502425184a609421dad12d18050dee2a38c2e84a331dc657861f04a1094e60f825304a10d5e077856686130c245ef8bd50b5e2fb2184c30921e216c463a4309a19e3122124c6c90ea908f639c83a31cdd08ae89f8c4517ad05063ab86031a3d04c66938ea91d1904b672881a1240d04962478bd905e24da2031c14103d604940318af9028204b457190850b8a2b52096c063024a16e457c4125849208ac0928131025a018c3a2869b09d108ae03189d28263049403186d702450496031813113a60504092812c8263018c4a0412d80c63a82091caf715a1018e12480630aea04c2031c12300c629dc11481310cd22ee45b5872d0e8e224c8498eb5113620bc40d8ce70259048e091809a8263048c62f412d8e5a1d1c44d882f1126206c0598327101a01041f28b79111a106a091c0630e5a050411483e102461d1c449889b2126206c417812d0262183c0518dbb036e29dc0c383b51b16345c115823d07c62dac0f581e70c1e0f8405181b723f2065c556852f156904c60a081eb00c632a40a081310b8a421452b412d822204b4534413180c62e0c2dc8ca8824705040f580630282048c8428b8b0b8a2ea2091c06302822e5c2dc81eb1751018e12483eb00c604c40c8812315a617148dc413198be048e09883e107d60504091885507d6018c09881910e5a08a43a3889b105e224c8498dbb0d061ae452e85c9149d04c61f58855028221d4114872d0e8e226c4178893212636ec85341239cd20c24098812306f611b46234309847e0d5c184871721a90c2611f8e6906ae0c2438b90ec90ab05040f5806307d642ec0c88b8d0b8a2eaa1f5cb8104521b641f58c308f3315b48a447978dae3092031c06302820dcc0a080630e7f21d462f46918fea2154017406382821e6403186910f2e29742d98a628d232894031c229016608643cc814100c607ac33f87450d224312031c0630f3205040f5873e8fef30e42de8bd68e7f3a741148ff30e5a1d1c449881b0166086444d882f07c2327c84990810222) (ReplayFast.packedGroup 6 0x424216827704e209ac1a883e103560b621a8c19d07c218346b88d750c720d441288f32885b0e4c44a827104d6123a1f5c7650ec606dc0e3931684ab09540ce43518c7215841c689a11fa509561a882550c1611fa158d27b056104260f888fb07d6042411043fd935e24ca084c1090c1a31b208bc70b0bfd042647d83eb0442042421692da821323ec1f58391022e042456c837f1d661654110410991f60fac11088fb0722045c084820d04aa0ff2084c3eb04420e4408b81c902c20424759859491f707c447d48fd8052007412248fba11e0e4a456c1351fed18be03d8f950c5d22a63628894914f07c41104823a53600bc1208a8090231de43e746018eae18046d147f3838e17b21e7c743079d1f36304812f1a991d3e39e87770e9d1e6698a88228d3b1cf434e472d83fe19fc45693488d471f3c6d6860d1aa21d6c4824695888634421c1c33907060f1a208c11918a50ede53680c7018a030c045808709f21d6c3b18765076e35ec20843fd87620f6a1e7c33d255106e619c83fd079e06e216ac1a305a9198633083da867f183409c833f0b2d1a1e18d8dcc8cc304e435146318e7a1c742ffc7150e321fca2f1c6c9260111fe0ff8bf308fe04e42cd457f8f661f3428d447b8dee2caa1bdccad06f6300223cc055048904ae95a812102562cca1dfc33b077d11ae154921485d309740ac9241149a3ff4319897905d1009e00d802709164aba02dc09d046601cc23c813900b50f6e4b992f4813f183c04f90ee8773089411985e3139d08c603181dd828e044e11481f1099a183c0ee847b112608c4238846b08fe38a436b881b099a183c0ee87211466028c1ed8a770afe06dc0c38113085e39f42478299040e0ee4017819716d515fe08880a314ee2fe47a8423183ba133457e8a3283bb13340f8823107b6183c0f4920f03ba028c18d91091cfa08641198225053211ec44986d714ee3d4408881b7030e15fc0cb92eb156a156c593447b919e1d1c396847a8aff206c36b8a771ea20ee44a88b3e89a3456c9499164846307c411844cd8cd230aa240c6df13b111ee57f86870b9e16e455e8af115d111a63ce806c82373fd4408811a88b34ad422c44478bfe13420ffc57703fd052e0a58cd887a31d5c8338aae83ef063c0658759081a097448081f704de444427b43cba3f2452a1d9c2f71be90e6e0a389ba86cb06fc4eb401180820042165c499114d085e45489be842b195c3cc4193832602c474e414187c205020f2c8fb13f9064e10a82cb042e3a741f0819308ee4a7450141939d3a085c34a83b31d3a0f8410b82cb042a0e6c3a2846908f6198475486c706ca1a0494d87310e2a1c3c66f81e504420f44266877d032641ac0da877a87673a7410b86951d3a0e6c1e582cb042e0d940148731076610247f983d18e86056c2bf844683cb04840d181e4842f0b2c10a839b0e8a1df41e882171d3a0f84621814124e6025c8c89198842f085c04d43d184560b2e24082cb0736120431882151d3a0f8410b866114061f6423784830ae630d46c18b6707a11986012808519bd085e19c87e51406120c2378bf30cc20aa410b43d188de0f440984631970e421409787b509491206304839b028e120474e83e103d6483c47e8bb50d2a11ec363868125361c5426686330c62131470189ec91fb051c74e81eb09020e6c5da860907c2483c34a871f0c12346c23d8365005215fc32684cc890307ac2404885a2be2212201c6770b920ed210ac4030596100c1cd86c707223a7418d869507b2356494d8215076623f248eca570b662e0a482c1291239100e4828402924715cc2378b67123b120c2378130922b27dc2e789e6920b0c6c74e48fda1921a0494d926f0169100e1cd83db1d3a0b4416c839103d23c3c0d1828d185a432210ac40307fa085247dc6e1147523d61f0831b03d227c21cdc39b1d422c3a1d9c47b08d21fd21cdc2291d3a018c1cd83d905321cb43a38893103628841d98a88842b085415a86c7228246a21cdc8f51d3a018c3ac839b188637fc501846f09062fcc15483d887371d1452b85cd03d20e6a47bc31b001523d60f880628fb32f4c3ec8be091e3296459448bf8eda07ac3be44818902316c2e68bd69177261c5ed85cd12d917f62fe85f4916f117450a48a98b82321243ec449059d21d62ad851c847b08f411885c518a5218e01280270ccd200630581891c523fc23fbccf30b49174e2e99180859f4114638405180a20b3a3e8cc231822171c4bb410f8e2e043a3dac605250d174e3da85d30b72249a3dac92b0b82284a1e6c55907991dce3078aa88d5b014c66f45a5a3c640e22baca550a350f7e13483df00f5151e29d86aa89c702ec03d44578c663fe2165c477219908e622b896a828f08e41658146877b00bc1de80fd0b590e362a389688473317c11c8147071a0e8a1efca8f07010f460c7809687470cc45de407580ea033a1acc7f70b6617245f0423184621b7c2e28a0a84cb1dcc5458a2a845f32245ce414784ca0d6411c81470746018c2ba822f050e123c95843a1926a1734507435984ca018c0a383a321f107461e28413078a074482c4353976a48ca19bc0f1183635f4191433387da32f20a3c3df028d08f665082318dbe28a2113ce651ba9058e0b183f307da2c720b1ca8307d22a620a3c1470f6a08e41998226828f058c4008147044f))) (q (ReplayFast.packedGroup 6 0x12ec78840959d520e1a005c70f0eae1d7c058823521a61bbc342800b012e025416c828902830a1c27b400b8e261c1c3ac88f70016063c20681f7050e1dd2080c10103b6079c0a08a61033208d41f0860f014606dc4758bd9091e472c2758d2b19be065c55a41998202079c051814111d64284236860f1c0204841168bd903b6123c29a91ca828305040cc810103d6183c6c080a307c24a6c4118121036e065c11a8cde833304040f5860f1b0205040ed819917b2123c17888e48333028c30783e10cfa08b45e18772828311b432f90dc8203028c30783e10e3e04040a38141005a00ac010846d09da2ad47a6901d08a21d641954141828e040405183e10e3e05042aa901d220649b20a0c235028200a4051810114c2183c70090a108fa19641f090d105ae337c05892c323fa065c23f815109dd050605188eb020229843078e01028213ac850847d07c208b482384d117b234ac0db414183de077c1f0871f19de169c3268af5045a2dd2080d0d12472066430780a307c21c7c08081470efa3c248018141200a4a0c9288209268a00ac195cf131b7d0406868923903321b1436681008333490c077832a8203183c6c0819921a248e492792510201066636288228203434491c80a30c1e0f8438f81990b062bd40db92370fd60734080873b214217b438d867b091d0cae9218f4d08e615a2194c339154d02661f0809921710c9619281110536202c849879310562f3455843258c1e028c1f08a3f036d0a8630c82a085530fa405192611056424c40d829b228a4b2a04fc55b013e2ad2147c55b24850986550823111c1090e2f792f684831b9c53b41dd8e8a04d40ee83ac810302045914113962a044c581422b8bba18e203ac32100e9046e07b85df0da5003e007811b04523002007cc0322c209045bd800f149e046c60088cf1126424c38f822b0432291c5978759083209045bd800f149e046c60088cf1126424c1158219148e2cbc11a809a845709045bd800f149e046c600819304562cbc8a18111178a2f5c2e681e912d108ae08d8c0104822dec4678899108e1c9c11586550cba2ff41da868e84571c7c08d8c010326183c1f78d4b0455090608d8c01119e224c84988e70486458414783e307da0fa455c8b2f06720f5468583c5259e065c0ca82410326230415382a90412478c55a424187d22cbc1f183ed15720ce4967819707aa0f143ac871f023630044738219040e23040a38241045a293c6938261069a2f8408885b30f6a2f5a147d161023630047fb8bff023630043718417225a476c03142438236105c3be8bef1802233c44d882f1126424c8b08147149e0a3c1948349148e1be41928b2f07aa285c1218be88653105c08d8c01119e226c4178219032646dc5978bd1154a0a6415c8bd913dd0a3e20b811b00c63002113c73703732054416841c827f1afc931411ba2c222a40dc896902361a7c5f0411b827e2cbc1948b7b18062ae41f9832b023620a4930413f957204fc113828f0e724772147c30706522dec0a38a4f027e0a3c19786c520550cbe3088c030ec61ddc5f786170c2a2f845f4857b1b0617ca147cc0307da0c9c09f83631146091c10c86c5051d0ca60dc89690d8a0ea2113cab90e3a089c3bc832913de1b847848bca865308d455c8227027e4c6c1da86ef06363ee2113c147149e300c3998b7b07da2a54798821926360ed20dcc7151806089c597832917de1f5c0dc8b7b07060f8c20e88291fea0cbc5f088770cba2ff41da8df887070ca45f78227165e05a43eb813f11ce200439e8be30eca1a8c1c147d786522fbc1138b2f0eb204fc6018ab90fae204c1f68b7b0ef24b6a409c3271806050c5f088110f9e15cc5bd87630b2a044451347d79572300c1948bef027e2f5c08c85af17c21cec2728b7b0d8a39b21b1c73306c648f484544e5864e0fb45134329827e1b143aa4227827e300c19484e50eee486c8448ab917c20fcc39b881321263cb48408bd70222089a272c13f17de20042728b7b0ef20ca460187d70f9e2ae45f083f302851396601832907d2289c08c8bd70c1a139209fc397027d21de8cb88018b8e2f5a09fcc03157204fc1d383b523da2dea3f6c5730e7636b48d587db88de223209fc7390d6e2ae43a68739028e293c60187790eee4c6c5bd8bef0432228c97686110c2e185409f8be116d22fa23ebd21b17de18348b08c0317c61de45bd84e5938213940888d5117c1139696984e48e2b051c52744418d52245a0a2c7d71cf9031e43b86bf018e15dc2bc85730e321c54388870b0e424bbc91c860d0e9a0e4c3b28dd1036e06540fc85ed017e1bcc04d87ed028a0b62063c5730e321c443858721018e1f6c0a584408fb71c2c49a80c30176006c01281f9253a46943b287db1002299249ac6bf25dd138e00d84e2845b0904116802e82171c6c822810b25e124ae16f8f72924f11243bf46ad80b21ab2482cecd1da2177c75b4901840e051c12248fb8f664cf490c851486870d0c25047f38a4213f443647a982e22ca237bc53b24c641548e740a581ba2f9c51b82b709f6029237ad2390dee443c37a4631947a05c40b68ea48bff1fcc0db447fa51e3c6a216c01d0f510e4e2cb859b0e161d8c3a64351a47244f2185c4a7094a0304185425584aa084c1c9425587260954318819d0e7a1d443b192190b25095612a8393112a) (q (ReplayFast.packedGroup 6 0x3cf402f8169101a07240d781f91bb63774211408f814a3b0c40681711e7a3acc0e4800d1f5205a402f808f0c9e15642ab82cb2396040c6f688b5028e0f849074103801a3ea43258fab0c8a0294761880d02e23cf4759859d0f16021478b80d300ba3e8c56c82e7017702ec2fe90691ef60d947d3408f814a3b0c40681711e7a3acc3c580fd0392021478b80d3001a3ea40b4805f19a606847d1925f1ef614bc8e583571f3e2bc4047876b1f3102960068fa9014a05a402f81df02063cf40b68f590212138c03d801d0042057c807852f1a26067c2739212833f00347d4816907ee3e9405281031e7a1fec084805f07763e640b68f5903be01ec00e8161211214bc2c58651010a3c5c6ed8ddd0512067c7d09003058223144f44109801a13247d44103801a3ea40b48102814b00347d48169014a3cf4081c4c9173502960068fa902d20fdc7d2805f022205b42c58f590392482405287630c1e180c0d38f7b02063e9c64891328207021478b81690a0630244ad85df0fa23eac81e8750814b00347d4816907ee04440b68f592412017c0e48f35108602140db9277211e132452d408583563cf4042810280a301441494085801a3ea40b483e680ff08a4359400d801a05a46ed8ddd02123c3c26284cb1f4a3eb40d58f3d02da162c7ac81c9034606cc90481b11ef603dc03f88430eaa02140b28117026a30ec44e8fab0bfa310430f8c66810b1d543228f7b1f5a167424c85a91b3a3eac29186d30bbe3e9c8348cc70fdd01fe006805f02d2042478784cb03563cf40b68f5903463dec03f84c5241207247d2858b095602140f887c5044212542d484d706423eac16d8fa10a4606fc32388f301490426006810303563cf200bcded052900360068f59002e3e94406816d1d863cf4053c4c51b65003605380171f4a00347598f3d020605a40e48161004600a46ed8ddd02ca045c93e8eb300be3e5413d88950212210c3048dd5036e0f841568683143500360e480171f4a05a402f800d02be439c00e8f3d02e2414c761400d814e05a41528fad121a04d40068ded19a642247d6849509723002006c2a51f5a243400b8fa5001a3cf42218095009a040a157c2f70a72135a152c0171f4a003479e816900be3e54081c1711d85003605380171f4a3c5c0b4805f1bb637741528f950886040c043808901163dec7cf8fa71d8600cc00684151f5d0a9600b8fa5014e05a46ed8ddd1f5a2434221810380ae0f3c3a181c9005e025417a842b028e06840818e0d1615029e00b8fa5014e017c0b48f95098a484a111c7dd0739034606b89e30121029e00b8fa5014e051c78b80d702d2376c6ee8ec3051a0a5401992b300b219f43ce90bd101a05c479e8eb30f16040c3a192d70735029e0b4805f0956484c7ca801b89763b0a00bcf1701ae05a402f8507002e12ac25884af1d863eb4141807b05123e640108fa10582238c80b87af1f5e1e3c171830e802f3c5c283803f08aa150400b80a701a2088c0458fa70a2e10ec22f81470b0e008c00d8169118604f408c8f3c84473b0c28380d706c6053c3d288370a95034600b8ec31e2e20d406840a7802e3b0c7d08f17059a141c3d5884d10c2238c44b82b705763e641958fae81270bf415740179e2e005c010804b00923e6479e80931f5a19cc283803f014e20e42c58464814f1eac55540938a0e132c1448fa111c61ec441b8897202e3eba00bc16900be01ec2658f170a0e00fc06b8fad014e09ec7cc8673002e3ebc452884d1072216423285cd0d69005e7d6890d02d2017c03d80a71e2e09ec7cc82a50ce6051c283803f0a82376c6ee92b701261f8c41c84611e6e119421c80171f4e161c11181191c0a3cf4649872a8127141c01f80d70f560b1404943638a4a148c7d792b71f550a967d686730a0e00fc55587ab0fc620e40d0846108ca3cf400b81190445029e7d68f170a0e115406b8fa1014e3dec15283630a950a962a085210a463e9c7d5844b0486183c28e40a7921a141c06b805f06c610f444b854b1f4e3ebc28f8523014e3eac7d182a505fa062c7cf4363909642f455540e38a0e14fa06fc147027903463d28852817705c40d08f3c80bf0ed406880bb0182017c05f8cfd1f42039c761838301be0e1c70e40df80be039c76180bd02d220340b88f3d0b52348a068c0ef0a123ea202fc0ef1f523eac32380ef1f523eac291805f01a23e9c22583631e2e037c0718ec31f420b8c1d48faf109a13cc865851107c90d8e7d5836301de3ea429183ef07060ea442682cda196214a068c0ef1f52148c068884d21960b341f7c0ed1f410b361c182e105c60b747d182cd1e2e214c1b142cd9f3e03bc7d480df1d860fbc7d688791f320b3483643ef9f5e03bc7d4841507cb053c7d240d1870603bc7d480d10a92140478b80e3242e3e8202fc05f076b038478b43a9870603bc90b8fa880bf03bc7d48fab0a460e0c068807d07523d6402f81c310ae47ec42488410a9213ec2808fa720d217742cf8626875303bc7d48fab0a460e0c06880c1017e02ec0738b891d863e8401991af00d50e1e15b82c105763e646808f9e870703bc7d484bb06c7039c761434992023e7a197ce1d11c60adc15d8f9906571bb47cf43259ad2359c3b64299836e0a648ae420987ca0c920fbcc0b249600ba0f7c2350325076e352853d169106660b488f0831f) (ReplayFast.packedGroup 6 0x192c8058fab1f4e0d942ef82db116214bc68940a7801a06ec053864b1f562df43e59101266617742ef900b1f4d029e07c81bb1d86034c02e807d0c8a00347d480a71f5a037c88c80bb029214842ce8fa709861eca06fcfa91d8600343cd84bb10d102ee0dd800d223202ac42b87e710620b6c1f8835b075e102c7d140a7837600cc069800d097a06bc43484fb0a021e6c3d28fa7015620dc99985dd0c92147c2a740a5811e029c7d2408f811e035c0698fa9228e3b0a047c455010a18246ed8ddd011e3d640d080a51d860ac40ba8961192e045c2c940a5807e021400684b5035e217c27d8fa71d66481c834408f811e16742cf8fab034214ec01f8f7b037603e405284fb017502967bd80f9037614ec01f80a5017702443d380ab031a17741fc40a58a0645cc7d3408f807e003404787ad012213ec2818fa720d217740d08f7b03760432047c00d20a20a92042c00d011e12ac04280a51f4a037c0cf84fb0a1a3c5c01f80bb035f21a40698b34833f02140cf80de82e701e411040df810a023c2648fa71d8602947d2800d10be0422052c0850982023a042c08505263e9402b80a501fa05cc06f40a585263e9404780a5121a0b2a052cf59011e3ea41498fa5014a06bc255800d0a4a15141b18faf1f42131476188cb0f3a42f41978108814b02947d582931f4a3ea40478085001a376c6ee82011eb206bc2908fa70986131404583630529080602b80fd02e61e2c759813d11661d0c19883a30b46249a0d7c0a51f5606bc2ce853b246d06be0528fab039a0a4c7d28fa9011e003402f84c3098a14ec7d68ec3121a036c06782db0401029602f8085014a3d6407e82931f4a015c6ed8ddd035e05cc3c581c9027a0cc4444842303f102967d4808f059a3b0c05282c4859b0a4c7d284c5011d0b16255800d05890b2e2618fac814b003488c8b7d01490b1606d879b23a50a4e05282c51f563ea41498f590b3e148c323800d037e2df43e988410c4e17742ef90671f4d0a4e04282b105250b167d4808f010a003402f81cd058a3d64165817d03f236a40d581a1114e3c5c7bd859d155633ac3b842cb9f520a4e1498ec2858b16a475942b181fa01240ba80de852700340d58b471e2d062e33a8f98811f023c6d98fa51d86048625a800e811f021402b8443090e23443078d81010a015c4688443090e0404006805f1bb63774047812125823b0c0c589dd0cf63eb491d90550a5e14d429e8fa901360ac425e818f9ce2259a0c5c05f02424b04042805711a2062c33c82928317015c46884431bb6377491d86810d2e10542528faf0e76100c59e408f810a015c4688443090e00bc6d98695086210547d78f9903f6110c27d86691d8600dc04785e10dee13a46c18fab1f523fb4323818e811f3b0c7cc84fb001a3e849a68f930f4a3c5c41b8513123e3ea2042c00d010a3ea404782cb03160b12156c59d0b3e128429d8faa8317062c22180851f520b34761808f055a3d64165800d0c8e3eac29d84a10b3a06847bd877120a21e84434810883170b3476180851f52023c1568f590596161c0068fa5236649fc3cd9119031609ec2ce82a48317003493f87a5106e1e8440f85d70fe616740c542cd811e36ca165c05f095a12e425d8fa51f5a3b0c2c78591025e18ba156c08f010a3ea402f82ad095a12e425d8fa51f5a3b0c2c7859102ea18ba156c0851f52023c1568fab0c8e0034162c12f12c90ab655f91b303ad0a963b880a484030c7c052c1a11ef5023e0428fa9011e02941008fa5236600342658ec324fe1e9441b827b0fe63e9c98a90690d2613ec7d7852510d909ee32386391f550806261808e814b029404741b58ee23d62052c4c31b59023e09780851f5200340da820108ee09ec262808f014a125c1528647246e3eaa152cb1b134d02967d6800d0d56151c05280cb1f56348c2cf8f58811f1f2404785470f3109ee04281b5040211dc24c93011f5a00345e042019f5200347d291b320d23e9c27e89710c8e3eac0e6853b1b5a18ea0dacfad121a0214006860b102e2bc42388acf0ae21c2c7f88fa509a61d4c0a390a10ba606d47cc827b040e3e847cf82bb021106d633988c907f9069e4d686a91379062e3d98fa6810b02142b0812f0316069c7d381b52366023a0dac4ab1f4a10ec2c3800d174206d478b803f0a06117c41a87a510d202ea0d3c085033f017c0cf408f801a18e4047419f8a5a159a0c5c08500be1e02084c1ab1e2d040e18f8f58810b04bc04240bb89923b0a052c98f131a264a042c08515e200346c884d9011f26847d540858c160034042850b1f4e1eec2c785f31f5606847bd85df132e258c2e785b7133e26244088350810b44f429683d6801b00347d48085011e14bc89e408f9bba00347d480a51d8605c479e81ad1bb64072042c0a51d8605c479e81a1011e3e840528ec3101a07240068fa90206155c02f80bb1bce3e7c16e864b1f5619140b88f3d1d6616743c580851e2e034c02e81691bb637747bd920706ca3e9c3fc83cc817700347d481030c963eac2ac8645011e3e840528ec3101a05c479e8eb30b3a1e2c0428f1701a601747d18ad905c202ea081c05f02d200347d480851e2e0294761880d039205c479e808f1f423acc3c580fd03f2068420b8f7b02063e8c92f818b0a5e3e7c1ab92b915e23ebc3b582011f31040e0528ec302e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a43d2883700763d6455f854f0c8e3eaa01dc00d00863b0c7d684bd010a3cf401a80db00d21e6c88c90cb0a82243402f92710ee2070c7bd8fab0a7600ec641404380a23ea40218fad097201f2040d08501bd010e02184c50886017c026807b02f23d6415680851e7a03d40048fa700a23ea42908083001a105414182891f5e3e647d082e301ba2db421f81c303823e7c7d58fa30a763a0203ec109008701447d480091f4e021479e800d1f4a010c21d84ad09fa162c22f8f0d1076177440f807d09963eb411485db0bb219142ce827a80fb021479e8fa5008600247d3843b00a23ea427e858b095a117c41d84df001a01f44af81791eb203d44fa407d9f4a00247d380511f5212b40428f3d0086162c78685dd09fa35ac99d87fb04f62f1a028c4c90a5e02146ed8ddd00a24cac809804d07ee05e403e88d10d861aec7d6918b121a15f43dd922e80fb3d3c728888a80a30024264852f00be376c6ee805103d62a44307851b03622202028c08524123cf47d2858b099200247d3800d00be01ec78783bb12be008478b8baf0a06084c521896f12fe3d3436f88c4808f03dc7bd403b81923ea476180db00ba017c00b8fa303820a541b191cb26a63e7a004c08500123c5c01d804700a23e9428884c502090146225853501023dec0468fab037e021479e80f700123c5c00684550b1627d490487bf0f8e4464055883d104e06347ac85dd09e214347d484ad0c8e175c2ce861f014e313a01dc08d1f56002478b84d5007601f40288fa8811b021479e80091e2e02342888fa50b16010c2868fa9095a13ec0408f7b01ee00344fa87c709be20d43d0846524fe3b0c04782830cde3eb2047c08500123c5c04685111f4a3cf40408f7b01ee13ec2868fa9001a27d402184ad0b161f1c41a818b08c902369888fa50bd614dc0428f3d01023dec07b80091e2e00346ed8ddd13ea1efc05581b323061cc497c85dd031a02a40dd81bd0c5a3d647d18ec306fa1b42040c00903463c5a03ecec301b600ea004c4d5011a02047d58ec300fa3dec004864b201901f622580d3010a3cf41e1808f00fa3e92046c0090992023483340a58f763eaa046cddd1bb6017c29a87b30ad221ec80e40819d86034c01d40518a1a21cc26384c91d8603640288fa080773e9c0428f3d1d8600d4006803b1f5212ec323852300d21e9441b920b0a91019e7618fa90976021479e800d006a01a43d28837029900ee761805f0a5a00ec2b380851e7a00d400684fb0a1a142c78b8fa5096a06ba01dcec322e61564285801b82423e9200ac2c105c60352004c0a500120a540048fa1014a3b0c00a806700b2003433e801b10ce0adc15d83488013029476180671f52002425e827d1f590026052808d056e3b0c00a806700b2021479e80e301ee3dec04380f51eb200240798fa901ae00ec006805f035e21a427d850121963e9c22292750486081c7d58f9f0a460abc45a8faf1f46071404040a580ce021479e80e301ea3d6407b8f7b01e63ea41418fad001a029407cc4b9001d02960e7807924fa057c98081351379019e0528067010a3cf407180f51eb2005426281791b0d029603380851e7a038c07a8f59002a017c0bc8f9480cf019c046cec3001a37aa033c0a51d86021479e80e301ea3d6407b8f7b039e3ea406b803b011a003402f86832396019c3ce90bd13aa14d47d340e3802a3ea40428f3d00760034071807d021a03e4761410d802a038c03e8109898a003a082c4451f0241a2071cfa901ae021479e803b001a3e9c28080910f561f0c08e8015001a021479e803b1f523e9c28080e31d8601342c3808d08861314475848681c712ec0d740159f523e942568fa91f4a00340428f3d15561eac3e180d70b1627d400a80e2811f022c0428f3d0076003443481af09f641a412185dd011e3dea07cc509035d02967618f99001a487c7d0407d8956111404287b31b0601f471d81091aa23b0c02680f909163ea435d84b91f5901f625587b30b3a360c222808b010a3cf4006805f1f5601f47bd810d022e13ec285850f0a2201347d48f1700f600ec06b8d510122122c3d585e1225e054c0da407d895611143d9805f00fa41a42f480a50de23ea2052c5410956021400d8d51009a121a03ec4ab0f6616746c18535088a022c042850b0a1e14447d48f1701ae148c03e8f59003604146a8804d014901f603e80851e7a003402f80f503862db416d8c82822f3b0c08484ab021a142c00d410d9b0611143d9805f20d2481c8168781090e12147d480592636064c1bd410989561ecc02f84bb1f52402c28585ef240e158a047c0851e7a03dc3cd879d015642f40c6805f037e06f47d58fa30a6e3a046f6808e81f3111402684cf1f05037e27d8501090e014c78b40bb888602ec250851f1f523b0c0428f3d006a19140068e5481773ea476180db010a3cf401a8645001a017c25584c300d23eb43cd87a5121a446441b80bb0a9e147c29280cf0e823eba05dc0851e7a07347d5882703923d62053c1c9095a021479e858b001a07ac0b0816512be03cc34e89f5130a137c09a87a11f5a49fc2658ec2810b021408440a58bc22342047cf9f10fe3e82042c0a51d8600cc0478fa5010a00340d081df03e23dec0538f591d66167490380bb1f52110c00d81af09f6140480f8fa68037006c7d440bb83d6034c02e8645001a) (q (ReplayFast.packedGroup 6 0x4b1c17a81a902ba2c2a044c3390676022409683e10ae60284181805519bd04b60448717168630aa044c71318860cf419d833907c215cc0da8e5112c204b4328864d1d0a110c1bc836b03563aa455a8cdf1c9609f404441b587c206d47548e4b086a4a720dac7630ae62a32074cf0f01d201ea0d9d203005d06c65d08763129d0226486808b0112021c17284db1fa106be235809a834f43e49588101146906966a98d550ed9057e0e6903a81bf0e9c06f401d82be4c9c53c801c80a7122c02982d8833b1b74581401d803a48120afc5731ad62a7c2d6401d803a00847b4815e8313486446b40df828e06240ce80df127616fc0d941899b0a1de43a8819d01be1c346d3818914b9067606f87791c2a051c53140df8ef238543a881a5034e06bc0d8819d20561b240078c390d8a31ec22d8657064e1c9406f86df18de1b7450c8601182906760d7819d0ef240ac364800f0b6216dc0fa8c4a836306bc3bc902b1c2a423c5728ad70d9216c400741af83621de43a8870b1c2a06bc0d9cda9001d06be6cf91b30c72094496484ab035e15840d984b5095a3b820d9cfe509763b620cec1b10ef21d443858d310ef240ac3648e1503e206720d8c1b10ef240ac36486c517ee1de470a8c7b0b6e07c465041b18cd21de481587510e0e1b2462f886f1b4506be6d98596834f1de470a8d3b205607c43648ca518fe16dc007418983e206220d2c1110ef2385469d87510e1640ac36481f103d2067490c8596831316bc5374185831206140d381a511ba1f345c141a58b7a06140c4800f244a30ac4778a451d3906260d285b318ba1b5c0d285b303121e5c62841a583121e5c640418986b206140d388f9123906167f981a7025e06140d78c1d031206920d7c5cf0b722f840c48b82834b221436b81a4830b069c68492090c1a2e1c23e891507c247e42bc8577045a06120d3cb1b042e2ed40d78185043208a43a288cf1126424c3ec88d502220d340d341af90aa1b5c48585c11901069e0a38116834b464c5fb419f85362d6a0c9c36f054634f20c7c73d1e7222541cb86c504aa1d6c3a8418d828e0eb20c5c1350e8d061633f819282eb35443b187ce82cb18243bd4161829636b408287ec816b1ddc05a4153806606ba06bc0d713a905361cc83b68293236c396411b872a0efa08bc08114f504360d191030eb21c4c860875f21d6337c38392a68213112c29a925110e1012e02583de820b11dc4914103a55e21d2071c4ab1189037e2b688510b19036e66b8d5081ab00dc67c892a81a715cc33040bf880e308205ac77904c902b609a8047015a02d466040bb9266272c08c8a0c816b04640d340ad826a318a054c6c7159d029e884877c814b02cc49d409fa64a463a047c72f1e61023638f85f8810b1db438283c481070a9c04f40818482429c03ec10103dd019e53b90a702021b9a02fc60f07c2028c14c8bd880a300b40108244808f1e1c53d404381b2372401b88c680770fa4456401b87da3cc200bc4c32431003605f82f7068d002602f800d010a3cf40048fa700863b0c01a80170956006c7d284c10886130c7d48fad01b62434034879d081e00ec27d85011e2e38440d9805303463dec07b811d0b0e1234028929b1f5607dc023405180363e9400b84c11f52010c76180db00cd011e01d84fb00363e9400b84c11f5200247d385011e2e37742218053001a010c76184ab010a3cf401a80db00d21e7420781a31ef603dc08e8587091a4d1c3d2883709863eb4486852100be073429d864d019e153c0eb82db0b5e040a01dc00d00863b0c00b84ab010a3cf401a801b1f4a13047d480db00d21e9441b8009260a3e9a00dc0170956021479e80431d8600d40068469010a3cf42c5800d00863b0c0048fa70876005c01a84ab100e103c22f85031e2e068c02389f4802f010c761801b010a3cf40218ec3006a003422180170b3a4cac2508fa90a3e14ec7d586471ca9005e00b807d00a200ec7d480091f4e110c0218ec3001a12ec0418fab0c8e2f1c0408964810700ec7d480431d8612ec00b807d088600247d38085001a16a42d0818512ba46ac06f401780fa010c761803b1f52036c0048fa7002e10547d78529010a3cf401a800d00be13ec25d80690f4a20dc44b85491f42191c7d581cd0b5214ec0c291cb031d01f601d8fa900863b0c25d8be080a3014401d80092072021432280091f4e005c20a8faf0a523cf46ed8ddd1992068c3268f7b02363eaa028c0510076005c20a8faf0086021405d8e512112127c4ee848503262cf2028c03b1f52005c22180091f4e02142508e512112037c4ee8485032630ba01dc05f0a5e15946ee8ddb00be14bc0048fa7002e10547d78529010a3cf427d803b1eb22afc7d585690c8a407408d81a51ef500ee02f80511e2e02940218ec301a6021479e8035001a070c93886fb0f95005e0218ec300be3eb401d8fa9002e3d640288f17097e021479e80f51f5a24340218ec3001a21a43cd9119029220140e18fa31f56234c14a40518a26227a00bd013265614bc7d6890d0886021479e80431d8600d40048fa70106003402f81c9157e12fc26b8fab26020b6c29380171f46071402880ad1f4203648e440519f463eac7d7922d0ede197405a8c0504622fea00bc52f1f5a2434021801680773eb40428f3d00863b0c01a80091f4e003429080db097a) (ReplayFast.packedGroup 6 0x78c34680191ca60c945d281771b1101960f2871d00ca12540b540658e3a3904142826d03a2079403280cb02d740840adcb3d1cfd019638e89bd1a06003c03281b506b600dc6f7859d0ece1bf438287690ec205ac7298389205e056c3f490bd03ea07de00c832483eb1c7c38e87210e46126c2148e611a72024427d823882d71c740da835b0ece1da43b0836f16ca36241d7816b064a06845b08daa83db172400741e58e3e1c8c11486ef1cfe079416382f11b9607b40f7823106b6390436e86d714ee08741368391050a37bc68182ed1ee61fa485e88611a720b244e841ef996a1b9465d41ed8e3e32cc36b8cbe83cb1c8411486ef1cfe19dc1148e090d9e1c7c65a82291c8208c42e68395136d075e38f8e3683a3372c13c8e40838739cc68181c3001d073e1c0806280371c7c38e8bb3160a006c65e41c3925e12c473041bf8ed2391c6b741bb84c238ba01dc18b11223fd44499093026a291c7a3907d0076110410d82a08103051c04041a98b9206a20dac18d1c8106ce83f84790001014e4558052836311242ba419d833a2b0a093c18b024d06be362862a831706140c5800b026a233c51d81af026a233c6f041af831606440c5800b026a233c0f28135119e1b8461841a98b9e312a0c5c18b0e5204d44678cc3035204d446781b1093206bc45d41b1826a233c3a28499078106be1ca82e8835307c409a818b0e52233c3a283c10932268a04ac0950f11004604a8010815f0254057419f812a0bba0b0c09523c1056604a87f082a302546fe414d812a1e0a0a2c09517cd05062b0848506f608e47e44131966e2d6a096c5bf0ba231a2094c03315b504960d787f48213042415f82c11bed04266da82bb1b7104161fd87210efd040600c8d5281d31a4c36540d387f60d3c50f40a785e62ddc0e840a194e631f202fc11100bd027e08c84e4812f04646254095812a22f436d8910812b02544888101120d025647686d9122102363908a5a8113067c537402f8ae646ac04b8025210a36cc044800b005e063403189bd081a2a843c58b38805f15cc69884430016025c65b808d0ae634c404a813b02520f8419f80250e4200bc050877f1c1a04941ec809e81430254306802501423e141ba838a814316ac01280a101964152050c57307c2023419f8129196e00bc05084470c6a028c18b804e814315cc1f0808d067e04a40058cb7005e34c40128095014e40545ab80a0814f15cc1f0808d067e04a40058cb7005e07b46988025012a40fc81380a1a48629e4621843311e9025e2b98d3102520f84046833f210a1834005809703da0ffc05083c9009623a420081f125464a02050c573088634c204bc7e50886012a04ad085004a002c2b98e4d0eae1c1c8338097216223a496085ad07a22b147b24089804a002c2b9872101be02243ac875b0e2610343118109012d02266d690850c1a354400585730e76110c09480df0faa0f84046833f004a1c840448777240606cc025877f1c1a2f6404f931b02c102360d08f7c81130f8458b80251a3e157a027d19505b100960278dac8047009401181b2809f2bc423b8c2a809700bc8fe934e8017013c0258af11b5a119c0058757203e025c24c822501a6243420d400b80960224005804f1b5a1d0c2b98721093221f2025d085009e002c04487430ae61c84046804b012a113c16740958722260427b404b809e012c140808d009e002c04a80890e8615cc39080a710fa000c05040a780961834842804f01121d0c1f085730e4225842cb929d252e48e40d583b904f2029c7b3844e814f295422981450e69012e027800b0ae618348bf87210e860224842804b208a023443e8e8d10c64bd2025c759009613da050ce4304fe1e7a046c04f0466022405080e90046029c04480a10e421d0c04683e1162e03a412e815b0712182c1e78421012a39443be40e981420f840468b170c1602245a58e010ca238a2050c75d0ae6127424f8593210a0f84050890d09c6392c0a0879e814315cc027875d22fe002c244926d0eae419c05090410ae6013c3ae917f0e1e02243a1866b044a0ef2050c5730c661fdc17a82fb1cf9013e842804f15e202360058c2a809f18342b9804f0b2901be1438380809f002c044874307c215cc3908e47011a01bc00f8021009e0b6466f82d7232e199c92e849f07120c74203406f814201bc1f08e4722cd01be046808900de3a34050866516e10286044806f0e861c84227406f811a0f84074806f0ae60282037c3e11c8e002c04485731d0a110c308853b24c61224053875707a249b403782d105f641040ec87f6814f1ba4746408d87c2391c00580890e8615cc390815b1b5a015c074808d089212240178e0d17b102363ab9067011902863ae8592811b13dc8b7809680172f24005809507c215cc11a808d090620840508d1f0b32013c05340a1812a182c03e92b0811b0f8411a8e470112002c746865f0ae602340a88130812b06c404a847d08de11dc050875b0eae1f3c82d91b1012e0dbc85240a1812a06c404483e10ae63a34046867b1c8e041204ac0df01121d0c2b987210c1a02540ac84f9029a0e641c2875b041e2a7204ac60d03621d0c04a875b0eae1d3405080a320ce4a62050c4c30abd0256306839701121d0c39081b108923a346a8857307620f8409480df211206cc901820b1c1a084404a82d11612))) (q (ReplayFast.packedGroup 6 0x1c7c38e80f10d961a2434c84b502ba378c52891070f36056a078c0f11a0503ce68180a584ea33b2030c0a500261c7c390852f01fe131c007806119ba12d46e191d508861ae42ce806480c3029400980ff0e3e131c00786990d2614bc344872100c2159424280e501e605760068ce9096a385a030c00f014a1a24006871f0e4201846748e2b1bae12d478a8e17220e144c22186b90f3634843d48d4e80c313ec052800f0d121d9c38f872100c215fc2ce849d0032053435c80f381e612d46708253199905366a48253000103ce6f182531a5901860068013126e003c4398df1008a01846f184b519c1018634487050e421c8c03081fd140a1fa488388070f36056c67a8cf119ee10ec0a680f302ba17242de8463003208c466890730851057638e872118c6162c2e585b119a226f427a817719a9056e38e8721269a17542e58c628283003c39081a9149103fe006871d0e42340c07884ab057a126407f839f0522096c35088a1028103fe6e58037001a389c06c84ab00d61e7485e87670ed21d8407f815b064a0a741e18d39034636aa0adc64b1d6639e42cf8d8881ff1d9c3b4876100320c940d58dcb001a389c38f87690e420b6469c82c111c622dc4ff40f18a5e1d9c3b48761001e03c48ea81570b3a015c0fb40a581fe004c0528d03202603c43778141801a340c7138dcb1ca639e473f80d9006e0b840e2852b02c103fe2988013001a404c02280a51cc2340c7138dcb01b203bc3dd864b0ace12ac27d806b0f3a42f440388e31a7220fc735843b08be1d9c3b487610b1603160d58324814b1c7c38e84c70d9501160628cf5008a3372037c1ab1a29004e0ad801280d3167400c4013802608a4037403989320774539401382ba12ac0a08219001a1d9c3b487610e3a1c8439184c7057a340c713803900260c9496c879b223205fc1fd80fd01fe36246d5816f0fce02944de401382ba131c681800d1c4e036415e80390956050438f872302e20064034859d0f36441c0cc805104ce23fc6f7868905be0934009862c8333057425584c71a060af401c800d1c4e03640b880690f42207c3ce8807217a00642ce858b0a5e0adc0cc88ff262a10e4735845f19c613ec69c80e50ace19140c285da8333003426382bd1a06389c06c84930c5a1da40068e4b01e6273a0aec1410502003c0ae80f11a0505760ae816b8966003a0aec1410502003c0788cf482830504719815b80b2055e38f8721098223420a0c141001a1d9c38f87690ec21c843918e0f19da3914171803902ae0a547208205096e3cec15b907f08f234940d282bb0a5e37ec17c858b02e20f2c4c1415799da131c0904141801a04dc4818294826f1c7c38e84c701d1048e25f800e81e312fc25a8e60818b00e401b8dc2817312dc2578cfa811b1414619400d8e3a003438f90f8801b00340c2406f8e3e1c7487c401b8dde3912006c01b093e00346c68cb70641019600c8d46801b019438f87050ed21c74037800d050e02340788337183606ea046c01b001a1b040078289050e38e425d8cec801b01bc00d8d6f05a6408c38086fd019a0032037c06f00ca02340ec81d50dfa1c0c2d6408d862a104a037c06f062a019400d86fd0e0609e448781bf093e380c0ab85ad0036127c67e406f803601940378e2f056e1d9c38287690dfe1d8438e806315420f1c04282c91a4a048c09b80b9018a33b424c871f0e3a1c840a0808d09f60662062c7010dfa09bc14481da8173031405c41378e3e1c741998bb282471c743908b8f07da319a062c499003502e638f8721001e116c71984850ed21c14940831500ca45ac0ca90670b4901be031871d16290196032815d00361bf4382870304ba04dc9a8406580361c0437e870500ca031406682f505e601bc006406580361d9c38287690e421c8c076825d1412483c24f80ce8037019400d871d050e01b637781b480cb1c7438f801b04fa01940df828904e20a1c365815b10d61c7438f86cb0b3a1c14036924500e901b639084ab0d4e1c7c1188dbd001233b4093803703fa224c8498019164a048c03690810171056e37e870505ea073a03ac7210fb9019600d871d0e3e1b2c3b387690e421c8c18c831b00ca01d4053920f10d5029e38f872118e501d638e871f00360c64138828704fa1b2c0f08cb7092a01d2032c31b0e3e1c746e6401b8e3e1c740f2868703ca006c38e86ef02b5006e032871d03ca33040eb83070e3e1bf438287690e06000c2c4816b014e09b413c890f092a408400d8e0302ae16b40e98637208229c46ef868b1cad006e38e8cc10e3e16243978723008e28e400d868b1b62074610e8cb88037373c10e801a814f1c7466087050ed207443468e2f1542029c004868b1c8a14f481041d18e3a032c81081b5967a39120b5c16b062a0c7403281d70dfa1c1438181b5019e05741b08f7920822d541c441b58e3e1c7424a800282d71c7c38e81e51b9901960f281d70e3e1c743818065000616240b581b50c6607d423d81d083eb0c7418a82aa83a31c8c38f871d008e1bf438287691472408c17a82f105e6461c1c0862504f2373c72b821d163106d60f2871d031a125481086251c8905ae38e81e519821c7c03285890e5e000c18387050ed2078c54b81f3092a1a348e583c50c4a29c47988bbe80cb16743b387690ec239040e8826d1bde07f40328169072a) (q (ReplayFast.packedGroup 6 0x441c0098dd70e3e1da438e800f004e010c707817f137a00e46dc829103fa1a9c03a81f1121e06ac1ad82d9049e40bc3ca895680731c8438e89bd0e460034707871f0502389c01c8bc08087001c0068e1f19d2004c6eb8367004e010c0068d2100361e7485e90cb0ece1c7c3b48721036e37ac5a3815301ae0adc70b84fb1c3611141fa811f1eae388c084852302a236dc7094043801a353c0038e1f19d2004c6eb83670086011c003800d1c3e33a41b3802703d61c74656800d1c1e00d400d879d081e05ec6bb80f5023a16bc00c4047808e1c7c38e872103d608c400c859d0119011e00683951c1d010e013871d137a00346a7803500361e74207879b219601740218d7701ea04742d98018808700346a7804300d249f2021c00d1c1e353c0558d9701ee03840e481931c260bac0de80af1626067c7118df7170a38aa013c01b0f3a42f4006802702e2353a013c169001a1c7c390872322b606ac69080331556024470b84fb1961006e006871f0e421c8c0a78e1709763264429806b23a636e4690803502d2353c70780d322b6028c65840138026001c38f871d0e46009c0218e73008e08a403081d1001a001c009871f0e3a009c0218e730036099c3b487210e4601b416c82d116ee0e5405681ab1abd010e13a8e38804f003400987050ed2010c00d8275004e0adc03f8b770f7209641ca83c7014a389c6e582c1034634e2052c71f0e3a1c843918229015a1c7c38e8723197248040d08d4680ff0adc13a871f0e3a01141148dcc808b00347138dcb05723822013c01b04ea010c006802700261c7c3b4871d0e421c8c0228b7704b20e541b8807f045201b405682d9014a06ac6a340a58e3e1c743388cb880ff0034003836700ba389c6e58e531b1200dc17081c102b239fc14f81c31cd612ac2908160808b006c13a8043001a001c013836700261da4168806d1c4e372c70480450956070c6c18e7f087e39aa022c01b04ea0034009876900860b440368045004d01b638e8229147101160068e271b9601fc3778e7e8037010c006802700261c7c38e82970d9612ac7078dbd00fe006a021c01304ce09ac72082290e3a01b2013c02704ce33b2013c013014a340c114871d0e3e0034674800719f632e448d8723008e03743b4829719ba009c900821d05b20b441ae8b7719ee09641b8852119e2335417081c10289004e0218013000e011434c86a11ce639fc05c8dcb04ce390205cc2e30e3e1c8403f84ab096239842428df109f62a8c69c407f806e0b8c1618f3a808b004c07940438026003434c8e268027010c006801304ce383a021c00d002633a40038e1f097a1a246dc88790f46097441280b88027004c344800704ba010c255804505c601fc13380b9001a0d9c42287a519321a846e7407f808a0b8c3508e44808b1a240098007008612ac38e825704ba1c8c08b800d06ce1a9c38f804500c2019414b807f10b2211440187a5061e4acc42982b7006a06ca032c4ab001a0d9c38e806501731acc11886b080cb216442288030f4a0c44465841702d20632030cdc704ce38e2022c03725b23cec3d1821d1385010e38f8721001e02e425e8e5d11a21a842428df100b239d427d8d330086371a009c0070e3e1c84009800f017233d42428df111a21a8427d8ccd00b2341c66e804385c62a8a009c90d000e1d9c3b0871d0e42126424b8353179e2fc40f992fe800f004c00380610086009c38f871d0089010e00380610026003438f871d008636e470b8673008b08a465c4043800e1a9c009800d0522010c255801300c2011406c800700d61e8c412806500ff1a24255807e80cb010c255801300c20114003871f0e3a08a403282e3066a3cea032c00704521c743538043121a004c00687210e06019417c8b771726088c22b835280cb1c7438f8cb9001a1da439182d1240247bc6e740618982010e00386a700260034007829100c212cc03285130085019625f8cf480c3001c3538013001a0a44297856501ca010e006876905b21c74114856b004228e2013ccdd0ce633d2010c00d0212348468a82b91a39001e01080070e3e154c61540218042009c00384ab00c2004c00684c70982389c6e5804501b201ac3cd879d220e42f45288def019e382402191ef00ca39fc36a8e6a819f372c0068e271d02039414e8d3880cb00342638e2722e6392427d88e31a710086013800709560184009800d0ece1da43b08689098e130415e8e27008a0364035879d100e019498a84a91cd6008421c80cf064a162c22f84fb0a0634e40728d7f0396379c16840cf9cd61c84391915b02d2217c0d58d3880cb001c25580130982011401384c7001a389c06c806b0f3a1f843cd911921f61a24030859d0ece1da43b08019064a372c0068e2707c6096414b829116ee098c3db8e0903f6362415c82dd16be05bc3b8881d043d009e68184c7000f0184009800d0e3e1c7407886cb0d1201946748cdd004e33d429786930d32341c6708a5104a61fa4666923101ca21cc2b28cf709f6001c7408ce4804f33740068ce9001e1d9c38f87690e3a1c84242851309f6009c16c8ccd02820b0447185550aba038c3d581e322b2033c52882ff19c10196009800f0a5e03fc25a8dc323aa055c2ce805700c903fe38f871d01e2003436586890d3214bc07f91d502ae37c42ce8057003205346a740ff801e) (ReplayFast.packedGroup 6 0x4c0008499092e006c68982208003000c0028013000201e4006871f0e3a00647318e7f1c8a236413f8cb90ce6373a00cc7210006001403c871d167a19dc2e688b8802700142658002801b0014262800380420004002871f0e021bf438e800d0026009c001401380420014009818100021d9c38086fd0ed21d8419280190b3a009c99e40138042000400287010dfa0034009802784e61a92006c00d0043008438e8721004e07ac8624027800a16740be81008043001438e872109de16746d981008037000438086fd257d004e013800f0ece1c7c38e87210006360c730851509b90006002801304fe000400c859d006a006c002871d0e4205cc0f589de801b0a2c0024001802600141458035000a00343b4871d0e4200cc01b82d9000201dc01482211436077c01092b9170a3132014c035000a1d9c3b487230e4201dc0098273263203f4014920f22b6012400682d90dfa1c1438e83bd1b1a2b145c283890042243c0f88924800300343b4803705b2006c38e8001147100de38e801b006626f401a871f0e4200dc01c803f0356351c3398c550b6a028424c86ee807f1d9c3b48761018900e60d58d5a806f00142628034806700cc01a4001801a351c6a782c1000100d600d8013000a00343b4871d0e421c8c073818304fe36cc03d8f0f003e013414582d9006a02ec0498020806b00343b482d90ece1c7c3b0871d064a351c6a78d5b000219cc1608a2e803700d4009800503061d9c3b48761006e00fc62680390302003c145801b064900fe009800504fe060c00687690e3a1c8411080a71b1a0b64168853d05fa33ca01cc0050992313201bc0050ece1c7c3908723026a077448786af0ffa3574264800e806b1b8c30880350452206201ac00d0ed2004c002827f01ce07345c282d103061c8438f8723136207741d0828b0089006e2de80188027006c009800500f21c743908222806701e40024013803600140198e41006a004c71c403581d61872019c01b001e00140138e33095e1ef471c4027800a1c7c3908f2a8037001438f8721003638e4013800f006612bc7958e328067009c38f871d01d23902013c005004e132c7204027801a006c48680050ece1bf438287690dfe1d8438e8bf10ca6039c5c28ac502be10dc717808506020e041148aa0803700142648137000a006c719804d02ad006e0b58e408027001420a84cb1c66001e256800e800b0034003803906ce009c00d80130e3e1c74391803f0066105c1c883a5084e044c02382b7000a377c17083111006432c429806b006a00da002c71f0e460b7c18888032196456464c885300d6001401a80431a8e355c47e835f0f223502023c00d06ce017418988030ffe432c8ac885300d6001401a803705be010c6af8d5706be02bc6a08d630b523762021c78b0356343c0838d28806f34640d58d4880670034003803906ce009c007801b0026011c14886a70d82010c019806b15b63cec3d28de9016e0b8c16e88370a9637cc6e9829f09fe3792019c035006600dc0378d46808700341b3805100860b7c38e8723022e1c7c39081270dbe224c44d8c53176232ec849882f040639dc06a910d265901461618db0808f00fc009871f0e420a040238def00a20adc02a890f01a604d44ef8d4880ab001c0098de9007e0a04006803906ce009c007871f0e3a1c84391816902fe474c6a484d30f4a006498388370b3a13ec5e786450aa1014601f82810026011c6f780071bd2003401c8367004e003c00d871f0e4201440b4817f23a6352426987a5006a016422188371e76123405b891880a3243c09a89df1a9206ac68c80331106214a023c03f001a001c01c8367004e006c16f8051061e200c865915923a613840b4804680a3006c01f871d0072009c00780070e3e014419a82df0e3e04d403282310d162ec465d91ed1605014638f8723056e23f4028871d022e0a0410c87670dfa1da437f87610e421c0c02180b30dbe314c4848b03072a04144d681190649010e38e871f066900fe38e8723022e0034003803906ce009c007801b00261c7c146829504321a9c360800905be00fc0b491d30f361e8c883878f061e0cd4059824b024e4254101403f8e3a1c8c08b87670e3e1da43b08721007e069401a8adb0dbe10444d6403f8e3e1c843918055027a23f40d582b70252349201cc039008633440bf8cec8073010c668803919ea001c67d803f1a0e149403085070356333201fc027000e33ec009803919ea010c6688721007e33fc676800f0dfa1c1438e84d306a6088c36085a903e22b9c1c4890e80c333b40218cd10036004c67082df000e33ec06e80270e3e1c84404854b056e213442780d322b21e3c66e83111256105c023c35b121d00fe29181ab199a141c01f80d0808700e467a871d0e42162c00c8c630b3a061201cc0390c421c7c38e8d03045243e201cc013004e003c00684c30521009e00d8013001a1c7c38e84ab004e338401c8cf500860a4466e86cb0d12094c6f88ccc808712ac38f8721004e00e467a8443115500e60038027095a33ea013c0070f1a12ec255871f0e42121400380131bd2006c3b384431be222ac6038d331b8e1a24129401b8026001c006871f0e3a1c8470f8ce91bae0d9c00d879b220e009c25584b1097a385c71389dd082a1b2c6dc8a5f2645009e003800d1c3e33a41b3801b0f36)))) (q (q (ReplayFast.packedGroup 6 0x3e5c7f785df1fd500167b8816f1b663b3a000c029000205d41d580011aa21d8c06d87850d7e0072000c023004a36b42a685730c160ec40ff92c900021cec84280250046037c00585ad11d2439c06180c9017a032c0178bf3064601ec31e926d000a095c35f8290801707fc03685730c160ec439d9085004a008c29d926300161afc3a6875b005e2fcc374800504ae48b41d986f280db000439d80250eee4bbc09f85fa80cb3b742ef8ee08017021c045800a803b3d3c6b580230e76000400e402380461a7c0a5873b000215cc03287db1a61019636280da80471a7c39d80df20b61adc32e849d0eb61ddc06d8ea720e21a040118ca2800301b445480008017030c032400180020644036400180160002036c00b18bd006e03f801a80970184001806d0095025604a8fce80eb01bc035807480cf019c02f40a19dca248475f40959fa6177c7c5409386aa0672007c4b1001d024625e800e811b12bc0074089896e003a042c5cb001d020e25d800e8103170c007407f8bba161203ec5dd2151000e2fa800280eb17dc001406f8336000a036c581000501ae301800280cf15ec001404f810e013a00fc01f0d5900f6033836c802b00f400a406988561f7a032c6411c4218fa031c3d50d2101161e9847e805b06240074001800227ea014c1a7000300b401480010c1a011401780a30afd01160228c5e80c32bd4001405583de32ca022c02d02920002016cc2b00fa3a72014c001003200a45e48c2a80530004009c0191d390006000807d005100060098001135a17340164013805201f40098184805b0004629402999b62b4c0148e9d1a0a23e40f64029a0f6173411f81eb0479000626680550e8a00b41188045067228cc3ac8029001e062c44d882f0cd2183c05180330efa06142e48743119a2e3400087731156362a016c055008a1d64014800f146600b40d44055946608c40058184808b0204118818b1126206c8498a330dae01545b54029805208c451987450c1e0f840518061036e07a4086804480c328cc00c80810462062c4498029113620bc33481111ea20864247830703d2004c20f8b990b662e32014c01901020d14118818b113620bc449832d1466183c1f080a3241e01843ac802902223d4410c8bd9091e0a9c0328f1d081237b4031828f020613ac22a858d00050196307819703361342014c3390eb20f8400c83450c1e483c051818b113620bc449885b036e35cc0c381950006013c076802900c602fc0fc85e50aaa48aa027c195032e028c1f08e7d009e020a031c3070052107c5c640618462062c4498a330032020440d909300aa254c2e68b4080bf17cc001405da05a000a01dc35b02c608da009c1e900c607a40f5908503ce062c1c7889b105e017402f81a90b8a003c5c68013083a107c4a683070dbe1b5c01d8e4b00c100ee5c689c5141e00ec2404061823604aa009d0850352003c24a801280bf42140f58c4b00be12540f6405f83d642141c7818b1126424c0f481e70026022408881a9256a003a009c7e5002501760f5908507c206b402e86df0e8a4ad41ee405d8e8a1162016c6070059016e7e58fc70bbe3e2202cceb90bbe3b5202aca470536086402f4001800206c2028c0010bcd0136000810a809300040aa404780020d0a022c001117d010e000842480830004801403f80022bba01bc001247500ce0008f08805b00047444029800210ba013c0010891006e000871a803302a400c8d91000500663058471255e177462f877300b600b41ed4013880e0ca2002c00122fe0e6a001c01b0006037c5d14003828e299c00180050026006c842802700322b7401f814b03d6003c2db8aea803332740028013210a07ac1288d608027323400d80050d3e004c61f85af18dd004e643801b035e001600286df133a00643228c9d00660c9c1f6801309ca050c30681111aa231ba00cc029004e2bcc01b8c9d133a0c9c1f68c870032089c84081111ca231ba01bcc3f0052009c579899d013e3272014c6df000b32740148005144600dc0178013000600fe0138aec80730c9c1f69264806f001420b92030036063c002803718d2267420b8aeb045e0c9c1134037993a001420b8a2307c200a401b80390c1a00fc56e8c6b064e0fb427292650222086436e8c13014617fc247403f8c2e35845794039993a004c56685af15b900de00284172406063c00d40218ba2003a002ca230052000400d87770c1232741a28005006e3c2436b8020806f0da40024029803600a43bb803702ca1c3c4a54037805226743348027193a27341938037013e280201bc9cd07da006c3bb814b044e416c3f68a10805326743348027193a00dc4e68a1d00520c9c1f684e5028618340888d51142100de4ce8669003632740198013005e052c096800e8067009c579401387da00cc01b897b0026424c84081151d6a010410c88af07da1ccc193801b1ac2150c2d7841d0c36080c416881516e602542b7885d0cda196c4cc931b133500de1f684e5083a20b440a803582da2dca019c3ed1896265c407834a80532734500809f125100166458c9d182e0f8400d87770c120aa40028b50804f006c64686c5112a006a010c3e116a60aa453b401b9936477c03e813280330fb4407401390561072006c45b001d0016000864280071b5c64a40018006001403c87670ed21c743908723241e) (q (ReplayFast.packedGroup 6 0x1d8c3b2800901d20334018805b000e00143dd852d016a0074289842d0172032c06c807d254a06dc75992d104e2303a00ec05f00ea1c6400e4007800e00fa02dc0030012033402a80e90062004403280290ac212140028007800e020c7654031814209dc061803080ab002429780050006019400380550012039402d803f0a7a14ec7e58fcd0c8e32ba02dc00300ca004402a8009017200a400f886f00b6001404188d100e2005a02dc52f0011005e00b85350a76019c045890480ab002407281eb00aa002430480b7014e0044001806500522f9402d853b0ca5016e3dd85330aaa12147e640558012000c0328007007f14bc0024015825e02e2008c00300ca007c0434009802a000c032800903d644f2004c003003e01940028009016e129a004c00300ca001c00f803f04ee00241418289002a05f40bc807101ce0154014805b010e237c2518f431f7a3dbc7cd84390021016e0468e8107aa0b4404d4055802a000c0328029003e02cc05f8765227a001401f80e701860a24141827706fe3a04447403f800e020c31e8eca80630e141bf833901b100560018065002a02dc000803080771e2c06d4031804226940408982805f02ec01840158006019400f84a68007007c0a380ad015e03cc3b18765016a005408080b9000603bc89e80f71906006405181b722b612a2001c0af002a02e4079801f094e007c05780f3015a1d8c035870b002a02e491b8003020203246ec80f1019e1d9438680b500d200a40a386ab01ce320c98a924300da1314254805b22b600fc02a867708ba00ec017403f9f8a00fc07040038172040402f8003038e44c406086ab00590056064801f015e03cc05a807901be005498a932b0a5e3d341ab40dfa67a00b203cc07901e6007c0568763005223ec61540cf815e0324056876500d61c3405a80690ec603cc014801f1e360f140e38b77226a030403c81a30afe30aa034c08d01760394740806905aa011205acc5f0053016403580290e1203f4057809a8053007c01480d5010d00a602c806b0e1203f48c58029003e1bbc15980cf016a02bc046806b0e1203cc7e28fb11f7e1b541848d991d39033e00f805901e64c5205ac0f3015a02d407085af019d00ee01d80df1595034691f8cae804b1bcc3314015802a0092006c08d001a3f6c067808101c50036046800d02423b4a006c0cf001a0342081c53b00db183400084a913b61132014c8a9005100ee036803a820301b494b40ff80da17fa05ac0b5005103f64a58028818f00a403680c681ef01b44e340f580da0d42079d301005103c603686f4808b01b402240ed80da0faa075c393005103a634e802881cb01b41b940e380da0992070c06d06ed037e036816280c701b403140dd80da408a06dc06d16590366036919881af343401440d5829600a2069c6eb0051034603688e0819f01b439f40c9912a00a2062c06d2405030e0368842818301b498b40bf94da00a205ed303005102ee0368dc4817301b491c40b7a11200a2059ce87005102be3aa8028815b40ac01440ab8e9a00a2054c74b0051029e3bb8028814b1d2401440a18e7a00a204bc739005102560368b98812301b45c6408d80da1032044c06d03f101de036895880e701b45db406b8ea600a2030c06d175501761d58028806301b466740258052178c03680290c52363c03c86c90e12134c35593150886033406087c10646252c92183051962059a00ac07904750016014806d004a051c2f1824901120054046807300ee48e494b93171086320c91b81cb00c201ac02e813d00061c64106920d00da0224002803116c5023601480250492178c044801500521b242f182130ea640ac2a3870b262a1d8c02f40898052009436485e31b1e01e43148f3920561c2c2a393150ec6017c04a81a11b8100960148213005200940438d8301123b3c0908fc90c7a486429d8e150ec6019c04a808b805238543b181a30a321a7c24240898052021c01280710116479c7eb808d24323f240b58fd50d8a0222046c0290116479c7eb80250d3e23440448fc8811700a401280cd094e18f434f8fc90dde3f5c044c055001a19da012c02900da007c0128ecf1e1e0c2c8448e151b660faa012c02900da007c0908fc90c7a486406080cb211207e200fc213005100560028025003d001600a80890116001412f408b8052022404580012112008604280211895022e00a8ecf1d6605c47a240898052005476781690bc61b241248fd5121a02240b78f70811300a40c78dd8802b00a4036801502d2022498b884303960dfc13b8894811300a400a835b02d209243a789811e1e09dc1448f9d1e3200244438fb6802b00a40738169002a42241248dd9258202247b8401580da210c7b88015035602260b68f44802b01b478c816901120024134826f1f3a3edc00a8fd70d421bd2044c06d005205a498b81cb1f8207347e988431ee20d7c109816d0b3e1bd47a29247000a178c57440878c1a000490c89ea80ff051c52e407b872e00a2032c6c9005101663628028801f025c537400b8016003c02c807b0112019475e407b9fc2177c7c740598122023402c400f801e02440468ed8801f3b840448fe480170284583800f001501b606f8028807f3ddc2cf8fd8805f162c7a04025804a26544d440258c3e18544c540238d7e00a200fc22b1fa5007600f803e8017) (ReplayFast.packedGroup 5 0x5403640138026006406a8c2a8027000c05380010012005c07a801b0059004649d85b514c5003e2e3800e8017005c00584670002002425484c301ae02e2005c4670002002400584a920262d6406980b8800702a4001400d814a000a005c17f00050026011800300ba025c05580a7018a02e408080090ec60034202800b0b2a031c2bb809d00422fca005c0970156029c0068139034206ac05c8001246e03142028147020200243b2875b0de6002c008400d800600240a380970156029c0628007005e02e408087650eb600340d581a110ca456c37980110e2e01149b08e3f19bd00460018097006e1a944e7826d05b1003604b80ab014e0314003801f020202e4004802f003a0044006809919061d943b181b7013a043c009802184ae4cba009c0970156029c08080b90012001c017801f003a0044006809919061d8c04481cd0eca06dc04e80c5021e004c0928003012e1bcc15a86a504da32aa009c009013a051c005c443003a025c05580a7018a001c00487630eb6124c028844b0036002c025400d800602c404b80ab014e031413f826704660894518800d00c600ac012400d890a00341c6813101a218c41f98092802302c405381010eca1d8c3ad8097014642849218445002203fc0db848f1cfa014c0e3804f0be2184c0264011828e029c062875b00ae004c0088bd8803b000c04b80ab014e0314003802f0172040400487650ec61d6c07a80f701de00640518c83036e051c432915b00260b645ec826d002211d47a6883315664d82008d15b014e03143ad8097002204f2009c003012e09e411989cf1cfa00460928613006d0026001807b0022002409d80128013025c05580a70022005c00080b90eca1d8c00480fb00321282009c0970156029c0088017000202e43ad80130136011a009c0130023004400b801d093200844c185bb187100860088017093200742e385af1321007e05387650ec600ea00ec0970156029c00b80071896051c0308a6f15f6269404f8cae802f017400140118006025c05580a70022017407a40118006025c05580a700ba040406e801b002e004200dc0a71e1e36cc0764017800e025c05580a70042000c02e8147127624c403b89bf12920b0c01c401180223eec0918ec48023020c07c8ec6801303ac2ca83410346031a003c07b00050016001866900f62502001c01f0006019400480cd0022015405980e90ec602e40188007000a15040418016800b00a400180650022002402a80e9003e02cc3b180cd0062001c6d0842d01721d943ad80a1000a1eec29680b5003a00fc19c80270086199c5f5801a807f00a400180650022015405080b30eb6))) (q (ReplayFast.packedGroup 4 0xc186848e80330034042892c802b005c0068085136900060008c588007000c0204013800600ca005c00d0016008c03940038006002a006c00b00ca004c042800f000e005c01e8949001a26fa009c001000e1a240488ad718ca19dc8f6401180ca002a007c0590017005c007800b12f9003e00589bf028e24ec008800f000e25240588235064e0fb44d988b9136e023c35e83071d26091c61e869b166100460058076801f002c49f400d800226b403b898307da139408884910c1e08fc1f080a3041200240db8953083a26cc03782151051002e0a380070002002c006811918ca0004006800b023202440078ad7006a0004005800d023206e4048400f80020034005811901220fb456b400d82d2003c000800c801f002c05e8001001e2972005c00b028e00f2006c01100fd002e009800d0016001c2da8ae48027002c003800115ad0036005800d0002001c2e38ad6801b02f4005800715f5002e000800b012216d42e38095017a0182005d081212620ac73b800b0b6a171c65780bd1909002e0009081212620ac73b8c648003002c00084c70c1a004c055870b0982164a000c00b0002004c0558097010d0006000800d0c1a00542c987110e32012200ac0012655002e00580090c0a004c08186528017002400a800b010d005630680090b36) (q (ReplayFast.packedGroup 1 0x3c004800d0002001c00b800d000602144d54003800a005401e800b0072000c00b800d010a244a001c03d043a0864005801507da005c009808d0032) (ReplayFast.packedGroup 0 0x11028e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40038 : (runProg 6 (evenMask 217) (s40038,get4 s40038 0) p40038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h80 h84 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40038 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z5269,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1582,(R (R Z5705 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u126 Z2382 126),Z6462,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1011 84),Z5419,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1757,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1757,Z1757⟩,⟨(R Z2608 u118 118),Z6712,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4645 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5495 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1928,Z6020,Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z6900,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z586,(R Z4864 u117 117),Z586,Z586⟩,⟨Z1389,(R (R Z5605 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u121 Z2126 121),Z6202,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z7332,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3609,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z5288 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1633,(R (R Z5735 u56 56) u120 120),Z1633,Z1633⟩,⟨Z2415,Z6516,Z2415,Z2415⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z1046,Z5436,Z1046,Z1046⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5840 u56 56) u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u99 Z2658 99),Z6753,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u78 Z467 78),Z4771,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1225 84),Z5512,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1981 7),Z6058,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7041,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4882 u127 127),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u84 Z1434 84),(R Z5628 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u99 Z2226 99),Z6262,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3355,(R Z7578 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,Z5327,Z909,Z909⟩,⟨(R Z1680 u35 35),Z5766,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R Z2452 u127 127),(R Z6562 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4252 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5457,Z1088,Z1088⟩,⟨(R u99 Z1845 99),(R (R Z5866 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u84 Z2702 84),Z6778,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z499,Z4800,Z499,Z499⟩,⟨(R u121 Z1280 121),(R (R Z5548 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z6102,Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R Z7128 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z722 7),Z5196,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1485,Z1485⟩,⟨(R u44 Z2252 44),Z6368,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3413,(R Z7736 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z5383,Z961,Z961⟩,⟨Z1735,(R (R Z5785 u117 117) u127 127),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z6622,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4455 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1137 7),Z5475,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1893,Z5978,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6875,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z541 u67 67),Z4840,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1361,Z5575,Z1361,Z1361⟩,⟨(R Z2077 u120 120),Z6152,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3200 126),Z7233,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z790 80),Z5237,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5677 u56 56) u120 120),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6416,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3489,Z7803,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z5273 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1591,Z5709,Z1591,Z1591⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6486,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1015 84),Z5423,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1761,(R Z5822 u127 127),Z1761,Z1761⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4684 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1196,(R Z5499 u117 117),Z1196,Z1196⟩,⟨(R u54 Z1940 54),Z6028,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2955 121),Z6911,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z615,Z4868,Z615,Z615⟩,⟨Z1393,Z5611,Z1393,Z1393⟩,⟨(R u44 Z2140 44),Z6226,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3323,(R Z7354 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R (R Z5295 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1639,(R (R Z5744 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2425,Z6528,Z2425,Z2425⟩⟩,⟨⟨(R u7 Z304 7),Z3883,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1054,Z5441,Z1054,Z1054⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2668,Z6758,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z473 78),Z4776,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1242 57),(R Z5517 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1993 7),Z6066,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z7045,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4888 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1439,(R Z5634 u117 117),Z1439,Z1439⟩,⟨(R u99 Z2233 99),Z6284,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3373,(R Z7592 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,Z5353,Z935,Z935⟩,⟨(R u65 Z1695 65),(R Z5770 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2484 80),Z6570,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨(R u71 Z330 71),Z4316,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R (R Z5461 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u99 Z1851 99),(R (R Z5871 u117 117) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u84 Z2712 84),(R Z6839 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z515,(R (R Z4810 u56 56) u120 120),Z515,Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5555 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2052,Z6118,Z2052,Z2052⟩,⟨Z3106,Z7158,Z3106,Z3106⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5205 u56 56) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1497,(R Z5659 u117 117),Z1497,Z1497⟩,⟨(R u44 Z2256 44),Z6392,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3422,(R Z7743 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z163,Z3763,Z163,Z163⟩,⟨(R u84 Z999 84),(R Z5396 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1741,Z5789,Z1741,Z1741⟩,⟨Z2560,Z6664,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z366 71),Z4524,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R Z5480 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1898,Z5986,Z1898,Z1898⟩,⟨(R Z2848 u56 56),Z6885,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z546,(R (R Z4846 u56 56) u120 120),Z546,Z546⟩,⟨Z1369,(R Z5580 u127 127),Z1369,Z1369⟩,⟨(R Z2081 u120 120),Z6164,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3206 126),Z7246,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z5248,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1557,(R (R Z5684 u56 56) u120 120),Z1557,Z1557⟩,⟨Z2330,Z6430,Z2330,Z2330⟩,⟨Z3500,Z7815,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5277,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1603 u127 127),Z5715,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2401,(R Z6496 u28 28),Z2401,Z2401⟩⟩,⟨⟨(R Z269 u14 14),Z3858,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1019 84),(R (R Z5428 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1793 99),(R (R Z5829 u56 56) u120 120),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2642 99),Z6731,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨Z440,(R (R (R Z4711 u56 56) u117 117) u120 120),Z440,Z440⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5504 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1957,Z6036,Z1957,Z1957⟩,⟨(R u121 Z2959 121),Z6921,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z625,(R (R Z4873 u56 56) u120 120),Z625,Z625⟩,⟨(R u84 Z1425 84),(R Z5616 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2180,Z6240,Z2180,Z2180⟩,⟨Z3328,Z7375,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R u84 Z901 84),(R (R Z5304 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u80 Z1649 80),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2432,(R Z6536 u28 28),Z2432,Z2432⟩⟩,⟨⟨(R u7 Z311 7),Z4020,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1073 u117 117),Z5445,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1831,(R Z5852 u127 127),Z1831,Z1831⟩,⟨(R (R Z2689 u20 20) u56 56),Z6766,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z480,(R (R Z4781 u56 56) u120 120),Z480,Z480⟩,⟨(R u121 Z1265 121),(R Z5531 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2012 71),Z6080,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z7055,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4893 u127 127),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1461,(R (R Z5640 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u44 Z2244 44),Z6350,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3380,(R Z7643 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z5361,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5775 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2500 80),Z6592,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨Z334,(R Z4356 u117 117),Z334,Z334⟩,⟨(R Z1124 u118 118),Z5467,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1860,Z5958,Z1860,Z1860⟩,⟨(R u54 Z2729 54),(R Z6845 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z522,(R Z4822 u117 117),Z522,Z522⟩,⟨Z1336,Z5560,Z1336,Z1336⟩,⟨(R Z2056 u56 56),Z6128,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3120 u108 108),Z7182,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5218 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1533 126),Z5665,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2260 44),Z6400,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3428,(R Z7757 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3799,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1003 84),Z5401,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1749,(R Z5795 u127 127),Z1749,Z1749⟩,⟨(R u54 Z2573 54),Z6680,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z370 71),Z4556,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5484 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1919,Z5994,Z1919,Z1919⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6890,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u44 Z561 44),Z4852,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1375,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1375,Z1375⟩,⟨(R u57 Z2095 57),Z6180,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7252 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z5256,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1564,Z5691,Z1564,Z1564⟩,⟨Z2339,Z6444,Z2339,Z2339⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R Z5282 u56 56) u120 120),Z864,Z864⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5728 u117 117),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2409,Z6504,Z2409,Z2409⟩⟩,⟨⟨(R u78 Z287 78),Z3862,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1023,Z5432,Z1023,Z1023⟩,⟨(R u99 Z1799 99),(R (R Z5834 u117 117) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2649 99),Z6742,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z456,(R (R Z4720 u117 117) u127 127),Z456,Z456⟩,⟨(R u84 Z1213 84),(R Z5508 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1974 u118 118),Z6050,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2963 121),(R Z6996 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4877,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1430,(R (R Z5622 u56 56) u120 120),Z1430,Z1430⟩,⟨Z2187,Z6252,Z2187,Z2187⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R (R Z5310 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1659,(R (R Z5758 u56 56) u120 120),Z1659,Z1659⟩,⟨(R Z2448 u127 127),(R Z6550 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4236,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R (R Z5451 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u44 Z1835 44),(R (R Z5860 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2695,Z6771,Z2695,Z2695⟩⟩,⟨⟨(R u78 Z484 78),Z4792,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1274 121),(R Z5541 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2019 71),Z6094,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z7062,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z705,(R Z4899 u117 117),Z705,Z705⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2248 44),Z6358,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3386,(R Z7696 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z5373,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1724,(R (R Z5780 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4407 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u118 118),Z5471,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1876,Z5966,Z1876,Z1876⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6860,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z529,(R (R Z4835 u56 56) u120 120),Z529,Z529⟩,⟨Z1340,(R Z5568 u117 117),Z1340,Z1340⟩,⟨Z2067,Z6136,Z2067,Z2067⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z751 71),Z5225,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1541 126),Z5670,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2266 44),Z6408,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3445,(R Z7767 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3822,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1007 84),(R (R Z5414 u117 117) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1753,Z5800,Z1753,Z1753⟩,⟨Z2589,Z6702,Z2589,Z2589⟩⟩,⟨⟨(R u1 Z398 1),Z4596,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5490 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1923 u117 117),Z6008,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z577 80),Z4859,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1379,Z5591,Z1379,Z1379⟩,⟨(R u121 Z2119 121),Z6192,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3303 126),Z7321,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z5265 u56 56) u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1578,Z5696,Z1578,Z1578⟩,⟨Z2346,Z6452,Z2346,Z2346⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z5270,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1584,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1584,Z1584⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6472,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1012 84),Z5420,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1758,(R (R Z5814 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2610,Z6713,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z422 65),(R Z4648 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5496 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z6904,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4865 u56 56) u120 120),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1390,(R Z5607 u127 127),Z1390,Z1390⟩,⟨(R u121 Z2128 121),Z6212,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7335,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),(R (R Z5289 u56 56) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u80 Z1635 80),Z5736,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2417,Z6522,Z2417,Z2417⟩⟩,⟨⟨(R u78 Z293 78),Z3880,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1047,Z5437,Z1047,Z1047⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5841,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2659 99),(R Z6754 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z469,Z4772,Z469,Z469⟩,⟨(R Z1232 u120 120),Z5513,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1986 7),Z6060,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7042,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4883,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u84 Z1435 84),(R (R Z5629 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2228,Z6264,Z2228,Z2228⟩,⟨Z3357,(R Z7588 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,(R Z5336 u117 117),Z910,Z910⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5767 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2453 u127 127),(R Z6564 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4272,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u54 Z1089 54),Z5458,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u99 Z1847 99),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2706,(R Z6808 u28 28),Z2706,Z2706⟩⟩,⟨⟨Z503,Z4802,Z503,Z503⟩,⟨Z1282,Z5549,Z1282,Z1282⟩,⟨Z2031,Z6104,Z2031,Z2031⟩,⟨(R u121 Z3060 121),(R Z7129 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z723 7),Z5197,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,(R Z5652 u127 127),Z1487,Z1487⟩,⟨(R u44 Z2253 44),Z6370,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3415,(R Z7739 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3755,Z141,Z141⟩,⟨(R Z969 u67 67),(R (R Z5387 u56 56) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1737,(R (R Z5786 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u121 Z2547 121),Z6626,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4456 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5477 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1894,Z5980,Z1894,Z1894⟩,⟨Z2825,Z6876,Z2825,Z2825⟩⟩,⟨⟨(R Z543 u67 67),Z4841,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1363 u28 28),(R Z5576 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2078,Z6158,Z2078,Z2078⟩,⟨(R u126 Z3202 126),Z7237,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z791 80),(R Z5243 u117 117),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1553,Z5678,Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z6418,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3491,Z7806,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z847 65),(R (R Z5274 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1600,Z5710,Z1600,Z1600⟩,⟨(R u126 Z2391 126),Z6488,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1016 84),Z5424,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1762,(R Z5824 u117 117),Z1762,Z1762⟩,⟨Z2620,Z6720,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4699 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),(R (R Z5500 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1951,Z6030,Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z6916,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4869,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1421,(R Z5613 u117 117),Z1421,Z1421⟩,⟨(R u44 Z2151 44),Z6228,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3324,(R Z7357 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z5296,Z895,Z895⟩,⟨(R u80 Z1640 80),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2426,Z6530,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z305 7),Z3885,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R Z5442 u127 127),Z1060,Z1060⟩,⟨Z1818,(R (R Z5849 u117 117) u127 127),Z1818,Z1818⟩,⟨Z2669,Z6759,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z477 78),Z4777,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u57 Z1248 57),(R (R Z5518 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1997 7),Z6068,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z7047,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4889,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u84 Z1440 84),(R (R Z5635 u56 56) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u99 Z2235 99),Z6286,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3375,(R Z7594 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z5356,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5771 u56 56) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u80 Z2489 80),Z6572,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u71 Z331 71),Z4328,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1107,(R Z5463 u127 127),Z1107,Z1107⟩,⟨(R u99 Z1854 99),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2713 u120 120),(R Z6840 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z517,(R Z4812 u127 127),Z517,Z517⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5556 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2053 u56 56),Z6120,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3115,Z7175,Z3115,Z3115⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5206,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1498,(R (R Z5660 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u44 Z2257 44),Z6394,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3424,(R Z7745 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3776,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1000 84),Z5397,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1743,Z5790,Z1743,Z1743⟩,⟨Z2564,Z6666,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z367 71),(R Z4540 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),Z5481,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1899,Z5988,Z1899,Z1899⟩,⟨(R Z2849 u56 56),Z6887,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z548,Z4847,Z548,Z548⟩,⟨Z1370,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1370,Z1370⟩,⟨(R Z2082 u120 120),Z6168,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3209 126),Z7247,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z5251,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1558,Z5687,Z1558,Z1558⟩,⟨Z2332,Z6432,Z2332,Z2332⟩,⟨Z3501,Z7835,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5278,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1604 u127 127),Z5717,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2402,Z6498,Z2402,Z2402⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨(R u84 Z1020 84),Z5429,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 Z1794 99),(R Z5831 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2645 99),Z6736,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨Z443,(R (R (R Z4712 u56 56) u117 117) u120 120),Z443,Z443⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5505 u117 117) u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z1963,Z6040,Z1963,Z1963⟩,⟨(R u121 Z2960 121),Z6926,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4874,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1427,Z5618,Z1427,Z1427⟩,⟨(R Z2183 u108 108),Z6244,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3331,Z7376,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3627,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u80 Z1651 80),Z5754,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2434,(R Z6538 u28 28),Z2434,Z2434⟩⟩,⟨⟨(R u7 Z314 7),Z4024,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1074 u117 117),Z5447,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u44 Z1832 44),(R (R Z5854 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6767,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z481,Z4782,Z481,Z481⟩,⟨(R u121 Z1268 121),Z5534,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2013 71),Z6082,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z7056,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R (R Z4895 u56 56) u120 120),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5641,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2245 44),Z6352,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3382,(R Z7650 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z5362 u127 127),Z943,Z943⟩,⟨(R u65 Z1704 65),(R (R Z5776 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u108 108),Z6594,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),Z4372,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),Z5468,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1870 u108 108),Z5960,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2732,Z6851,Z2732,Z2732⟩⟩,⟨⟨Z523,(R (R Z4823 u56 56) u120 120),Z523,Z523⟩,⟨Z1337,(R Z5562 u117 117),Z1337,Z1337⟩,⟨Z2057,(R Z6130 u28 28),Z2057,Z2057⟩,⟨(R Z3121 u108 108),Z7187,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5219 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1535 126),Z5666,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2261 44),Z6402,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3430,(R Z7760 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3800,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1004 84),(R (R Z5405 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1750,Z5796,Z1750,Z1750⟩,⟨Z2576,Z6682,Z2576,Z2576⟩⟩,⟨⟨Z387,Z4561,Z387,Z387⟩,⟨(R u71 Z1161 71),(R (R Z5485 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1920 u117 117),Z5996,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6891 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u80 Z573 80),Z4854,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1376,(R Z5586 u127 127),Z1376,Z1376⟩,⟨(R u121 Z2112 121),Z6184,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7254 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z802 80),Z5258,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1566,(R Z5692 u127 127),Z1566,Z1566⟩,⟨Z2342,Z6446,Z2342,Z2342⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,Z5283,Z873,Z873⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5731 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2411,Z6510,Z2411,Z2411⟩⟩,⟨⟨(R u78 Z288 78),Z3864,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1025,Z5433,Z1025,Z1025⟩,⟨(R u99 Z1803 99),(R (R Z5835 u56 56) u120 120),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u99 Z2651 99),Z6743,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4721 u56 56) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1219 84),Z5509,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1975 u118 118),Z6052,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2964 121),Z7037,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4878,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1431 84),(R Z5624 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2188 u108 108),(R Z6254 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3351,(R Z7523 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1666 1),Z5759,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,(R Z6552 u28 28),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z318 71),(R Z4240 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,Z5452,Z1079,Z1079⟩,⟨(R u44 Z1836 44),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2696 84),Z6773,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4796 u56 56) u120 120),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1276 121),Z5543,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6096,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3047 121),Z7067,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4900 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1474,(R Z5648 u117 117),Z1474,Z1474⟩,⟨(R u44 Z2249 44),Z6360,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3388,Z7725,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨(R u84 Z950 84),Z5375,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1726,(R Z5782 u127 127),Z1726,Z1726⟩,⟨(R u57 Z2521 57),Z6608,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R Z5472 u127 127),Z1129,Z1129⟩,⟨Z1879,Z5968,Z1879,Z1879⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6861,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z535,(R Z4837 u127 127),Z535,Z535⟩,⟨Z1341,(R (R Z5569 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2069,Z6138,Z2069,Z2069⟩,⟨(R u126 Z3195 126),Z7222,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5227,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5671 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u44 Z2268 44),(R Z6410 u28 28),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3446,Z7771,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3823,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z1008 84),(R (R Z5415 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1754,(R (R Z5804 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2596,Z6704,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z405 1),Z4616,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1169 71),(R (R Z5491 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6896,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 Z578 80),Z4860,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1384,(R (R Z5595 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u121 Z2121 121),(R Z6194 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3306 126),(R Z7322 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z811,Z5266,Z811,Z811⟩,⟨Z1579,(R Z5697 u127 127),Z1579,Z1579⟩,⟨Z2347,(R Z6454 u28 28),Z2347,Z2347⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1585,(R Z5707 u127 127),Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6476,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1013 84),Z5421,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1759,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1759,Z1759⟩,⟨(R Z2611 u118 118),Z6714,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z424 65),Z4668,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1177,Z5497,Z1177,Z1177⟩,⟨(R u54 Z1936 54),Z6024,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2953 121),Z6905,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4866,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1391,Z5608,Z1391,Z1391⟩,⟨Z2131,Z6216,Z2131,Z2131⟩,⟨Z3320,Z7345,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z5290,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1637,(R (R Z5740 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2418,Z6524,Z2418,Z2418⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨Z1049,(R Z5439 u117 117),Z1049,Z1049⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5844 u56 56) u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2661,Z6755,Z2661,Z2661⟩⟩,⟨⟨Z470,Z4774,Z470,Z470⟩,⟨Z1235,Z5514,Z1235,Z1235⟩,⟨(R u7 Z1987 7),(R Z6062 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z7043 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R (R Z4886 u56 56) u120 120),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u84 Z1437 84),(R Z5631 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u99 Z2230 99),Z6272,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3359,(R Z7589 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z5342,Z915,Z915⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z6566 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z325 71),Z4280,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1095 54),Z5459,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u99 Z1848 99),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u84 Z2707 84),Z6834,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z505,Z4807,Z505,Z505⟩,⟨Z1288,(R Z5550 u127 127),Z1288,Z1288⟩,⟨Z2032,Z6108,Z2032,Z2032⟩,⟨Z3071,(R Z7132 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),Z5198,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1495,Z5653,Z1495,Z1495⟩,⟨(R u44 Z2254 44),Z6380,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3417,(R Z7740 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,⟨(R u84 Z997 84),(R Z5393 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1738,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1738,Z1738⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4472,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R (R Z5478 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1895,Z5982,Z1895,Z1895⟩,⟨Z2836,Z6881,Z2836,Z2836⟩⟩,⟨⟨(R Z544 u67 67),Z4842,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R Z1364 u28 28),(R Z5577 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2079 u120 120),Z6160,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3203 126),Z7240,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5244 u56 56) u120 120),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1554,(R Z5679 u127 127),Z1554,Z1554⟩,⟨(R (R Z2320 u46 46) u61 61),Z6426,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3495,Z7809,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z5275,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1601 u127 127),(R Z5713 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6492,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨Z247,Z3841,Z247,Z247⟩,⟨(R u84 Z1017 84),Z5425,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1763,(R (R Z5825 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2626,Z6726,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4700 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5502 u127 127),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1954,Z6032,Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z6919,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4870,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1422 84),(R (R Z5614 u56 56) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6230,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3325,(R Z7360 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R (R Z5300 u56 56) u120 120),Z897,Z897⟩,⟨(R u80 Z1642 80),(R Z5748 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2427,Z6532,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z306 7),Z3886,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,Z5443,Z1070,Z1070⟩,⟨(R u44 Z1829 44),(R (R Z5850 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2674,Z6763,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z478 78),Z4779,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1253 57),Z5519,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2007 71),Z6070,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z7051,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z4891 u56 56) u120 120),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1443,(R Z5637 u127 127),Z1443,Z1443⟩,⟨(R Z2238 u108 108),Z6288,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3376,(R Z7595 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5359 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5772,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u80 Z2490 80),Z6580,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R u71 Z332 71),Z4340,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,Z5465,Z1108,Z1108⟩,⟨Z1856,Z5954,Z1856,Z1856⟩,⟨(R u54 Z2722 54),(R Z6842 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z518,Z4813,Z518,Z518⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5558 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2054 u56 56),Z6124,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3118 u108 108),Z7176,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5214,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1499,Z5661,Z1499,Z1499⟩,⟨(R u44 Z2258 44),Z6396,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3425,(R Z7747 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3789,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5399 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1744,(R Z5792 u117 117),Z1744,Z1744⟩,⟨(R u54 Z2567 54),Z6668,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4543 u56 56) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1148 7),Z5482,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1902,(R Z5990 u28 28),Z1902,Z1902⟩,⟨(R Z2850 u56 56),Z6888,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4848 u127 127),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1372,(R Z5582 u117 117),Z1372,Z1372⟩,⟨(R u57 Z2089 57),Z6172,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7248 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z5254 u117 117),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1560,(R Z5689 u117 117),Z1560,Z1560⟩,⟨Z2334,Z6440,Z2334,Z2334⟩,⟨Z3503,Z7836,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z5279,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1605 u127 127),(R (R Z5722 u56 56) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2404,Z6500,Z2404,Z2404⟩⟩,⟨⟨(R Z271 u14 14),Z3860,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1021 84),(R Z5430 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 Z1796 99),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2646,(R Z6738 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z450,(R Z4716 u117 117),Z450,Z450⟩,⟨(R u84 Z1209 84),(R (R Z5506 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1971 u118 118),Z6046,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2961 121),Z6931,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4875 u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1428 84),Z5619,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2185 u108 108),Z6248,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3333,Z7387,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3629,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),(R Z5308 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u80 Z1652 80),Z5755,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2438,(R Z6546 u28 28),Z2438,Z2438⟩⟩,⟨⟨(R u7 Z315 7),Z4197,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1075 u117 117),Z5448,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u44 Z1833 44),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6768,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z482,(R Z4783 u127 127),Z482,Z482⟩,⟨(R u121 Z1270 121),(R Z5538 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6084,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3033 57),Z7057,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4897 u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5642 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2246 44),Z6354,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3384,Z7658,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R Z5369 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1712,Z5777,Z1712,Z1712⟩,⟨Z2507,Z6596,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z337 7),Z4380,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u118 118),(R Z5469 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨Z2735,Z6857,Z2735,Z2735⟩⟩,⟨⟨Z525,(R Z4825 u127 127),Z525,Z525⟩,⟨Z1338,(R (R Z5563 u56 56) u120 120),Z1338,Z1338⟩,⟨Z2058,(R Z6132 u28 28),Z2058,Z2058⟩,⟨(R Z3123 u108 108),Z7202,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z748 71),Z5223,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5668 u117 117),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u44 Z2262 44),Z6404,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3441,(R Z7761 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3818,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1005 84),(R (R Z5409 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1751,(R Z5798 u117 117),Z1751,Z1751⟩,⟨(R u54 Z2579 54),Z6686,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u1 Z389 1),Z4564,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z5487 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1921 u117 117),Z5998,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6892,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z574,(R (R Z4856 u56 56) u120 120),Z574,Z574⟩,⟨Z1377,Z5588,Z1377,Z1377⟩,⟨(R u121 Z2115 121),Z6188,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7255 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z803 80),Z5260,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1569,Z5693,Z1569,Z1569⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z5285,Z882,Z882⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5732,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2412,Z6512,Z2412,Z2412⟩⟩,⟨⟨(R u78 Z290 78),Z3866,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1032,Z5434,Z1032,Z1032⟩,⟨(R u99 Z1805 99),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2655 99),Z6747,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4724 u56 56) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1220 84),Z5510,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1976 u118 118),Z6054,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7039,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,(R (R Z4880 u56 56) u120 120),Z644,Z644⟩,⟨Z1432,Z5625,Z1432,Z1432⟩,⟨Z2189,(R Z6256 u28 28),Z2189,Z2189⟩,⟨Z3352,(R Z7526 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R Z5312 u127 127),Z907,Z907⟩,⟨(R u1 Z1668 1),(R Z5760 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2450 u127 127),(R Z6558 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4243 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u54 Z1080 54),(R Z5453 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1837,(R Z5862 u127 127),Z1837,Z1837⟩,⟨Z2700,Z6774,Z2700,Z2700⟩⟩,⟨⟨Z490,Z4797,Z490,Z490⟩,⟨(R u121 Z1277 121),Z5545,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6098,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3048 121),(R Z7097 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4901 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1475,(R (R Z5649 u117 117) u127 127),Z1475,Z1475⟩,⟨(R u44 Z2250 44),(R Z6362 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3390,(R Z7733 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5379 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1729,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6610,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4409 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5473,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1885,Z5974,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6869,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z538,Z4838,Z538,Z538⟩,⟨Z1355,(R Z5571 u127 127),Z1355,Z1355⟩,⟨Z2071,Z6148,Z2071,Z2071⟩,⟨(R u126 Z3198 126),Z7226,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5231 u117 117),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u126 Z1544 126),Z5673,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2295,(R Z6412 u28 28),Z2295,Z2295⟩,⟨Z3447,Z7785,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1009 84),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1755,Z5805,Z1755,Z1755⟩,⟨Z2602,Z6708,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z415 65),(R Z4633 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5492,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1925,Z6012,Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z6898,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 Z583 80),Z4861,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1386,(R Z5597 u127 127),Z1386,Z1386⟩,⟨(R u121 Z2123 121),(R Z6196 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7324,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5267 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1580,(R (R Z5699 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u126 Z2377 126),(R Z6456 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5272,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1590,Z5708,Z1590,Z1590⟩,⟨(R u126 Z2388 126),Z6484,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1014 84),Z5422,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1760,(R (R Z5820 u56 56) u120 120),Z1760,Z1760⟩,⟨(R Z2612 u118 118),Z6715,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4683 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5498 u127 127),Z1182,Z1182⟩,⟨Z1937,Z6026,Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z6906,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z599,(R Z4867 u127 127),Z599,Z599⟩,⟨Z1392,Z5610,Z1392,Z1392⟩,⟨Z2136,Z6224,Z2136,Z2136⟩,⟨Z3322,Z7347,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),(R Z5294 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u80 Z1638 80),Z5741,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2423,Z6526,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z302 7),Z3882,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1051,(R (R Z5440 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5846 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2666,Z6756,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z472 78),Z4775,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1239 57),Z5515,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1992 7),(R Z6064 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z7044,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4887,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u84 Z1438 84),Z5632,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u99 Z2232 99),Z6276,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z5348 u117 117),Z917,Z917⟩,⟨(R u65 Z1694 65),Z5769,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u44 Z2459 44),(R Z6568 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u71 Z326 71),Z4313,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5460 u117 117),Z1103,Z1103⟩,⟨(R u99 Z1850 99),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u84 Z2708 84),Z6837,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z514,(R Z4809 u117 117),Z514,Z514⟩,⟨Z1296,Z5551,Z1296,Z1296⟩,⟨Z2041,Z6114,Z2041,Z2041⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7134 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5204 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1496,Z5656,Z1496,Z1496⟩,⟨(R u44 Z2255 44),Z6382,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3420,(R Z7742 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3757,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),(R (R Z5394 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1740,(R Z5788 u127 127),Z1740,Z1740⟩,⟨(R Z2556 u117 117),Z6656,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4504 u56 56) u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1143 7),Z5479,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨Z2839,Z6884,Z2839,Z2839⟩⟩,⟨⟨(R Z545 u67 67),(R Z4845 u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1365 u28 28),(R (R Z5578 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2080 u120 120),Z6162,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3205 126),Z7243,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5247,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1556,(R Z5683 u117 117),Z1556,Z1556⟩,⟨Z2323,Z6428,Z2323,Z2323⟩,⟨Z3498,Z7810,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z5276 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1602 u127 127),(R (R Z5714 u56 56) u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6494 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R Z268 u14 14),Z3854,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1018 84),(R Z5427 u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1764,(R Z5828 u117 117),Z1764,Z1764⟩,⟨(R Z2634 u35 35),Z6730,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z436,(R (R (R Z4709 u56 56) u117 117) u120 120),Z436,Z436⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5503 u56 56) u117 117) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1955,Z6034,Z1955,Z1955⟩,⟨(R u121 Z2958 121),Z6920,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4871,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1423,Z5615,Z1423,Z1423⟩,⟨Z2171,Z6232,Z2171,Z2171⟩,⟨Z3326,Z7372,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3619,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z899,Z5301,Z899,Z899⟩,⟨(R u80 Z1646 80),(R (R Z5750 u56 56) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2428,(R Z6534 u28 28),Z2428,Z2428⟩⟩,⟨⟨(R u7 Z308 7),Z4017,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1072 u117 117),Z5444,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1830,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1830,Z1830⟩,⟨Z2680,Z6765,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z479 78),(R Z4780 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u57 Z1254 57),(R (R Z5529 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6072,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3029 57),Z7052,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4892,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1447,(R Z5639 u117 117),Z1447,Z1447⟩,⟨(R u44 Z2243 44),Z6292,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3378,(R Z7596 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R (R Z5360 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5773 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u80 Z2495 80),Z6584,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4355 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1114,Z5466,Z1114,Z1114⟩,⟨Z1857,Z5956,Z1857,Z1857⟩,⟨(R u54 Z2723 54),(R Z6843 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z519,Z4818,Z519,Z519⟩,⟨Z1328,Z5559,Z1328,Z1328⟩,⟨(R Z2055 u56 56),Z6126,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3119,Z7177,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z742 71),Z5216,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1530 126),Z5663,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2259 44),Z6398,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3427,(R Z7754 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3795,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z5400 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1746,(R (R Z5793 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u54 Z2572 54),Z6672,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4544 u56 56) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1149 7),Z5483,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1908,(R Z5992 u28 28),Z1908,Z1908⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6889,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u44 Z555 44),Z4849,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1373,(R (R Z5583 u117 117) u127 127),Z1373,Z1373⟩,⟨(R u57 Z2091 57),Z6178,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3231,(R Z7249 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z5255 u56 56) u120 120),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1563,(R (R Z5690 u56 56) u120 120),Z1563,Z1563⟩,⟨Z2336,Z6442,Z2336,Z2336⟩,⟨Z3505,Z7846,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5280,Z859,Z859⟩,⟨Z1606,Z5726,Z1606,Z1606⟩,⟨Z2407,Z6502,Z2407,Z2407⟩⟩,⟨⟨(R Z272 u14 14),Z3861,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z1022 84),Z5431,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1797 99),(R Z5833 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2647 99),Z6739,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z454,(R (R Z4719 u117 117) u127 127),Z454,Z454⟩,⟨Z1210,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1210,Z1210⟩,⟨(R Z1973 u118 118),Z6048,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4876,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1429 84),(R Z5621 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2186 u108 108),Z6250,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3339,Z7390,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R (R Z5309 u117 117) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1654,(R Z5757 u117 117),Z1654,Z1654⟩,⟨Z2440,(R Z6548 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u7 Z316 7),Z4212,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5450 u117 117),Z1076,Z1076⟩,⟨Z1834,(R (R Z5859 u117 117) u127 127),Z1834,Z1834⟩,⟨Z2694,(R Z6769 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u78 Z483 78),Z4790,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1271 121),(R (R Z5539 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2018 71),Z6092,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z7060,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5644 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2247 44),Z6356,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3385,(R Z7692 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R (R Z5370 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1723,(R Z5778 u127 127),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6598,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4392,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u118 118),(R (R Z5470 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1873,Z5964,Z1873,Z1873⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6858,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z526,Z4832,Z526,Z526⟩,⟨Z1339,(R Z5565 u127 127),Z1339,Z1339⟩,⟨Z2061,Z6134,Z2061,Z2061⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7216,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z749 71),Z5224,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1539 126),(R (R Z5669 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2264 44),Z6406,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3443,(R Z7762 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3821,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1006 84),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1752,(R (R Z5799 u56 56) u120 120),Z1752,Z1752⟩,⟨(R Z2584 u58 58),Z6688,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z4584,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1922 u117 117),Z6006,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6893,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z575,Z4857,Z575,Z575⟩,⟨Z1378,Z5589,Z1378,Z1378⟩,⟨(R u121 Z2117 121),Z6190,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),(R Z7256 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z804 80),Z5261,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1574,(R (R Z5695 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2345,Z6450,Z2345,Z2345⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3608,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),Z5286,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5734 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2413,Z6514,Z2413,Z2413⟩⟩,⟨⟨(R u78 Z291 78),Z3868,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1044,Z5435,Z1044,Z1044⟩,⟨(R u99 Z1808 99),(R Z5839 u117 117),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2656 99),Z6752,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z464,(R (R (R Z4725 u56 56) u120 120) u127 127),Z464,Z464⟩,⟨Z1222,Z5511,Z1222,Z1222⟩,⟨Z1977,Z6056,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7040,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z651,Z4881,Z651,Z651⟩,⟨Z1433,Z5626,Z1433,Z1433⟩,⟨(R u44 Z2196 44),Z6260,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3353,(R Z7568 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z5323 u117 117),Z908,Z908⟩,⟨(R u1 Z1677 1),(R (R Z5765 u56 56) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2451 u127 127),(R Z6560 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4244 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5456,Z1082,Z1082⟩,⟨(R u44 Z1838 44),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2701 84),Z6777,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z493,Z4799,Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5547 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2023 71),Z6100,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),Z7123,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,(R (R Z5650 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u44 Z2251 44),(R Z6364 u28 28),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3412,(R Z7735 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z5380,Z958,Z958⟩,⟨Z1734,(R Z5784 u117 117),Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z6620,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4420 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5474,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1888,Z5976,Z1888,Z1888⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6872,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z540 u67 67),Z4839,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1358,(R Z5573 u117 117),Z1358,Z1358⟩,⟨Z2074,Z6150,Z2074,Z2074⟩,⟨(R u126 Z3199 126),Z7227,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z5234 u127 127),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5676 u117 117),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2310,Z6414,Z2310,Z2310⟩,⟨Z3449,Z7796,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z5418,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1756,(R (R Z5808 u56 56) u120 120),Z1756,Z1756⟩,⟨(R Z2607 u118 118),Z6710,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4636 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5493 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u54 Z1927 54),Z6018,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2950 121),Z6899,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u80 Z584 80),Z4862,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1388,Z5602,Z1388,Z1388⟩,⟨(R u121 Z2125 121),Z6200,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z7326,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z817 1),Z5268,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1581,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1581,Z1581⟩,⟨(R u126 Z2380 126),Z6460,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40038 ok40038)
