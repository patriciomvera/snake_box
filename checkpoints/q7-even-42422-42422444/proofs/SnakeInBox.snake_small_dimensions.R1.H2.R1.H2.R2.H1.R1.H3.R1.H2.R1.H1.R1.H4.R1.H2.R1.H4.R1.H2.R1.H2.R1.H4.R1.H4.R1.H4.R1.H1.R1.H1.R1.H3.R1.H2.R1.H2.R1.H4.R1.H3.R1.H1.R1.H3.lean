import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s39423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260715) (lf 8560226089090658467876) (lf 90117)) (node (lf 53330676293649) (lf 1035944471588290644) (lf 53330676293649) (lf 53330676293649)) (node (lf 96114251527134608856825886) (lf 1103512759985618956) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202699612367) (lf 6125039685380314759180) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1663115) (lf 3490139) (lf 130854232637510) (lf 1663115)) (node (lf 12416508069) (lf 8265096193911231774748) (lf 12416508069) (lf 12416508069)) (node (lf 1017928978064244931) (lf 1103492971191943216) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1908841) (lf 7010483405318030360596) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 981870486713761803) (lf 10403094675) (lf 10403094675)) (node (lf 4362477615) (lf 105565330604086) (lf 4362477615) (lf 4362477615)) (node (lf 14832672909) (lf 738672804676943880) (lf 14832672909) (lf 14832672909)) (node (lf 8523817079) (lf 7674584207470803320854) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407060603027) (lf 954863185621057590) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 139651399532616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 114361557975048) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 999900282681540634) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138823) (lf 3391803) (lf 882796791127900198) (lf 1138823)) (node (lf 123708011454621) (lf 139647037456470) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551866527) (lf 1103489670912180246) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025212113) (lf 7674593209172499939340) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 647185) (lf 3482023) (lf 8191291221909447508030) (lf 647185)) (node (lf 10994520702000933650442) (lf 12215222326) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 56630687899719) (lf 134703328313412) (lf 56630687899719) (lf 56630687899719)) (node (lf 15168258218) (lf 7231916391796985692180) (lf 15168258218) (lf 15168258218))) (node (node (lf 10182836931262867980292) (lf 102266124582923) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959840803) (lf 9371954895824997842998) (lf 3959840803) (lf 3959840803)) (node (lf 7449731143) (lf 84667093172232) (lf 7449731143) (lf 7449731143)) (node (lf 1144050661371723958) (lf 999900282413105174) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1279039888305635348) (lf 954865381221548043) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136902151184565) (lf 15033172054) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 122052099489800) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7010510433512864399392) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 936842186350706730) (lf 2483134469)) (node (lf 15235063971) (lf 15033524320) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421881) (lf 134700912394272) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892579) (lf 1071957875780075532) (lf 1892579) (lf 1892579))) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 1008926174841929818) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 1103512766159634536) (lf 57729259970569) (lf 57729259970569)) (node (lf 909393) (lf 8560172037099036901396) (lf 909393) (lf 909393))) (node (node (lf 117108525670533) (lf 1409035) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996995749) (lf 119859250413626) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448521) (lf 855774093314916360) (lf 14027448521) (lf 14027448521)) (node (lf 1810621) (lf 8560289131788860375062) (lf 1810621) (lf 1810621))) (node (node (lf 8117288054694580748428) (lf 954868679756480523) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105016045559963) (lf 9371981940512506298464) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253801626) (lf 7010429357724455305228) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 909828290536620064) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3342667) (lf 882809992917844030) (lf 581639)) (node (lf 30239724199971) (lf 1144050653250650123) (lf 30239724199971) (lf 30239724199971)) (node (lf 9445602264933595545760) (lf 1103486373450989606) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214782563847118798886) (lf 5903633724897170210836) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 9060401163) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 981883680853770292) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 693635708220506120) (lf 1695947) (lf 1695947)) (node (lf 1666396739890462770) (lf 693636810684973078) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1319063) (lf 981883683873701940) (lf 1319063) (lf 1319063)) (node (lf 11437512784544503578662) (lf 126456722931776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 93463186325512) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708849987774) (lf 828755800259641370) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 86441664369572614550798358) (lf 981894675969933323) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953559197) (lf 134703328296968) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701915) (lf 7453160222693544607756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 936836688792567840) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 8191147093527231856678) (lf 155659)) (node (lf 10625756967207516225552) (lf 1144030862041055243) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691405487) (lf 134702523645972) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621479582) (lf 7010483400919983849484) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 1206973497100812292) (lf 3375457) (lf 1044949475108126800) (lf 1206973497100812292)) (node (lf 15637880999) (lf 1116978477548617756) (lf 15637880999) (lf 15637880999)) (node (lf 1459205866317692932) (lf 1103512762401538096) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121032777) (lf 8191075026037589147668) (lf 8121032777) (lf 8121032777))) (node (node (lf 12013723795) (lf 10470088732) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 109963377180726) (lf 12953460911) (lf 12953460911)) (node (lf 120960239353996) (lf 101165136265224) (lf 120960239353996) (lf 120960239353996)) (node (lf 8523800679) (lf 747680006213517334) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073901723) (lf 981884780365135883) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719541) (lf 119860995244116) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248672326) (lf 882809985133166600) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 8191210137324945391642) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3162431) (lf 936839987327451174) (lf 1204363)) (node (lf 123708011454609) (lf 1008926169741606923) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751548590) (lf 1103473178505953306) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 141302345490641) (lf 7453250294686092181516) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 647199) (lf 3424627) (lf 1044942872669372484) (lf 647199)) (node (lf 11745468587) (lf 12483657786) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 134703730999366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 855785094202769428) (lf 7449927759) (lf 7449927759))) (node (node (lf 12147925139) (lf 116559776374868) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 9372062982216054931510) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 747685501624123400) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 8191210135125922136086) (lf 25233924214) (lf 25233924214))) (node (node (lf 88521223397517) (lf 981886979388424203) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581241) (lf 17046683734) (lf 1581241) (lf 1581241)) (node (lf 1558297154224209946) (lf 1044949469739221000) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 8191102054232423186464) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 101166881488944) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1144037459110920203) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389089) (lf 1103478676735262756) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859747) (lf 8191210129628363997196) (lf 1859747) (lf 1859747))) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 15436447846) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101532530700077023240) (lf 720652908340805640) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449747505) (lf 1044916484390305812) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 136350985707640) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 136351925076026) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206673) (lf 792724797103849480) (lf 15101206673) (lf 15101206673)) (node (lf 1720444884563640414) (lf 7010483408616565243930) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8117414157133615890572) (lf 981890277923356683) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 102816351084699) (lf 139654620758136) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 7674512144379207122956) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 1071957877122252832) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205138888510980100) (lf 3375445) (lf 999903583229689918) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 1116987276057837596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1597507) (lf 1103496269055787046) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 7231799298206673846292) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 11879587985) (lf 94568470110236) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 123157382692916) (lf 7449600047) (lf 7449600047)) (node (lf 13893198019) (lf 792714901499052040) (lf 13893198019) (lf 13893198019)) (node (lf 2007219) (lf 6051252714582900473878) (lf 2007219) (lf 2007219))) (node (node (lf 1515669) (lf 12080701492) (lf 1515669) (lf 1515669)) (node (lf 105015777091751) (lf 116561655005256) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 101166881308680) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249067233) (lf 7674611231267590848538) (lf 17249067233) (lf 17249067233))) (node (node (lf 14966595743) (lf 13422911560) (lf 14966595743) (lf 14966595743)) (node (lf 7084401006900703232156) (lf 134705073340424) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 52232909938767) (lf 8781325796003048243212) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195173) (lf 8560226086891635212320) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 101166210400294) (lf 548883)) (node (lf 123705863954589) (lf 123154362794070) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691372703) (lf 1103503964429336596) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 7674566187574735667212) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3514795) (lf 1071984267011932264) (lf 95118293049477)) (node (lf 15637881009) (lf 9150593952646429409308) (lf 15637881009) (lf 15637881009)) (node (lf 14295834821) (lf 134703731900490) (lf 14295834821) (lf 14295834821)) (node (lf 136355080093896) (lf 7674584206371291693076) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7748434236364146507923) (lf 1116978477548142603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 9150539923744552026166) (lf 12953460881) (lf 12953460881)) (node (lf 5436465227) (lf 936831191234035720) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 7231916392896497319958) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539944263818) (lf 12214255627) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526455) (lf 126458065109076) (lf 12953526455) (lf 12953526455)) (node (lf 16711950549) (lf 999903577189629960) (lf 16711950549) (lf 16711950549)) (node (lf 3383707) (lf 1044919782925189146) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3375425) (lf 8560226090190170095654) (lf 1597603)) (node (lf 2885984291) (lf 1035947770123173978) (lf 2885984291) (lf 2885984291)) (node (lf 9371806279240076607646) (lf 134700509741082) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17248821457) (lf 8191147079233580695564) (lf 17248821457) (lf 17248821457))) (node (node (lf 1187975) (lf 3252619) (lf 1044949469739221062) (lf 1187975)) (node (lf 11745452195) (lf 13423181896) (lf 11745452195) (lf 11745452195)) (node (lf 44535120453701) (lf 134706147213382) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911055) (lf 1044936278552674324) (lf 16040911055) (lf 16040911055))) (node (node (lf 117110136283283) (lf 11543863382) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 9150449853951027707962) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 882793492458504200) (lf 1712209) (lf 1712209)) (node (lf 17249018089) (lf 8560172038198548529174) (lf 17249018089) (lf 17249018089))) (node (node (lf 121506572230805) (lf 1035930177937129530) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 9150593986731289870426) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 5534689831825006821388) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 7231916398394055458848) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 855780690921766960) (lf 11074183301)) (node (lf 12148056227) (lf 16643981319) (lf 12148056227) (lf 12148056227)) (node (lf 106115557171377) (lf 134701180829732) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616135) (lf 1044912086343794700) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731789) (lf 3539327) (lf 2214731789) (lf 2214731789)) (node (lf 846771849111306380) (lf 6863008549512073887796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638012101) (lf 101164465094664) (lf 15638012101) (lf 15638012101)) (node (lf 7047094321) (lf 8560226080294565445652) (lf 7047094321) (lf 7047094321))) (node (node (lf 10256777031044682629126) (lf 837768495797583924) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 9371846814931498893376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 91264163037192) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887615) (lf 7674566195271317061658) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228128799) (lf 12885426187) (lf 4228128799) (lf 4228128799)) (node (lf 846779546229620890) (lf 134700240912392) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843421) (lf 5682272791614206427148) (lf 1843421) (lf 1843421)) (node (lf 3326235) (lf 8191210140623480274976) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1138699) (lf 3539285) (lf 909834889216999492) (lf 1138699)) (node (lf 12282290339) (lf 8486313007608072929308) (lf 12282290339) (lf 12282290339)) (node (lf 5033746499) (lf 1103478677137915946) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 828747003763834900) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 819740897712504843) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 7379535399074901999670) (lf 16040468655) (lf 16040468655)) (node (lf 14832771275) (lf 81368558239752) (lf 14832771275) (lf 14832771275)) (node (lf 1859795) (lf 7010483406417541988374) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 1116991671687872523) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 1144024264971305032) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916741) (lf 909823886718533640) (lf 14295916741) (lf 14295916741)) (node (lf 17248821441) (lf 828759098794573850) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819095703) (lf 1144024264971190283) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956091) (lf 1103472078054785036) (lf 69823350956091) (lf 69823350956091)) (node (lf 105784551419033653416149022) (lf 828747003226963980) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 7674638258362913259556) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1044936279760633894) (lf 1138821)) (node (lf 12953329821) (lf 1138774) (lf 12953329821) (lf 12953329821)) (node (lf 105015911309487) (lf 1103472078725873686) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457250336) (lf 7674584201973245181964) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 909831583300108350) (lf 6346382602072256233604)) (node (lf 127555698213028) (lf 12081004596) (lf 127555698213028) (lf 127555698213028)) (node (lf 47833655337027) (lf 134706147819630) (lf 47833655337027) (lf 47833655337027)) (node (lf 15235375275) (lf 7674593213570546450452) (lf 15235375275) (lf 15235375275))) (node (node (lf 29139004465157) (lf 98967589650443) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 1144014369366655030) (lf 3959857203) (lf 3959857203)) (node (lf 5302214727) (lf 747682203089190920) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 882806692101259286) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 1144014369970962486) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 1008926169741606998) (lf 16711622839) (lf 16711622839)) (node (lf 1843401) (lf 936856480001851400) (lf 1843401) (lf 1843401)) (node (lf 3260681) (lf 738678304516898848) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 936849888971980842) (lf 1409359877)) (node (lf 6644097059) (lf 1144034160575987723) (lf 6644097059) (lf 6644097059)) (node (lf 175926223028256) (lf 1103478676466827296) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 909828289194442764) (lf 1859683) (lf 1859683))) (node (node (lf 1302667) (lf 3449251) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 1117009267364134996) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 1103512764146368586) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452495) (lf 8560145015501272629268) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12147925125) (lf 123156845821963) (lf 12147925125) (lf 12147925125)) (node (lf 1482805) (lf 116560715481146) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 999887084514967560) (lf 6510223433) (lf 6510223433)) (node (lf 2105565) (lf 1044917583901933590) (lf 2105565) (lf 2105565))) (node (node (lf 103914654638221) (lf 1144016568389681163) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371814563866) (lf 9372063002007264231514) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245001371) (lf 6124985642184786214924) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 8560081971703559094304) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3162443) (lf 936845484885590064) (lf 1105927)) (node (lf 12148056197) (lf 17046757502) (lf 12148056197) (lf 12148056197)) (node (lf 141300197695649) (lf 1103509463061299236) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808365607) (lf 8560226075896518934540) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288473609) (lf 102263641554955) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 8486340042399976734772) (lf 3288719399) (lf 3288719399)) (node (lf 1486230763019452426) (lf 936825693675814920) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 974899) (lf 6272586621870053474326) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 954862086109429812) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 1116998268757917760) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 1044926379994693640) (lf 5839151123) (lf 5839151123)) (node (lf 140204310257855) (lf 747682205236772890) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596059) (lf 1144019866924613643) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 134701314785288) (lf 12685107373) (lf 12685107373)) (node (lf 1810589) (lf 828744804203675660) (lf 1810589) (lf 1810589)) (node (lf 3490077) (lf 7674728328156437577760) (lf 3490077) (lf 3490077)))) (node (node (node (lf 614411) (lf 3490135) (lf 111063023042630) (lf 614411)) (node (lf 15503646887) (lf 8486340029205837201436) (lf 15503646887) (lf 15503646887)) (node (lf 14161584323) (lf 134702523875376) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 7674539170375017906196) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5570207763) (lf 954848888546885643) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 9150422830154240180278) (lf 12819226791) (lf 12819226791)) (node (lf 14832722061) (lf 1044916484389896200) (lf 14832722061) (lf 14832722061)) (node (lf 2040053) (lf 7674566193072293806102) (lf 2040053) (lf 2040053))) (node (node (lf 87421711769747) (lf 837769590141796363) (lf 87421711769747) (lf 87421711769747)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295802005) (lf 104465953177608) (lf 14295802005) (lf 14295802005)) (node (lf 3195139) (lf 882806692369694746) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 981901273039798283) (lf 1318945) (lf 1318945)) (node (lf 69823350956063) (lf 134699570216972) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862875) (lf 7453178237092054122508) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326247) (lf 999900283352629284) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 828755801064947750) (lf 155653)) (node (lf 10625612834976808796176) (lf 1117009264881107028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 96114251527134608588390430) (lf 1103464382010146836) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699612319) (lf 6272613637970259607564) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155085) (lf 3539291) (lf 936859785516154954) (lf 1155085)) (node (lf 15637733541) (lf 116558702215196) (lf 15637733541) (lf 15637733541)) (node (lf 1613893) (lf 1103496269726875696) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 7231844334202947633172) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013707411) (lf 1008892087498440732) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381430800) (lf 9150449851752004452406) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 120960239354052) (lf 747680004065902600) (lf 120960239354052) (lf 120960239354052)) (node (lf 8121147495) (lf 8191093041535610290198) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073885339) (lf 100064618528822) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076626847213796245654) (lf 14227783764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 122058139484168) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 1044936278955327514) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 3440955) (lf 7674728331454972461094) (lf 1204359)) (node (lf 12953329809) (lf 139646433148939) (lf 12953329809) (lf 12953329809)) (node (lf 140200551833775) (lf 134700241305622) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321425) (lf 8191102043237306908684) (lf 15101321425) (lf 15101321425))) (node (node (lf 253963) (lf 3506545) (lf 8560226103384309628990) (lf 253963)) (node (lf 1342097980609806346) (lf 1116992774689718326) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 56630687883331) (lf 1103503967650562116) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857051963562) (lf 792714902975676436) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10182981046450943836164) (lf 102266125246522) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840787) (lf 126456051843126) (lf 3959840787) (lf 3959840787)) (node (lf 7449862223) (lf 909811792090447880) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 1044936278686892054) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305635340) (lf 102263641784378) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1515701) (lf 1117015860944044118) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 127550328717320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7231871362397781671968) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 1044928579018211370) (lf 4630618117)) (node (lf 11476983971) (lf 1035951068658057312) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 1103503965234642976) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 855760899712466956) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 103915460059277) (lf 14631141466) (lf 103915460059277) (lf 103915460059277)) (node (lf 57729796874249) (lf 666609712007053320) (lf 57729796874249) (lf 57729796874249)) (node (lf 909361) (lf 909808493555925012) (lf 909361) (lf 909361))) (node (node (lf 117110136348821) (lf 1409163) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996995733) (lf 123157785346106) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101206735) (lf 909817289648668680) (lf 15101206735) (lf 15101206735)) (node (lf 140753864720572) (lf 6125039693076896153626) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 8117414157133615939732) (lf 105562176667712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399648923) (lf 9372063005305799114848) (lf 103916399648923) (lf 103916399648923)) (node (lf 990912328639266970) (lf 7231790286609372577804) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 936849888300892192) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3178833) (lf 104465953243198) (lf 1237127)) (node (lf 56628540137507) (lf 94568469676060) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602264933595480224) (lf 1103489671985922086) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214755541699262988326) (lf 6051207677487115059220) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10805715085) (lf 119855827861515) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 12080300084) (lf 7449468971) (lf 7449468971)) (node (lf 14698504387) (lf 720657306387382280) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 7453178242589612261398) (lf 2023669) (lf 2023669))) (node (node (lf 1515671) (lf 981883680853491723) (lf 1515671) (lf 1515671)) (node (lf 11437512784544503578646) (lf 136352327729216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 909820588183601160) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708313116862) (lf 7010528444612839030810) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10805829787) (lf 13422362631) (lf 10805829787) (lf 10805829787)) (node (lf 12685058221) (lf 16442245128) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001999) (lf 7674521151578461880332) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244321) (lf 999887084515278880) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 8781442903887011250214) (lf 286731)) (node (lf 10625756967207516209168) (lf 119855827861590) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691405471) (lf 1103486372243030036) (lf 106115691405471) (lf 106115691405471)) (node (lf 9371954918371161129118) (lf 7231844329804901122060) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 95118293082253) (lf 3408225) (lf 1071971072872398928) (lf 95118293082253)) (node (lf 12416589989) (lf 8265123215508996046876) (lf 12416589989) (lf 12416589989)) (node (lf 11953868501719538221060) (lf 134702926594110) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712016103) (lf 8560009907512451268628) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161207443) (lf 10469212171) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 9150485880549023481910) (lf 12953460909) (lf 12953460909)) (node (lf 120959836651660) (lf 882787994900283400) (lf 120959836651660) (lf 120959836651660)) (node (lf 8523800663) (lf 7674593214670058078230) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073868947) (lf 1008906381149601846) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 9150566961834990714964) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 104458302767112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 882790194058133530) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3244351) (lf 1044926379994955814) (lf 1597579)) (node (lf 8265006124671624773776) (lf 14630838362) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588751548574) (lf 1103478676064174106) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025113761) (lf 8191120057635816423436) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647215) (lf 3473779) (lf 8560226106682844512324) (lf 647215)) (node (lf 102815948431523) (lf 1144016571477246010) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217821735768226848774) (lf 134704133701702) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927727) (lf 882806691967041556) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295408787) (lf 116559776407636) (lf 14295408787) (lf 14295408787)) (node (lf 12148170899) (lf 7379562422871689527354) (lf 12148170899) (lf 12148170899)) (node (lf 14966972619) (lf 792721498568917000) (lf 14966972619) (lf 14966972619)) (node (lf 25233924200) (lf 882787995034877974) (lf 25233924200) (lf 25233924200))) (node (node (lf 103914654638235) (lf 1008908580172857402) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711688377) (lf 1144040757645852758) (lf 16711688377) (lf 16711688377)) (node (lf 1558295504352788506) (lf 1071971067906097160) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 8781397864592202580000) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 909828291610361904) (lf 10000375941)) (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 134702523777060) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 909804095509413900) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574581133446) (lf 3408255) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580123812) (lf 16644407416) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12101532530700077006856) (lf 747674506507681800) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 860241) (lf 7674755343157132083220) (lf 860241) (lf 860241))) (node (node (lf 47832446984211) (lf 139649520484363) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 139650460008506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322158224) (lf 101166210138120) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884563640382) (lf 7231844337501482516506) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302559) (lf 1008911878707740736) (lf 1302559) (lf 1302559)) (node (lf 855787295844221098) (lf 9372063008604333998182) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810651) (lf 8191020978444014092300) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 855771894828744736) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205138888510980100) (lf 3391829) (lf 1044939579503476798) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 1144008873822109724) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4765294659) (lf 1103503965637296166) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 675621312663830548) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027071633) (lf 810733703893778460) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (node (lf 14698537163) (lf 101165002031112) (lf 14698537163) (lf 14698537163)) (node (lf 2023651) (lf 6125039690877872898070) (lf 2023651) (lf 2023651))) (node (node (lf 1515681) (lf 12080021515) (lf 1515681) (lf 1515681)) (node (lf 105015777091735) (lf 981894675970048072) (lf 105015777091735) (lf 105015777091735)) (node (lf 186922681647172) (lf 855780690384781320) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249067201) (lf 8191120065332397817882) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671579287) (lf 1035937874518523976) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 134705744510984) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 5903651734897633214476) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 8781587015776552484896) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 909828290939273254) (lf 548899)) (node (lf 12953329823) (lf 123151745466379) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117047) (lf 1103509461987557396) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332689952801) (lf 8191075021639542636556) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10537246853) (lf 3539297) (lf 882809985267433534) (lf 10537246853)) (node (lf 101166882275492) (lf 126454307012636) (lf 101166882275492) (lf 101166882275492)) (node (lf 13490495621) (lf 134704134553680) (lf 13490495621) (lf 13490495621)) (node (lf 16040878283) (lf 828753600833699860) (lf 16040878283) (lf 16040878283))) (node (node (lf 1220629) (lf 1144000076319801372) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 12214517814) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465223) (lf 999881586956746760) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 792716002487304214) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 1035927978913873974) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526455) (lf 136353669906516) (lf 12953526455) (lf 12953526455)) (node (lf 1843413) (lf 1044939574134423560) (lf 1843413) (lf 1843413)) (node (lf 3178761) (lf 8560199061995336056858) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 792726997603581994) (lf 7158066364012550996100)) (node (lf 6644080675) (lf 1117012563415990362) (lf 6644080675) (lf 6644080675)) (node (lf 1581121) (lf 1103503964831989786) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 855785093665898508) (lf 15101206689) (lf 15101206689))) (node (node (lf 1302673) (lf 3375481) (lf 1044957166320730182) (lf 1302673)) (node (lf 12550791339) (lf 116559775973460) (lf 12550791339) (lf 12550791339)) (node (lf 57729259987013) (lf 1103496271471706186) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 855765297758978068) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 119858310889483) (lf 10537312389) (lf 10537312389)) (node (lf 12550824099) (lf 109963645616186) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412361) (lf 87965628104712) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712016057) (lf 909809593067552790) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914386186381) (lf 1116994971229945914) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576050203) (lf 126458467762266) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 5682263784414951669772) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326223) (lf 792721500045443104) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 882802288686039088) (lf 13221666949)) (node (lf 99517413499043) (lf 16644104312) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557105825) (lf 1103492970386636836) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616103) (lf 1071933684510670860) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473613) (lf 85770966892555) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580074636) (lf 100067638165556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15638077641) (lf 882782497342062600) (lf 15638077641) (lf 15638077641)) (node (lf 1657385142991847472) (lf 8781587009179482718228) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10256777044239291965446) (lf 837768490630152203) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424645268) (lf 116561118134336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933443) (lf 909818389160312840) (lf 5704933443) (lf 5704933443)) (node (lf 141304358756543) (lf 738675005982015514) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375612447) (lf 1035933476472012864) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 134700509380616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101304989) (lf 5903633720499123699724) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 8560145022098342395936) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106507) (lf 3359063) (lf 936856486981271620) (lf 106507)) (node (lf 15503515811) (lf 6863008536317934354460) (lf 15503515811) (lf 15503515811)) (node (lf 5570617411) (lf 134702523826218) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941351) (lf 7010456383720266088468) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1543675923) (lf 837755296490422283) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 7822257256844736544822) (lf 11745452199) (lf 11745452199)) (node (lf 14027415693) (lf 909808493555515400) (lf 14027415693) (lf 14027415693)) (node (lf 1859763) (lf 7231844335302459260950) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 1144013270459334708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 8265123239698251857992) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916693) (lf 936845484885409800) (lf 14295916693) (lf 14295916693)) (node (lf 1157564758855778496) (lf 792718201510559770) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14966579351) (lf 116557292945492) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 1103478675124649996) (lf 35738356211759) (lf 35738356211759)) (node (lf 105785658228184424395685918) (lf 7010456379322219577356) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227943) (lf 882806693040783396) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1071957877524906022) (lf 1204357)) (node (lf 15100813469) (lf 126452897726550) (lf 15100813469) (lf 15100813469)) (node (lf 105015911309471) (lf 1103473178237517846) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457250336) (lf 828753600296828940) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 139275) (lf 3285391) (lf 936853181466984510) (lf 139275)) (node (lf 127555698294950) (lf 1116991675178090548) (lf 127555698294950) (lf 127555698294950)) (node (lf 56629748359235) (lf 1103489673596534846) (lf 56629748359235) (lf 56629748359235)) (node (lf 15973761226) (lf 8191102047635353419796) (lf 15973761226) (lf 15973761226))) (node (node (lf 46731190509573) (lf 100067101958198) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187619) (lf 8265123229802647207990) (lf 3557187619) (lf 3557187619)) (node (lf 6375989323) (lf 765696601867108360) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 101165136658454) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236557) (lf 1144014369366392843) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 14630469718) (lf 16711622839) (lf 16711622839)) (node (lf 2040033) (lf 999906875724562440) (lf 2040033) (lf 2040033)) (node (lf 3293449) (lf 7674584212968361459744) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 999900283755282474) (lf 2483101701)) (node (lf 11208532131) (lf 15033171975) (lf 11208532131) (lf 11208532131)) (node (lf 1441187619047604256) (lf 134702523744288) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024067) (lf 936849886958714892) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433739) (lf 3473785) (lf 1433739) (lf 1433739)) (node (lf 103915728511147) (lf 1144030865128407124) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729259986953) (lf 1103503968455868496) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452463) (lf 882786895523250196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408773) (lf 123156846174304) (lf 14295408773) (lf 14295408773)) (node (lf 169328347856932) (lf 981886979388653626) (lf 169328347856932) (lf 169328347856932)) (node (lf 5436416017) (lf 1044923081459761160) (lf 5436416017) (lf 5436416017)) (node (lf 2105533) (lf 7674755344256643710998) (lf 2105533) (lf 2105533))) (node (node (lf 121506840682637) (lf 900825487650652224) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414162721943142426) (lf 126458870415456) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 6272559594774731063308) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 855785095008075808) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73735) (lf 3195211) (lf 7674755358550294872112) (lf 73735)) (node (lf 99517413499013) (lf 17046683659) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197630113) (lf 1103512761596231716) (lf 141300197630113) (lf 141300197630113)) (node (lf 56631493189671) (lf 8781587004781436207116) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957257) (lf 105562176487435) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 105565196386356) (lf 4228259887) (lf 4228259887)) (node (lf 1486237360290619402) (lf 999876089398525960) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 811091) (lf 828747003898052630) (lf 811091) (lf 811091))) (node (node (lf 12282224791) (lf 954862082686615563) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 119859653066816) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 1071947978161569800) (lf 14698586323) (lf 14698586323)) (node (lf 140203773386943) (lf 7453232287984164061210) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112407) (lf 954873081225707592) (lf 4228112407) (lf 4228112407)) (node (lf 12685107357) (lf 134701985955848) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 7010438364923710062604) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8191237162221244547104) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155211) (lf 3359067) (lf 114361557975110) (lf 1155211)) (node (lf 127005875364007) (lf 105563585773596) (lf 127005875364007) (lf 127005875364007)) (node (lf 15235326147) (lf 1103486374122078256) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963174) (lf 8191048004439824875540) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1812127763) (lf 85770967367708) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 7379562420672666271798) (lf 16040452263) (lf 16040452263)) (node (lf 14832771269) (lf 1071938082556772360) (lf 14832771269) (lf 14832771269)) (node (lf 2007253) (lf 8191075027137100775446) (lf 2007253) (lf 2007253))) (node (node (lf 102815008792731) (lf 864791193073483830) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802505322647) (lf 9371954905720602493000) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002017000365523092) (lf 107764488110088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 101165405093914) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749213) (lf 14228185172) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638576148527) (lf 1103496267310956556) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 7674539165976971395084) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 7674728330355460833316) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 828759099599880230) (lf 286725)) (node (lf 10625756950164884652048) (lf 1117009263874179083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 96114251522628260181950494) (lf 1103473178103300116) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621479630) (lf 6493974566855176880140) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 1071967774337515594) (lf 9887580933094851559428)) (node (lf 12416589991) (lf 9150539909450900865052) (lf 12416589991) (lf 12416589991)) (node (lf 46734143692867) (lf 1103503966308384816) (lf 46734143692867) (lf 46734143692867)) (node (lf 7047274569) (lf 720657308937617428) (lf 7047274569) (lf 7047274569))) (node (node (lf 14161191059) (lf 1008892084880637963) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 900819986804178998) (lf 11879702701) (lf 11879702701)) (node (lf 990906280788394124) (lf 765694402843820040) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8121147479) (lf 828753600967917590) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776339) (lf 100061329932299) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651826838) (lf 1117009263874195540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907479) (lf 127555697704968) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326211) (lf 1071957876719599642) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3506491) (lf 8191237165519779430438) (lf 1335431)) (node (lf 15100813457) (lf 139647305891926) (lf 15100813457) (lf 15100813457)) (node (lf 140200551833759) (lf 1103503964563554326) (lf 140200551833759) (lf 140200551833759)) (node (lf 17248821471) (lf 828755799320117260) (lf 17248821471) (lf 17248821471))) (node (node (lf 647179) (lf 3359091) (lf 936856480001867844) (lf 647179)) (node (lf 10994520702000933650442) (lf 1144014372453990454) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 56630687948871) (lf 1103509465208782916) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 7674638249566820237332) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 105564659515403) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282405043) (lf 136351656640566) (lf 12282405043) (lf 12282405043)) (node (lf 14027448523) (lf 936833390257324040) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161192) (lf 855766397270605846) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1279038238836817932) (lf 102260353220619) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622837) (lf 15435874390) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275530) (lf 936859778536783880) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 747685503771656224) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 8560226092389193351210) (lf 2483200005)) (node (lf 12013887651) (lf 1117015861950873696) (lf 12013887651) (lf 12013887651)) (node (lf 106115691421857) (lf 1103509462792863776) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007331) (lf 7453340366678639755276) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 15033794656) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101532530700077023300) (lf 675616911396012040) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449944145) (lf 936830091722801172) (lf 7449944145) (lf 7449944145))) (node (node (lf 117110136283269) (lf 136350985674872) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 9371954898024021098554) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 936838887815544840) (lf 15101206729) (lf 15101206729)) (node (lf 2089087) (lf 6272613645666841002010) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615939724) (lf 105558888153099) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399583387) (lf 136354877866086) (lf 103916399583387) (lf 103916399583387)) (node (lf 999919527894007962) (lf 666609715362562060) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 999900283084193824) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3244369) (lf 909831590682116158) (lf 1368199)) (node (lf 56628540203047) (lf 981879287236476956) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933327044768) (lf 134701315047462) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214782563847118569510) (lf 6124994653782087483412) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11879456909) (lf 123154362793995) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 1116991671688151092) (lf 4228243495) (lf 4228243495)) (node (lf 1663171) (lf 738671705165299720) (lf 1663171) (lf 1663171)) (node (lf 2007267) (lf 7674539171474529533974) (lf 2007267) (lf 2007267))) (node (node (lf 12416458901) (lf 1008905281637974068) (lf 12416458901) (lf 12416458901)) (node (lf 11437512780695877238806) (lf 139650862661696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 981901281160872082) (lf 936842186350477320) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1148553160883421374) (lf 765696603746287642) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10805829783) (lf 13422878792) (lf 10805829783) (lf 10805829783)) (node (lf 12685058205) (lf 134703730999304) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701911) (lf 8191029985643268849676) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 1044923081460072480) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 855785095410728998) (lf 548875)) (node (lf 10805829789) (lf 119852807929867) (lf 10805829789) (lf 10805829789)) (node (lf 140200686117051) (lf 1103489670777962516) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621381278) (lf 720652910891106316) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 10537279629) (lf 3440993) (lf 1044957171689521246) (lf 10537279629)) (node (lf 15637815461) (lf 119857237147676) (lf 15637815461) (lf 15637815461)) (node (lf 13490495683) (lf 134703329247300) (lf 13490495683) (lf 13490495683)) (node (lf 15638257865) (lf 828752501322055700) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013756563) (lf 10470121500) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 9371846809433940754486) (lf 11879686289) (lf 11879686289)) (node (lf 120960239304844) (lf 82468069883912) (lf 120960239304844) (lf 120960239304844)) (node (lf 8523800631) (lf 8191102048734865047574) (lf 8523800631) (lf 8523800631))) (node (node (lf 6862900449933387776138) (lf 1008906378532012043) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639157) (lf 123159530176596) (lf 12416639157) (lf 12416639157)) (node (lf 12618104419007622332438) (lf 909831583300042760) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 909811792090808346) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3309887) (lf 7674755353052736733222) (lf 1335443)) (node (lf 1335331) (lf 14630469643) (lf 1335331) (lf 1335331)) (node (lf 9371810785588751483038) (lf 134702523695130) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101305041) (lf 828759097855049740) (lf 15101305041) (lf 15101305041))) (node (node (lf 81605370723245044590002182) (lf 3506547) (lf 8560289157077627813956) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 12886310976) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821735768159698950) (lf 134705073340486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523735087) (lf 101165002440724) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339626131) (lf 11543830614) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550856883) (lf 8265006138411358617658) (lf 12550856883) (lf 12550856883)) (node (lf 16040714443) (lf 101165807435784) (lf 16040714443) (lf 16040714443)) (node (lf 17249018103) (lf 7674728322658879438870) (lf 17249018103) (lf 17249018103))) (node (node (lf 86322065875085) (lf 12483354682) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 1144050653250650198) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287405265141786) (lf 1044957166320730120) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 828755800662294560) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 936849889374634032) (lf 11074117765)) (node (lf 160531180961796) (lf 15435874315) (lf 160531180961796) (lf 160531180961796)) (node (lf 141300197744817) (lf 1103486373316771876) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273482311) (lf 936825693676290060) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 17047060606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399365) (lf 765688905285599240) (lf 14027399365) (lf 14027399365)) (node (lf 860209) (lf 8560199058696801173524) (lf 860209) (lf 860209))) (node (node (lf 47832447049751) (lf 819754097288069172) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 9372062984415078187066) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 855775192826560520) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 720660607472500762) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846491) (lf 1008911876090232843) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221082) (lf 134699569741832) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853149) (lf 8559955859918876213260) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 7453340377673756033056) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1188989884648439812) (lf 3424597) (lf 1071961177267748926) (lf 1188989884648439812)) (node (lf 10847144912193109417990) (lf 8043591149838238384156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5033730115) (lf 1103509463195516966) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 7674521155976508391444) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027202705) (lf 810733698323546123) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 136351522422836) (lf 11879702695) (lf 11879702695)) (node (lf 14698504387) (lf 855765297221763080) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 6493974572352735019030) (lf 2023635) (lf 2023635))) (node (node (lf 101165808402580) (lf 12080734260) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802505339063) (lf 1008916274136924232) (lf 135802505339063) (lf 135802505339063)) (node (lf 186922681647124) (lf 882802288551657480) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249018081) (lf 8560054946807259938842) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 1117002667811340360) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 1103463281961631756) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418639) (lf 6125012663782550487052) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309861) (lf 828753601907441700) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 936849888703545382) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 123154631229526) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117039) (lf 1103512760522489876) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818512) (lf 8560009903114404757516) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11610988677) (lf 3309923) (lf 7674728344649111994430) (lf 11610988677)) (node (lf 1044936280432230564) (lf 136349911810076) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14295801989) (lf 134705074077790) (lf 14295801989) (lf 14295801989)) (node (lf 16040878251) (lf 7231871355800711905300) (lf 16040878251) (lf 16040878251))) (node (node (lf 46731190509587) (lf 1144000075715018763) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 1035927976699150390) (lf 1466419) (lf 1466419)) (node (lf 6376005711) (lf 1044917583901540360) (lf 6376005711) (lf 6376005711)) (node (lf 17114800375) (lf 7674638250666331865110) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043618172539877081226) (lf 1116992772206690358) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184567) (lf 139652204838996) (lf 136902151184567) (lf 136902151184567)) (node (lf 1745097) (lf 107756837699592) (lf 1745097) (lf 1745097)) (node (lf 3211529) (lf 8560226083593100328986) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3440961) (lf 101166478835754) (lf 1089541)) (node (lf 2886000675) (lf 1117012562409111563) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 1103472079396962336) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821409) (lf 882806691430170636) (lf 17248821409) (lf 17248821409))) (node (node (lf 1433745) (lf 3408249) (lf 8560226109981379395658) (lf 1433745)) (node (lf 12550758563) (lf 14228488276) (lf 12550758563) (lf 12550758563)) (node (lf 40136939708425) (lf 1103503968053215306) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718415) (lf 7674701299961603538964) (lf 17114718415) (lf 17114718415))) (node (node (lf 12147990677) (lf 119858311290970) (lf 12147990677) (lf 12147990677)) (node (lf 12550824083) (lf 9371846811632964010042) (lf 12550824083) (lf 12550824083)) (node (lf 5436465225) (lf 909815090625380360) (lf 5436465225) (lf 5436465225)) (node (lf 9445854497302812360888) (lf 936831191234428950) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230797) (lf 1116994970222805003) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414164371814629418) (lf 136354072559706) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066955) (lf 5903624713299868942348) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 7674638256163890004000) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 7674728336952530599984) (lf 13221798021)) (node (lf 12148121765) (lf 16643981323) (lf 12148121765) (lf 12148121765)) (node (lf 106115288670369) (lf 1103496268921569316) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 8191264172823892541452) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 98965106622475) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 8043618184630142189620) (lf 1433647) (lf 1433647)) (node (lf 127557309112516) (lf 76970511663112) (lf 127557309112516) (lf 127557309112516)) (node (lf 974947) (lf 8560289130689348747284) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 864790088797028363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 9150539929242110165056) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 936839987327189000) (lf 6107619411) (lf 6107619411)) (node (lf 140204310388959) (lf 6272640667264605274138) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2080595991) (lf 1116998269764829248) (lf 2080595991) (lf 2080595991)) (node (lf 12953559227) (lf 134700912082952) (lf 12953559227) (lf 12953559227)) (node (lf 1810645) (lf 6124994649384040972300) (lf 1810645) (lf 1810645)) (node (lf 3391773) (lf 8781505950983259668512) (lf 3391773) (lf 3391773)))) (node (node (node (lf 221195) (lf 3408215) (lf 999906881764573252) (lf 221195)) (node (lf 12282355879) (lf 100066027552796) (lf 12282355879) (lf 12282355879)) (node (lf 6644359235) (lf 1103503965905731626) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365787996386) (lf 7231817312605183361044) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1812111379) (lf 864776894657298443) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 8264979114614571089974) (lf 12819226795) (lf 12819226795)) (node (lf 14832722117) (lf 936830091722391560) (lf 14832722117) (lf 14832722117)) (node (lf 1728691) (lf 720658408449245206) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 1144013269854748683) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 119860189937736) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804037) (lf 1044931877552914440) (lf 14832804037) (lf 14832804037)) (node (lf 3162371) (lf 7453277323980437848090) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 116554004594699) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 134702523580428) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658223678075989245982) (lf 7231817308207136849932) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260711) (lf 101166076182564) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 855775193363628070) (lf 1335429)) (node (lf 106113677893777) (lf 136348502523990) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551866551) (lf 1103478675795738646) (lf 140200551866551) (lf 140200551866551)) (node (lf 193520556703776) (lf 7231871351402665394188) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 253969) (lf 3408241) (lf 999903577189695550) (lf 253969)) (node (lf 127555698294948) (lf 837769597792239670) (lf 127555698294948) (lf 127555698294948)) (node (lf 47834058006599) (lf 1103503967247908926) (lf 47834058006599) (lf 47834058006599)) (node (lf 15973761194) (lf 8560036929110215540756) (lf 15973761194) (lf 15973761194))) (node (node (lf 46732801187861) (lf 100067101294603) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 7449731147) (lf 101165404733448) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 909828289865531414) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944730714125) (lf 864793387331960843) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 1117012562409111638) (lf 12953526453) (lf 12953526453)) (node (lf 2040009) (lf 1044942872669356040) (lf 2040009) (lf 2040009)) (node (lf 3326217) (lf 8560027928508030550048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 1044936280029069354) (lf 4630585349)) (node (lf 11476967587) (lf 15033491552) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 1103486373048336416) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024035) (lf 999900281742016524) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695883) (lf 3506553) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 1409110) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 1103509466014089296) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712428351662) (lf 7674728321559367811092) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14295670933) (lf 1409031) (lf 14295670933) (lf 14295670933)) (node (lf 169328347856916) (lf 12482953274) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510223377) (lf 792723697592205320) (lf 6510223377) (lf 6510223377)) (node (lf 2007261) (lf 8191291199919214952470) (lf 2007261) (lf 2007261))) (node (node (lf 103914386137229) (lf 900825483422728203) (lf 103914386137229) (lf 103914386137229)) (node (lf 11584834533905444192282) (lf 136354475212896) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 999920078253867210) (lf 6493920523659648335884) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 882806692772347936) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3244363) (lf 8191291214212866113584) (lf 188423)) (node (lf 810742502000967812) (lf 1144040758250029158) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7121298999747529801888) (lf 1103478676869480486) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808136231) (lf 8560289126291302236172) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 109960223064075) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 109963242962996) (lf 7449485359) (lf 7449485359)) (node (lf 12175256455500754599946) (lf 1044912086343319560) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 7010456384819777716246) (lf 811059) (lf 811059))) (node (node (lf 819742003734659206) (lf 98965106901044) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65425170161687) (lf 123158187999296) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295916739) (lf 101166478606344) (lf 14295916739) (lf 14295916739)) (node (lf 1153061708850118878) (lf 8191102050933888303130) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375596055) (lf 109960223178824) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 16443179016) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034775) (lf 7231799293808627335180) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490079) (lf 8560172043696106668064) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1269899) (lf 3391835) (lf 122058139484230) (lf 1269899)) (node (lf 8486322024707295297670) (lf 8486367050803601473564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161633475) (lf 1103489672657010736) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996326) (lf 8559982885914686996500) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5570224147) (lf 85767678558219) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 864791189785149494) (lf 16040583343) (lf 16040583343)) (node (lf 14027366541) (lf 693636807732150280) (lf 14027366541) (lf 14027366541)) (node (lf 2007221) (lf 8560009908611962896406) (lf 2007221) (lf 2007221))) (node (node (lf 120407194837147) (lf 864791188308672523) (lf 120407194837147) (lf 120407194837147)) (node (lf 7010591510958326464662) (lf 126457259802696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641470535) (lf 12348604424) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 909828290133966874) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293663) (lf 14227767307) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216705591) (lf 1103503963892465676) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 8191048000041778364428) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 936838887815823396) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 792724798580326438) (lf 548869)) (node (lf 10625756967207516225564) (lf 1144030862645379156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691405495) (lf 1103478675661520916) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 828750301761896460) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 9887580933094851559428) (lf 3342687) (lf 999913478834339920) (lf 9887580933094851559428)) (node (lf 15637815463) (lf 10469687324) (lf 15637815463) (lf 15637815463)) (node (lf 11953868501719538221060) (lf 1103509463866605616) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500755017) (lf 7674566191972782178324) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403111059) (lf 10469212167) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 8043681236124437119030) (lf 106114751783085) (lf 106114751783085)) (node (lf 114362766885004) (lf 792716001010696200) (lf 114362766885004) (lf 114362766885004)) (node (lf 8121147447) (lf 7231871356900223533078) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194820755) (lf 981884783385329718) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653868811560468630) (lf 8265123246295321624660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 130854232637448) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3522875) (lf 909818389160575014) (lf 1597575)) (node (lf 15101075617) (lf 1008926172358901850) (lf 15101075617) (lf 15101075617)) (node (lf 7084410014100092207262) (lf 1103509462121775126) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321377) (lf 765688907164893196) (lf 15101321377) (lf 15101321377))) (node (node (lf 385055) (lf 3391859) (lf 999906875724578884) (lf 385055)) (node (lf 102816082665643) (lf 864793394579767354) (lf 102816082665643) (lf 102816082665643)) (node (lf 98530627489893313900199942) (lf 1103512763743715396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735143) (lf 8560081965106489327636) (lf 8523735143) (lf 8523735143))) (node (node (lf 10537312403) (lf 109962706092043) (lf 10537312403) (lf 10537312403)) (node (lf 12550840499) (lf 139650191573046) (lf 12550840499) (lf 12550840499)) (node (lf 14966989007) (lf 738678302235164680) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 7674701301061115166742) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1279039888305586188) (lf 981886982408585274) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711622837) (lf 16643981398) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275482) (lf 999913472794427400) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 7674593220167616217120) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 882806693846089776) (lf 4630683653)) (node (lf 15235113123) (lf 1144037459715145824) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389105) (lf 1103473179177041956) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859779) (lf 7674701295563557027852) (lf 1859779) (lf 1859779))) (node (node (lf 1695903) (lf 3359103) (lf 1695903) (lf 1695903)) (node (lf 103915728511117) (lf 1117015864433901664) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532526851584983048) (lf 693631310173929480) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449944113) (lf 999880487445512212) (lf 7449944113) (lf 7449944113))) (node (node (lf 7822230220957683957892) (lf 136350985551883) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 126456320278586) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027399313) (lf 765703198936973320) (lf 14027399313) (lf 14027399313)) (node (lf 69826438225983) (lf 828750302701420570) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8117414155484147122316) (lf 981890280943468608) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911211163) (lf 139653412798566) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 7453151215494289850380) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 1044936279357980704) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1188959098322862084) (lf 3342673) (lf 936853188446388286) (lf 1188959098322862084)) (node (lf 10846928735012479320070) (lf 11544002588) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602263833815416992) (lf 1103492970520854566) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777123) (lf 6493929535256949604372) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14026940557) (lf 136348502523915) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 119858847760436) (lf 7449468967) (lf 7449468967)) (node (lf 1794251) (lf 747678904554258440) (lf 1794251) (lf 1794251)) (node (lf 2007251) (lf 8191048005539336503318) (lf 2007251) (lf 2007251))) (node (node (lf 1319061) (lf 12080021511) (lf 1319061) (lf 1319061)) (node (lf 101717107957927) (lf 9372062987713613070400) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1044928579017981960) (lf 1744981) (lf 1744981)) (node (lf 17249067257) (lf 7453250302382673575962) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819112095) (lf 13422362635) (lf 12819112095) (lf 12819112095)) (node (lf 12684992669) (lf 134704133701640) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001951) (lf 8559964867118130970636) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178789) (lf 7674755349754201849888) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 882806693175001126) (lf 286739)) (node (lf 106113677910173) (lf 119856096297046) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372719) (lf 134700107087892) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144036915530023070) (lf 7453205258689818394636) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 11611021453) (lf 3490145) (lf 1071978769453793374) (lf 11611021453)) (node (lf 15637880997) (lf 123155772080156) (lf 15637880997) (lf 15637880997)) (node (lf 14295802051) (lf 16443179078) (lf 14295802051) (lf 14295802051)) (node (lf 16712016073) (lf 738671707447132180) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161240211) (lf 1116978478555529244) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 116560447045686) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 909809593067159560) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 8560036930209727168534) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 12214919222) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136901614297269) (lf 9150593983432754987092) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101239497) (lf 936853181466918920) (lf 15101239497) (lf 15101239497)) (node (lf 3547567) (lf 936833390257684506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8191291208715307974694) (lf 1597587)) (node (lf 2617548835) (lf 14630871130) (lf 2617548835) (lf 2617548835)) (node (lf 9371810785588483047582) (lf 1103486372645683226) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101304993) (lf 792710504929165324) (lf 15101304993) (lf 15101304993))) (node (node (lf 1187979) (lf 3539315) (lf 1044946171204288582) (lf 1187979)) (node (lf 12550774955) (lf 1144019870012129344) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 134705744511046) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 936849887495585812) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108525670547) (lf 11543429131) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 105565599039546) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 855771894291628040) (lf 16040845519) (lf 16040845519)) (node (lf 16712130793) (lf 8191237156723686408214) (lf 16712130793) (lf 16712130793))) (node (node (lf 103914386186389) (lf 12482723851) (lf 103914386186389) (lf 103914386186389)) (node (lf 2039993) (lf 123159932829786) (lf 2039993) (lf 2039993)) (node (lf 122610379350219) (lf 1071978764487606280) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 765699902281170976) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 999900284157935664) (lf 13221601413)) (node (lf 11611185315) (lf 15436177510) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744801) (lf 1103489671851704356) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273482279) (lf 999876089399001100) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1140957193) (lf 3506559) (lf 1140957193) (lf 1140957193)) (node (lf 846773498580123788) (lf 1144050656337707128) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 128107132035269) (lf 792710503452475400) (lf 128107132035269) (lf 128107132035269)) (node (lf 663601) (lf 8191291198819703324692) (lf 663601) (lf 663601))) (node (node (lf 10256632915856606773254) (lf 819754091852234763) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 109964048269376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 882796790993436680) (lf 5839167571) (lf 5839167571)) (node (lf 141304358887647) (lf 7453205266386399789082) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2214846487) (lf 12886007872) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 134700106678280) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305045) (lf 8781316788803793485836) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 7674701306558673305632) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188989885118226438) (lf 3490133) (lf 107764488126532) (lf 1188989885118226438)) (node (lf 88859811120685952352403462) (lf 98966515908636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6644342851) (lf 1103512761730449446) (lf 6644342851) (lf 6644342851)) (node (lf 135805324288167) (lf 8559964871516177481748) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 936845490254913676) (lf 819740903148535836) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819243183) (lf 139650057355316) (lf 12819243183) (lf 12819243183)) (node (lf 14027415749) (lf 882786895388639240) (lf 14027415749) (lf 14027415749)) (node (lf 2023603) (lf 828750302432985110) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1116991672695062580) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 13422477384) (lf 135802102669479) (lf 135802102669479)) (node (lf 186922681532436) (lf 96761721257992) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249018049) (lf 8781415875692177211418) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 1144024265575612488) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244527) (lf 1103469879031496716) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364418591) (lf 6272586616372495335436) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162407) (lf 747687702794911780) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 999900283486847014) (lf 1106053)) (node (lf 10805813393) (lf 1106006) (lf 10805813393) (lf 10805813393)) (node (lf 140200686117023) (lf 1103469879702585366) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818464) (lf 8781370831999322030092) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 11611119757) (lf 3342691) (lf 8560172060188781084734) (lf 11611119757)) (node (lf 127555161342116) (lf 139648446742556) (lf 127555161342116) (lf 127555161342116)) (node (lf 954873085387358340) (lf 134705745166440) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040681643) (lf 747678906701889556) (lf 16040681643) (lf 16040681643))) (node (node (lf 46732801122323) (lf 98967590330420) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 1116992771199778870) (lf 3691421747) (lf 3691421747)) (node (lf 7449747535) (lf 720660604922314760) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 855785094336987158) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 1116992771199516683) (lf 1286173) (lf 1286173)) (node (lf 1515703) (lf 9372062998708729348180) (lf 1515703) (lf 1515703)) (node (lf 2040021) (lf 909834881834975240) (lf 2040021) (lf 2040021)) (node (lf 3227913) (lf 6493992592248802672672) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3506497) (lf 909828291207708714) (lf 872488965)) (node (lf 3422871587) (lf 1144034161180262490) (lf 3422871587) (lf 3422871587)) (node (lf 175926223028272) (lf 1103473178908606496) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005126304) (lf 101164465569804) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1695889) (lf 3424633) (lf 8560289163674697580624) (lf 1695889)) (node (lf 6862972516324592599178) (lf 1035944474071318612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874311) (lf 1103509465611436106) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718383) (lf 8191210134026410508308) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295474325) (lf 123156846141536) (lf 14295474325) (lf 14295474325)) (node (lf 6863008549520194945170) (lf 8265096210403906191418) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510223439) (lf 936836688792256520) (lf 6510223439) (lf 6510223439)) (node (lf 2105589) (lf 999881586957139990) (lf 2105589) (lf 2105589))) (node (node (lf 88521223348365) (lf 1144016568994218042) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629402) (lf 139652607492186) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066907) (lf 6051198665889813790732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 8191147090228696973344) (lf 3195157) (lf 3195157)))) (node (node (node (lf 882795696851353733) (lf 3490121) (lf 8191237171017337569328) (lf 882795696851353733)) (node (lf 11611185285) (lf 16644137080) (lf 11611185285) (lf 11611185285)) (node (lf 141300197695665) (lf 1103503965503078436) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365639) (lf 8191291194421656813580) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 2214731785) (lf 100064618266635) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 102266661453876) (lf 3288719403) (lf 3288719403)) (node (lf 1663051) (lf 909804095508938760) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 5903651740395191353366) (lf 974931) (lf 974931))) (node (node (lf 10671546515) (lf 900818890580885556) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680279) (lf 12885606464) (lf 34638307680279) (lf 34638307680279)) (node (lf 5839151171) (lf 999890383049900040) (lf 5839151171) (lf 5839151171)) (node (lf 140204310388927) (lf 828753601236353050) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112411) (lf 1144019867529101376) (lf 4228112411) (lf 4228112411)) (node (lf 12685107381) (lf 134701180551176) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 6493929530858903093260) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 882793492593016864) (lf 3440925) (lf 3440925)))) (node (node (node (lf 352267) (lf 3424599) (lf 1044942878038360132) (lf 352267)) (node (lf 15503581351) (lf 102265050841116) (lf 15503581351) (lf 15503581351)) (node (lf 13624713411) (lf 1103509463463952426) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 693635711173345300) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3422724115) (lf 954848891969896476) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (node (lf 13624713357) (lf 999880487445102600) (lf 13624713357) (lf 13624713357)) (node (lf 1108019663920054450) (lf 7453205264187376533526) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957989897410068490) (lf 837769595309211702) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 9371927884122838220872) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803989) (lf 1071953475719790600) (lf 14832803989) (lf 14832803989)) (node (lf 3187075) (lf 855785094605422618) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843104918) (lf 981901276059746388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956087) (lf 1103486371706159116) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 693631313126834188) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 936849888569327652) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 8191210143922015158310) (lf 1597573)) (node (lf 123705863938193) (lf 136347495612427) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866543) (lf 134702523662358) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321437) (lf 747674508655378444) (lf 15101321437) (lf 15101321437))) (node (node (lf 385041) (lf 3457393) (lf 1044939574134489150) (lf 385041)) (node (lf 1400875) (lf 864791195556511798) (lf 1400875) (lf 1400875)) (node (lf 56630151028807) (lf 1103509464806129726) (lf 56630151028807) (lf 56630151028807)) (node (lf 15973564586) (lf 828759098391920660) (lf 15973564586) (lf 15973564586))) (node (node (lf 46732801122309) (lf 100067101990966) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691405347) (lf 123157516910646) (lf 3691405347) (lf 3691405347)) (node (lf 6375989319) (lf 882790193923571720) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 936849887629803542) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 954865384644313146) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1144034160575987798) (lf 12953526453) (lf 12953526453)) (node (lf 136354475966664) (lf 114354578571272) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178765) (lf 828753601639006240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 909820588183830570) (lf 1409392645)) (node (lf 12013838499) (lf 15033171979) (lf 12013838499) (lf 12013838499)) (node (lf 175926222913568) (lf 1103489671583268896) (lf 175926222913568) (lf 175926222913568)) (node (lf 1594330349826490402) (lf 1044936278015803404) (lf 1594330349826490402) (lf 1594330349826490402))) (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (node (lf 103915460059301) (lf 136350985551958) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120437257) (lf 1103509466953613406) (lf 44535120437257) (lf 44535120437257)) (node (lf 909417) (lf 8191237155624174780436) (lf 909417) (lf 909417))) (node (node (lf 99516339626117) (lf 1409159) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347742228) (lf 1116994970223034426) (lf 169328347742228) (lf 169328347742228)) (node (lf 12396644407632502259728) (lf 101166075904008) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007229) (lf 8560226081394077073430) (lf 2007229) (lf 2007229))) (node (node (lf 6936696433977169445004) (lf 954868683179196480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105016045559979) (lf 139653010145376) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253867162) (lf 828743704692031500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 101165807747104) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3260747) (lf 8560226095687728234544) (lf 319495)) (node (lf 1368103) (lf 1144050653854679160) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 134702523793446) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798918) (lf 8781650055176219508748) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 116557292929035) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 116560312827956) (lf 3154468903) (lf 3154468903)) (node (lf 14698537163) (lf 675621309442588680) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 7231817313704694988822) (lf 679987) (lf 679987))) (node (node (lf 1237141) (lf 98961818288139) (lf 1237141) (lf 1237141)) (node (lf 65424633159703) (lf 9371954901322555981888) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 882798990016725000) (lf 14295916691) (lf 14295916691)) (node (lf 1153061708850118846) (lf 6494019610548032061466) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6375858207) (lf 981894678989979720) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 134702925594632) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034767) (lf 675616914617319436) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 909815090625691680) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1400971) (lf 3440987) (lf 127555697705030) (lf 1400971)) (node (lf 11879637157) (lf 109961632350236) (lf 11879637157) (lf 11879637157)) (node (lf 15235375299) (lf 134701986136112) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 828750302298767380) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10134659219) (lf 981870489734168604) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 8265006136212335362102) (lf 1450033) (lf 1450033)) (node (lf 14832771213) (lf 720658405899026440) (lf 14832771213) (lf 14832771213)) (node (lf 2023543) (lf 8781370837496880168982) (lf 2023543) (lf 2023543))) (node (node (lf 102814874558611) (lf 900819990092513334) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641470487) (lf 111063023042568) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260675) (lf 936849887898239002) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293661) (lf 14228217940) (lf 53330676293661) (lf 53330676293661)) (node (lf 96111964126363120197550110) (lf 1103509461450686476) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862815) (lf 8781343810401557757964) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 1044925280483328036) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p39423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea43d688c111621e4c424924da49a129a931c0e524c3019417680caa4bf12fc29f525b83ae01d492d525d86b6464292dc0fb06b6476292cc0370111495e8ed87fea4ab036428c9246a4a3144402d847124a1494e02d9251897212a2927c6330a95493600380688f671ecc05644058e8e1012925c05b02a149268ed8864a48f12ec3bec05b0ef949163d480aca487461413448a7918a229c370523b80b648ea037d1a300dd490606b923f80b601ba91ec169038548ee01d8066a473035c16c9190a46f016c8d2406b80b601aa8c8c05b237222143fb8267001e00148c851b980b61e6c3e291b8a35b46b413652358e8e100a8ccc015015a46643bc4803910a200a919c1f106fd48c6064854a908322c4420522f847a0b3a427c82f109d1e1e3c380aca45b1eac056522b8072016c06b819900d21edc0905229a41610fa913d1dd0405489602d80cf010a01a4911d1db0f45488607d814ea43f15542ee85a6a43b07b490dc2ef08590a8603b82a0a4330fc421b5217919620864628820a42b016c06b81cf0406053c909d1b10fc5484644d8800a41f1c04906c5e11039472e03d80e5058a472a905c8b7106948264428780a30302b48c080688f1b1e344375207a22a185a902c7010e4d480e465887d918a21f245bc8b9116d1ec63d880aca40321e444888ce90d7231443551ff86320cf28fec39706fd20c621b881f9062207a8fdc27f06fd47e68b5833aa3ef1c2c2f2874ca3eb0c6419d51f383da10c2035c4c1007a01aa8f8c815107622fc86251ef902a20ec45f8728a3db06dc23351eb863a0ff41db41b781c606da463c8c9118e45ba3dbc7b711861e528f4c31923cf0edc40f88c911661c9a8f2c5290195478e297860a913f02cc05c889ea3af0c648eb51e1854602b48cc87fc8ff723043fd51df846a197413747f391621fca8eec7e323b722c43cb51cf80be473a8ecc05d015a46bc0aa51d7867644f41db51d59192207a8e9c0c7086147468b58726a39f00e403351cd863245b68b687268f43230c3d051cb809a02628dfc07700be08d48df82a323931fc48e3c8c30ff946b68d687f2a353088423347ef80be46fa3c3c7a911821e7a3c1c84f015a1e1c3d947778fde1fdc3bb87830f2621348d451c58f5a02b23bec0ad0f521eb43bb877d0f2621248d4d1a900d5470e4588848a3831fdc442884ca37f08d413451bd88e2160c25651bb81f646aa8dcc0670006053a403c08506061e844618806a36f02048dac525019546ce8d780aca35746ac05651b191621f028d7c7c1235b22c43d651ab8f5e43fc0a7480b8f06202a8d4c007095106de03d81b7113d1ef646087bca34f017401d80d7234b019c8d1c0ad230346043c951a191361f3a8cfc8450fbd46368c687eea33b07540a7519b91821fba3e5c8c30f9521164608844a333230c3d55197889610b28cac7cf1136217a8c9c7df0409064603e81908f871f0c44d87f4a323053c033918f8f7a46364608792a317230c3db51898f061fda8c3c0df040546163fb80ad0f061ec20cac07d0329460e11a8266832b041c0ca4805860602b4402918191821ea244fc04b01311e2e3c5889ea2ff433439250d180fa0652215c70121a110a621580c5085145f6063842c903b14e434491188f1f1e3c40e513da27a207a890c3e10bb244828bdc56d10de1ca43c6c78d117945e63c8914ca2ef1c048b787918f22231a8bac08d0a1945ce0b881a0a2e321bc18c878d10260cf28b7c7010e9944ae895881ea2db0cf48b5c8b5101f23144075169916a1ca28b0c6fd22c11e2645b8789106a10da439c8730f231e444598728a2cf0bfc21b51658a9e15b28b1c70f094216228b0c3250699457e064860ca2bb044c19e515b8dbe0cf28acc7010e51455e11f8032a2ab07fc30b48318f2220c28a9c86d0ad9454641b878d111e185a8a7c5510b4d4536386874ca2970f6c09a9146a29310e41b18831102f232440b51478df20c9c1d3834ca28b18548a1c86b118a222a8a0c1ff0871204640884390f1220d289fc8c7227b2324406513b862e0cf289cc6fb064e04f41a651378b961d0a454c8a90dc144d63eb886d917221b243dc87b11921f4a899c7150ebd44c64408891104944be434912d919221ea895c8c9116544a60b88a66a24f232443951258fae448e45c8810a243087404681c4a1b31b9486c511f87c21d0a88ec2f5056d446e2e584e70a05446639291178c2a445645b88b91119444e3b38734a2231c341fb8360a21f153c2b5510d847a0afc15b510b881a0f32884c6fd073a0f741a5510787b20f42414c8c1105144163b5910387be1d0a880c84b21ff226c3e150fd87ae0c9c1a54241817a030c019423f847e090437b50fb8a5e032a87cc1050ac943de2e88508a1eb149c879c1e90c0d43c6017847908f6051c1a286f6a1df174428650ed816202fc11550eb8c5643a6293854aa1cf031411550e588a6438e0748312a1c304a412980328c531c5438d86908c430bc435e46098c5218843a146058c12031c30250df8dce43762ec83e70e85436e37390d987c2435e2ec8742a1ab090c15b50d38dea1bb40f581ed0701434639390cf8e96433645990cb9192231a864c7050e51431e087818ea18b1c1c39450c38aba157c01950c18db20cea85fc31d07da0ed285ec24305e609f285dc5dd0aaa169285cc4a10989) (ReplayFast.packedGroup 6 0x4c3a93cc1e901d649e2880c05d0b0622bc8808154a63b067c043531b85b610d41ff5319807a03642608068a62f190434d531585b610d43d8882d07fd4c4e2e981c8a62300f425a930f89524c369368068a61707ac083818ca44b0434193818ca3af10d40e880668aa7076c1ad814e824b489416f823500b601dc01c81c101e61e4c3ca877523361fec8c591830fde0a84388835906b618ec8eb83b7024a208c2a9888ea61306340c8810f0b794c1e3fb8268a60b06e43a15303807601a296dc03725b51ff632487fca6030b1c3a152ff8bae1d0a97ec2ef06254bee1f2834aa5f3174428152f78fda1e0297ac4bb0caa01b48c68268a5e70d6c3d587c304cd4bc68df8268a5df0d6c07991830f86053a229c45b08a61d0a976c88f10fe1692975c5d903854ba62ee8204a5cf08bc91d92e5a31a099a8e0d1c104d54b8e192834aa5c3145442c52df80c607c4065445188a21d0a96ec037097e01a49118086a5b7066c04352d985e20c4a96bc447084d464e3de9192a5ab0b1c18952cd885a10bc1ed92cca557033c95552d38baa1d0a968c0e5058a0c4a967c42f259b0cb41e852cb8816032a964c2ef03ea49ea87dc1f521f51fae11882a30fd60932963c6bd258b190435052c388d6129a07fc0ff02b948260f8806324114b0610280870f421f8295fd243092d4af601b819b00cd4ace29792b2a5770dec1b986f6a1f70bf487d51c1a38212aa95cc7b90f454ade320867aa56b477410252b38eb64a72958c31907694abe8fa913d07694ab61aa8426a55700dc93352a98676203c953c833086d4a9687f877ea5470b243a152a18b06055294fc85923254a7617e86bca537188c2a552998ea61d0a946d28d084d4a5e350864904b94a561d88426a52708fc12e5291a3b601a2947c6350e854a3617e875ca5170324213528987c2070a943c8630a7d4a1602680e3059206e404c52838eb60bf42175281808a093292fc879112d496e3de919c8f4b03ec0e687a30f3e1e948d887c90fca053c0b9820306aa0ec42198426a4b347a43d15255a3b648fa929c00523d149360e681990072019a925d18f24cd491641c8438a48711ec23c86f6a473499c8c7919ca4570bf43a8842ea44b036416b803b04620a8c910c7ff23d3476c93347eb8fd61ffa403c8870c290e160698041100d0df61be86ef0709477e13691bfa38212a2056c1dd0159201e03988068f0f01cc3c351bd80be490a8d6c05f2359469e38391e8a1e3014c87850e180f249523c1c5190f051dde03087769193073c8d348c582724382152c2e10549230e06d925e918301e492648b985ca496a458c06123bd22be28d91bc915b03d491548ab80e64892454c1cf250122960e7924a9143073c91c489b8a26494a44cc07324b1224616f91be80db016c036406980b601a20b9c07502e5099e02f8266811301cc04442a380ee0a8a0bac07502e905de03a81768953018425444d980f21362253c061094d12b603084ac89570184255426b80be09aa137c05f04dd09b602f826c82ab01740aa415180ba05420a9c05d02a5053e02e814e89b701e426d408780e6021a26ec07909b9223e45c88a890ef22e443b48539172214a40dc8b910351f5646287d48ef722c43bd47eb91621faa3dcc8b10f71216646092448eeb23043ba483b9182216241cc83b1071209e41d8826902b20ec40a47db90761f6a0f0c89103c1221e448888e910322444404879912221e2437c89110dd215e44888568fb322443ec485591422262417c8a110a91f7646487dc8c7f20bc31f4885905e221a433c82f10cd1e1644287848fdb22143f647e591361f923bcc8c30ef120fe461883e8fd3230c3f446e1915e1b8244bc8ad0dc1225645586e08fbb2294370463f912e18fa3c2c8950c7d07863ee81e0802b1e1400a47818f0200523bfc77f00291dee3bd80148ef31de400a47758eea0052033c0d700b6019a8c1c05f2305467607d805d233943d60e690f4a28f0f5c8a3513987ae44e288ec07f2239444e37c9112a21b01fc88650eb81d643aa1a7c6fd069d0d4637e835084fb019413e42b780fe0ada86ac07f21a90576031815c813301ec04c457b8df615ea1a6c6fd06990d4e37e835286971bf41a547358df21cd2863c07d218d063e03e818e831b01f40c6419380fa064a87ec6fd21f942f603290bca4231da43a1520985fa47928e7c7e30405019e9138066a1eb01d407a819902e51ff632380328f2f1e5c45888090605070606c91ce837f07043a081be8f830b6c06e843506050a9603b81d707660a940b947ab83ae017c1ad92208c5718ac87a40ad8ffe1ff445888c30f821eac05681508f9f46c441540ad8bd202b2152c2a524221f3a416c8851059119639c874108bd1176232873b08b9218641788608f9323043e45185a30a09ba042c07301a6010404247f7802a48243fb528181e6053a93fc07d03de49ea93ec159022109a602f82688f5f1ebc056527b81da49e629380ca8f0f1e1c04452778612032a3ddc89b0f7549d621a8202a4e701dc8ec527186b646aa937c0cb01ca03a40e4526d908a1e4a3c1c05b00f21e0c928526b8f96211a934c00324cf016c03352658f2648fa909d2130411493623884dca35b46b4056518385be460a8d7c0ed235d216e461885aa35f01fc17580ca9093016c92647ad815a46bc0a847a9815a)) (q (ReplayFast.packedGroup 6 0x1bc437a8248a9170f641e65489845e521e1738268a52314fc9488864a90b210442e54838d62190433a54818e3a1d7aa3fc2dd01a64712a3ec5b721a151ee04c947987b6435aa3bc5a302ed51d603b80751aca0f1c692440583be0ba4202547383aa03ec0aa547181c606a404c447f88fe1bdaa37c0b1015e11dc0298032a8db0b7c137546b82160572a34d34d0e55519e0d79390a8cb21b441a546382024342a30c21128a95176a2e8824a8bf05bc1db53ad87aa4eb2a2ec8810b4d068e43d81a2a8b70f543a154598e361d72a2bc7030e4950b63b891028daf1b5c36c942ca8ab174c31b5453871a4ed2a12c71d08265092a28c1e72799513e1d58a0ea89b139c285544b8bc21692a24c3e7012e0b3aa23c3f708714b16040807f258951166a5900f096a4042a21c717141f1dbc39a4949804201ec03f830b04aa0b3249ac25506a518662ed86188043008449148e9a24e162a010c0210b3623a248fc08100fe1bac35048e9923e2522010c91f00422522282c3dd069500863b7802107c21be486b402191d224d401083a90a0a02f405c807d141e181ca224935810201f42ed89350b96170249ac021075224d4040859700f600ac00c9443092e5106a208506944b17641f08a158ede1be43a149358e2a283c50a85e11449008649a80bd017602e4010807d04324c9295ec1cd257951160b88f80926b0ea42828934a88302f4057854a926b02f405c860700fa24ec474893502e217747c045058ede0ea4a2087350b96020403d941d09a61344282541d817a02bc040807b2839510e3b7868f0e69510605e80b9010201f437687150c1a1712a1fc22708cd50f6865874a8a8b020403d802b00321512a1dc56d10de225aa11c76b0e8524c62ec850892571a943a5491f923e24c4495831d0e0e508a738ce7f1ce2066c6df54358b8e50d2a11c08100fe1ca445a9423010201f42a68551264624d2498c931123d50e645a880f23fd24c62ea807b00fa24c447483e1026e071a498d427126a05c486288b510fa164c49d921f1261151628585090a8a125aa19d1ef067947c61f0807b00fa50ca6f6d1f1067937466e88ded06b637caa1bc8b5101e47d2a1ac08100fa17e42e054338ba608840e254318aa215b2a13c08100fa1724a13542f902621bc8b2542d8ada0cf4a15c81510e150a603d807f059d509e2ad85c2a84b1dac3b046678cce1bdaa10c1711eed3a061f18e80a63f146498f4e8184aa0b42739ce811ce5503638394209d035034740819d1c11508e45386390d4139ce7398f48a83f507c1b1542186c61ca4a0fc78f117d4dde37e9376a83b152c284541b8bc2169aa0cc03700d2488c44c541784321182a0ac07b00fa174c10d81c4a8271e342b64dfb833e06646fd5411a58e1a7a9cdc3df2735503e3a084669ce739cc0cf8df2a81b06640cd8dc0a817463c0a746db8daa1b6c2c45409848a091c37b54078bba501643e888b0c2d500e03b82d70f615006313860ca7ff017c1178774a7fb1474238865d09594fee07d87aca7f301e428d8858a7ef034c06e8cc8a7eb04e41a953f383da0f1c0c653f18e121d2a9f7c0e927db079c06553eb81d24fa60f480ca85730bac15c93e7847a0ada9f2cfbf2092418c0f382ef0896109a463c8c711654f8e02a92bea7c34f34065807d07a11e2e3c588baa7bf4d3486253dda61a129a9edd2030b4d4f6607580e31b914f5e28984b9261a12aa9eac037010d4f4e2d184dca7a31db43a153cf83aa03ec0b953cd80fe0bd406553cb81e603ec6d953c9821a43429e3c7790f291eb602e87aca4af495c15053c5846a0a829e1c05500654f063b4875ca77f190c38f86f6a77b0c3c1ef808f059d4eee16b823105454ee6290865109514ede0f5810702b946ce0e791b302a54ed619283e506994ece0f683c705ea109a9d8c3c722394ebe8918834a75b101c19683caa2f30ff48bc53ab8bb2025c0e453a985de10c29d3c52f0c410e9e1d3834ca6670fac99953a583f2185a9cec54f27394e8e2f291f72743185c9cfc887119d4e768fb856d10da23329cdc30b08cd4e6609a834ca72f09541a55395827a0e7c1a653938b9e1d0a9c8c10103194e3e3ea888aa71b0bd4217538b8a5e1af29c4c09705a54e1e2f08616a70b0c9c1e845ad8bd616b29c1c54f10d615aa9c0c55b0af54dfe1f883b8a6fb18d40e1537b873e0d4a9bcc5cb012e060c0e3537787ba1d0a9bac325069d4dce1ee834ca6e3208c89191fea6df0abc883536d844211829b5c3eb07994d562e59354a6cb17349b2536990fa17849b3c88b0c294d960c185bea6c717842d453618906446a9afc07500f24cbc8a9c55122a621fa9aec2f508594d6e0a0857aa6b314c430a53578ada15ac0898483039214340fc85310c394d5627385bca6a7156c2de535187b21d0a9a7c7050e524d3690584388423087c10880caa69722dc8625349823a06929a3c4e70dca1a6a9a2d1d50fa54d0e157869ca6830abc1e5533f86320eea99ec30b08bd4cee03a8073267307fc0d15337a43e4cd6998887ea66707e42305331916e1ca21dec31d07fa0ef2997c5510b5547ce17a83c723e54cb602f884d23864624995d1c5001609a2994c0790a3a2162993c07b01c6032a992c5d922420f84065807b03894c8e2e585c28cc3198444ac85511294c860ea81d903ae3ca298fc4710976) (q (ReplayFast.packedGroup 6 0x5a4a9655338d4e0fdc9f8552faa5a19f4257950102d218b460686310e8618cca978e84aa6302fc01190d107b6063aa97ccf100c639ac06b81dd0c22176c05f84ef09fa3b0c6e280790a3600dca638e772a5e4c240cb92c0aa5f33c406b80631cd6019474b80c1016201641d883d507b20f041898eb31d460d6c98a552d895e009c00b84972a5a12bc06180b10af254bc9278e7eaa5f018ca64552d99da15e46758ead09723abaa95c57529fd531e06b94c6aa53030405f87710ed210baa93c51f00b207742c188e124d3036416c88590f5a1e4c9345525995612fc6505259846a46f23f7c2df0fdd226692c8898aa47076c92e48c7918e4812a90cd212a1b0f640c6449f85b208bc24f54fb8162005ca7d449f8f0e022424f87a30fe609a26a3c06505b20b5c6a354f38e0e3b3e8e8913a981b009c00b86fb092d19f633e8c0d29e63b3c31181691b053b3e606867d29e63b3ca8681690b2612c46768d7aaa1b3034a79950caa37060c19683cc9d9f53cc76755198e3a5282a79c67d181a546425a84bf090653cc311951aaa3319f460684af004e005ca8c862302d2164c24b94c120e547be8f791feaa3f3f0c25c8fbeaa3b3f5c25c8fd8aa3705a483e5519895e164ca8c50578522415aa8cd4ff02d241d2a87d0730c4641d233ec67d147953ce0b49504a9b7019476ac6410d5e19fa49bc3e7126d3b3e60681691af93afe45a880f2275303633e8c0d147933b625794fe981b30346768ec529863af62578eb5804e005c73d4ced981a3b1c3119500981b12bc06180b119da12e425d8c0d1da24a6c76a4c0d99da12e42578c0d292a3b3c25c8eaf1d220ea41488eb51d4930362578ced096a12e40138017181a188c75e8e7b8b26125a606cc0d1d9e3afc319862d0c623a2427794f31cf6536c2de857129fd53ce06b84fd1b96531e0cd94f299ef463c452447380ca339c16c829119d108e611c82370fb90d7e32e82e7238a470c256801108ea11cc8ec835f06b21c943ee88b299db33ac676816b19c533b667b84af004e005c67686230b26531c67a4ced80c6337c0e7806519ce33dc5e7867d095e030c05f805921662394508860d0c0e29142cf84a10b02161c24e855b14861c6ca4a8cf5096e037c39288b50c821bdc33f83150eb6229c676823905ca0d6c8c2467d895e030c05886110a7219f4a8795178a9633d2a87c6112a1d54562598d98aa270a3c6a2550f8cfa12bc06180b10a96543a86bc6fd21ad215e42b88bcaa23243c0ff89d4aa1f14e4a86c1691b01541e42d87f090130b9492e467d8cfa05a4a83467d8a7212bc06180b1101219f425d8ed38a963b4233ec539095e030c0588ed28cf319f43758678901314e425780c301622024769c54b1d892026a838539095e52544048e91851e3a42404d50b00ca3a6401d8ecf05b23ad421980d9060647a44044eb580ca3a6416c80d9045e018c73680bf02d63a1c0e788a1247649741aa87931d6a466c94182690cba3b4aa85c2911d49303601380170df6125c6065509806e4692a83c539095e030c05895070a963abaa83c4af2166167c2bc84af0a725254a82d07b2a0712d48395501895e5252a7fc027002e125aa7ec00d095953ee0de8098a9f315e424b54f7824653d62b3859ea9e700dc95cd259010d3d360cf92b89bef37dc7a6819d1c1937de0cf81991bed53c63c6910ea9df1ef40a753018a024c02a76c7010e9153ae273869aa3670d6c17291b2a9d3025c28654e780c605b2a72c22f291d538e859859ea9c3481c39554df87b610b2a6ec1d527f5536e05f8023031e51e486854d9828e05b2a6bd1b102a550e6a1c872aa9a753146718cc303363382a62d4c51992067468b54c5833e066466352b9810e4ae4091549780e601e466884f71afd42cea4b90b30e66534c2cb84af004e005ca628d7d092e5302a62c4af004e005c25c84b129895356a608d7ca9a742cc34789e4a9a34f1c03454bf9afa12dc6c2530f802600149874d1580c6345425b8d0ca95f34ec25b8d32a1670ebca4b94af2166030c05f91130c1952bea5f80c3018202fc1d79113295e10bc2ce89ef29a226ec1fb860d20d1444e38a9112a99f044ca64c1f902d9529e1ed94a6a97f0eac3b7949729921cd438b94b52166533ca5f907ca9a316744bf54bf80ca52fc80b54cf8b3a27aaa66c03d00d21224a65c83f0f295326a4b8a3d0d1e14e44f254c7892e530aa62c4971af5530ea6184b9097e3aeaa61ccf1096233baa60c4b9097e41baa5fc655211952f638c8395141d42cea5e90b309863682a5ec4b9096e36b2a5dc31725514c462359310a9730fac1c354b5818602fca5a54b787ee407aa5ac7150c1952ce13787c302a9274e4e983f714b952c63a68807900e233aa57c0c1017e0194031837d0e320e0c507832d085952b61fb914d295710dca54c83911a14eae1f393aaa94f17340c181c2a93f4ffca4f88588f6f048c3db9266a1af0f9486b54a5881a0f5423154a38b9a1d0aa50c06500c610741968386a93b019403183250705525e2ce8597075e5274a4b549f87e60d82a4ec0c3017e181c0588027002e152c24b911aa937153c8b194998c2a449c4445497a10e525606180b10a95524e032806308260df2424c799109612e442454918d2e1a6433a531b83a24c6aa47c2d923791dde3bb8268a29307540eb9148a91b) (ReplayFast.packedGroup 6 0x5c04c8cef1ac20af429c85351ade239416c87ae99df037c0318d0d039e03cc0a891b10fc61efc8e380651aa202fc011807705be08d43d682a10a660ec4102818d0332348224fc19f093d338e058801705820262670c077046a1de266fc03f093f034404341ab817e008c0d583c103190d7e1af8d7d02d6127c2e88cde893f05946be835f093e05ac6cf8d3301be018c68681cf0c2203cc0328d5100b2338c10287e3236222a42a9835519c1338e1af80631a1a073c24f8d9f00ca35446be81650162005c0cb819f19aa02643678d6f057a35841cb92ef19c354a46c54cdf82ca35f41af86111a66127c6cf80df10ae2f8c3a1485780c634340e780f300ca354406080bf00b2215c10287e30fc246c43e588a90aa60d546c58441084e0ec41e090f51a41215e0cf8cd5017e02c40118017032e0664a9080988b0b067c960449f86be127c2cd8da30d12294a24fc49f06bd131e0688f4c893f1a042988d7d099220bc45d872b072e1ccc31885d100c634340328d5117c626541ad8d8b0e86030405f8441084e0f644a2435f895e030c058854b1afa0ebc6cf8d7d00c634340b58d33093e184c47285150afe161406f81cf00ca35442578a4506be120c25e878b0e4a22cc11c86910c960a44a478d6e893f059408984af018602fc6d090b30a72181c2cf8a450ab61724382857b09060d7e344872510ae131a0b2c4af018602c40b2854b06be127c66f8d7d1af612c46c04cdf893e0d7c6704cd39a6234dc2588d328f171e2c6ca8d9f097a368a3c5cce51b3a12c46d4467d896235521a3ccd90962334a0decd6d096235ca0b2c35f093e06f41a3867d1a660594678467d8cfa33bc0b28d308cfb19f4319816919c519f62588cdf02ca34da1a3c1bd06be127c6be8d7b1a5a12c43198d80837b1e2c308835f093e19f40e9834717ba33ac6be8d7b0a3e12c42358d810c5a33cc67a8cd119d253ec0de83e31d2933d63d38059004601cc06880430f660b9416f8d791aba021c0cb819b27e63472679cd7d00c634242c1851f018603044278885095a17cc325865d0e8a1af46c3434786be0d1c0b48cf099d318c43a14347893e0d7c1a3862d19c1339e0318d0b09623442672c4b72a290d1e24f835f08e619f43c583470e8618c4670c16919bf530c67a447382d22f3a1a3c06308e60d1c0b48cde88e712cc6734347868e0a3c67c43478b06176c0fc87410e7618dc28f81d30c2233e4670829109e611cc1a381bd1d2911ce6728ce919e6037403c847299f305a467c4ce199c20a440b48ce899c3037416c8ce099cf05a46774ce1817e008c49683e707b20f8c74a818d1986338403993fa8f170d7c0328d4b02d2339a1afc06506be1e2c80881691d2d1e2e3c5803d09820d7c33e80bf1cfa3a2c308862d0c6618c474780d703a639ac7568c8f0e863a4474a834921fa0f8ca3394fb1cda3dec0cd8e369d2b008c00b8593028d3a4606b8e909cd739ac0b48ec89d23065c7364e6b81ae18c43168611018202fc0318169181e39aca9b87431d223a641488ea3114239b492e8eb306aa065c21383d71d293a66607845108823a8c7378eb29d2b02c400b80991b8a018c735953701ae0fa4736925d03363acc1e08e769d23018c7359537181e035c06080bf285a0f641488ea3114249741aa84271d653a3e74281691f7d3a2ea808e7d8f1612fc1af907b02d23b12737c35b114139b695a92669ccf1e4c933478b893e0d7c83781691d750d7e25d84b9096a19f424f84af018602c47338e6d2a0a152c032900f0b06077428f80590c663ef42cd80d711c2549c50e835f0e561e2c3694e6d8cfa127c25a84bb1cce01940b48e951d820a44a938ea09cd30a4482a4e6780c63c640b48e6899f718cc7de449faa5a05a424f453b80c6074c0ee8cfe899701946aa80df1a51127e33e8e8f0a3e54b42578c0d0bb6030405f80b100ca016429d8cfb0ba2127c0ee85830996399c25d8ed11d3a13bc27e86330c623b346e68e8b0e8601e406794c724d246cc73e8ea71d720f04228831327564c22733c51f00ca016467a8ce719f213bc32a8cf3115e11c4732c8471cc7216c26c44cb8cfa3a3ca96853b19f6127c2c184830d021ccc73184cb105e22ec3958a1c9cc754b433e8e8f0a7633ec24f858303ba147c03282911cc2398c27e84f71d323a947698eca9cc7019402c8dc91b7236f42778dc700f249a2730c0cf006e226224fc06319be39b425d84fd0c6639bc6d88e6103a6127c1488e66893f018c66f80cf006e12ec73780651cca016424f828f1cc533ee29d8e8f095e19f40318cfb0b0652547364cfb8a7619f4747851f2a5a12bc032806319f612ec76194951cda3a640ee8e911b9213dc76582911d4a3b4e03c805924d13a4625794951d22542a228c45708a13a46067803700ca3a6402c849f1d213b0e06180b11da533ee06180b12a2d11ce0328ce7045e11cc0318cdf03ba01643d988850be646f43a280c30182192c35386bd19f514ee74784b92a5a12dc67c84730e6619f40318cdf0b0607740328ce70a3e12bc29d86910c960a3c9968ce5095a08bc00691bc9d1f54b433e952f2a6a3b1467884c31d9254dc39980631cd6077428a80db00ca3a5c25780591d8647143f986910c960a3c134822f1d1d54e61178266aa6f019474b82d905223a8a761c07300f2371427b8ec2aa6b)))) (q (q (ReplayFast.packedGroup 6 0x154c7e581fb032e12146fb93f3031a3ebc1d893c4890b05941af81251f7e01947d281c10f2a1fa401c84851fca14d626184c11fc213f47eb448580ca3e94242828f1f311216117824c83f7018c77a80f300ca3e940e087930f2a462c3d080d90072048c2b381fb1fc214d47eb84c1090a3f940438e0d051e3e649ff807909e63f7a29ac4fd010e38320fdc4af004e005c29884bf092e5472092c16506be00e4257806500c617c4092853503f6029c0e781d11e363c2479a8f13097e130c29c81c11e563ce43c987950e66466c8c594ff0ace048c00780f704ce50342c98a4483f70d7c0b280d7007212bc032806312ca41ec8148f3520b203cc0fd81c092cb0d7c0b280d7007214e47364535824a0d7c06b81650072018c29a853912ca33d478d49658a6a14e41af84c3024a059406b803919ea018c1488f388a6b04942f8835f02ca41ec0318f35039e03cc06b8039095e499c0fdce6d0f2a18448c581230ace0ebc2cf4173839e03cc06b803900b21e4c3ca87990f7a21648c587e5114a048c10285670c22178ca7141258be20d7c0b280d7017e02c403280630046005c0cb819f033204948148f351c9a3e3c0e78099031a0ec40b991cb057a3ff4820923b045e0b7c92b4173804602fc0c683b100c63cd4032902920b233cc0e0925d0f26426c3fd93f3278a4102092c165033e065c1af80d700ca018c02c84bf098625940928f1b1e12377c7958f3909ee0a447998f1319e601e428881c10f261e6c42c880b03f60c0a092c023032e02fc0b2835f097e130c4b2818d033e05cc0588065002e04948088e1f204240ac04c829109ee401c81380790a2214d467183c71fde407416d88c88a6b0a4414782ca824b073c0b2819700460d7c25f84c312ca06640cf80d70a6a38dc72882911c5e33cc92e8e4327e604947134cef8b96142229ac0bf0046063c0b985f106be059408980b100c6005c04c853523960af40b684c3097e34846b784f7052233bc7ff904300f235826b7c4c3097e0a448544d218a2a144467784f70b72429a677c291215d14d629a8cf3017e008c0c785cb039e12fc06b84f70b72549482990a70e862284309851524ba0d5467790932a52239229accf3017e008c0e7818d01ae348429a8cee9a4301dc03c903f078e497484c4cf380460b6417282df20a24fcc8194cef839e035c01c8059234925960cc80d700ca018c02c8df71eb23dec7708f8b1f22073c27b8f8d052201e42888f730593070416c91a282e717c41af81650162019403180170e761d040b9863712ca33cc0cb81991a4212fc6778df71eb23e2c04c84f705860b247c68f651ea601e42888ee11ac30b7c4644d219c9a33c47c74cf5839e39b2679c35f02ca05cc2f887410e7618dc30880d70072018c67792670f321f9410281cf039a3b82677d53119e233ba4b2c5f10e821cec0b986370bb6059408980bf0046020c0cf896507b606fc8688cef8b7243da4b2c5930b3623dc47d890f0a9e21ce38288730b1105ce2f8835f02ca035c01c80c1017e019467c8cf502e6020c0cf8cef19e614e48148f8f07520e5c93392390f260d6c3e4909b252a4f3a3d5c539120505ce2f88cf919ea0d7c0b280d70072030405f806500c6016493387930f321ef43e487e51a4205cc8148f351f1e22a40cc93cf249a1eac1aa83b10866109c84d417386be059406b803924ce1e4c3e48063098614e41d483a3072e0ebc4e589651316291418b8d611dc250340e680f503320fb40b94d6181ae00e493387930f7a02c4032801701e6073c7368197033202647ac83d90aa6469c4d54d218be233e467a835f02ca035c6778df71c9a073c29c820499eb0d7c06b806519e233bc0e78cf51c9a387c2618e51052238bc45083550752343416c925d1c85343606080bf0782109a67cc1650226539a67ac165033e33c467781cf06be035c01c80bf00ca008c6798539205233d40c683c50782410484d82df24b933d60329029039e035c06080bf004a0f6c1f383e1056e410416f925d23224ab484d4cf3839e035c7364cef82ca018c79a8ddf0a7233ba678c0bf0162008c00b81b32a1a0262677c19f126e240a2f8c4af0186030405f80b100c617c40e781cd03a2074c78d8ee11e4a3cdc677953108820f0421685f90a9533be2f881cf00c6074c79b8c230c1254022f8c4af018602c42f8854a99ab00e48f44857a44607022f8c35f02ca035c01c85f123d21f8a2f8c61106be059406b80bf00ca018c0118205032e067c2f88e1f1bee377c0c6885707820f1472192ef1c4d215e05f8197004605941af85f11bee063c2e3819f17f233a22f8c199032e02fc01185d109fa13cc2f88857031e13cc2e88c310dce188c2de4c318ba233a242bcc3119d117c60588197002e02640cc80d7007202fc032806300b2008c16182c907b206347c68f531eca3e2c7ac8ee108da48ec0798ce10f290d7e0b280c101622f8c6be835f02d634cc67785f11b3e18b442b80d101ba33546b78ce908a24b5242bc62d0c222f8c42b8ce88be318440318d0d039e03cc0a891b10fc61f1c4428be3017e008c06f820510ae065c0cc8d21031e17442d087430c4a368428a85f099df018c68681651afa0d7c0b58d33039e03cc0a891b10fc612bca4a8d9f01be14e41028197033e335406f80631a1a073c079815121fe01946a880b100b2) (ReplayFast.packedGroup 6 0x492c24290572159259606b8173024a12d40b2803901e612bc03294950c46164c4b289cb090a13f481249cb81ae492a4b2c6230c22073c0b280f3024a01946768e1d204a067c8c9848482e704940b28039035605ac4b289cb01ae05cc6719267097212d4032902301e6030c05f87930f7a20ec24288a5205e126424e84f70c0e40b467ac5a109b9338e06b84b5097200e402c835919c633d49338e6919ea01641ac84b9007203cc3c987bd114a126427b829120b63fc403c93fe99eb035c25d84b9096a00e4079805921564004933822f0f261e543de84f7114a42d424c80790ef1338e02c8359097212ec147828b20bd0d660e780d701e6070416c879323b61ef48cd88a5094212749954173897212ec1ac8173051e39620b9c4bb097201940b9828f206105ce12580d7007212bc0b9435981ae12ec25c803901e6019402c8ce306b240c44c5900099c7035c25c80c3017e01947108e1924761e4c3de919b090a22942a98e570942391c30694890eb6396a1acc73301ae12bc01c80f3033e499c3ca918b29ed05ce933819f00e6073c06b803901e601643c987950f3205cc3de918b0fca0b6417288a90242080c1ac92a8931701cc4c549cb896a12e425d803901e6019402c951d1f4e3fa44e58e1100e6033c1478f9b131708bc4c5923b09324f1a4e5c9cb051e3e6a4e5c0651f4e00e402c822f09ee0a447f38fb500f211c49e381c0931708bc03980cf24761e4c3de919b27fe054424d80a704d125962e885930c2212bc25a84b9097605ac4b2898b13960a4485549cb897212ec0588065002e0a448188fe91396065c0cf8e5909ee026414590b5057a400403c85191ac241124e5c1cf01ae00e4736498b804e005c24b905492cb0ea406c8611097612e401c816b01e6019493387930f7a12144b290311fd232f485b8553039e228473686250e86428c1aa81991a1a3e524b2c59302d60a3c06c803924ce1e4c8cd87bd01e6019467684b9096a408c7ec8ffb05b2229411784a104d114d61cb899488a710fc30e8887106d06ae092816500c606ac68480f30a6a36042588513297e35ec4b281dd0b06262c6b48453035612bc0b280631a1203cc29a8d81024a144c2588d7b12ca07742c1898b1ad2272c3df918b19f253fc0318d0901e601946a580bf0162159c09181970b2608ac225837d1af20d6c4c1498b80c634240328d4b05b20384a4b87ac92cb33e40d581250a6a360425b80651a96018c6c186270a7242cc522896513160df41f588c7148e1d6c3ac8d8707061974379867f148525968598a451b06018c68480651a960d6c4b28d78939733e40d581250a6a360425b816500c6342407980651a96154c6bc84851b06189c29c90b3148a25964638a470eb61d646c3865d14861ede320867e88a701141468d3e84c300fc03980f3039e127c06887a30f3e46c43bd885904c2053a0d5c1ab01b2033c09284b9096a114c826904709fa38b2229c1ab01ae033c09284b5095e030c05884530a961edc27e8cfa8f6f18cc7034453824a12e4a8281ab019e38ec28080d72a3e324c06080b108a60c4c04b82c7251e43b231ac7ed049906ae0b280390356499a317c519087b11c426c41ab8f261ef43ca8125097205940328063035633e429a8f1f202a03cc2a990670c5e10f43138485210d10f60b28125097212bc60687a1007202fc01184f509ee38ec0438197033a43b47bf844f087918be0b281250972018c78f80f300ca40543ca918b0f2600e42578059210601e423893ff19c23fdc81c94ff0ace15d4091819719c6142229ac53519f112160ee835f8b0605420d5c7930f7a049425c84b502ca018c8398f1901e606ac319950f1f7a160c45241ab824a12d425c950120e5049625780c301620d7c09289650356530424241ab86be259409284af018602c40d5907f09861216927907a887b516c0c641ab82ca25941af8125007212bc242907b01b6399c4b2835f02ca018c78d80f3095e0494242907b01b610f4313907d03ba14544e583eb0c6a18bc64781f90162005c3de87c9029e0d543db93e507621d0c0d583db07b23dec04c93cf033a38da3dbc0652022016401282ff05b233d221ec35f12ca12bc0b2812500c63c6c242907b01b603cc032901100b2009421e907d03ba14544e587b720920b640e0879319eb216403b807300ea40d471b8f7b05260b049d847b792ca0d7c0b280631e3603cc2578039024a121483d80db087a41f40ee8515139602fc058844b0456065ca7f85670f6d272e0318f1b00ca404402c837d20c60b941ad88d7235510f64b284af024a018c78d848520f61a0403290110bb642cc29c8a4519ea10f41f5835b06fa262a21ed04903f2418c22589cb087a482c3954cf586be059403189651e3612bc092848520f603cc0329011018602fc0e087930f7a154c83194010eb61b248404cf383ba053a66ac2d901b2548a4b2c16b024914d62578485818602c492741fb83f612fc26090b083f7429426190a8824b0d7c0b281251f7e07ec7d984850a6a0a447f2448580723834067848512ca1e8c04349659c1a033c66a44859c1a033c0318ef500ca3e9401c81971bee12147e585f183b62022242c023017e06341d893f31f5e01947d2823505be033c91082a083f7059403181251dea03cc0328fa51f7e0d7c05f802303820b643c987fb0f7a)) (q (ReplayFast.packedGroup 6 0x35cc148828b1b52351432a8045045e4ffc8de87b505ca0b7c0918d8f19f635923c5c1cf08e2146403c80c3017e016416c89cb12ca160c42d878b1b4d0d66257816b004e005c24b859304c2131c07980c3017e016427e8cd7199201e428c847106b2073c66780dd05b2272c4b2858310b6336c3c5c49909b9131e0328d5509fa332a130c017095e009c24b856701e6019401f8261098e34a2130c4af018602c402c82610a9634da130c03f00e603cc0e780d104c2127a33ec623093316843034359895e30341ac4347837a13bc0b981ab02d60594079812500ca016427b83470f1619f46638d551a6e073c0cf80d119be09863d187a1236225940a880ab09320982663c165007e05cc0d5816b01aa0a44a5781cf0a72161233ec173035619f4092478b80e619f666c84b7052233721a3c1bd09ee12bc2778173004e005c1a3807319b214e473d88e4868f06f427b84f509de05cc0d5816b024a059408980bf00460d1c69b8d2b1992144c070867d03ba075469c8d170b7254c40e4818e8cfb00fc0328d2905b201643c34347837a13dc2778173035605ac0b280f3024a02fc03280590046073c1a38cd91996333c28980df0a720b644e5898b0b06081466d8197298a18b62dc818e868f073c0b9816501e604940328059007e067c0688cdf0b0a1e8429c89651aaa0b646b941bd82e606ac0b281250c5a06f43c5950102d60d1c66380f30c22188c669846b008e073c279867d0142147c2c28cda8cfb019402c867d1a920984667467d839e03cc03280dd0b0a332c33e8cda99a7073c0328d4f1ada366c16c80dd0b06147c3d64cc781e612bc0328d291a560b64a4a86231a72077428f85830f5a13cc9fb478b824a05cc0de83470c5a06ac0b5816501e6019402c878b198e14642388cd31a9e34c46b68d8905b2073c06e927099a703cc0328059008e12cc6698d291a7634bc2a987bf0ef208bc1478d2699a712cc02380f300ca01646698d6b1a9235d42a987bf0ef208bc1478d3c99a7073c259804701e6044c25780c3017e019402c80dd19a635646a68733086a0b6c4e5898b0b0608241018d570c22067c2cf8607199613fc9c04cd381ba073c079805905b247148d5877b06b608bc6c9828f1a81331e257806500b234d46a98d711b1a073c06e82d9086a262c104861129291e2e0928173037a0d1c31681ab02d6059407980c100ca0164012878b1a6a354c6cb8d71039e11ac02380dd05b225943e587a10ef233841178d631a86331c9d882b71a460ec40cc93ce998f0b0498e8cd68f1706ac06080bf0f1611046638ced199b1cfc39d80b1002e0f64a3d4cc78e82142a4e5c1cf01ba1eb23c5c125035605cc0de83470c5a05ac0b2851901e60194a80862318622fa45ea8bd917b619f60ee858301ba0b643d6461f80ca35d416c8d58868f187c1a38079095e030c05884f317ca30c42a5461f868e01e403984af018602c45e68cd709e233a42a5434780ea01cc03b80c1017e008c0128347198e33341e282b707ce06321a3c07500f233c42798d22837b05cc092861f037a01cc03a834719e234942588d1e837b04940b9867d0c5a06f416c81ab02d6334c06e81cf0f1605940798059131625944e581ab02d605cc669862d024a06f406e81cf0a2614e46718208939701646cc846b008e1de4117951292cb1efc4b2922c8c3f04940b9867d0c5a06f416c81ab02d6334c06e81cf02ca03cc02c861f139614e4104898b0752236a4e5c67d05b205ac66980dd039e03cc05f80231396154c1ad87c5236220b43f1931b04060ec40cb8199031a34924e5cd99008e11ac0b58cd30cfa363c1d481cf01e6016446d898b0412080c3088cfb13963594670922c8c3f05cc3168125037a06ac0b58cd3086a338c289851f17ce363c6d389cb0c4a187c3a14ce382e618b409281bd035605ac6698435086619f416c80dd039e059405f80590046338c25885391b12348410281970332347c0c693f30762357c11a82a11006500a690c1cf01e601643f1898b236201dc03a88a91abe347c67cc3552765338e0b58cd3086a19f416c80dd0f161ccc0e780f3095e01646cc8d8f08d6011c67c898b245a33846b28cfb040a18446714cfb8046065c0cc93f31a4933e621980c1017e51d4676c397084d338e07988590f6a53da4e5c0c3017e148428f8dab1b4e1d6c306498b8fc61f7c8d8885912cb12740a8462d82e606ac09281650c5a0a443c5467d80ca19f46a7462d852225941acc4af052205ac06180b10a9618b431186310b360d624b2cbeb09662f8244cc0c101620ea41894359818202fc058802308a21d0c18983e7058e0f640c694c5121e23ec2c186891b5905ce0d5816b024a059425784b5097605cc1ac889909fa3f744b282911f61259603284fd1f4603cc06180b103821e4c3de848525363f6a44cc35902ca00e40d5816b00ca259470080cf113125961ac812502ca00e40d580f312ca12ec0b5805905223854067898b05163e724b2c35902e606ac0b5812502ca259406780d91c092596257816b01e6030c058896503821e4c3de848513964a6c70949cb83821e543d080390111259625d803901e601647028fb913160a3c7cb435982e6049425d84b502ca06ac25780c3016201644b283590a96073c06b803901e618443118ce30b0a272c2428e5d052238c2671c0d709fa) (q (ReplayFast.packedGroup 6 0xc341694d5397b20d6c5e84d4fa42e1d2a6a3d15b0ad9351606d92909a871c348bc4d4183e60572424c0db109134f6039947e9a6f036c9eb4d3583ba4402695c2e525e51e0e06d8782944f14c45134d2980820222672c4bb19c9349e0ec94769a4b172ca264d2385de4fba690c1e9280116b62aa85ac9a3f0f6c9bc4d1981aa4b72460c519118122c617188b0915f01844574d17806e22aa678c5cd19e11d4e0f787528c5b07bc3164d1587ca4e620dcc0e50371127e01f849e9a231764a7445458ba21512687c3dd272934361fb914c9a1707d494148a980ba22a2683c3d52215336e3b58cda99b30c9c66c496583de2592682c13528a5340e3b391329a030bcc86a4cff809a097267ecce9135d33ee32e877699e3060c2e04ced830616fc37a83d099d301d403b933e99cf14bc17b80ca99c71bbc1e5478d8f1a4322670c68f289d337e110945499bb0cb41bf4cdb8826520266cc3d70795335e379867a99a703643bb4ccf8dea0e0a666d18f00d1332e01c91d699930c9c1eb83cc8eef4c3c3bb4cc78a5e07d43ad860a998b08d4a364c218ed21d82606c051028d2f2e3418b46948b1c3c382870b1795290e34286891789289e25c81fa94232b745b4811d14fd262e5bf868316f92596087947c926f08bc17282669207156c2df48e583de4e42463c6f72486215e32280328f571c048bf87488f2310c421783d507a11e2e08785bb21a11d4e29585b90c1514ee32384e50d35132e11d827c85930abc16541c184320f843b5846083730af40d5c04f013105ce03a80fb03aa46620b2c65d290d04960318173035604941648165037205ac67f41b9895e030c058854b0972018c0b58ef882cb06e4164806302e606ac0928165095e019429d8039097212ec0e094951e163cfc6f18291093e215c78a41c18382140427f84ca838312bc06180b10a9612bc25a878b01ae12ec25c8063018602fc032805909963c2c79f84f705221d0c79d8f1500f2146423882d903821e4c41d885909ba07440e985a11e4e3cf43a9860a8c3f17640e4453b82e6018c16481ab2a02344468a82910d9e341a0dcc2c902e6049425780c3016206e424184b50a96339a0dcc1ab059205ac0318173024a059429d8cff1a1606e468884fd09de3314687803f0a3211c424f879f0aeb20ec26c41b982e6018c0328d03035604940b285131a2a14e406f828f1a02011411782911a0e0b642ba8cc519e206e467e83e70332240a2bac53902ca067c49b87aa8a7705ac0318039097212eca808f3f051e3c0477c80d724761e4c3ca87a10aea466c03180651e1608bc16c826909364c746f18cf11dca01d407a93fe859305cc0d5812502ca12bc30f853b096a0b24618878b80c6303461042c98976188c31980c1017e019403182c9014e02743c881cd03a2074c7a08ee71e523c3414783c10882109c3c58f028f2302740538063018202fc0328eeb1dfa3bec14781d903be3ba476b8ef107821104213878b86aa4b9a164c4bb096a00e4311863300c6019402c82c91de63bac77e8efb09fa0a4428f8dd31dda01cc067858585b24692164c4bb096a188c032806300b2035c2c282c91e5e3c1c7988ddd0a3e0a446788f111dbe0b640e0807523450b26031806500b213f42778de71baa37946f082910a3e01e41648dd68b0b035c01c8611033e39b229dc61f0c4618cc0318173024a05945e88cff1a2614ec618878b0b0a33123c5c51f00c613f46788d0b09e633f42358d0f01ea06642d184dd232a05d22c2c06302e6187c31986231a2614ec67f861102ca0f1601f80d10b0906e61e280b100c6016400b8cf1013233f427b81b901ea343c67f8471039a46621e2c0c100c6009403b807300ea34146628cfd05860f1415b461f895e04940b98eb5099515d61488f148997018c67384b509723cb21acc5d50af50d1e2a8856a84c321ac445861c837b1e443a44173895e06f4a958165024a06ac0b98347037a09841ac80830a6214221acc12502ca06ac0b981bd068e098425b85130a6205ac03283590996354c6658d590a7201e42ba82911a9115d6032816b1a52073c07980230aea05443d691b105b6351c3f18d4d040a065c0cc93f31a3115d6257850100ca05ac6948c0d0186030405f85831aae15d416d82dd1a9a356c3ad860d0c4a1d0c6668441085915d60e784af181a03cc06080bf00ca01644c591ab041208141aa8433086a06646a68d19085e343494c4359837a3af41ac44c78f121caa1acc12502ca06ac0b981bd068e09841ac8539035605ac0b98125018602fc50884a10b06290c69c860d0e36536a1acc165024a06ac0b981bd068e09842578539142212842c185870b0242cc2cf812502ca06ac0b981bd068e098425b85392166291439288bf107222d443e88210ae215d452188e501e60164263861f0d9e0d6230fd0b3148a0b9416c82e70c3e231c6bb8a470cd6536a263c165024a06ac0b981bd068e098429c90b3148a239425b816b01e6044c02c82ff06b20b944638a470e36131c3d593ab1131131e16f82e503320ee42d389ab144e52842e182910752364c9d98d6686b3037c0e78513131646ac104835b086d0986257816b01e601640138017092e159c2c98261098e0d646d28d3700f211c43c5809f01ba35cc148828b1b52351432a8045045e4c1a3c5c1cf08e2146403c80f30f16) (ReplayFast.packedGroup 6 0x2c0a5cec5e51739485e1f8874d242e0ee29ebc6050c1a05f410681c2948f291c51b85dd14414f462aa85eb22c54f1e0e481c7041a43423d5c5db0f554f1604b8930a75f04d41a94d4f87e2353c1dc53a187e20ed257cc3f707e22be2082c5cd02fa170a081c103020a1bda751c2171d454e660f3842ca72b176428549ab935617944d15391a86e48129c6c3f11ad94de603180bf085a0df29bbc5630b7d2eae3818baaa6d7196c3ee52cb88124b2a9b3d3b703854d7e0c185c2a6b702d4059842ea6af092c149533784e20e0a96ac70b25a94cd63b89376a6574aa41a5531d87ee10da987c0d700d14c1e38592010e914bce1d08460a5df1c2c2f5855527b61d2296ec0b70c1d215e2a485430195190e3218856a26b191489a4fef9fde00ca96ad127219615542f5858b0e9a0524a5c52cf891e15ea900d2010b153e7645a88b310fa432c7ce85a6a5830ea423052b582920df2769d1f71da62332474c8e911654aa6128825900654a6e38f82790c8619ea94cc3170e1a223a948c5e12216480c8a6479f90761e7a7c5c7071f1545ee8bd880c9ff715547fd85a6a51f1c2c2aa85eb27b61d32941c7671ab6488c30352718126187a92ec16f0385495e9d0874ca0030eac800524b9a1a44fc79c52458266024c0e3523da75e0cf2914c3a50d1e444a911c7671a0614bc6ad4ffb9ff6162a910c52b0c0d151e2a08546a3f3177430b51e98b0634da8ddc0b70c19433e8678728a3671c1499b51a38e361d7a8cac3a31a29464e1f5943d10d145fe1cf8d14a2f744b42d351798bca38c2451c887114545d61d79112a2d70ebc39a5167850219ea8aec3d1271a0f328adc16b247944f61f58d6ca26b09cc33d51338eea20f641e8488a263176c3b051178752070288ad1170e51442e2a8941aa203086422e50d5862e1c1c1b050b78cba523a85ac52709be140a857c52b0c1942b682b83ca9d73487c2ee8eb8a14f14ac2968f3a8b5318546f285a8a14b079c0e15099879a0f3c03f9056a0bf01f403f83cea0b702dc303505786660cd4019505580fa01ec0e34afd8e0e1c1457e4d079a0e40fa829c40d08c1414609b857aa08f142c073854aa08b032430350438796410634a86f6a07f1dac2068760a067177475c90baa06301748dd502f8bca201ca76502d843a118a7c8c1371f21408e2a686df204540aea55874aa05317aca7650279d4a0fdca5550258bca1eaa811d15d0af54086269854aa03b05bc2d550078d161cd2800c68b28853ffe196841d07993ff6196841d079538762a88e1c9ff721dc43f4f3b8ece3cea772c5e11dc93fc61fb91f69fdf1c7c32286f69fb7012c07280989fb317ac2f08ba29f73175404984950a1937b60ff8dec9f6b17ac5d04fb18de60f2a7d7d2070e513e961cb8cdc9f470374a724f9da2de05bc9b54f9b8df20cb438c86f68f131e243934f99a22e48127cbc32d07a53cf617f8f3c9f2b17648ba4f9184320722710c4d71c413e3e02a84969f170c5c453916899bb09e466e4f73853e0b427acc6e30dca19d278cc18f1e320f3a7a9c5e50e913d3638c839506fd1c4618b87110fb93d061f591669c3f07fc21f4879910e21e4437870b0a9e179470f4f3f8e3e0e0a72dc54f1cb644ea789cf1321893cf60fc843e9e771c543ae4f39862e0cea676c5cd07b633b223fc47d08fd3cd637387429e6714b40654f3187aa0cb420383cc99bb1c7c66e4f2f823a397636b8e5c9e5b1f6c41c81ff07b2441c1e5816f07d64ce421d808305fe0b3a683c6ef1a0d3cae20e871d0ec13c9e19693be9e4b49144684f19831e4b3a671cce30ec13c4e18b91f89e2302541674f0ba6924d146744f09823a4d7a783d13522c93c0e4078f01a3fe0cf418b8af69b330f7c6cc4efd82e229fa779c6c3086d3bae095927c9dd3031c2174ee78c2e44543924ee58bca2e6a770c1ff28093b7e2ea849526b53b4e3809330942b0f7c50a4ed18a721872766c3ed27bd3b2e3b38d5a9d8b04944f74ec3824a27b24ddc12513753b061fb93de9d7f08649d54ebd85ea3aee0f6842c9d7321f49b34eb582de4cfa2a3c54701953ace37c93d09d4f48a43944ea58e1a0fdc3a54ea3841a032a74cc41d1d313a862ec88b5117a21ac44393569d3b1dac3ae4e998e3a1d9274bc3f1240a44ac9584e95a2624cba748d1ff22d64812747c71b0cfd388638093351c413a2e34194569cfb44ec89f874a9cf71a243924e6d8d4e1a0c2154e6b870239a60f58107031d39763948d47916a203c4358d469cb750ac2b64e59a17644bc8b24e5781d6152a728d1f90e55393645b872a9c8f1ccc6964e318e121a9c3a44e2f88360e02713c7170ce938862a8944a9c2704747094e1f8ad6162425886149c33154470c932e9c3b512c70cd12f0ad5384e0ff913b1c0b4ebc21f4ded887e482c3934d978a9e365a6f2d12d1111378e37187429b1b153c6c64ddd8c3a44543954dd7a67e44f48fa4dad917a22fc44388391b571874367843e9b4f0fc45a44da5823a45926cdc86f117a48126ccc30b05a5098608e81ff04c245926cbc11d1b1b1c148bd4d7780aa14326bad46522c935ce75f90c49ae30c5c08e8dec9adf1afc3a54d6d8d4e4fc26b5c1e30195359e891913a9acb19543d54d6387260df24abc12512ad276e09289da9ac307fc0d04d5f8d1a19e26adc7150ec135660f1822a9aab))))) (q (q (q (ReplayFast.packedGroup 6 0x494893881710fa20844078059062e0d841b189a7143626c42aa90bb243e47fc8fa92b10b1208e42388519008a0b7c0b949a791be073c43e880f247e1e4c3cc87bd0fca080c89d8199243e519246fcda10cba36ba46cc433134e47fc32d924d0752360a2bfc76b0dfe1ca445e88870c2e07e4960457d80ca355c7ae80690332489a29ec119296a1bfc51e8729117a221c30b81f908eb0ea4829411992d228f4a5a84750afa14f438d81191495052e08e913a82331bfc38e8729116a2084407857f0b0617743b585db0dc628c446c811911be554c4c0899f062e052c8ff91f5008a4bc246fc12511bd0466092811911bf277c2ca89f68233203c38e86ff0dda4d9446f85c9130223dc18b814b2276046497848df8ed61b8ca2d48d991c6237c67485c928b62362518c86b10421bb48b28a31023a54fc9b588e311a7234c674936511b154fe371898711de54ee2e6911ea6d7047c37f831725e3049402c83a92a8a35f4131806d114e1e4c31d87748a7b1c7438d8a3d0dfe019403188e11436260c0928729116a22f4407886b110e26ac4f983a9146214f430e81f902da414c08991ff134514f60ee815121fe1e6428a853d0f5a0994787d23f1a9528c607e80f30ad926ae092859513b9196e18c83b68afb11d40ee8969147a52d4523865b14420494aaa8a3113560c642d086ff00c61ca4a1988b5022603cca32857d10421efc47d87cb043205d40b691eb0726260a518ca3d024a555432d8a470bb625a4a5a86ff0dda4d9447d8a312a960c5c2be943294630194031953e8cb728f42f28a5888eb0ea432d94b5147a432445a886b08ea0494aaa85e512d228062ca87dd80c6281c8b28113023a05b410c89128cb752d44b484750cb6260c38f8a1b14420e4c03280631e363c1432a953a8cb7288452385db147a1bfc3768317024a5554394940d116a0ff440789ab26ca23ec89d857d823a16544f94475942e1c7438d85db12d228f4a5a86ff0bba178c2be899314620c5c864940d1166205c1b284750a9e55a4500447585ca449c092858d04721f7423a92f08afb28f42ee94b50bb625a437f857d0e5222cc40b91270b1a3c3c18b83650cb63e2a787c6ff0e3a1ca445991270b1a128445a886b130e25fcab58f0f0dfe4daa787c06500c63c3c3ee556b8ed61c7437186ed063225dc1ea936511de1d0c2e48da5130115f6031857d07523c6aab4c76b2aa71b8c3769552aacf153c2c45565916a22cc45e886b110e443c30b803d01ae01a43c98775063e18f43ee55638d4a4f926b2c65d1ac955868bb835b11d24322aafc06306b63c82aaec5e512e5556e0318113023a05b410c890ea3bb035c10191dd00d152d6a5a8a529e1f193478784d309a2446aaacd5251aad555e1d4816ca96b42cc38a94b50ede291c37186ed0b965542855c4b52155291e51e8a470bca1784505555593ba17944f755538b925546aa685be93db04942ca89ecaa9f297c2f28a1caa9b02fc011945b0e860f840c6554b930617944cc5549824a2792aa3c71f07165272aa2c0652022160c80b55438de61bac1c1554186321f72a9fc4071ac554f66a5865d1af954ee03280631e360df432e9476aa6f17243a15413a8261c92a9ac583109154c618e83ed06c14d061ec9340aa5f4d0c1578fb0aa5b160c6c5552b87c60c941c6834c8fef08bc3fb8936a0a71dac8295395812e4e529d7c3e5275d4d7e2e6935ea5371a3494d4cdf8ee2337a164c3d9059134a60698d289ab71d9c6ad53778b9a4ddaa3ac3d728e946ae02e91aaa29307348a4531583a24c52056c05d015946fe32e91bf02c954a60e79464aa4b12fc01e8068a7bb1fd43cc9267000a09a2424c849097243fc452801100064f72702ce0523fd0c1e18783070195548e3b486fb0e85542e3b485c72a15356e38a875d05fa356a9cbc3e3272d548608e91feaa3f0f8c3a1551d81d64792892d12523fd545e114950ca69b4d34393551589be16f29c9c7692725544e22f950f85e24faaa86c417082a032aa85c5f90c6d414e1ea9052a47b48f4a2a55058bc24532a80c69d1a0219faa7fc07b0102142aa7dc07d0102170aa7bc159070553a637686ef02214fc61cb93f0a9cf1bcc3758380a9c709c412454dd82d60a62a6dc7cb0f29531e33986f6a98b0f841109312a98707d42164fd9a0ae3f62a5fd35d03ce07b40e2544d8bae04dc82a4fd98bae430ca268032973b153c9834b679fb22e745d84b2996522d9aa5cc03302fe42625d5c12724f929165228baaa95f0c949df54ab80fa01fc1e854678102519aa50c60b0ea6525e0fa83cc953b0fdc1f88a9ca92b149c30654898dda19ea9bbc18126ed521e30685c0a8ff0bac178869ca8fb0bac15b547787d610aaa3ac327069951b60f690d0a2ff0c9c8bf546788ee00caa32c0f302a12046408833aa5bb02cc96e50afa15e170a5a6c58329b92ca65a683ed165151561f88438a8a7547c696544f82fa16faa26c12f07b605fc08881610385507e380941f22b12c0e38f93ef0ded2be657c8b02a8870fc4578543d807201a2a0dcd4102d950161c1940382161bdaa00c0b5016610b29fdc4b7098635f2096c12d00654fde194832b00654fbe19793eea7e301940609378a7df0cc401950cf8e02433a9f2c701037949a602f9268a7b70bec13e504fa02e360c8278f2111423f12581cb3107fa) (ReplayFast.packedGroup 6 0x144c464436d86da0464529436d947a1c54132c12502e71674aaa41198232273c0b98a3d04ca177450b42659456172c37f8a3d04ca1ca445a882102e6176c08c86ed0b7e05bc2ac81d3040207fc30d836d0f6a0fb432d436d947a05cc13281190dda176c2df816f0ab2074c10081ff0c36242451e85e30dfe1ca445a880f1e720c5c1aa86ed0bb61f54410836d117e20e44598817018202fc9b284270db6435421b940d05b22324a9646db87da26b230dca3d0dda176c37f8729116a1f54410836d101e049402c86db0bc617943dd87dd11de186c9b2859512ee260444783190cb647d41f7933f0a9e045c08f91c50462229c31d877a8fbb1bb438e891326ca4fc236dc6ed13061b6c32d87b48db71bb436d83f10f691eeeaaa871d12fd1ed647d93651345186e4cc871b1325156637f8a3d1b5a1ca229bc6cf0c390db699d88d284cb05cc2ed8a3d0dfe1bb402c88d504ca253486288b5117a22fc3ea8821110e20e44ae85e70bba178c4b0836d07d60fcc1f6895126ca23ac0ff861d1d4e038491687a10a6e05bc99c8d61007e022229bc6ef0dda16fc3a083cc86db0db49b285cd12a216fc18e945e86db450447542658e3a55744ae4173947a046437f86eb018602fc39488b510fa14dc0b9871d0c1a09944eb93e50d4a1a6c26b90bb09ce271a132c3550dfe1ca445f883900ca018c1328439086e07e417f904f06da407c6c888a11e510996032806307d607861cb837c82e7030c29b80bf02e61c6c3068a3d0dfe1ca445e88870fba455409286ef0dda07844bf899911de16548bb83f1130225dc2a783db26ca3e744c341e18fba05cc38d8a3d0dfe1ca445e88870a6e22cc86588b510d6049468689ef0b2a281c8878615090614c434684d482e728f437f8729117a221c3ee91550a6e22cc8938817116a203c092872302e6255c4bf89eb11ba0c5c79c9433094a07840fe94f504c907f645f8839117a221c100861b01c210fa0f0c1fd029a0fd48a481e0894b03cc2ac858a84cb0114092806500b2048c3da87bb0f3201a413285891aa2155c9ff4265894a128ca4f417392d21c8c3908a4b131e28f437f85370fba1ca445e88870b2a223c08988b3224e205c45a886b101e019403183171e72011446d854f0c2e443c08b86150b1616240fc81fd0402120c2358531094a05b426a829102e60d8421a90090eaa3e2c32b900a82e721f402c826504c605cc8a791992236238a46dc59513f5225e17f8292911f1ca445a886b22ca50cc18b89808fbb04644e7478391b622cc89388b510d6019402c8595137e45942a7910f022e162c2c4846b06b655946ab4537947a04643c186ff0e5222fc41c88bd110e22cc40b90cb116a21f437788e112ba270c4c19155062e343447d943314421c6c50d89ab13e6185c08b86150fba503486a843704ca14dc4e547dd87d60fb44d183db079a05bc0c1914f14151e0e37f8a3d0e5222f4443812502321bac37680c3017e1c7436d89c30c1a27748bb93e507e2455435289a311f616549b289f30d36388450546db8e3a2882326c3db079915f6290822f237d14f626b869a8233223c29e811912d228f4a5a86ff0f0615f44ef8729116a21ac1d480c3017e183403280631e42405c1ad917711fd15f63c186ff0e3e0e4c2be83eb080e45dc5108a0714ba26dc2a787dd063221a44378897224e22f436d864d0e49277e4cc898113ee260a3c1c9ab0b2a030c05f860d147a1c8c37f806500c63b14092872927ca45dc4ef88b5116622f417483eb0aaa46cc43e9127110e15f499090bb0b16162430a872112fe192c1ad87831aad223e29e888f1b5e16547624daf823252d451e86ff1b431ca49f288bd110e1b0430a4a319042196a4d8c0bf00c6008c1c9857d080e063410c813702d9223e4d8816f018602fc29e860d023225a451e94b50dfe018c011888f14620e4c2be83eb080e1d340c688cb043220840b6865b0226268c9ce899e946327ec50b89f78e461c8432584330dfe1ca42a788b5116622f443590cb224e221c43c9165221e45bca7685890c2a185c08e846b03a214844fb488f8e4610cc37f8a21140e153c447857d0e423b144cc864b095e1ca47d788b5116622f44359127110e4594887858b0b12185408e846b029a144c4fbc0df0406467c254488f8a9e1bfc37683eb13ee1c7c2038a5d136e0c6432d8823116e21dc44787250c9a16224fbc0c1017e10c49b28f2f122526c606180bf0a7a183437689a78b9616fa47fc7dd144115f603280631ac514f637180c3017e1dac29e86070afa1bb42bfc4e7264515f62d8954c8a7b52d451e89690ed6046437186ed0a7a15f42bf85cd2aa115fe2be86ff0e5222f444386ed017e008c0c685bf0b92185c0fc8023002e051c03195568afb1bfc38e8729116a21f405880170afe0f7c1f080990afa260c4c3897711de23660b8921e8afb049437f8729117a221c30b861501be02fc01190d11166449c21983171e2650cc02288d907d607444d388ff11f615542c5835b0af9269e03280630332067c6e848d9862e1bfc38d8729116650cc09280bf0046434445e8887116a2084407843311b2185406f89a70eae39246c88f89033a345a2bfc6ff0e361c7439488bd110e22cc45a8821101e10cc2bf83eb0eae185430b80df11b2269c43e88210dd6260c4bb90bb2562135c14f86a2934f)) (q (ReplayFast.packedGroup 6 0x2fac1478bdca51349b4036526f8df21bf4576811d1529493613e8292a497036ca9251dfa3be2b8a909c7072699481e37c86fb1725480637d86831721477e08e8a86a3bb1cf439f926ea37f03940e451b58e7a1b9c05e94fb0c0d467e320869ca33307a40f18d06a30b10349118ecb1a060f543b59184a32f0eac99e5185aa26414a8c0c6410d5e1a728b7c6fb07ce4bfa8a4c319255d45063b583df08264cf2898c40d08bd239699188e50b7944663578674a203036491d50b38a5e543a827c4e719e1407e0f79496a0171c6c3578676870b10d416d8384a0131e5c91d4eeb8ab60cb40c58eea9fc71beca9b4fb79e764b246814fb38bc253b27d4c7050bba44627cec70b24021d327b6c5c70ba6063a7aec46d09b252142444f0d87fa0c741da4e89855e0f3c1e586f3021a18b43504e219e1a38847444f4b8bae15ea79bc38b25c53ca603f82f72a393c360cf8e889df70b941364eed8caa0b948ef4edd80ee01d47b64cfb8a4233ea763c0cf00d120c685f83ed10613b163b5950d0ec1382ea5494469beb37d40ce81991c1537d66fa819f1e9539de73b8dc49d374adc35e4e779d0a066c73b4e899c0e06646f84e21833a3d1a6f7c0fb02a1374607d817485631acc158869c9b5f0f840e24d9ba8120ada6b2c1ed078e4c226afc1cf23b9355e2d0818e9aa3502488e4d3983a23b72689c6550eed334e23885190951333618e83b6946f07bc0c64a3180ee01d46f74a2b806200bc19b92429437073c909814e8083066c020808694174cb42548a07801a280600991bc8ef71a0c331436580ba017c1b24557a3621dec2ab946493ef171c2fc85be93db04f41a9478d8f1a443a4f5c05504b9277e9fb803302520d324eec3d706a1275e2ed85bc93ab153c6cd856c93a7050c9da49c78dfa52ba44ac8950cbd270e2a584e10a1526fe109841108b926ae1ee89aa93770c2c16449b789da16f24d8c393220126b61c4916093570e24971499980aa519a4c3c73b0e7204dc9eb497fa9e245624bdc5a31ead25ce16c8cd292af0f6c1e686e928f125160f1807d01d646d2489c1e3031906ee0dd93049207079c8cb48ff835a063a471c05b2301237e01c80f50332035c0ba94db00d1237603f82f30195235e28c8471094d235607a81cd02e9091e15b82470d35113e083862c888b113c222874291a7077495048979f6e3ecc2c18eec911f0e4ca494889946220ca43ac5c9120521460fc844b2262185a420c86b10a11f763b583e10f771bec97f47b5a85e47fa3c1c3eb226115de06c80688473481c86441fd8e0a47ba0b9c1fd147a030c05f860d02e6285c4b990c91166432c8fb85e527ca0ba44ab88d5117a221c89388b510d61c1403280590b2a25642a79165221e3ebc30a858b0b1212940e780df0a2647148d591db2ac255620feca1702e6030c05f860d023228f40fe82390aee05a40b583972a961e0c4cc4577947a0e5c092954b133225fc4c993e50d4a15da3c1d563024a019403185e527ca1e0c7868fa91aae186c74d478380c6197446f8fe31e6e3b1c30dc0d7115200e46664239823205cc50b81fd147a432445990cb024a030c05f860d047217948fb8ff127ca1a9438283a913761e0c4e9857780ca357a11cc11902e6285c0fe90c91166205c45a886b1042203c092870513de05a42ca816b140e459408f83a913ae3ce411c89b72a6242fc1fcc2df0fd508e651e90c9116a21ac8b2811d1226047c887854f1166449c09287050762529c5238a370b123ebc8d9846b21ea1f34420848883fb28f486488b3219622d44358125018602fc30681fd0472186c1fc423983fa28f486488b510d6049406180bf0c1a08e41fcca0113dd08e686488b32196049403280630bca47dc9f2907d202e0fac3528d6506fa264c6af897e83fb28f486488b30e0a030c05f860d00ca018c02c85770f6a552c46b899912f64f948bb8f2120fa405c0fe82e90a420fe42c08d65047246123daca3d219222cc86588b5101e1c140328063062e186c4eb8f392866092c089816d03f2225c753461b80ca17943da91f68aef03040328063111e4de22acc24b0d020a6229ac6412685099610c928882e705cc3ee8a1c82e7030c05f860d023228f4060806500c605cc089816904ca42cc52f896f0a6a26541be838307d61bd419691f7273a26cc21688cb140626c441081370aee16fc32d890f02e228ca29ac1690226234c52f8889273a21d41ad954484cb28f4132954e82e7030c05f860d147a2374092853502e642ca29ac12502d6030405f806500c6016452f954f11ce25bc761870b0b2a280c3dd88750752073c4ea82010c3614d41aa83f7249652b421794b105b242742ac8d908c372754032861b1aae3a6c1aa803900d2045ca0548758a9e1c2c03280630b164c1c6898f0d1e6e21d4290865d01ae21ac988910e8f7734e47448fa91fc63bec01c81170f75237606180bf0c1a28f4031816d03f21f74aa7896f1112234e4f68a02911f0cb41c1488994be1c2c473806500c601642a7861711162234444886b10ee432c88791650b1616248fb80472ab612941f589d50f760df430d47dd947a099485947bb8b021c2c2f286171116222443590cb0472443c8fb846b254a154a3dad55f202d0db6a549454823304641b690b314a51b6e9d589448c37297c06080bf00ca265421794b68ab3) (q (ReplayFast.packedGroup 6 0x57446da80d71cde4b9c50551c1851a36da776c7c5231217a46dc835b06be37340e58809126e0364505cdb7051a36f21afc5e91b7257741af80d71b6a07946d881e91b96079c6e08dc506b6195425d85831dda004c8e0435fabba17a46dc81cb1b8a195425d8a0b05ca37041af918f247d577605095dd1b96577e28f8dc4abbb17a46dc81cb03e607d46d888091b81576634b8dc68bd3575c2f495d381b2330a2f4d5e11b820b6c66195dd0f36202caec8dcb23b6016caef87c90f7a574c6da85e906055786aef87bd06be37122f4c1cb03ca078c0f395d11b6236cc9e58dc107e60fb40a8807502ee17a48e2435f839607c40f681f51b624f2c1af8dcaabbf1e4c66195ddabba373414382831b7a44046db55ddabae036491f84bb1b8957460f281e32ba236c2aedd58d1b8157660fa81e92bb112ae2c184aaa49f134c92755d9aba636d2aebd5c71b795756abd8dccaba7571cae655d1a33a36caae6d5cd1b79573e40587c0ab9b330c6e0843505b6035cae5d57f201236daae4d23b1b6d571e1428dbeab6f46f4733c859000a399aad8c0db11c534de1718dcf05ae36f469b95b6899712ec055809f05aa019452784712b62192c85e827d099636ec0168db705ae00ec6de80690f26211425395c51b62160cadb90fb1b9557160f8815cab63027c98f803b2b61570e16d82e91b7a373c076852924c157060a781cf02d636d2adfc5112b7b11b426c55b9850e36f2a59cdbd04df0a446df400f83b601741ad94b3238a47643f9800f04dd52ce004800b2965568e17c95891b7151ce13787c328e534de6618dc50cda3734066803b097601a43c987fb1a6e4eec6de4d3781da3724ad180e91b6a03b46e480cd016e02cc3de88450076192c03b8bed1b8a12e469b889b2b2600443cc87e52b72029c17082e31b82373c3388673280636c42c1814f1b960d543ad8d0b0c1a10ccaddc6110411500e1bb815d0212500aadcc05b119221646d881cd03a236cc6e08377276d46368c68068ab6f03b46e495a31b8a03a46da8cc3039e01dc02d80ed1b92033425c88490b064c0c6e5879323b62164ad282e31b824acc6e755b5888e342aad9c5832b29552e0fa875b0d2e552c30752d7a5ae36faad8cdbf050236daad7c84b109a43fc8c48151001e09a2ad6c64b0d7956ae25c86231b9156a61d881970319569e0e882db10b1569603b82e12389568e2898dc4ab43463413651af85b20b7c6de91af1b75567e294875b0c4618329e1d243278556761bb8db8ab3705846d85599a7b2330cac8803b2b25565e01d931eab2b05746d8559381b601a2ac8c4b91985563e0ad8380ab1b0da46df525980ee4962abbcdbb276636ca3acc05517da072c0e981d1039e07346e58dc11b6236cc293862300c601f4083860d0c0e4edc3ac85b706e608fcabb558b84da46b48cd80011ccd5626661958781c20b9c25c8cfaab0b13bc6e155838eb63482227d23f1985087e0e58bed256637040eb81db1b6636c42dc844f020e434410f94790e9e1d4aac0d5791b6155fe1408dbeaafb36f4abe86c51b9955f616e80e1097233ec6dc957b851236faabcc1631b7d55de92180329f5b19742358521095919ae9b8865a877f0efc1f3911c8ccf19ac3334e7187ce022c0e44da78c263eb2557ce211ce12aae6d38b62954f2d4c1f88b38954b2c9c5b283ed16952a7e54f8b0107fa2cba54fc3f707e22bda54eca9d153e2a9c1fe8aae953b2a7455283ed15552ca6265829c95f32be45944b2da18a2c9a57fcaff07fa2cb2883c0d7040513d61ec910688a313d4228544f8b9a513aabac5d90a0555ce23593b8aae33304657865d18d950660679418aadf014c0a352e983aa43fc8d087e502a24ba40ba4d2b845e34aa658d56f0ca61954658556f98de1944632556d8022129a883d10703da0f2aab5c24b05912bd61f883f715e955a6305948701955596086818ca8870fdca21556387360df2ab0c4b909623672aafc59b0c09007600e8031092d55760ff9172aab3050caac555b84f20a6aaacc3e50bae4152a08c13520a90f4e040807f00fa0f3c1e987410dea170a527d2c528221a0c527512ba18a44ac85f4e8180f601fc74055578ba64842705ce0b1a19521e05e80b9010201f4a43555580f601fc39d82d0aaa70f54a55555182be45824a4d3851291553e37786f30ce948f618c923c83f71a0425d81fa9cef01fc03e832d220d37de6fb8e76aa9b02ec05c8021084d335e3778cd6aa9718342e385c29f2f01fc03e841d1f2d55163e8886109b954fe040807f0d4154de0cd8204aa5b01fc03e94f4aa4b1a0488c533d87be4cf2a89c2790cf61bcc1bf550f80fe01f41ec83cea9eb0f541e754f18c4643a29c2c07f00fa0f5c9c2526b915e49ac69351198e36190488c541194ae0ebc03f8081017a02ec3409113282153b6018802f066d52de12a93aea96b00bc2b094afa64628dc2de54a787b20af417783d103da032aa4fc219026e4eaaa4bc033031642622fbc4df0bee16f2a42c6e50dc61be434882870cfd517e5f593b51979511e296929ca7ff12e462853f189c21a6a9ebc6f904f21a429dac4b9195d4de63418aeaa6d716e4879536581b603646415321a4c219da982c22f046e0cea135c22f04d5474638391d11e714bfe15793aca5e30b9c16c8c88a56f08bc957c2d904d14a960e983c4a543) (ReplayFast.packedGroup 6 0xbc00d875b1a1610c42209057280a0f42923d5791b6204446dc8d3506b637041aa8dbd0efa19f46e7816f1b8a00bc00d802300520d7c28f85191b96371c3ad8e678d2e1e4621890570f2134d66de877d022236e46e295791b62008c014835f1a6a143c28980cb27b2330c4508db49a6b36f43d78dc12ba619f46e795791b62075403a8dc50fa203c48ec858311634acc6e547af8efa574c0888db92bf23714abc8db1004600a41af850f0a26032c9ec8cc31cde36d23bed5d30cfa373c0888db92af236c40ea8dc50fa203c41af82fd05ee37046dd835b076657a4afc81770a3e144c2d08dcb1b921adc31191e28cfb04446dc95791b6207546e287d10cba14843be867d1b7a574c3d7835b2bee370233ec77d019237140888db92af236c40ea80f106be0bac1778dbb1b8208d41d9835b28e622c43d78dcb0fe222e43e58dc90cfa05da3becdc5022236e432e95791b6203c4011802906be1df469a80cd1172574c20180cb1b9236f41ad85270a4a37046df8dcb1b8e111c94a926a9a6b371429081111b7255e46d881d500ea01743e887b1231205947338cc28f5f371429095791b6207543e88075022236e432e91ac8efb371429081111b721974abc8db103aa01d43e88355235a100e6e295791b6203c4011802906be033445c80cb1b92149c2928dcb1a6a371a088cdc52af236c40788023005200b41af877d0222033445c95d31b9236f4176926123ca49ec13e85251b9e372c1aa82871b8e37343288d34822305bc3be81112af236c40ea80751b8a1f442018dcf1b7e0a246e68cc30ca2491a201c0752af236c40ea87d100ba05bc3be81110f5e43fc078802d05f609f41aa814e82233714abc8db1004600a4016835f0a1e148428f85131b9e372c6e482fb2a3a49ec13e80cb06620444661856308064b723bec16f2af21df4abd94e88efb1df46e4816f2b9a0be4aea95791b62075403a8dc500ba1f44078802300520d7c33685291b9a032ca9a87930f7a216428f95970eb6372a3bed5c71b7a05bcae682f92baa55e46d881d500ea37143e8877d1b9e19b43688dccabab55e4ae9954b1b7a0a1ca7455cdab9a5752afcd5791b6201d40ea80f10fa246aaae6c16f1b8a55e4011802906be1a04a7482fb2bf2143c28980cb1b924f6407695cd1b6957e6abc816f0d0253a417d954b0c9655e46d881d500ea37143e89247198553a6a74954f0cea1bc408855f785de0bd46de8dbb2ba64962afad5791b62008c014835f259203b46e0926106b636e2af9c3c71b7557c63e890bd1b7601dc47155ef80d2001413355ed8f863312af5d5c71b7157a63e687f3046a579e1ad8266abb7564467d8cc2aa97008c014835f019a22e406585291b91531e0b08db494032804256477d8a42330cabe84b9050e1df43288dcc9a4f0a0c6db47d1805a2fb416a87d11a4e373ca63827d2a9636c4084810b0ce1552e01482d500460d7c6938dcf005a1f44a63827d0d62032c3578dc501e2552cacbc35f090a372c30686270c46571c077554b85aa349c6e7802d0fa2531c13e866d1b9a371404f90ff0f3254d2aa2c60f0b6a16e42bf5535998612ec91f54c78fa2571c6de82db2bb541066e2827d04fe192c1438db71986565c6e64d278fa20b74aeb4a1b9a4e371a338c671298d1f466dc82df1b760b946e09041078e286c1738dcf06be1f446e594058eb6552c2b1860e8fa336e416f8dbb05ce373c34b8dc705ca370482083c71b660ec405580f10b46349c3e8886109b541066dc82d91b7a0d7c01482d51436330c1728dc10046348c6da80cb235e372416f8dbb05ce373c055809f005a2fb488e830f084e4d74198875b2082372c0858db12a6a371250dc0231b7246bc6e482df1b760b646de82e51b820b9c6e7809f05aa03c41af8bed0a5e372caf395450862240c2168355066236d421984470d2a184ca02837b143636c2aa2c2e71b9e14b46e38dc508e214bc6e582df1b760b946e080ab01e20ec41e38db30b46551469355e785ce1ad46e751af85ce373c1af8529235d41063ab9040abcb1d74375869aabc709a4ae1d19b0f2648eaa39c2e70b061974a39559d80ba017cace8db088071d146da81cf06aa03340578dbd06be03bc6df83691b82570c21a84031056476c14095c8abc3076c02e88b90f26002442c82e505b6575c6dc55dd8076574613f8db6a967145c17491c4a797148432e84a8a3cb0bc48f251c18ff2466c42787930952001c0365021a3123312776c6cb1b9922e606d8cc286bf0d7c6e245e980ee01e4aec8dba86bf0d7c6e488b91b6207946da80df0a2607ac6d98075039617a46dc805f03e23704172885910c607cc6e58613198612e429f48b986be372428985e91b72072c45c8db501be3bb42c18dcb03ea07bc6e08db327960b941ad807523553bb61af8dc9117236d428980df1092330a45cc35f1b92144c2f48db903c607a40f38cc31b66372c6e080db0b0622e2505c35b126d0d7e6618dc5141637040f68db300ea079c6da80d703ea372c0f88db127960d7c6e685e91b72072c28f8583090a49a487f8dbd0f3248ec8e04a0b86be3734a598a0b1b6207946da80d706be37340e580c7016610d477682090c224082776ca0b1b6207946da80d703d636cc03a81f31b9617a46dc82e500be072c3ef95df10b1282e2f48db906b60b941af8dcd1dda)))) (q (q (ReplayFast.packedGroup 6 0x36ec0ed835b24e50bce0038db90542372c6e2835f05e622e4ae983791b9236f406486232bea0bc417586071b9e36ec32e8cc52a0e1122179cdc52af236c40038db90542372c0888db301e2008c01482f3039e076c0a68db51b82189c2fa8cc30be6373c6e3865d08e2110493c8dc91136212c87f95c11b7d110631380b501923484879841503023562179c0071b7237143c88dc105e60bbc17a82fd1b7a36ec6e78077046a42da179c2f30bd211046e742f3aaf236c417983550f2237046e2805d0fa247148ed867d000e36e40888db32af236c402e87d124b246f46dd822f078e4ecc6db82b9086620146de467d8942113a179c7911b820a846e582f30cfa373c2f4852f0eb656b43a847919b8a55e46d880071b7201743e8835b0cfa373c2f491c523b61fcc3a884a10efb57bc66147518fa2001c8d68db88cfb0bcc0038db91b8a1f4432e91ad088337140038db90cba1a941508dcb022236cc011802906be01dc03c8a4d1b76371c29585b901964b7434c8e8e85e7001c6dc82a11b9604446d98dc506be0324179807700f236ec6e382f70b72373c30786990cba3a3c52642f3800e36e4abc8db100ba1f448e287f305e6373c17b91831b750bce6e287d10cba09b2003c2a11b96001c1798dbb00ee1f441768dbd2ba655e46d8805d05f237040ed87b310c2112442c87df01920d7c2208db5086a076cadd8606889304446d98dc50b4216e44608dc68883001c1798dbb00ee1f441768dbd2ba655e46d8805d05f237040ed87b310c203241508dcb022236cc6e286270be643cc6e385a11181001e6618dc52af236c422082a11b960de40888db30fa203c40168449000e073c0ed8db51b82189c2f98dc70bea373c22082a11b960de4016958d0d9241046de45f58a5e560a2f9c52b26d511266e284b90542372c0888db306be01e40008dc700d214ac2dc879d0c0e219c308853e800f01748d587b3246e0d54427800704fa192c44d44418542372c1bc81111b663714abc8db100ba1f44011802906be372493c85271b6a073c31186070b4216e46e3807908e248b442d84dc880756146e34379804600a41af80cd1172032c2938dc8854311046dc82a12ba6575a150c1111b66176c224837906aa00b42208db905f209f45f6810f021a19c42018dbb00ee0a82201d3b323e61daca2c4379888236e422482f92af236c40ee8dc50b0604446d9810f021a1f44078802d17da234c3e3884f0806476403b8079001a36ec6e384ad0c9609f434c83790ded100e6e295d32a96100c6de85f51b9d11262208db91b8a008c014835f0be6112406688b92ba637246de91e505da373c20185f58ca20a1c6e644499b8211246e280f12af236c42f988d30f8e213c8d884411b7207742c181111b66043402e87d1005a4764ad2800d1b7612b4179864b0bd209f46e783810e3a1d1c51144498be6371407895791b62234c3e3884f088236e40ee85830fa20a142248dbd094e574c00691d88be711046dc95791b6207746e285830fa20d54ae38dbd1b7e574c1408449198636dc01d80690f3a57c4471884f0c9653f2224c2891b9a12ec6614441888236d46e285f31b9e1974abc8db10fa2112406b8cc2889307742c18176888311246de8dc50be6373c32e867d2af236c41af85f50882100c1aa835b25ae370233ecdc52af236c407882eb05de36ec6e0835b2bda234a2fac5f31b9e11246de8dc52af236c407883b10bea0bbc6e0835b080a1f3c46945f59b8a17cc6e7865d2af236c40ee8583022236cc3e88023088222e46e489451b8e56bc45745f3889236f4abc8db103ba37142c187d101e20bc4aa585e90f5913c632e81768893574c220d5791b6207746e285830fa205dc32e8dcf0bd20a86abc8db10fa207746e2858301e21eb20bbd32d140e12b2088cdc52af236c402e87d100ea07540888db9089236f415095d30c9605dc6e585830a3e1ecc4278a0082ef13c46e08029089236f43be802306be574c22080cb0cfa373c0888db92af205bc6e28db1005e006c3ad81770a32144c6e393d9198636d445083551ccd05de33e8dcf09e237043ad8029089236f43be802306be574c22080cb2af236c40ea807500ba1f44078922d0f9617cc1aa8431076205dc2d092dc8be701d40888db92af236c40ea84491b7a574c150864b0fa246b2278c4491b7a04446dc95791b620d6c3d744498cfa373c0888db92af236c40ea80751b8a1f44078802300520d7c178954b0882032c0768dc90a2636fc5a691ab1b960d541ad95b51b81110633e8dcf2af236c40ea80751b8a01743e8850f0a5a14bc29487b31b8e372c6e4884f08810a8633e8dcf2af236c40ea80751b8a01743e88dbd2ba6491c3d9884f054214b429785291b8e372c6e4844188e2160cac884a6854336f4ae995791b6207543e8807500ba491c3d98885245a471c0888db91a6a36fc1ad8dc106aa1df433e8dcf02de00bc00d802300520d7c94a8dcb143636ec3c881111b7208d46e295791b62160c33e8dcf03aa1f441af8bed0e8a1d442fa85f30b46371c15083b1084e11242208db50e86184c2788dc894373714abc8db106be05bc33e8dcf1b7a1df469a8355022236e41ad8dc11b7e4a546e585832ba607543e8807500ba491c3d98885245a1f2c0788a1b0e8a17d42d195d894370d7c21886970762286a94ac0290046) (q (ReplayFast.packedGroup 6 0x36d2037c06f015255e4278406f800e0d7c03783552b2a17a40e7840280df0bcc6dc806f1b9215d4661826b05b217a4ae98777096a370c25792e71b6e1d646da81611b6207748758dca8bd30bcc6dc806f1b9215d413582d91986574c003835f09e205741aa958a8aeb197432a851d1b9d13c60378dc904d60bcc6dc82d91986574c6d88dbf0aea192c2788dcf0a3a1f2c28f8dcb02d6003a278ccc304d60bcc6dc8db100de372416c95d319f6148427884af0b0653c46e5457584d60bcc6dc82d91986574c02d85751b9e19742908a4d2b6d15d60378dc904d60bcc6dc82d91986147432a90e11b8e1a5c6dd87ef23361e4c98c958480df09ac1798db905b2330cae9835f2b0e1df425c85131b9e1ddc32585751b7601fc17b80cb00c636c42f4866900dd17a60ed87911b8115d61798db9198609ac16c85132ba612e43bb864b2b0e373c3be85751b820bf42f487911b624b7c03e8db3039a531a3c8c1dd116119be2d8818e8bd30bcc6dc80770a26330c25c826b05b2574c037c05b00dd15d61798db900ee144c66184b904d60b64ae9805b00de076cac044ab807601a43c987fb27750bce17982fb1b9e09acabd86c71b990bce032835f095637248db8dc71b8a12ac6e4806504d6330c1af82f31b96149c0658a4f1b9a14746e785e9095e15d22f4ca4f0a3a373c6e6852704d6330c2a595ab0aeb17a469342f3895637241358cc305e612ec6e6851d1b9e1ea416e95d31986016c994879305065722179c51900f212ac6e4806504d6574c66185751b9a14746e782dd05e6238c01d8d2685e7330c0ef8dc105e649922bac26b19860d7c52780cb0a52373c32882dd0f524382255c26b04df0bfcabd87911b9909ae6de826b04dd113eac984418aea1e4a1bcc22f0076564c175c24d0fda1e6a135d5eb04d619546e2426b99860bac03180651b6211046dc8dc509760de4135899306b637046df828b1b6e08bc01d80690f2621148cd866f04d2373c05595b50956372a135c2eb1986371425d80651b7211041aa826b1b6e0a2c6df437999860bac6e284bb00ca36e403184410d02335c1bc83550e3e0e0c1458db704d709ac01d918c86f336fc175844f00ca1a0433c8cc31b8a12ec0318db12b6a372c28f83790955113e66180651b72018c2208db10be23702175d5eb089e373c5278cc306be0b9c3d980cb05d6371429087ca8f670b9c661850f0f6637143e5c4bb0eed1ece2208cc2889f293c661835f02220bc46e480cb1172130c2968dc51b8e4944427879d089d1ebe16e91c48ea31d440c6477d9b8a36e416c80611172143c003835f2b12373c296852f1b8e372c03c84712b221ea43d88859238a46243c991c3094e56cc1aa877c8f53074c0ee959b1b691e463688dbc8ea30ec498d467d872e1172337d19b108a059400993b88bd300ec16e95d319f601a46dc879300ca1fec1af82dd277633ec6dd88dd1b7114766e6826f1b7a36fc1448db9051e330c6db803b05b211246da95d30a3a37142f480690f261fec0b193bb1b6236ec46486698d2e01e46e345e985b2574c2f484a102c636c4464923b001233da2f4c22f05b2574caf1451dabbe372c00781631b6111260758529249d09be1378dcc8883035c201cdb5077f05ac6df43798976212c42790ff0f3a1214001806c85d7330cae98dbd1172372417882ed05d6373c6dc8dbb0ca61fbc3fc884f1b8a0a84238846b08050bce3fd837905e636ea1bcc51d2b72090c03f8079000e0bfcae98379050642f41bb959d1b6221640ea8db327e64ec41df82d286f30be4032884500f20d7c5f6864b0cd219bc6e2806108e2216425494031b6222bc0e78dcb1b6a564493c8dc885e756e49dd8d26854312ec9dc421f83a64fe20bbc4350411044607691e4801f36d466180a1015202ac0888065001e36e46de8dbf02ee3704ada8355232105de05080a900ca05564048db8822305541af811105e249ea0aac0811b8e14646e2400f814202a41af80651b722284737812506aa370491f8d0b0f3210cc3f282090c22003a088cdb5198636f40888db902aa370421a8cc3014202acae541558c460d7c0074111814202a4055835f114239bc1aa8dc11a1610cc007861104124acc3f2864b27b9003e3ad850f0c19001e5f68dc5022236cc086810f000e148428f85190a26373c6e58dc71b921a4c37b87550c461d4a003c1111b6655e46d887d101e2008c014835f0542372c179800f02aa373c2f4852f0196001c6e493d924fe36d44e58dbc800f003c1508dcb02aa373c2f4837905e655e46d887d101e2001c6da81cf0f59001e00782a11b960de46e295911986001c427879d247d001e6e280071b725644014802302aa373c1508dcb216636f466189730c9655e46d887d100ba0bcc00783790bd21ea41af852f0196235c10f8dc682ab003c1508dcb004604446d981551b7a49fc6e48dc5000e36e41bc87d12bb505566e280071b7219741508dcb001e0de417995791b621f44011802902ee073c6da92791986561c6e4400f85e6001c6dc8dc52af236c43e881550882373c32e800f1b820bbc17a8dbd1b76568c3f78dc90ff2213c9fe8fad0805055606482f3000e36e41508dcb1b8a55e46d880f1013a22e4ae98dc91b7a57d417882eb02aa373c6dd87c50cba4082220c2f3000e36e4abc8db10fa203c417e82f71b82) (ReplayFast.packedGroup 6 0x33e469a83e10a5e17a43b887429b630c442334d598c2a2efa4f7c9ef256534de2a78705282527be17e81f50eb633e46938d351a6e356434083eb0d4a1a344f74d59a0024aca69bd2b300ca1d6c0fa82fd0a5e183c0c184310e3e3a6a4f7c1251d8610ac4f74d3585fa07d43ad8cf91a4e10b40c1852f0c1d212628988489a4f07146d794de99f317342e98cc699ef1d6c0fa82fd0a5e43ec9e6807d259a36bc8f885cd23c533162ad84e711ca15ea661c76f07ba4bca5f6c76b08c2117c859875e9787014c95f4b51809e4afa5a6c77128b5286e1c99416940f0e7ca3a44ad8a3e160c2564a01a51a1d824eec3ed07fa2d42245c06d2996122a4e5c2e52b61264e25a8992938f146c9e949ad80a201340e34993a61a235a2c2c05b0b09262e05780b9045525ce1d2939691ff0c944e38fee91c704040c7438f871e458246ec6171bca1692469cb67178522e6521898a8bf717eca2748b18d1a0a72457c031056e0bdc29d48a5878e2592442c3a3275d20a615783d905a120267b69210801704fc00547fb87220e023fccf39227e3a923fbc15b065a38ba1a8c3e327ee0d421acc49506b11fb61ee937a8fa30c941c687cf82720d3a3e5c3e703850ece835903d07663e0a3e2d40125bd1eee1f182551e6d1ece1ee832513560e248fd845e8017096c00547af8102019417d8f328f53020429593e88f2f07bc91047918ee20f849b6477d8ede52f47a6828708bd1dde16f92588eb304748b8856e8ea3172c334c6fd2a3d17d62eb90508be74d9c0b645e983ea18322d9c2af0d411476692848f09e300cc32482b50997139c35044638132039c88d44478066430c2478f4a88071ce4281850b0803039c04c43bf87b61eea1b7c6f30dd60dfa1b3c2fd27d90d7e08088fe85e703743d7426f81e60d6c3fb426b86b622a43e18efa84770f84231415581be4b82055c3dd135901be35e852d0d41003e03d83db012652e2004c4e1262d001e004800f1b72001c6e082db2bad001e0078db92b8e001c1aa800f1b72330c1df800900de36f407782dd05ae373c6dd8dc50a3a42f426586810ce652446e34007801e36e4abc8db119860efc004806f019a001c1af80ab1b7a03bc16e82d705b6373c6dd8dc11b8a147412184bb247e05543c9925b1b6502ae0078db9001255e46d8806f015636ec69b95d0815702ac6e0800f1b7255e46d88cc3077e01bc066800706be090c0aa8db32bba48e2055c06f01da37240078db92af236c466180090156029c06695dd24ce1e4caf094ee82ab0f1c9f993b121a21734738400f9b7e002403780b1235e372416c8dbd05223bb2004c0091b8a55e46d8806f0a26148428f8dc927b2373c0078dca80170c9c4ee4009aaf236c411d826b047655e46d881dd1b96002c0aa8db9001209bc6e2806f27b2330cabe85f51b9d08ee00581551b7200241378dbd2af236c403780cd1986016c8d28035000600f401d91ab1b8636dc1aa823a801355e46d8806f019a02d4661800706be2fb403b807900ea028c00080091b76371c6d9926704860f1c9f98793276243443de85b3029e39c422292ac82ab01bc06682f31b7a0d9c219879700de0334661926702aa00041b7436785e636f400595791b6201bc05a8cc306be0d9c1b781d503ba073c6d98dcb1b6a4f640aa879323363714ac38dcf1a161d6c1aa842d230657ca0aac06f2af236c40e78db527b203340aa8cc286df0bcc6de95791b6201bc0668cc300b621648e291a524d21e4c3f98005247e09a42508dc486cf55e46d8806f019a330c03b8075014636ec6d98cf923210bce00595791b6201bc0668cc301d236d40e791911b7e0d54223826f00ee01d4abb426faaf236c403780e91b6a073c0768dc9019a330c02d88590f26055691f84b91b89002eabc8db100de03346618dc103b60554aeb806f019a330cabc8db11b82076c0aa82f32af236c46e081db1986016c03780cd001621643c9826f1b860d9c01a803b1b6e08ee11d806f016a02c4661800704fa192ca338dc7050637148708dcc86cf55e46d88dc103b6330c02d806f019a002c8d2426f998600f41b3400b9b8255e46d88001001609bc6db83670f26466caf3957f1b710d9e03780cd24ce330a137d5791b62370403783671b6a09bc6dc835b126e466c3c984f084df01bc6e083671b6a09bc9ec4367998601d46d980791b8e002400095791b62076c03780cd000e0d7c21a91d72476065c3c98799031a18b441487bd0fca0ec46e588a50412179420042f3aaf236c46e081db00de03340588cc3000e0d541798db906ce01dc03c80091b76371c121836f1b8626642018db68aeb189c2f94403829e463c91d436f86ce002400083552af236c40ed806f019a330c1b78dbd01da372425f940b00d10dbe1b380751b6600241aa95791b62076c0378cc3000e0d7c1b793d91b6a10d40a792150f8a065c416875086df0d54abc8db129de330c3c9924a86cf0d54abc8db103b601bc0668cc300b621648e287930fbe46c41b783672496370a1b7d5791b62076c03780cd1986016c003835f1b924f640768db51b7a467421a93151b6656a48834367aaf236c40ed8cc300b601bc06688590f2602c4057800717da14c4ae380ef1b7e0d9c1b784031b6e13c6acc8dc4880708ec9e142f3aaf236c46e081db00de03344048cc280df01bc6e2426b839e))) (q (ReplayFast.packedGroup 6 0x21ac9b0910e9ddb10e421f83f31dd953e603280630c2e222c449880f107210e421f83eb05fe0df4a77899526ae3ce2a77d0b11f5d53a60318d090b0635f2a6fd54929aa3974a6dc339143a16640b991650f6a21c44d988152a3244ec4ca54d58b3a5522a65d4eb0de24d52a63c63b21c152de37a9437056a0f429f9c2af26de0f3c37486f3065a07d43a1922b268536ce2ad90c69a1f0f54206905f1b65009e1d48d0f0fda532c49a832b004e24fc95450b18e0a1c1c4c150ab82e23ae2013c7ed075224d468786f5004e1bcc37783dd299652dc89c90ab08ee15ec39c8d35216236a4295852d1d3942c601384e90e720ea485894c708be4fcc88e869ca98f0ae4310869ca1631ce41d4950127e6531c13f828d1d3542ae1d489351a1e1bd437986ef22721bec6cd4da9aa1a36d269ac3a91a69289e5138da9215642c2a65c3dd027a0e7c8b08948a98f1ce406482f127e5366e34d86a105ee366aa5cc0c921a548861f58db4944f289c9108da2a96f0ca46874e87a96e06740cd8e86a96f001c0cc8e109ad701f46b554b59c7e067c7e354a98e6e1cfc23350d3884e3a742184df980e601e46fc503180ea40c2471c07d21a6513c471421f8c26087aa50cbbd174e2e4c9ce8bc8a92305c4947547381724e14216545d8f7e20fc2444b198e0a2c62a2ad0c30af5513e37b94378ac61584019542b83ce08aaa0bc39f08b9502e8bd8dc2a0bb16cc2969342a0b30bfcab54f4991aa536c9dc4ef1a0ba160c82c4ed78c920ab434e4d399a7207540e781db1e9134e669c81cd03ae3bc269ccd391dad501685e869ca80701a47638039000d4a1e1ec82af059d24d61f1893499cf01fc673421f8a22037c10f9286a34b036402d82dd0a4246929fec0cf19f54fe605980c70a954fce3a0846508ce088c1b34fb59f6a2efa5b8c5e10bba2dc29f6d4370e494fa637d92d2a7bb0f541e550cda18a433475253d9824e06fa9e9c0bd09d617042e190fb0de21a8a859c75f21661d829e6c1bf03921734a3653bbaaca043405f85cb242a4fda9dcc03901ae499a9d7c4b5275d4ec6076854aa75f4b0c01e928897db5094209838917d93c967928d6ca71f1bbc3798676835714240d58502a6f7443c42084c4a6db0ab432494e2a6d7139c98b488982de22229b3c33124f94d4e3248248a65b0f9c54a531b823a50c298cd42b28614c560b88d1aa61b07bc0c852f3904621b4a184b35a8862cd2973c5db22a93b86770914ea5c350dc395520b87e2482a444c8890871377629c86891bb94b5e16f82350545482e21c920b24094b3e14f919e803f00bc00f8146a24b05c408e9124a2f71acc98b4af382e245ec8ff4ad182e21544a2e8ccc94e72b44539811d15e54b361278257006545c68b89430a55b0fac1c04ed981ae17c268dc3ed199922867af8f451eaa3b644508d1aa52b2ba453781ff15b5449689281a09acf359c3eb528d9672052c53b52738d321bda170c2e505c2400a932c19928a9498e1f89176954b2e547978a96953f2a7c552525d87e2196a92dcad7167229dc7978b48a4b30424ae24e7d87fa39f2086c10d0325493e2aa85eb0b11491e1fe91f6a48b0ff48a64b198e0e1c0458c4bb996ce2ee2095c12b027600ca8c8c1cd23213b0e0758ec28cdf077c33748df839a237a91dc1f52b3d48d617295e69ea71c2c7a95221896e558290ac4e329693a261ec8e88a05b0f84816519787be465a883c1cf220d01060688040a403036491f51fb8de252226f2c0ed1bc9479607692d8a3c7175496751e18b8e17da8ecc3a3296d473e03d9262a2830e448a0500b8c82402a158c6450561471e9009206a36b02e48da4ec7806e3b1a481c2ef120523560cc88d4937f0e4c4df4a458e4629128dec5c926a528c60398a30832b07ac0ca51af8a5652828d5c3db297142d606c931e948b1c045224b778bb249125b9c5cb21692dae5b58b770bca2dca594cb2905351e5e2dc8796a2af01448ab519181a254da6f7c1d51bdd19be1749234836307bc08081b10cdd110e221844d0e85463e2599572999f1bb4667518da9aa41ea8b9c6150b4a14c426b9574a27f153c750445383fe114a898c55b0be93e662f294b08d831b047cc50e18c7a44ca85bc3911b6941462e591049b6b1dac6da4f1187923c4482b50418bb63b9a3dcc54f0e0a1ca47d788b5116622f44359127110e4594887858b094a185402381cf0242037c3dc91ce94370f8450d4e0b83fe382a81ec70b07e24864a54874c91d323a439250218ba248427f7c71d1ffe0cb420e8e6a8b4f1544a1885a71f5b044c92e4f6d8d4e10aa7a6c2791ac53cce2e893509df70fb4666819927bd3bb606c91a49d8714a41b34e7185f60a6a737cdb9217a0f2a0d0c11d0341399e29c90b89c5f01cc02d80cf2a113796294854a9b9f1fc46e6c7a11a51372e1c689df027245826e4c4e70e721a8434f86f10e9e16f26e3cdc70196180c7624dc78c021ad474e4dc58d5e4c5a6e1c6a10d36370617b86bc9b7f01dc8f04dbd80a653e26ddc2931b730be413e4db7a2e64e3c8fc47b388261eca6dacbed0ec136ce2068bed207d34d61118db092571dac1ea91308dab18e436a892b0d39349e26586f10afd33e6a1b915899ef0fc48fb49ef9b661cdc4f78cf719f234d417e81f50eb6349c1f0875b03ea0bf496e818308620e446d84db38eb6) (q (ReplayFast.packedGroup 6 0x24b635a8f3a92530f649f9491b891e12542784917855e3ec42d9451d802e147424a8d24921f51fc0728312921323dc1e3857e91f714bc30648f789ce132c34f8641256523be9aa904f0de22382475ccf10d2e33b2470c5cb09ce132c6b285c091b7005ca1b89b7006522de2e385f90de21bac2de86930b4d13c600b857f031613c2447c41d1f49204637b87fd802e1ff2404c1290af9178e35785348b4f17e49e0457d802e4caa243c01704a24aa4323944e8713022c9434201a07e1b8c1ea8d070316062440441738d5e5162096c75f0dd653aa08cc3a908b9030e2e584e726aa170486d8563031902fe20981c08163025c6924065807a035ca684063802e04fc0964017a9aa005a02cc2e727f900962358486804711ac2be4017818628f452980170d0202c402c806305220c2c146802300ca22f444380bf02da1fb408c802502e502fe0898065116a203c02c8929027a05cc44790b10402204405f4201a39a245a05fc97722762542011c0b1002e0a3402c830b0522030c529868100c6019445a886b004608640b68113017d008e03288bd110e22d4435856700b202fc08987ed004605ca061c0170d02294c47080650162236c08985990b26276c45a886b00b20c2c05fd1651259019602c85a7240a1c9444787051441005e52980b1002e55242ca80650226030caa38201017e22d2100d0b10e51030e10080bf116a169c90294570712297205fc86b13f6459450b406580b20e7c03285e30b3228f41ee80c3017e018c0b6834d03f21bd43778cd7244a22dc01286171a42269c52348b7911a22dc7458a4a90a31dc41138460804b1dac428402380b21dac08c8a3d10a2008a00bc0590162019400b802511c20c2c12e829891cf174499a40b191ce01641cf80b1127d239e4b48a532a92239c475805900ca018c4c783911ac6450414d83eb0d021a3452c8f6d149523ae02c88eb0722246a475c065002e009412e829291cf294c3838729116a203c18b833b0496016403283a9052523861d4805891b70164031822702d922663b883e12351225e1cf94751023059c82945a7a1621c92011c0630046005ca6c420b9a5a360c3098d80840f17842d3409d8416027410346db8df64e4a2f1c05900c608642f140b180b2019418580b0871301641c494928ab317249c0435b87b6546a060c07900ea3b8a02cc059072e0302092c3e70595030609280c113c908063418a4a8183236c2ac820101820bfc2c5893e818301641d1824b12d20d6c78980c08b170f9c9c4435b80b20ebc529420180b20e8c2ac8059075e05a40b586db00b2030440885590b3205ac51e854f0e26273c86488b5116621ac893856b0906226426a86810522225c2c58589047211ac1008125139e01943c4835b299a352244cc05902d605a40328017004a134c9d5889904ba0a5a408c55900b205a40b593ab1259156640889cf0ab2030486288bf1072166451e8e1f1211225e03185db112e184c7788f14902301641d182ff018215640328599218a28f445e888710220a5c1258f1312d1204626984d110223cbc4844811939e23ac4ae81ff23f2446c4b0455980b20ebc2ac45e7813a01a22acc90f00b20e8c4b7811d29b510fe3b491a281830164060859d0b2a05a44ca8981087e23bc9d5891a887f016479783a3129903060b5805881630954149405980b2273c05885e7147a03044f98705219222f4443843f11ee07fc4709154887f27cc86488b5101e1c14031843f02da044c09a895902e647bc89d899f2a32260221fc9f3219222fc41c81f902ce10fc4ac8d0528ea2604473899e887f27cc86488bf1072019419c843f02320bfc2ac898126ae3c4a060c5952a9102c602c954929aa16545014059aa9216644e794d5016201644b78811018202fc0318a3d11f6341409a816d28ea07e42138a1d1e2e418c21c858322a123eea6a8a3d139e02c402c896f1022018c876951102da10e450e81131ae9204637e806500c60fac1be899507ee0fb452f89b328ea0f5c6648113026a05bc4878a1d102228f47838d60902302fc0118808816302c451e85e78b325522058c9cf00b2018c05881f903fe05b42f381131b1902c6031806501620df41f5861100b2273c4088d05293a1bfc4708fae90234d3c4ae40b18c22273c02c80b110222574858898329de1ca445f883911c204d4a3a89a311cf0fb421c48e1939e019403190ed1dde3efc7cf8d2d2a4e3a9a408c0b1139e01640fc81ff0bcf018c4ae88fb0bc704d40b640b180c643242a788b510d615b408994c90a9e432445a886b0ada443c0238113117a221c3088059017e02c403194ef0c3a53a49258795231605b411581971a32048407980f51bb206a476d4059aa9212bca6a89cf00c6016419c94df0226047c08b8599147a04640b681f929f2178c2ac90b10e523a9c45a88bd117e21ac44388390c3a10e428a80e103be0b6c2f394e9221e01a43c9879510b220fc00684888bcf018c02c88e113061eb47768d088ab30194031837d07060fac18a88110ab251a22f1c9cf29aa5524a6f8599147a018c089816d03f253e42ed833902e602fc058822b00ca28742ee8a330b9a178c1be8ccf2a320fac2df88891365178e4e794d52a92537c2cc8063022628f40b681f929f228742ee8a3329d2179c2f1811f132a239c02c8eed106e221c30e85311066) (ReplayFast.packedGroup 6 0x17548824027827a009a4b0c6cd0d96114a08dc0830b2e2d3c4b0811b1b591d961f585db0ec936b65bf8a7f16f22dbc6d681ff0e0a1b347534dad96fe2d3c53f8b790e5607fc6d6501d83ea41142134305860a0c340654fd98d5e1a4278bcf171af241a48338ea920c600e48f44fb7816a439a7d8c0db263d1d9638d86af0ec93ebe0bd83069ebb1dac2258ef08237046c1f080830bae1beca114d1f8826553468c498f87c224fa1dfd0d11b5d046e08d8083131e1d9c1df498f9562020c08d83db131e175c09b80971a3e071c0b78f5c9f4b3ce489d824b134f044c79e498f8bae548a08dc9a713d2046a223c4e71b89046e08d898f088e020c09b8b3316fe2d3c56e83190e56394445f824b10722ac479ed3ab1e7a162a08dc447010604dc2eb811b16653db6680918082372dfc5a78b6f16122b7486483ed116a22fc410883902350c8e1f3832292d32ccc5bf8b4f161225a456e4f5d9eba2dfa223c083232a0ca41958143110a09642234e7185e239c2751c6f10cfd084675182110196039c9894f2d83da42924b0c5930105046e32d89610871020e08d8083081a54b479683ab1dc13d765bc8b6f23662dd2796cf2d0b3d36de1888db69e5b020c08d822708e908062fc8200802f005ca5b4f29802e5152673c01719cd35ae00b8d6a91c7005c4714da9802e36a278ac017289d3c4600b94369a1f005c6874f07802e455a778c01721653bb600b92cc8257005c0954ee3802e4f4a770c01723093b0e00b8ec29b8f005c6e34db5802e36d2762c0171e210d4600b83508f53005c3d44ea3802e5182321c0170c8523fe00b88fe801f005c0074ea1802e46da745c0172785266600b89988223005c0884367802e0d9a223c017088d393600b94a69607005c5814e1f802e525a6e5c0172ad1372600b91dc9b6f005c93b4d75802e3b126b2c0171f6d352600b8f289a47005c8564307802e0c1a68cc0172a19341e00b951699e3005ca8e4945802e25124efc01713bd335e00b91aa9993005c7514bed802e3f6252fc01728cd297600b92ca94b3005c9fb4857802e215a529c01727dd151e00b85469497005c9544a47802e415a51ec0172131231e00b88c69467005ca284a21802e4faa50ec01727c1285e00b8d229407005c9934211802e08424fdc017264927ce00b927893cb005c87d49e3802e4b22462c01724fd21c600b927a9087005c46240cb802e032a019c0170065069e00b90c28343450c8fc408396d22d3c4f1884313ca046c5bc8a7f15ba28440ff88710fae06840d38ab102de020c1ec92871ffe0bfc7098b0890e321b48b28b6e9087278c4f2884314fe2de408d832716de451c089916510e22ac44f3c2af1e5927962cd884293c7210c3b386f928f2046a4edc32707464e5a4aec7fd2685210e421895d13b6172c5bf8b4f16de2de453f8b7503fe273e8fc89cf1119276e2e8884292bb1764421c84313b6046c5bf8b4f16de2de453f895d0e0a07fc998888d23f22ac45ba8669055e37224edc84302360f6c5bf8b6f16f2153c55880971d420abc8628ffd1611273e3829330936f17e49aa484382362dfc421895d0dfa0f5c90848438ed2210c86b8adc908739740898843156126ce08e87b492bb2dfc5b78a111b19046e5b48ab11366046c4ae876716661d4456e8a110f6a2dba4d9c95d134f1d9c37c90dd1561268e3b390d6933f4c242e04995802e025c9d58d11272a25140e3498f8d021aa445c4983886e0a7c17f94489303346c85f897782de0a7c693493f8e3a24fa4b7c5150a7d257608d895d0b3d25a61f68707063245b48d39213022625860b781f90f962ac24aec7690bf2172c55884e7116e4d542e084cb0dda437c6b28c2092b30f9c04b9395038e135c80e42a38c82540208dcb6915620a8c08d87670df20f7c86e8b3312b2005c38a8b7513d22b745088a7f063205c497983b7075a48824acc11b05460e843b383df061624d44a8c16708cd0a8e5b4811b16662ac45ba86f90ece0a8c86e8b4f142229fc2cd8b7916de07fc6db42a395622dd437c83e320421d9c86e8b4f14fe2de40b88ee10bba2dba08dcb690546046c3408b3316ea1ecc56e8951156124fe00b893e92a31dac1ef830b0752119c0fc8219224a29fa3d9cab1073a0c2c12a829c8bbf1c743d9411b802e0a8c5ba8b3313d22dfc55883df02362b7418c85df16121c7449fc413216d177e56e870722da044c75f8a10823715444f4876b0dfa24fc86b9021161229fc5bc870702e2504c392811b116a21ac43e8347229e4cbc2ef8f5c85470a8c5b4484384364eaa191c09705a10a8e5ba8b3316fe2d3c4ac8b0905462df4558832310071a04354c27920150c8e6e284d70aa20c8c2ed85a51c9a21fa191c0170d5e3b5c6e284e50e3a27a40b987650e760fac6e58add0632254439542a396ea2ccc4ac8b090e3a2dfc2a889e713c61a0c381832328261c9408988b5156221ac43e82a3068e1aa40238f5d0b4a16ac2ed816f02e21d7453f87390e76025c0e3432396fe2ccc5ba89e713c61a94151c7030aa2504c39288b5117620844358855068e011c19186dd0c7a18ec24490e1108603d440183b707760fbc1514323914e197c191832108d644ca4accb7f063a0fb455890c512a322d445f882110720edc1da843702e20a7c17f944914fd25361a3912f0b4924fe00b871d17d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac1f88b43065a0d6c96a8bae8d533d2c3dc464d8d761ae406541fd815634140fe864d01560f84527893f0d061aa45e38efd17491aa61f08a4f127e0e4c21986a88f7309e438f83e104320e4c340955b05320c2c3dc86f10de61b94322836f07064a4c67f815902664f323dcc3931cf91aa634481970d522b745778ae30bca1ee45ce46a984f21a04354824b05311aa63548ba919f22cf2354c2790e3e432445a880f23ea2d2c769826107d61a949c791fc83fb193434180ab0d522f2c5758b610d062e9434190c903fa22d445f8113101e20e48fa824b1e7a2b22354c8030d51240e0978f288d530e5c13c871f0c9a1aa48fe837d0d0209e49c786a50d12240c59989dd169e0fc486749038d0209e49c786a50292293c94d859514a60a6412b8903159a433c13083f11679240e4818b648d531a2405583eb0d52277457d8b4e8d5309e452786812536556c3548298973b165456f490396ae2d4c2f28b9c8d5350041778903243a0c4c96893d91dd91936055864d080e0d6c1ed8683149e24fc7a58bc717661c042f093e50d8a4452326c39701561a0c3548b610d0619341f5841d15f62f1a326c32d06b619345d9816f23662e9257dd159117e20e486787c58d8e10da354ccdd07d61a2457d8cdd07d6107413c871f065a0e0c0ac8a4f0d024a6c14c8eed159a3b4c55e40ab81561aa478b87c49e97101c1c88cdc9e2f1a0c5dd839704f21c7c94d832d0706293c340815905323bb456249618e3a121c7f746a981561aa43418a93072e33741f5841d1eee2a5a354c0ab0d061aa42038391275a33741578ac88d531a0c354896116c11aa634086cb0d9a1afc3548f6c95f72bec4ee4e7d949e1a0473e4efd8d961afc8174e7d8e3e09e4aad867706120c443588e7d0822032a73eca4f0d020a6c1be831102b6032a3e8c2590fa102ae3918681015622e413c871f0c8219dc35287c50d1227741308b6e8f8b1a245bc42618bca4f92055c595149e09843e28f4b01562ad45338f2f153102ae4d580ab0dfa1c7c320929b0206292a3e2c2610d061eec73e839106161a04aad42619dfa293c3408f17158a3d2c38f864104f219dc35886b30f8a1b2c55a8a6715322ab41308abc8f8b0c941c583830f8a0dfa78bcefd0e463c5c3dd925b0d0639f47b98a9714f60fc47bbced3150d39f673e8b909ee73bf478b86810e3e190413c86770d4a1b2c3668f6d88a62d948178b569e2f2a3c5c687bb15d204746c68ba09dfb16543408efd1e2e3d2e3418ac89e2f3db480548438d02210a77ecefd0d021a0c3548b909dfb1eec77e48438d061aa45dd438d87c60c94a95838d10860d2a77ec6810d061aa473ecaeb1e5e2a4a6b7c3d92a5d351627284029703044c7a549e984963dca44dc89b1702099455888b913d20f5418582af059214d432086a1277a095c35884e51a8729746914cd9875225a24ddd42d16f1226e1328b8119b22ac456e8083113622d44078b09062e0cec12589ba99b3020c4ee889b04ca2ac445990cb055e350c66c913d16f9350e15785350d4a51dc66c49958bb226525c0c265161227745c08b4f18631b3435f902697032d3c1fb842b0d4a1a9c5b6cb7d0a6a2ac2005c32700164dbc0bf895c966b10ac36187889657089c08c4b0d96d617842f58b6c96170f9c582c0970bb20712132c26516fd21d61fe90cb23aa45342ed8ccd02de21d2132cb33161227741fe82650b262de457dced316dd25de2e7942c910b06648f547b3a59e4ac211dc771044208ea132cb7f04ca2ccc3d9888492d31dc4a1f488593ba1c045848add142239f435f8e9084cb1ecc59989dd16120ff44bb85cd110a2c2456e83fd1d22469c4b4811302de09924bbcb09166627741fe8afb110b1afc86747b396fe25dc3d98b3313ba1c044ee8b0907fa22144658d6e92ef1ecc59989dd240a22d4442c821110a2c223bbc3fd063a1c0486690c51d9a22d445988bf1a86074c41088171072148c7868361243203743bb4885a3d625dc78647b396fe221458286810f652c165828b091666277490283fd116a20845788ccc960f17443344b05910a2c1445c8b3313ba2c245bf839d0d021c341fe831d0e52433c45986a5102e0d8412f938f272e2ac2582cb7f15f72c243838725116a21f44358b6916ea1544a1883470226120c55889598bb22562578cefd16e927760418b8091371c9c9028707161922161d1888501062774214906b11722ccc325889b15e23eec18e8b7f1af22c6439480d7247e22d445987931042205c8cd83b50fde0d8244dc59f0c66189c0b3859f0c22020c4ee842920ce35e48348ea90a2a00e46a24885810622144ee86910b3e10a444d496f8d621acc065489b8c220e8c19c889b15f63eec58281290272064c6bc8f7701ae48fc3cc879d0fca219c8c88e3301324b742a4906912de419a582cea91f7605b46bc93b7115a3dda57dc64b0c66058431381671e2d226e32583a30dfa0f8c49a9397258a30c40b3813914b2419c7dd8d7908d2037c91f8793108a226c83149dd966a277457d48858106167c8ca888504a209648ec83a3026a0f942e994150436277c0e193c9018a031c9f384e5258e14ea4eecb3513ba2caa578cb0d16162bec5788b07160a17ac9314b35966a0fb4a218b0ca07f181c50041a3834616aa6d6c3a92679046e38d8d0e8107046c04186fb1562) (ReplayFast.packedGroup 6 0x330e6c584b11b1d0e3e013838e96d74f9c3504a2785724c924d5c66d052525a69a78d4a8ca7472c8f64505810213942be44498a9602f4294853b0af90e861d086530caa42021d0d0110ca2406a1c7c3a113564424194839d07ba0e3c96a876f200211221c7c3a1071e14145b5438f96d60e843f68167061647bc1ce90fd22120ca4a3e89ab1292296419586f30dea0e3c8008cc30a760e9c240918d09d2020c94e43a794be1a821d0c251073a0f741d083a712d2289c2cf514792de09dc98b84e90195289e3b794bd2002289a1d3c3a716d7239c2cf43a784aa0e9c5584b5181b648fa1d3c59b07ba47bc1d094bd129215f41d3839d1b610e9e6f2853a87430e741ee828d12d2167c1ee91ef051a0e841418b51129215f432382550ede0e7422f825102ce0e9c8a386f5223a4d845b586a0a6c3191c9abc4e509014d3e80884b920294cd6037869ca65713a434d532785ee0ada992ca0f0c4201bc3238240941f1a7434f80810ff90e861ee83a10ede119a282c3a1141e1bbc282532380a6125a989c5050652112297dc0cf01ae381a971c5dd22c54b76195815ca5ab0e7c1ee89690b3d2dee37e9385064e3c525b8c71f23f92dae23b8496961b2c345b58b7116f536ee01c8037000d2d46192871916a1289e14d8db908bd0e3e2cd838e83f707ec51344499b76117a1c7c76f07ba34d49fc92dd21d214a479d838f051a4b8c87e8353275244f21c7d3f90e5e1dbc1ee846708be059c8a3838f0891455e5d38bb50bd62f226d8d15725f506de0db8db1013146368c692d52a063602910c48f2441373e1178dcf255d4bee6c29089097241fa979c6f309012b4654a8b49164a2b445da52e98226451a96ed3b11cae119a96ad4c1096235ea8e9c0c923a510c60fa85e9019210c2968c07b0102141a224d0e90a961124a5c50078e2e0e948034e479c8e34ea967c4a126f5499638e85a6a4bb497493291fea59b0be4965c2fb0ebd2566361931c868f50c41a383f5822625620a6c3f5029a0d8a964c3ed1a36066490952a995b629ec0a58b52a44348841a6527f8bba45ca93dc6ed184149e66888a5f278949de25a8d84a4d742f4149525985da09f2910c6f5244120261938808830b00a40c2400ba70a002a68fc40d1a3d493e385924e9093035c424491787b2245a90ac5cb2429465e3b79196a0af1da482b4df980ea37e28f1c37324b1155e2ae91e281fb03f42ab477d872a1df24e5c03b139509be02f826e9d8b016ca6843c387863b12245c03b0915161606c8584a4c703ec9744e4d80f63932689c4bb1a25264e01e8992998b172c662525b81ba569a0aac1d302a91476a13851ca0bf130c9da4e1f87a6387a472c5cb11c9402606c900899f70b9c67d477b8e061dea691d05f1a4535560478d54a4af52242405097a13e364c25a90968abf1bd42af855d14960d3a915c0bb28e5489612c805306a54886194822906b2296250ec421083e28722bec3a314b215f290ec2210ba653140808daea3f709cc14c45f38bb217ca4acc48312b117ce1f083a9043217ca2bec9df005a15f2404c3a307ae2024a3a51ef84b204e43f651e987460c2c12a88b0a3bb0f7c1858cd8a39b2a0c8b28a86a1a7149c29490d2a3771c143838b12a36f02ac58751ab83da48aa5cfd43122ca2e7a8d4cee51e2d469e0f981f10ec1468e85e82caa323168c7a4502781f649aa51ec189204d0a9e0c482a70b821bd480f42a78312170a0c2c3d9005e006c6918a3d054e06140654b158e062c528c2c13f04b209446cf413f87ca4bec1a9813f14b1367e1f2806314b20d326a1c3d51a8533961d488b0962b1c143838b1491371c8c44d42cf81ce0b3a0fdc1fb19ca365425e8d9ea2af4fec6c084bb20f545465db85dd1751061e78881872645453e08e942ea27b059c0b4846090e71554439512f816e0c4a892c2f10529447e2fe80caa22b1094ac750fb811e1422876c10b0701439e02680510391332666481c8a1c30a741b48296a19f174c3b8911ea1873c442de50b7842a05b2859c397053942c60ad841b06f942b61c98411214b056c1be4bc18bba2f0284cc5e522a92dce5b9860c845702dc063822aa0af1c7421285ff0ec141160fc92569f3b17942a78f9d273a495c0898149299140be73e81aaa04f3c442e24fb58b8e1d0a7c8cba522ca2e427bbca991e5e2ad27b9c3e11f213db63438bc69e2f3ed45d74e9b848e1a7a2e4c55b0b92239273ec0b3237539ae02781c899ff1bec0d38b0297974e0c4654b9d8b7a1cf437b4b5182d605841c14afb8846032a578c4190836032a114c145045123fe30681ef0b85210e2818b510a11200e03181c88d7f07d406546b98202064a354d4250a5e336a1adc32d080e39ac79840bf872602fa114c131006502ae05586b883fb08a41c8831108b902ae34480ab0d52020a055c689015607f42cc8b6e83fb07f47a5868906b602ac2cc89dd1666200c5ba8af10d7d200e055871f04f20e4434091fb0cf2544c8f082fd1d351ee638f8279072e1aec37e87d111fd1afe35f92ee8d770cc4a7b435b86b61ae639188b90d531664055435b83fa3d2c68287b883fb1a2405581fd0b322d3a0fec68901560e5c2cc89dd15f60fac1f88cdd166502ae0fe80ab0d062eec682835b0d522d721adc1fd01562e841ad8843177d0d6e3418bbb219222cc38f827915f6)) (q (ReplayFast.packedGroup 6 0x10a4590804f168a0ade7db82b721ca26ac34e4b459ce605b40a48a95281a29d2590c05709e6330a507c029164201bc3a083d707ca0f8c09e81390252283ca0e87fd052651fc5c3854500624c8a507d0bd141d2cde277869a941f1d0484a8a0f05f64cd2590c0290e76401c09e859e96231d044e1850c8a8b3f6c18980ed0a19090612087fc848705740b64143819202dc99a831304860a4a014c143064e34540144143828600a48ec8544961b216c3f04ad1a5b24f6c14a44e9868a4b6427482fb05252b1e3b6900689db060c2e6856109da170a542c0c91dd1050e0148143064e34520a1c029028646142ec94108287050c29d489f8dea4bca318c68b1c4d050e3188029113e2a149128143158e167424b4ac7806200bc23d848d144e095493c8de50b152a162ec94ff272a28f68c289ed8c8e3a0a44fc06f00521dcc86b46318052020427291848bbf00ec7d84481968a2d7c1f68b208893370c0648b86868b02d405b86bc837b39c435e912f165100a60de85d1089200a49c2880900de00bc19383450bbe15842de86fd0c4a1d0a1a2c029089206f42e8947513b61bf444f87430c6243da0dec44900524e14404806f037a00bc19385df0b9615842de860d0a5e14ea0dec02908924e144049139018e191c0de86ed090212342cf87171b8506f601493851012276c0378647089214ec3529139157e00c4193901f147a51d444f81130dfa490c37b85070a9a14c49fc859d037a234c1a2856d10d6222c30a8ac6837b2c640de8bad266222346ac46b98e4a22d44358b9f157506f658c8bad03790d165c78345171617845cb4449957e14121a6c67923ca0a6a1a2cb8f150a2d545cb8e0b162107de6c990a30972427a014cabf068a3a042be8935272e0ca412a89ed0b3600a435c8d5500de167437984290a0a112429d81f71b8614bc1a64a8195022cda1a6c6b9153e0d34214839d23522a5c5a59421176d0e766c8909d097242820fbc39d02ce057caaf81f693db2afc1a2825513da4e5c58395550afa0ca45688b0d0d222972586c06f068a095449a89ed272e2c1c55f95550afa14ec9dd8d5508522c344b749ab93560a72586c2150c4a057c0fb49ed957e0d14740857d272e27b4568c48d0de61bd4282848093db0d1412a89ed0b3d2546410886b076a15bc59c45458b262afc282854512a215f41288647144d0bb634688b105da0a6255fc25927e9297614e92590531296652c8950869b2c345bc89dd16122d3c7058a7e868b254412c82510a0a289c37986470c820d344ef8129048301fc05d824080530d1490a802913bd296612c82510dfa141451386f30dd6191c1a68bc32136277a513c6a1264e1a6a4a8c35302720d2c37a86ef0de61bf42828d9a881310245e449498de254fc0d342ed85da0c4a48fc5d11d650ae615c829a91cf032489748af864e2964457844c912f123c6a293e88d47031405983128bbf063c8ae44e9862649321eecd0105250e764b7868b228e4e3a037c06f0ed6177c4a4806f0ed60f741ce91ef112e34d42be86a30dde4e5c1a688e7006213a2473c76b22791a8e3238da90ca71ad499544e98eae447468c84e90d4511de5688b92889b1bcc73a8a5880df239c0374345a42a172ca43803280df0e7403790fd28ea0d14203816702be424c22e44098d062f1a1a2c39d00de51d487e9385101200c48bf89db064e47bc1c783dd0dfa059c2ce8345282e102c204844d1cde1c848a8847f0ca511363468bb8868b0e3c2ce806f073a43f49c2880922fe47bc184831104fe0a343238327270a0f741c78345089a102c5dc444d8c8e00bc01883270dfa0f34226872116f611fc0c780c71b85113632386790d2e123492b434587964cd434e86b114b901be1ee839d00de45840948f3704a20c948f7815f068a00cc03f80bb089a09e4120953e889b247c1c1434587ba0e74037916102ce3cdc12887bb071e4a6c3238345282e44742079334868b01bc01583dd1e6e47bc23b406f80de04d42f9406f80de25241ce83dd06a624d48f7857d0a0a2daa037d1ef07ba25242be839d00de0d1423b8950868b01bc1a2825523de0f744a4857d0c8e00bc018838f073a1bf43b7847716d613b423f84e903261814390868d089a0a6c88e86730d3911de323827f051a0ae451386a108ee2d9a513c02f00620c24513406f871e0f741ce806f061647a48d1829280df0f748f789490afa01bc55f8647006251f473a406fa2121bbc37a91ef07ba15f4323802f071e0e7437e8d9b09da13a40c9860500de11360b3815f244101be3238031223a113434e88b105fa01ba910d41703ee36da849c27f06f92b3e0ee8f80957f0f7479b838f073a22c48494aa3957e2b1c5518acf0e263e62120c647141e090435e46a38c8e1a8a5b5c6470d361a8417b8b6aa2a3134414d50afa15e16fa329c4030a8e194c2834f178c8245ec5b54d9f8e72116c6d74bb9891a151c26a4bad9e2e3b948a84b67805e190c272925691a72d9c4698bb90bba2eb25c3c2b7266904fe09f825304b6367a540cb8728422a0284dc07b0102510284ad41d0ff9424e1ee93129d0b1a446d84e83915e39d627286a09b1304e452c4cc39b12330c25a84bf2135362684a8d890972424a6facdf729a612d46fa80071d06066c73a4e839d0612d474251ed805e125a0a1d559028648826c7c08d0a95) (q (ReplayFast.packedGroup 6 0x141429d8dc30d4a0d142948749013243dc8d44241874608543e882ed28ea04a424090fd04a20f5c9c28f11048214149aa94eb09d314bc6e14481a1fa0f5c9c283250dfa2582176c215064a0e8c03786fd05da1c7c13c8b711e7e07c432086f7057248aca00896f1d450bb610a80ab00de0bb439588b321962ab45548acd271a2b22176c21501560e8c39182ed0902415c0c88aa908923e0c2cc869089030bb410a80ab0e562aa445a887d158a2b0c53388d915790bb610a80ab0e561c7403787d1064a0e8c1768aad09ce172c5628481069e094451384870de253ea243c4e704a2289c3e883250dfa121c788815929ce4d546a888f6890322f444388b510d6044c7c891cd0e0607fc29b8ea685db1c7419286fd20ae17e49329435116e171c4cf8f150d2e0944a71421585da00a410a86fd09020f94aab448180520ae4037821500520ac45568aa9162a1ca445a88211542346c224d129158508561d18215089211f61f285d9282228f2224c06f042a112223bc683164511265548aad158a2a84766840183fe299a1eec3ed163d0ce65a18a7722aa2cba176c0290dfa0f5c810821485731c6c35782a2856f0c741f6940c856317e445b89b711c249ea10ac327232a0852114c6470e361abc74782830ce9085601483a3042a01bc193947502260f5c1f583cd02de44e41588229116a431455042298faa21ac8e68d61158905161eb9385028a225c11442158746085489c90fd04b251d41eb8113005214146e28b150e5222d445f886b1072473421c81ff15890ac657e8b5716a6153ca0986810d0644645b0421580de2ab20dec48115ea2bfa0abc5fb0195050e076834c82630f2c217810b879607b41e84029874600a2057ca8709422a4a018d4ff02ad00a6085859900de00a41eb83e507c6042c2ce80af0e8204c454e834104b209441a48031095e10a4268814302da3edc8728b28826301bc01483d707c602bc08580310262014c09482b709a206f2057c10b0b3200a41f2810b0b2a0f5c1f180af1e2e01bc01884e709ee09444cc86fd068219041a4873b200e192c2578339153a08547db90e527ce454434e8671021e0ac4469847685632a7433342158c0a10a40b6930b1ce6085415888d2815f042c03780290d1a00c41f183d705da22c414c80b50166438c1398d01015e0d3c96e816c815f02bc029812928de190c350426593320adc22440318062042c014873b0d1e1cd4375806f07c6401c1eb81bd837a1a7468082b9053100c60858599021600a43a08265006201bc25783d708520f8c1f2813104a209641a08a9d028605b47db928521ca2ca4269850c82871c8437e8339261605840a186f1048213a43028b55042b3adc7e88f89115a36420a1cb870dee0314a35413180520f8c1eb806f042900c601483490686099403783d707c61bf40988721025204e41ee80310c92050c37b8dc309ce43e21eec24107b904c61a186fd028a04c42b987210dee0ade324824084cb190401492c504ca042c346864b00de0f5c1f183e50dfa0adc128825906823c5c2a2829b1a021a7433884d508fa3c4429884011496043c54e8aa30ccf181421482b1175a3adc7c4819d1c911516320834d01da135215bc02904ca042c03783d707c60f941a783290656190434682b7053a1a8c121439d9cfa267a1a6d47f0625099601483e30692042c346834323f60f5c32092c50d1a1bf414e829928fa1a743508129027219cc23f8032821700a408583e3156108561a786f306520f72085c06f00520f5c10a83e302161bf412c834116be2dac1ce859b08522a7434888b9212d08561ce859b042a0d34085802907c60f5c3488265069e27b4991434d82161a4408582650af20d3a10ac10b00520f5c037869111720852132c02907c60f5c03786f306522e1c05a947f15a2501414a421588522a7c84b41578abe15ea085c39d158e01bc01483d708520f8c962864104ca2d7c10a834904b23c5c54e8e8309c2292c24b8cc30a92042c13b80cb02ae42da085c06f00520f5c214839d158e09945af82150dfa0d04962825907c60f9454e864106923a0c24b8cc30802292c1a685450dda042c751816d216e1acc67845459e2e139c320864b0cce1a7488680c5032215141588a948a8b18cc6fa42b194f62a5c53b877714e90856037802907ae0e7456382650c824b1421483e30e821cec37e82b1069e1bd4377832b1b3622bc54e8b2109de151410a822512de0a8a2a2d41b0c6d0ac65af806f00520f5c32092c507c60f943a08e83264604a409c8033056209cc2a2829296bf164c1ce44e982ae4c2c857439d805213a41a0825906920f8c1f283d700de1bf41ce8b5f16ce2dae95f84970dd63a0a5b3cb671561118e2318d2496cf2a742148cc327f210045888d25068a03ac0c88df520da2a4c3538a9696bf00a41eb83e309d209443a0941d04b20d2403783e50aae25245258a9d16be18142148b5520d12d7e2739355030e5254817439d84a20f5c1f1873b200e190451384e70b3e181403783d704ca1d04a0e825904a20d2421483e31e5213bc54e839d16ab46a45664b45929215ea507c22b1cad13a6507834f06521bcc01483e307ae01bc5a283dd89d22e1c34e947f07b92d1601483e507c61d04a0e8a0f069e22bc37e83d70dde1bd43798d9b09ce0434194831500de1cec8038265153a) (ReplayFast.packedGroup 6 0x227626b944a898f0fac2634897a0821d72434c8b5117e203c410883924b9208e4688ea48bfb1da482b871d04aa1d74a4085fd15f51ede38e86af04f21eda404d3411e820b22401c641160500c62f180308fa30a7c9d04477815611da3e7cf6d13b9061e00d81868f770f9c4ca46538c8e194a3dcc6471ce91dde3858f9c80cb016c03240fd80ba03f23a8d05519910f961f288028e9f005c949426f808a09ba0c3c0b9030d16be2d788da8e432424477470383aa40c236bc70b1f311b4e05b8ee2878701f41e1448b8982122a35cc0e51c9919fe1578e8919c5055e8f885d30bee055a33ec6fb12ed19ce157891729ea35bc2968fae89eb0abc9a184f512de4cd2338c3eb0ccf1a946b745fba6664e1a2d7c07d010217022bec3db1ff915ce52f90c28673052419c4325864a339a2b7c1331cd514f6352853c8a8b0f6420e8e1f1fdd14de6f681ff0a6d141e2aa95408a0b03248be44818432119a23ec5d7003605049e344638bae3dca1dfc2210ba648741df444d844e19f221fc4130e3a36d221dc2b517d910b608e86d71a8e1c92201c4e729d6172c2d98dc30a5e031c4cf43dd8e820b4a1ebc4e729d6370c1a283a58a5206aa1d1c4d10b3d0e2e3a181c904361dca1a8c7711f690d2e2e385be869307ec26a808286731c14474432b884a2bea194c62310ae108c61043258166416a176d18323924b5a13ec5290a4e1d8a12cc4e10195095635b86b5019501be38d86af00de3712128c76b0e361abc6e281730ebe14ac20b860680df01bc882422989ce172c2bf85c10de21d3ca754139977a2a540ff8b62825305aca85406f8b5e3a72014c4170319005e00b806f07ae0c9c014838b025100a6014801700de4e141d18809045243f2094c2792aa23cfa037c3a3002e01bc0948029064a1c7c13c8f3f16e2056c915842d0f720bf47514129802e0e8c09483e3157e14146e241298572005a018c7690d5e467c0b9843f0552094200bc0170062452c13e8017006204a409c8719074a43f412c832712e651d41eb93850dfa202428286470a7643c46e18345080614a4a3d85068273341423e4129802e0e940189475005248a404187150ece044c193897307ae4e1437e9021226e4b4c40486470dee153455a856d10d2449c5618abd15924b8c5624031806234140188017134600a2018c0170b3a09f412a832902721eec4f680170e320e9417687d114b204a43a08349212a0d4c01842ed802e1c641d2916126ea1cec3a08735283a0bb2194c1390f7627b400b8719064a0e9437e91132452095413e87d114b22dac3a094ff05da4dd4094815f266e0512176c2830d76292a13ec597002d09562cd80168273005c1d2806f005248a43b38715010609f412a83e312e63a049f48751126a2c1c18a832906560434089813904ca141422680330526227c14f82ff09060d2c35291130d020bb45a98b5d16ae2d8429c92ce85db444c34082ed07d62544419889d08760d441da882310da15bc369853917190bb688986811d96176c17689511116227419c83b5104621b42b786d30a722a02176c2ed068314e430a88a30da50bb61ee8b4284fb005c0148767074a48a437e827d20424b4c52c427d802e00a438a83a50dfa166c13e86f50de60d0c1a08d9b09ce0bb213ec029002e0e942cd85970e2a1d9c914806f0dfa09f412c87ce84fb2dac240846304f9120604c8b1088fb0f5c79b825907160c9c38e841d1ffe12040838380802f005c4ed8544802f005c8ec8017074611f200bc01700521eec2a2455f8e3a4452286c47f0a15005e1d1801700de1bf42a287bb07c624d40898e8120422afc2be921516c62d2454a8bb5177a14349a2955c8a8b005c565450d96922c9498a8bb4890f3a14041444995562f221a9c27104ea2e1a1a8cb2f168607fc53b434f974e45945c9434d8a5a1d721a5cf3b203a340a176c93500de0d3c1a986ef0de60ca439d826504fa0d34149427d816602dc81f426584fa36e496542518bfe109a00bc0170f7609541f180291d0209443578265069624d429d8d8884cb005c3dd802904a21abc76b86410e363a041f182550dfa14ec132900b050a0b4c04a8351020600ca132c0170f7600a412886af0c821c6c144867e84a3005c3dd8e8107c6095439183a3069624d419481390afa141452e8691091a227a10ac6b50d3500c61928383246600c20a2c7fd1d0600ca09ecebb298616fa018c32506fe01bc87e921b0525005e10a832507461bf400b80310e3e190437b813d258a157a018c017074600c4a3a90fd04a208544e98144806300c410a83a3002e0bb41288259089225244e98325027a45843a08b4504ca056493e8191018a07b4a738b868893005c2ad82ed04a200c410a83a313a60c9403784e70afe4d54513930b0dd60e0c1c0827529850bb610a8017074604f49ba4031802e0e8c89c82150e3a0e8c00b89d301560c943918aa90baa121c286803109221a442248f83032a0bb2286c13d002d121e38e89d3064a509c2ad84e711ca121c1a742ed870210940c842418e0a1c0c5d24017842a341410a80ab064a0e8c37e87d105da4e141eb90fd28ea2024128811302521204120871f1e4e09e466e864311c6005c1f5867f0d4a10ac35c8705175109061d182150fa20bb4a3a81290902044c9c2880907ae02ac1208647148a1c9445990cb0d72)))) (q (q (ReplayFast.packedGroup 6 0xe449d682b3080e393212cc40713623cc40bd832d2aa64eb434b86990622096271fc45f0e724eb497f83d51c7e39ac22d90e7047939ae71f8407136138fe7988391275a0acc2038e3f1c9b117411184e11ad538fe1c8832d2aa63cc4203827f1c630df48588e6909d636da22fc40707aa0e442308f3108be0cb4aa981e31c4f13846db41418282069a70fc5550bd64bb270ec3eb232d0db61b68cf69c1319043184dfb90722054413925c99e703cc6794df79b76499a689c51f1a2537d606f853e9bdb018403c8519238937265338db5958a07fc5564daf8df63b7c4014d339afe34c66c185a31a392b3e69884b3098234ca11ec23d002e097249ac3d90ed61034339867e8807172c20183d68fa34dbc37985b28dab1b743e886d491d3234467b460987b6173427388e9209e0a9c37386f10c1224d2466c3a9273516262a787090bca3d4c567930711962334467886b10ee221c8b285890c2e011c45484a328b9364e05a80b3084d364625c90629a27036416c8d12918714444614d8f8f7a21142c1851f2ada12126c5c03d00d2492c06b8fa69b13079c0f48eca9a633f5c25d8d309aef130c25b8d8a9acb006c8f64b7ba9a62dec25c8df69ab3016c0308d7c9a8f148c290907c9a8b37946b24d2f9a5a39847034d158d7a1a72682c0752965339634f8cc98a521af2661c739281d2fb6016801b04b92f2e808851f202d2ee6055842a973f2f242249491169125362e88857011e18dc87b90ef0bb6135c241894c972f2a345da8f2f15cd2e3e2f090449717181c3ae4b7b9d0e2dec7a84b878a72526a5bdce871bf639e25b9c5e1228a50c2360c6c120492dc62e58a1496cf2d9c9c349c39a2235544e14b67a28650c2484c76f12110ce62a78b670bca0ce2519c6f914652dae8558b8894d743b437b4a658a5618da519c76721b919963828e7b1166449c45d88550156128473686a70b1a28cc3324a6394ca298c2f58a6a96cf1c042f289d5299e3b9a5afc5cb09ce52ba5aac11d22a61242595c48321712ca62f28b218c2a4e7c718487990f2233a588c9dd0bc22dd2583c76f160e1182581ca9716062bba583c1612ac52c0e08e8b9495ff297c2844afda80e487a55cc4831a4929a655c811d14d12bee68893c50906135c70e4a3387d628ca27ac6a526d50e261969341157e4dbc20c864709ea0c341c446478c8e05fc3fe8eed012220a21d2c0b709c20e9474d477d865a101c1ea877c95571aa4303942495470cbc555423f865e09c411f940926a519de13c8aa3215a0c4433b4af587c208640994ad18a721b5a567cbcb1ea52b1e1969340932b34944ca8d8f223501666978e091f423f2c02c8fd48cef190433b4abf865a10749a04aab849e4db2265d35529d6132c2bf8e7d03de339a551c68d2ab52a7613c8f3e9503104c35490571b6e2caa4b7c199243d0146028825c8cef1c7c13c868d12de19da52cc4e11d35292e29c8fa8948b0c4c87191be947b0ab42d74a3384be4ad2194d0570e3a0ca223ec09108f904ee04a813b092a015a50ec4252149276e2e894fb23c2032a2a3c3db1f72276c2a349ed89ca1234aba49db891e1394aba49d3a49248fa4dbc80f1042163a4d1c5d9012635da4c0c96f001125de12e823d252d24d687b869b0d42023467344ed89da27b2481ccaf194a12d45f544e989d21a6a472c24f04ae240c776422984520f6c47486f111c908a62ec83db04523cd447448f79b0a398471f4229830608a22d7c5cd26ee16ba1a8c3e10bb21dac6f189351a1e3d741a848ef861623bc47b44678432176404b8daf00fa0f843b581c120a6105c86f846712ee260418345f78dda17da4cac0c909c2258474d4351841e08744ca83e121b20d4422f49958bb20f843b590d91bc6124c6d44935a0a6008449a49818c0254524bbc5d912e70f8430f8daf024e51b24b0c4e10a5255d249ac5d907c21dac829874308c2119c86c90db05de105c4b08935005a049c51384e11b9125863b590d92242124c4fd4951828249c24a4c1a710210d363d4834c926b51b4a75875b26a9246e3b58909861612020ecc1d9159e3b6a0ecc1d503b23c8247dc0e101b23602339c673250d23de185811891df47cca244133826649c2324c3e10de652ac3248647001e335c47780530c3d23be32486470de617649ee800f0d32142a474c4e726bd096634e869b05660962472c5d909ce53ac82782a711f5238e2ec84e702fa1702470c3e1258122c63098c9289030f841d484808b1f47fc7d6865a8a8f151c66b451d8c72124e12a93f0892305c48854351a3a60d9c519869c8317156ca1386fb07aa12449aa857f06a2124c0c590e901ce1472248c58f09211ace1ec82af0d721acc3dc88b090472604a7588270d4a208a278c5570ab60d6427848db849622ba458c3351dd922be1ec82af1052025404787b900f6291c691810b143a0954270869e8d730f6415782c910521ee403d8095148e348c54286b8901320a44048095148d22b604a849691470abc0984547856a348a249c55b1236446a0c3c6410b961c8424984e7242a45ec98b84cb055a00cc0c3896f0a8e43ea44fc3a906160f7c1658ce524d5124e04a84931a4914d635285348a7b3ecc29e944a8e43139c2d989170de21c82248c4e70ab612448de857f03de2dca3d5c55b29d64d5435287aa8d670abc29a86b30261) (q (ReplayFast.packedGroup 6 0x422c6c384b9210102a629380bf0f224ec202cc3d704320ea41f0819706160c44184843300b2231429380bf0f22070423090e90e72367c57a89fb00f607cc0e584d30c0a041415386ed1e2208b489a8cc9048e02a40508d791a12357468e80fb054902a610c80bf0f2243a47e080a91f9102fe0fa81fd13c502a610c8d2d118a0f842308d9f09fa3ef401e846d09a601b47df8fc70f26211415040a181ae489c92040598142016410c83a91a59028602c83a91afa02a402c83a9032e10cc05f80a719a6028442587e51b02461c0e88d78814f361c328865d1b0a0a1c6a540a183ea0ea40548059032e10cc669884b109a1f948c480a71b02461c0e780a11a11029e05391871b01029e1aa80a7039e09b407fcd0906ee352a05fc0bf0c96334c423885b0c5d03064f2807b13dd02fe9d392b3038102a602c83d7075235fa02cc3d704320ea40cb83110866104402c8407247e1e643f280c1040607440e680a91efa419403e89e5210a41e467d80a106ee404a054c3a904321044203923f0f321f942198197018202743088203015207340e887931076466c02c830b01fe11c405080bf19ea181207fc3a901420d540c790631ef6323c1bb837b12ca35448089183206903061d4821907ae3f041d482190822101c91f87950f42065c9ea80c101fe14bc6db807b1c0d03fe10c83a91f9103061d48219080e3efc91f8793108a08641d4847119f60a847cf82871f8d028607f85f280b310441eb821900b2028406b80cf01b63f9c708807b1b6e14bc7f08feb08e239949e582a11f4e0a1c7f4405984320ea40b683d7032e0c4491f87930f2a21143d08059018205d403e81ad13ca0ffc7e093d51c1a11c467d82a11c020a1c70a41758182016491f87950f421e4c1eb8219032e0c2c184817513de103c22f844d05c9117e9ea8dea889b0ffc3e4805b03aa4f3c99483b105c6091c9ea8e02881f08641d48fc082eb030491f879d10ce1e4c3e487bd043210441eb85db032e01ec6db850f081e3f9c7a78ef71fbe14fc0ea80fb1bde05d42c088dc881f0ea410c923f0f2620ec21e8fbe818348fc3cc87e50752065c2198203220e073476d923f0f321f940cb8433220e01643ca87a10f26211410c83a902da0f5c188807d035a279478e93d51bd2377c2388cfb054237541438de680b348fc3cc87e50f2a1e843c98845075208640b6841107ae0f840cb8311061210cc3c881c108c21ce46e5852f018234e40d68059220e07449ea8dda80b30ffc02c81db05cb4f546e940599f9a3f2c02c847105420a1c7e940c187520704184841106221e4410c83e108c21ce46e5852f0a1e48fc3cc87e50f2a1e843c9883b02da0f5c0cb8433040603040d683ff05ca3f3421e8fca87ff4f5470b42e580b60ba471793291c1d030691f87990fca065c219820307520704184841106221e4410c83e108c21ce46e5852f23b6016c1eb82e507fe0a1c226840f01823be4a598efe889b3f3c7ea86c51fa510461eb82190752065c21980c7039607d40f781f30382101c91f87990fca080c7dd8433247e1e643f282030f2621148ed805b0612103c77b80c11df23bd4a598cd32b5a3bfa207c433247e1e643f282030f261f243de91db1f7e3f047a38ded233a0fec9e742e585ca101e06b80db1f850b9691f879923b61f941018fbb05ca17c477b8ded1de90ffe1ff80d701b63e9a1ffc05b247e1e648ed87e504063e847d38f431a0a3eaa1ebc3a9010214ac6db81f50f22070427386048767168430241fd80fa02f44fd41ab8356103c209818f23ba07f405e808100fe4b1c74d41fd844e47740d58411081e104c3b88391031e07f41d98cc31d360f5c31b852f258e1af49f389aa87af3a6c29480cb068a3c5c4d543b3835610446db81fd044e47742078771031e3a6c2e883d683fb06ac20881fd044e0e446618771081e104c42b86370a5655120fec1ab0822389a0d5c7710722063c0fe933d10a2089c226874106120ecc54081ab02b636dc1eb8e9b1d4229921ebc1110a5e18da1d9c07d00fe020452786a106de0a1c1adc3b31245096634888b91d6106ae1c8818f1ac6539c7a68352831f0f54203839110a2063c12c83d5065a554c49f8f4b275a0acc15a84070efa086457a864919ae1a6c664854713da167a0c7c391080e063c22e846504b20e441ea832d2aa624fc7a593ad05664bfc1ff869b0dd60f5c1ad89f319de038c0d543ff99920d140d5418fa5fe1df4565818f062209641ea832d2aa624fc9d682b325fe3cc41ff901f10e218142d881aa87ff02ac1c88f31080e4234143837d08be39a20c7c5db07224bfc798840707fe078c41580ab08be39a40c78d6300360a1ca3888f688bf09641c883d5065a554c49f8f4b08bd20ae19685db04b20e441ea9553127e3d2c3be88d308bf172c1eb8402880b29a454d43ff8bb60c4412c839107aa0cb4aa9893f1e964eb415992ff080e118439c83d70d3633240d543d78de21bac2de835a84b30e441ea832d2aa624fc7a593ad25fe3cc4203877d076210cc34c869708be1ce43b887531c7e09644d8845b07fe0f5c4d8825907220cb4aa98f31080e38c21ebc355050e2b2c055909120d63f1c6c283d703be101406b8e69105a46e479143ff86aa41a48478ff91f8a074417483ff1056476c3f99539202e0a1c8468d83148600ec98749b19e62) (ReplayFast.packedGroup 6 0x1e7c17043ef8886144c1f780d5201e352c92587930f7a476c06d805b0112121480b86270f2e1ea47ab82d500ea07548e243ef804a3a4c0798442833b5114455404381aa511401280d51d26010c7ab819d1a96403c02388aa808701cc0128e9302c23c140798575202e07741f7894505aa40445e5858300861eb21f7c1611e0a15d480b80251d2603cc06a900f202a40442588513068712142c187c7109e4b0a06ac0251d2613dc70d901109de405401f80d5033e06747cf8f571a9625a4a01879302c23c146c78575202d079600d833526de0262071c0251d2607940f580e31f3d033e06792b8807f405406a80251d2600fc95c8d4a8363009474995290a8e1efa0cdc49f1c3504d606e92748203492c92488c2804b00946a586112022040480a89690a26036c29f831f10c9040680881011056403a080c0250c663e7c31190171a96035c80884b5007a01a4226879281531f8c8ed924b1a95010e0678d4a804b02a425781350362403c1a18025032e13cc70d80431156352a012c343026a13cc6a580a9026a134c70d802502023d5c05484af1d8e1e543d080cf0362403c021808703362132012c0250532005c60643438686404a1b0c527007a4044527805d0112035c0e78d5f00d64c443c983a10f92216491d82d5201a032c1f781ef279e3d5a1a1c0a9202214640d8900f1a9600f423684af088201b46a541b1826a133405441af81be274a09ad01102ce3e7c0af8f05039e352c02d901501be02a425785131092160c80b81af09a2406452781b11eae01d418f87a3238a0d0c80281350fbd0d0e04482f305b6406c4f2900c826b02a40d784d10532014c8e582c5026a13dc4bb431fa4aa352a0d8d0191a9602a4257879703de404c92a8a4f011237b416a80cb0a5e1b1480d41af82be3c140b38f9f202a352c4248583202e144c06f80a9201e135401e924b08d64c4434087930f2a476c3de81af1eae06c43cb8502835f21242c08587039e016c06f807501f646743bc831f0c7a229c330881929660d82054c84d1a96035c054900f007a06bc0af8f05039e0d0c808944500d22dbc3c985830f9220ec80b8083292a557c0f785a11eae3744460819b202613cc70d43439a9602a4807803d202a18dc9258795107e40442358488835f00942cf40a9a02211ec277901308e213f470d84fb004a057c7828d4b0b3e18bc0298c5f2646201c80b858316de12ec80c87310e5e1d0c9218343028e065c0d780a91ead201e403847b804a059c7cf815f1e0a352c2cf9011202a25a44248583202e4c8c041847908f6132caaf484d82ce3e7a415cd4b09fa386c27790130a3211c422092aa900f022487447dfa5b6386a317cd65004b059c7cf85670af2352c807944501ae00f403490110f2a20fc012444382c23c12208c1d1039e40348f18f0481c7237c7ab40898fbe18bc0718d4b1f3e49043c988450822038c221900f1f3e03948028d4b01124054808851300c218bc36486d1203640642688807201a4acc325925109ee404a403c3eb086a496c22e89bc8887038c7cf80e5200a352c04490152022144c030862f019a00f498880690c961e4c8ed883b0d92406c959900d03a25694adf8443200510462089017016602d405b8089202a184c7cf8a030fbf386c6a5862f28311dc63b8885c847b0b0411e479f8d2e406a208c411202d1dc68ed8ec68823022480a85150c5e1dc443291db0f3e401407284111c351e7e31792011a951dc63178089202a033429f46bf80b6352a324c83b2b7d18de25f8d4a8c5f02244b445f38f2a151e3d0849e88bf074c0e8901724764032226cd8f02be3c12221c697202502266a580e71c36022495544119d8e352a044c7950f42352c0738e1b006e0334044440f878e400a203cc130e850ffe29c8b2a87eb1be43b39478854b025c692818109ce53ac76b869f0de21bcc37286eb055215fc1528e8b05a50f5e0e3829f1d690a860c182af0541091e18c872b2872394412388be878747fc40691d506320f9c191858b053e0bfc1dd8e0502de07e458242e587da07f20c0c1810ac615fa153c3e705a60b2c0488a3c854b17649e288c50b790a864948cec84db331c8d7869e848f092c41c89a683fb07f408991ff101a203c8ea883313064ac20fec5d9012e0f9c9d581c703f222220fbc55b16bd07061ef9341055e35bc48b8e890f721bbc1e793bd0a5a35d431083c28017228c9a082fd001505d62a890c9116a21ac43e916507ea443a0b2ca9915b6432445f8839020a2b4c05581750d8610ac1f583f102c905d654c843724320fac0b2cac715ad04164ac90cc8183179477e86c0817f17944038f52815300dc06789c70f3e021a033c5270d7d01662b884968027005c57740058a4219748e081650026001494484a8800308641d4830900b212bc05494530622086400080c100b20ea41848219095e02a46d8948500021764221400186120ea410c8059095e02a40cb8433020a143c297817500b6035c0e081d10406019c3ef800110b20ba405f41c182ea08641d4830900b212bc0548d9120cd05d61d48d79020a10cc18483a904320f5c02c84af015214bc0e080df032e07448c387df1ab2361c6bf81752651070610c83a90612016425780a91b0105d617382e91aee353414381f6820b0ea410c8059095e0f8423081c10f22261c3b7859e817f))) (q (ReplayFast.packedGroup 6 0xd540ce41b19a6e2b8a0cec3df0432176404b88ef038901ae4a08943127a2ad400b8a99033a299c03583a9157a153c0d88aa106a23e2c7898d73159a08cc08f811712fe093423792f68363250c055898f03562b3456281af8bca1b02035c01715322ad449e894100d62a8455e87071b1a153c08f81171f161ca47898233116a093443587e70ad611bc3ba406b955a005c0ce8a6715322ad449e89410e4602ac1cb81af158a3974395811f022e22d4459859f095e2af403587050672153c56687b71592531caa088a715520c6c1ed857d083a44cc89f82b508d2003a0d7c3970156250c2cc8ab10e5622d44358abd221e153c24181af159a17f41948f94835f038c33283eb07e22b2466e8aa8833b005c7bb419b8aa20d1a0c2c54d26a9041e67c9159049622d407cc82101ef17641f3809707ae0c8a071c0ab240a22fc41c8ef31771035636686c308560c04383831724263b3c3938045116a22ec45987eb101e208442a8817076a43541b18365260a03cc12687e70f7a466ca94826901aa1dd452d8941115e26ba06ac4a30c76197a053d37915d9027e06c84aa813354f46c340898b9a0a82035cacb0f1a2af2021c5f90b4e0bf4610403f816a0bc49904025807e3e7c0b08f052022010c80980251d26352c01c8089013201ac46b4099804a3a4c78280f30086404c80884710a3212bc4b480f7202e121473187be811302246a58f05202200fc7cf8583202e026425790eb12d102660128e930072010c809901108e2146404c844f20290266808803f1f3e010c809862b0b4213f446087711c3502260128e931a9600e478280f30086404c8088519007e3e7c80794450686405c04490150c561684460885d23b601b2044c0432026492c324879280d7212c42790ff0f3a179ca32403f8d7e01ac04f90150086404c01f8969043d00fe06a8f05007e027c4b491db013e405406f8f0e807f027c01f8e1b014e403c027807b00d6405430980df03a6176c02180251d2602243f182050412065c0cc8301013214047ab9005057a0b140838e690ae652342de40d5813e00fc70d80a7201e01ac80a861301be074c0128e9301aa401407187bf23621fa43f18205032e06e48e590031fda08c494040e3804a3a4c079806b090a404206ac0251d2603cc035809f202a184c06f81d3060208243f1901123621212053c043202601ac04f90150c2604046a5409f814e4044a22809f004a3a4c053900f008e01ac0e98043202603546f691db05c1035606b8d4a813f352c04f80251d26029c80780470086404c035851b01aa12bc034879320224c446c78f0509a603e40719019200a293c08883a081ab029ca2280a7201e01ac808809f05aa010c809851b2622192c06a80831991038e021901303d625ec07140f981120b6c16b82dd201a400c80d807f2411029e07c8f0500d606140d880a6830b160c80840f98086404c035851b03a601e40128e931a9600e406b80f91eae07ac0c285a1032a48dc03e808905aa032c294901b05d20b8c207900c830b40446a580251d26010c80993b90f2620ec46040f99a96009474980432026464403540a789fa386a035c0a712d2405c03580f7811253c2053d017004a3a4c0538d4b0072035c03487950f4203dc27e819a81ef009474990171a9600e406b80690f261f243de80432026404428c806100f200fc70d80f71e0a03cc0e7814f10b206140f781f51eae40341fd90f481ef405c053803f1c36013c03d806b16de404402190130a3211c40128e931a9600e406b80690f262114254870f00c201e40448c5f03e606140e6841103a23d5c8068107276e27941bd901b2486195c019822d0eea03dc07c925f0949061603d80432026146423888450952018403c808910b20b54065852f01ab1aac80d403f804a3a4c0cf803e814f01ac0219013202211c428c8185095206740d780d501ae03748028de5014d0356021901320221464238806b201e067406a8795004a3a4c02382e180d2352a0d7c0432026404428c847100d6403c0ce80d50f2a07e46c58d4a833b010c31192f8830b01ac0219013202211c428c88472386219406a86110c4637d480a40d590b6010c80984dd0b42020c302406b80d612bc0219013202211c428c806100f200947498089099a134480a8d4b2032037c01c8069149e0c7c3c987cd108a1ef425483a113ca40340e8925b2b4a400c67381ef03e63d5c78280f5033243d46af8831029d01ae25780432026404428c806100f200947498089201e035429384d31a96406406b931100d6293c1d0879308be216416a80cb03de07cc7ab8f0503320d8206ad00f0086404c80884710a3240546a58441249502a647f8604808702a470d80431f3e0094749819f01aa403c023819d1a9502a680880251d26010c7cf81851eae073403a81af015213cc80a80d5201e020404483ef05aa032c0fa82e120190fbe258851308d6018406f804710b220f20c2c1af09f2317c0c281b30e8618943cb41858152022404081af03de032c2dc862d261a006c04c8185083e183a0d7c4f3202a035480784b10a26010c7cf80df202e184c29f81af1a9502a6279901501aa403c258851300863e7c06f80251d2614ac26f90170152074c30982050a7e065c0cc88631eae363c7348f0481530354054900e8087010c70d84f3202a0fbc80842e185d2) (q (ReplayFast.packedGroup 6 0x5945b7422595620b9400b8adc8403005c100421f93ba4e3446880171bf62b72100cadd13ba2de4558821f16660fc410081fd16fe29fc0ff923d0b2e284210fc9dd065a1c84563936f16ea0fac0b7928f16dd086e558821b166608241ec891f16fd086e4ee83f101c608462cd8b7e84130cb410489dd01561c0439388b321960fac2158d6d0d4a2db2104d341156108064ee8701015610ac39386a50d4e22d45be88210f6507ee943828d1051073638a8ce0837321ac43e819a8363156c2ac8d25198a06b42bf4175a236039c69241738e761ce4522416587fa4a3a014c0290bf21da40b940438b8e3aca014c5f90052238c1584029805250d4021950b0a9209520abc4d30d2100a62fc8029116e1da493285a70ec61bb44fb93b30d3904a665784b5194902c627385c08087010c11285f90ed21d8c61086ed13ee078ca1a825480870894a1a80431d8616642cd8129090d010e0f38043083e169c37689f70bf23cec2c9821b122618cc2cc80830d2235940fd40438b4e1bb44ed4029844e0ac4a8585f90ed200a411d8c210ec60bc407680b08053542c01480431a3e50d420a83e10ed217e420b821101da06c2021c0430a86542a021c769018e02dc06485f90402171c110899f0a5a0d343b186e3088900a62fc82010ed2171c0b28157005216f40218525044e542a021c5c70bf21da4100816502ae00a42de943507be1d0c37187610086169c6e38d070d2e0c3c167950a82af05943b483df0bf25094100943519be05f40ab841502ea084418381b182d222620d7cfe51fba12d469d41758b8e17dc86940298dda158c014876082cb1da42e389f70dce440a0abc769047609f4183414984aa257208ac76b2949041e9b48490820b160c9d740d58e861ba41e540b18dda055a035c8791fe1011e2ad81810f563b7c3fe401580d6035400a80470162005c5698e5d0226047475f8a74816301ac00a914101561cac45a886b008e063c8ee80b1177e087c5748ba1168627542168113020e0822058c06b002a02ac8ee818f0e5622d441080b117522cf408a8a19020904563808da0820b176c5d693550b96139c37885610d4217041c6829f02de4cfc57140b180d6005405591dd0e5622d443580471a6e443c08984832a5604142f28bad01622c0a082c06b022654ac05582390d8207e49d58b02808f01ac00a83df01aa27fc5c191b7161e24fc5ca91dd035e2e3200ac015002e2b7c03580d502ca02ac5c18705020a2afc59c831922da044c39388b51042203c8fa824b01ee2a0c45e888716a627fc02385371719011e0898abf20ae0ac42fe85990322023c2a4822516f6284200ac06b01aa005c0b280ab020a06c43958113002a22d456d8b571042047455f870514f62cbc9f6824b01ed005603580d5002e05940558105002a2b8c8ef8abf048e2cf200ac06b01aa005c0b280ab020a1c1439388b510d60054023809702ea08b2023cabf15ae25b405587050e4e22f4443854f0e4629bc023915515d217f482b8769056202d4112894d172d011e537811512ce25ac05587050e4e22d4435910f008e22cc893887d0a9e1c7439185db037207340a48aeb02e6111c3b48b9711b22ba20a4c14908d6128489941498e0a02ac39388b5114e0c544599127117621542c6877b0cbe052412f86c3098e0e1a0e6c04708de1de43c091330f0a1efc250825a83730c84453863d0f6e2baa00ac06b01aa005c0b280ab0e0a1c9c45a886b221e011c45991270a9e044c0828d97022e06e44858907157e07349f69541046611bc00a877f226618fc87f84a122c6096e679858c837302ac3828727116a21ac88784830bb20f9c04b8175227e091c9d59395038e086c3cb8baf168623ac74c416595a62c3c5898d971b1a29d4864811307ce025c89f93ab04362c7a082c01701aa01ac0b28ad3161e2c4c6cb8d8d14ea044c082416580d605945a98b9501c60fac5638aa682cb02ac00b806b0372096c5819205116a21ac8ef81651b4a29ec07183eb07e22b1c0e6425b8156005c0d841b98156005c0358105022606c672e81b0820b025c1f385d90e464eac1c5821b0dce1b942658605175a05ac64a40d5802e096c1aa81b90e0e01ac39488b5117e203c410886b10fa20e49548105054203545378adf15c645942a78efb04d20f6415788af0f720b149ef83eb04ae348a162c72115ce0f6453792950332174490885ab0dca135c2d940d58e0e1ca445f883900d635cc789824b115e07341f680d5086d09a656b81cd1e01096e0dc806b002e025c3838729116a21ac43e825b15be066c116425b8e0e1ca445f8839116a208440780971ae63c4c7d28113049603dc4148b2e845b2b8c5738ab9221d06e60dc806b07be1c1c1aa8723002e0ea48ee830b2852096c0ce822d04d20a843b58dad1a6a233468c841703f20b1424989810d6a1bac0538896858b3cbc4e782391712176c35a94ca85432bbc5818d72833b0ea4233819c84d301ac0dc801707be0c2ca148a97045a29bc541876b0a9e36b469a8f8b1a32105c28e425b95d22e345df8d7308ce08c608e8a8e837301ac0dc801723ba08c45748253971a35c45474231818208b65c18ae31e5e2a1a10fc38f0b320e7c1ef8b8d14822e8488789d50906044c3f6937304a6096c37a86f326ae277a104ca87035e2a3a0e6cb39023a29da0dcc74500d6) (ReplayFast.packedGroup 6 0x10a452690bd038e026c0ca836280c70d1c156817d0d2e3cec37c806326ba071c9e4878b24e5071e1a38f3b055a05f404b807500e637f46ff83511be5018e1a382ad0d2e3cec04b83e700e201d40398ed70d32176429d94bf03c637f46ff81c71be61d1c0898063054d078e2ec83e70a763b5c1a38f3b055a05f404b8071032a078c0bc861f07ca00cc089823900a60a9c68880a30a623cec3188a4d16420d8e1b1820300e60d4472985831bd10d8e0398e491c86376c2c18a131446178450643518e8e080c52485dd14710d1e1a381ef03d22c2a1a3c17d012e28cc305852b0a4e24c217bc3991c710ab604b82ad00e20abc82e864714610ab60389287055e28c40bd8304854f26e41bd897482fb025c1a3817d14660f9c038807900e601dc27382a5126238a417b85291a92044415680cb1cfa0a9a1a3c4e71bf1080e4e28a2307e22692052d36f055e0cd41e784210291028e03a807900ee27345148b43171a3a549bf409b9c46397c32e8e4e801b0034013c59b14a9003603a807900e60d4451f8363146a009c502932f11061f6c1a389b5001a005c20689712692445c488400d86a228fc1b18a61143e28fc1a88363068e26d41c3807900ea28d40138a05265e21f444588830fb621fc43b886d0aa210cc04d800d014a028c03992ef0e16396488785a923f2493c7fd81130962281c4b8934904061f8c8e191b1095222a432b9298868f01e403a8351147e0d8c51a8027140a4cbc441882719d20d1a1c3c351147e0d8c51a85dd143d009e1a88a3f06c628d403a807900e60e1c53087dd1222009c0d18555143d009e51f835106c628d403c81f9004e42ec50f402786a228fc1b1838714c2009c4b88883104e33a423a89b4870f0d4451f8363004e25c451a807500f24d8c2f088831102209c4678ce9136a063c4cb870d2a0a1d241f586a51ade251a1b1c01706c50dee9b88ce886c728b42cb876f0df201d4039836111061f6c413896b19d226bc1b189f5269251e447e436380e20eb43b7859706c2220c4138ce9135e3b841ea887d111601d41b18a090bf64a3a1b1c76f0b2e0d84441882719d226bc3ed807500e64d2437c947912150d8603a8079265e42ec4fa435186a229521adc59717190d465b88940868f005c4b84343867213dc4cc882886730abc48b87d123561a7a198d1b3217605bc26b87d0864f3b5c153c3e70b9a0a9c87385ae80170c9c00543298bca1c0440e432581922962028c05105390c8699d88ec863f48bc169430f8d224382183d04920c610d47df42f1949e01fc03e835a85c31dac188902c85af30243a142cf816a48c2162c497009e0b4a158cad3023a29d2151cba7173e2ed2150ca171de1096e38e83d91ffe10747fe8f2b03de0c943af4187802e2ba2086d1f51685041e086859d021a061c083864101c614e405f86a50c61041e12d85971766038c5c88539020d061e08686f9032e0ec43a286110b96139c0c384030de21bcc37593551cfa43a42cb8842830f139c2e586f90c82002438b84cb0dea156c421854b27f20e72086c25b01821d143088bc50c82061c08685cb09ce4dac26586a50dce1bb437a855b108614c405f410d8182179438587450c2204320c3c25b01822f1432081970bca1c2c3a28611030e043630282a111961d3492283eb032e0ec45da8449164a05c438f83931f0232540c9810d14d50a86060887d11b22ed20c3d2c5030e2b2a12dc0c10d4e45e412d88cb119e038c410886b110e0a842ce85951725066632d819923fd0a862f2854f0b1215b4442861684fb25bc8fc426981561c9a054c4e701524d5212dc539165106be56781ae84774c6489d413583a204d202cc47900b108e61f3847c845b0cc45d541d583aa3742112c609045100263588008836f01fc21d404b809606da10fcd65074d086e01d9236829b1c4c0a64211823a15440b88af30f0619aa104c0ab0e550596055920481c7038c5a7838f15ba0594584820916fe1df4599821f16d2086c8b882111561086e0718b4f071e0594584820916fe0e543b7821f16d22774508859b14362dbc5bc83eb0eed08260b28b0904360824599421b843e27743808165161202ac39388b51042038c5a7838f15ba4e44748824b0226086c508421f843e059458489dd16de1c2c2cb8b7f01561c9c45990cb044a164c5bc422593ba40948bc86a526d62df210fcb750b2e2dfc4ee870102ca2c2405587271166432c45a887d0df6038c5a78b6f2052155435286a716fa063c320871f0baa14f44dd82a282cb087c1aa889b16fe038c5a7838f15ba08b41128b3302ca29fc508866b156205c4108cb7116e905960718b4f02ca0d5444d8b7f0ede1be41088b792a762c42108c35511360842116c9dd07fa2ccc112c0e3169e0f540b2835511362dfc558891f16e22c445bc416581c62d3c1c78add13ba1c340b28a7f043e2da40a5880d1562432c922914d0e9219c4599421f86aa226c2cb8b7e82cb0d540718b4f071e2b744ee816516664914465880f10423c0479c81130496086e07b8ab082cb038c5a7835511362dfc3b786f928f1038e0718b7902ca27745848b6f07ee1c342f294ad0d9e52c2071c16511362dfc0718ab104030f6448f416584360802071c9dd16660fc40b2821f01c62dfa10fc59b040205965998b0913ba089453f821f16fa19044118b7502e2))))) (q (q (q (ReplayFast.packedGroup 6 0x80404d406380862954007800d00ea01e403b861101ca23d448a8901030e4d8c2f08063110623c4413809b065a0abc9a0826d02f90396006804300ea01e403980e5147227640ff81a30aaa288a072c01700ea01e4072933b0fa644b49b18043145903960218a55001a01d403c807312aa27249b188830fb60502021c0e50086071c0218a55001e003400b802911da25540ca8ae8808705e452a800d00ea01cc11c822d00861d9c087899d07b23f8c4e09349023a359a087c239021e29540218195a67607fc3ed87d9112620dc21c83eb0329043e52a8043005208b411c807500e6091440987d9021d0916014814b06b5010e116823901ca295400689d9048a010c5244245a6761f5c891814b0b2e2822116c17901ca08b439089b8808705e407289b907b2010c52a422d82f2295437c80290ece08b45a1898d07b209149a8422d94aa165c11c8179001a08b44ce89a1267604743eb886d22ca2692116ca550ece08b2122cfff0b623caa11cc00f01ca245452a876702f223cc116c6f90b964d420bcc179044b003c48541a98b2e29520bcca550b2e05e403a80730352005c0148ae91e162e320d4c0e500ea01cc50481a9104a1f649a481c68353039467481c682f303940bc8a5500ea01dc99d87d323aa33a41dc83eb0351078e00b895a835306a40e3c01712e906a699d87db112606569738eca82f32954007800d00ea01cc47a801702f22552072c00d13a201d403b80e5032a4cec3e991d526fe1c844d741958e42003c0d480e4830f003c1f183d9030e06540d4c8f3013623f441388e8832b01d403b933b0fa61f6c8ea889326fe42644d2418794aa003c006807500e623d44aa899d02f333a441287d902834d242cb89c081cb295437c800f001a01d403980e511ea27343b685c726a219a44ce895519d220943ec93490b222702072c72114aa03942cd8b4281cb2954007807500e601dc9bf88250fb203940138905021f4d241ad40e580ea01dc9bf882711a24e345268a55030e1db42e3866912be1c2c27a8d4e8137003c006807500ee23cc9bf88f4801f2954006859b075e003a031c3f700c5003e2cb800e80c701d403c936324065412007c09b0df2003c3969478801f03940ca806301360f6c37c810f07d6003c37886f32086340c48e83f71295043e0728179032a026c2ce83f500ea043c5248a29251e284a087c075021e27e4504928f13e9043e03a8079021e4cbc70c887f10ee05044cd8a2313e217743899567096240ca0a0c075251e4a444c2410f931228e4506806b13c1003e072807500f2003c7be807900e64edc71c81ad035205b2007c4e501361be41ed8179021e0ccc19a807100662ddc199807300ee05ec3cb83c92506003c5d68e2a821f1bdc1e6847f021e1592072c1c70df2026c1968719028211fc2cb817901ca1a642b28f9a828301e403982f701ca026c0f183c702820acc0ca806307b61be403c81b503521d0c0b98399040741947e084352095078e03a8079040601d403981e3073637c20f1c1c70df2026c196871908fe039415a8071012600ca0e3c09b01ca018c03a807900e605fc0e386f107363df46f8869709e63e147bf890f0d923dc20e3c17f0459050604d817902820e6403a807900e63df471c817b06bd050604d80e5056a0cb438c81790df201c423f86991f36040c0a0856481cb026c0bc8399065a0f6c1e8857d00f201cc03b90371c4a46bc0d4903b00ee01e481b80731c4a13cc0728a49145217ac5094179844a026e0ca81c70e3205e404d806300f201cc03b81e307d608e41cc8e39206e06a46808fc106fe10d4122947d209508e603a80790405078e03a807903c6080e1cd8f7c83c701e403b81e31d7a0e6481b41e380f20e6c83241c780c62484031809b1296018c04d81c700ea01dc9bf882711a2078c4c68cf71309078e03a807726fe209c46889391fe224ba0e3c075133a27644e6897d23d6209c468924713890656031892482fb0e6481d41798136018c0bc807500ee2494490894b242e1c2c49741798136018c4a589390bc2139c49940e59b4e40e204dc06300e201d403b809b214e05e40be8ecb1e76356c34b8f6b01ca364c1b38f45146201d403b84f31ed2184c49c40e5884a01c4065835500ea01dc5188f61140603941b58369114105f60bc809b00c61d9c37c817d032a340c03b80751ec628c434981bb121e3d140e38f5e832b026c031817902fa1d6c03b80751ede1a7403a80770c8229347b2865d0ca23d5476e82891ec105f685387150df21a5c68181f51aa216d4303417981361c5403186f902f21a5c79d8d03114a35420bcc09b02fa1e5c03980771d96356c0f684270732389204dc76700c61be404d8179032a018c03a807900ee3d9c17a8e9b00f201d403b8f6700c634047ad86af1efa293403a80790e663e3432a8f92832b018c04d87670df201d403c80771a0606547b38f870d2a06ec4878f4f1eea071e21a8924832b018c04d817d8ece1be40bcc1b3036a1d0a04dc7150df201e403980771c5237e404d8ecb1a06259434a8d9a813701cc03c80771c5237e417b93b280c701e40318073012e05f41568df9032a37841a38e5500ee38a41f385d9146652fc72282030b06392a031c4e1012e018c518807106465124182817909ca3bb2031c347055a05f404b80730d2e3cec03187190e2e) (ReplayFast.packedGroup 6 0x2cc05c80c71aea07bc0e18113002e05e43b58071082e028c8dd81410e51028e58590dd03de1b8c3b0407f838a518c0e44021818617643b583e10e861b8c86c822300fe0084206952d11c208741784021818617643b583e10e861b8c86c80a3044605e403f802105e20874046897305c10bc63b5825509262e2a162c7610a5e1d7a111c0c30ba647c41f0876b044602cc06385ff1bc635d2111c0c3044201fc3b588e123e210542068857077e337c046911e82f3082445e8887284a176c061841307c21dac8a08391127e11843c893a51275050645a8f031531030e061812d8b2a0052061c0a30185046e3b588cc82333e3c16240c3818604562c9801481871c8c2cf808301861dac08d85d50df60c24188945b074a152c08a40c3958a046c04180c3022b0ea46d840c3828204b458a81790e4a22f444385310c3a07e408c807f028204b458a801702f207e408a8725116a208440783eb01862aa40cc8a6682f31c8c45c4141835605e411184130d520e4c0a042b9a4861432111c11b01060e446d8417983565094209871d00fe05e419782b882f3336c0d58179025a046c391818f264e088c37486f319b63794350848708a20d22111d42508261aa438e82231b6d0ae6555822383e61fea0bcc41302363e5c1c882f0825b446408dc12d01460ea408d82b881471dac1ef80a2825b1c8c34840c395a62b9c5378ad7063a05c48f3407f818601f403f8d268187030c0bc83a90c02180c6db876b09ce0d1c1118d1904aa04b21a3c76b2736117420a875b1d35030e3b58179068e1d8420b80c2868f1bb49aa417987aa1dac0bc840d07a61ad41d483472332414a1a3c3a91b6e24aa198c71b1da902f605c80bd0c1904360868ae8864305c457e42f79d4a343429183f7062e20e440a878f086e10e479c911101ba074c116423b823a08ea10dc39b0d750036006821a80cb003403242f3801a4a7a172c00d23490ace0068fa2855b00344e542a7801a1612137c00d24b509b600682f282ab00340aa4269801a09ba12dc00d246d091600695b081fb003407e4239801a3b12116c00d29c90896006926884030034a4740ad801a02b20f1c00d2459071e00691c4838300343d841b5801a1e020d4c00d2359069600688c8834700344024195a0ee49dc83f4187999214a4277940a82fb2ba48a48b4282f34d1c89b4165a33e2f120a0ce5708b9043e2e4855881ef07b40f78eca81cb453c0a540d597123cbc546409b976e2b0c04d80830b32020c06a807316b62e6c07290c9116a22f445f880f110e20e407b8fa5157e2c7207bcbaf151a07fc6d540e58b2a2d045c48f2f151a0b9412380ab1639035603980d501062d048a080e525c2092c44f40e58d021a0c88c8bb281ab10343b58dac81474fa400a4063881a018c2f181c081372edc03a8bb480ef03dc40f8f3c80eb020c3b387150d1e45aa039c01715cd01c6205817b12ad018e20683e10ed624d41578ce31ade022c1e781ef04a9010e08980f6804f06e457d888b26b1003e0c880c5018e3452006c00d001e22d4104800f116a026c006400f802e2504013800d0086003c55f816504d21c14511400f80c6092c4a08043001e10cc45786b880c701c4039880f00c501ce4a08027101e003455f816504d243044ba4071804e00340388821101e003c03a807280e301c4134407380ee346c674807280ef254c79c897880e32084407807500ee1b641dd833b12a5009e00b802700e22462013c0a300e2035445990cb10fa1f540078433001a005c0138ae9064202244af833112c5009e1ec82af001e003436d895f12ea1c1401383eb07ee2b1c4a740a39042028a038c07101c9010e4108042821713844b0869a80e301c44a040798dea0c5419e81130aae0d645234071801e035445f8839101e01c415787b910120f649f485d5001e0abc219807900ee092c19f833b02260c549b7934102160fac21c843703f20bfc9d592871b6615ec27b9037072e0ce206ac9fd01aa2502072c82119f9035603c807510fa4cbc51688210e42028e00b804280e7005c4a7400f801a01cc007809ba18a2642039c00d001e0822031c9911e7225aa021ccfd12d5003e45a882113a2003c4a080430ed6005c1ef807112d633a44d7840d126a0abc33f94f5036a0352021c8b51282003445990cb104201c44c88a5b0e0e018c4d782af0086009c1f580970ce5009e3a58d6d004d018e03a80770779010e48588b510fa1f5403a807900e6005c4b5934913fa19f451f872126c628b2013c6a5233e2932007c9d1116a208400b896b19d2063c4d7400d801a009c0078924804f29540078225004e24e499d87db112607fc2ce8ed1124d003e52a8597004e005c021800f001a01d403c807300c6258c4aa88ed15d2078c2a881ff0345018e051802714aa018c021800d01ca026c087811d1e120dec4d440e58146009c021800d01ca043e4fc8b8d13820d8443d933a81cb01d403993491e121f5c4c491230295028e031802714aa010c007807500f2240447c932f10fe220c891882719d223cc04d88f111b63ce204dc76704b5018e52a80630136166c524409b80c6009c021809b014606a45c640a39452003452a807500f201cc2b3932f0146220c3ed9349034a4ba4574409b81ca220404d40e58086003c480807500f216b447e409b801e018c4828a55104a)) (q (ReplayFast.packedGroup 6 0x8c28993af00ca32640788d0b02ba32542c18c1e81eb1cf437286e30dd21cfc39b86e706aa47f41c186bb187600945ee8c4b191a323c0af80d7045e08ec235802305ae0b7c0328c9918e603d49598697185a2e741e3946c81471b8c37480a323fa06240f981ef004a312c6168c8b1a56307a051c4af03e2028a0c4c189192901b60cf80a1095e0a44143828d17ba0094625822f007601b43c9919b03ce07a4645923502c2307a0f4c0e90dca0bbc50b939920ba4bf20f3c0e90dca1b8c39b82a105c20d3410a419f844e084c3718f5d0896115405084af0e7a1ba43738c8b17ba0a1c14691fd004a312c117803b00da1e4c8cd9235183e4edc8578605061904f61488bdc81671cf439f873717d631145ff8c971a2e05a40cf8406814302cc05086e32906031c05b80c90e7a1b94189854109264cd427082bd0a1102ce2cc80b2820b06f456540b38df60054059830505a102ce050873d0dc61ba437c86e7018a02cc1cb87f702b6157c64b8381015607d409e88d3192902ce05084af05fe1cf439f86f90df61bf437380b3050a0a2c08283eb142e07d40f685bf03ce2eb43a280150842026c0f48b59162e2b945c28ba3167e384c5448437136e20ca0f4c6fb002a1bf437c84210e7a1b8c39f87370bba2ba45c68b4304222a44796811322e1079e0fa84af18862fa463581e718ad06f637d8014820b1bec00a81050dc61ba439f8737037a0a843b081f3203e07bc0f481eb17ae306461a8ed9188d07ae0f58bd117a634ac5ec41eb807601b43c9919b0466306c0f58936846700ec03687932336282c61b8c2901ae48e40f5c6f916920fb45b141e997be30f46308c4d03cf490401d822f05d506f637d86e90e7e1be40de81e9203e07bc3028af90b422f7c61e8c2f1e9252820dec6e90e7e1be464e8be918d6315c57c803b045e0f3403693b70f2630948cd9234820b1b8c39b86e70bb61d849aa8bac816702cc06280a10e7a1b8c39b86e7020a079c1508a211ad616fc5d681bc820b072c05084af0dc61ba439f87370df21bec08281eb031206f400a876103e6407c0f78bdd1876324c6458c1f185a035c92085f101f61e4c01287bd04fe053c6258c8f0076144c12283fb07e62cc20dec6e90e7e322c64a901f153d062637186e90e7e1cdc2ed87610466322c0de83cd03122eb2119c8b1187507ae2578c9717ba30ec64580d724821e4c3de81eb03e607bc0b68c1f185a133408985f101f646746f78c8f191a00941ae83570b0200f4235827f0472312c119943b091507ae64586e30dd21cfc39b8761192a0bc40f583cd153d0bc62578c1f1b1e323a082c0b3018a12bc96f81f5014613345ee8c1f192a323c646851f0209028e0fa81ed0e7a1b9c2df86f90df61bf45ee8c3b183e32546168c9301ae490430987930f322ba45c687bd24c646746f781971b2e028a050c4af0142166402540a18b320ea464b830b0dca1cfc37c80a1087e19dc0c780ab178a323c32a835300490286063831106160c2439e86e30e6e1b9c05082f102223a84438875d0b7a0c365d68c9485e32f742578c9316a21e4c0638c97191e1354178802d02ba307c3628d8f193214bc64a42f18dfa27ac52e40a1818e1cf437286e30dce192c33d8f5904fe0444297864d0f5e16f45d68be9197e32b462b8cbb0bbe32d2025c3a906220c2c18484330e7a1b8c39f87370dce36dc6d481cb042611842f492df03da05b42df8bad18862fa461980a1257a065c0258bfc85c31b94a3f42d18df22b2a161c163184d08ee11792e52605088e372953e843b324c25c8c8e829b173404b84e3091a142a013c5e1004d01de089807681230fdc40c8833119644440a684371a1a3a9417380dd0bda0bca045c08b01222b1c1968af126de41740bf87fc82eb482c0fc83f10b1d020e03a80150b362e4a03ac015172601d455a84af01062ce400a8b9317062e3429c87670df20f648ba83af0d162e4425081fb0e8613fc83d4083971a020c55a8015172608745a98b830a721d9c37c9175075e1a2c3408b91094228cc54181ff0c3a222c44687d510fa214c46c84c509922e242418e610b9644dc692911b02ea4ce416382c3141e152c0b786d3060d08763b786f9043a2ad486e8a82843b167438a83ad1a1e2e34041853916722e0c55a8b7116d5083e10488b5101e2a648fa8aa883930e5c34888f682f707fca34876529c105269468a72814b0abc1ed817b05a24a1c186825702921f4404080a482930abc1ed817b05a2095c943830d00fa05220bdc3db00f6022c04880a5029305fc0bd8148838b025c3a841b9934609720dac6b514b105e631e863b0c6a06d205cc0b9002a05e2061d12b07f254c205cc0150e2a2b2c0e2871501721c6c5e280830c5222e40dc80c30dc64084250932d023a3b240b4907e838b166406141b98e2a2e9a08dc711101a3ce205cc71517261c74010801715be2c3c5a986ff0e5235cc45a882102362ce405c8ab482373bec1f68a8303fa2ad2061c0150186046a05cc6eb0dde02e208dc71517261c545d3871515961c545de8715176a05e438a871d164a1c540dc91f903f2046c09c93ab0226396a0dcc88b10d606e46d28a9482f31c540a0c01715d9030e37586ed29d61d549aa40b9a6821d5c9a140a3952208ec5d84071818e124a010c76b01860f842ec8de30186008410785d907c2) (q (ReplayFast.packedGroup 6 0x1b8c39b875d00961be47ec808581c604a407a40698092012c002873f0df21bec04280a300d2005405a85270c46152c6aa8aca816b038c01186e30e6e1be465f8c570eba3214348866d0c9632b463584b51b9e328c27e8bfc8147012400280230df202d406482f505f2152c14b86230d2231ac63a864b11210216002802321c24f5c1cb829280d3029c01186f900d2021465f8c57190a1a44144864b18d64adc8cd8793220102160fa83a9085d01a601194a9192a07d4217404b814e2fac5ea80d30c462fa403481d30df22fac348864b000a2f5c0118bdb17b2373c1598bcd0a3613cc5f2404980962fac26980a700962fac269800517ae2f7c0118bdb0092192c5ea81d101022f646e782b3179a143c07384f30a962f94311851b17d102065f5806985122f72025c0490c96008c37286e3009601a425784cd09a619ec6578f59194a321c17d846b01b24c0c3c9879b108a202c2548cd30a3e32dc65f808113e6028c622406980d2012c0028023053a05ac0118c87193e0b6c6228435201101a602580490c9600140348085014e034c308862302da0a240c480f101b244043c9879923361f9495b8c6b186e31840ef817681e3008c63d8c3918ba09ac60e40d38df21bec2cf40a78df21bec319859e810b059c01180e302d226ac04284b5191d021601180a718fe021465040a78046029c63d8c391912307429082e90349029e02d91010f26021464d8c3f194e148413740858df61bf46b284fd2ade065c88087950f4200ec0428bf723ae2fba034c0e3009600ec02480050046058c0b089ab00d2323c25a8c9b18fa329c61f81d105c901a63728b36809700140118c4918b2313426982db01c6314425a8c4f09de13f46298bf10a32012c60c81611c5e074461a404b8046312416d81db1c5d012602587370dc601243b086e50df2370c277806901c61a4448140698dca1cdc37180490ec2012c6e184f3095e134c5f5941917fd019601182968097012401186f90a1e1504071869101e22fac6438c9f197e00dc069805b05b6077c3c340498bb60014011804b007a01246528beb190e316464f80d905b6019487584af00d21e4c3ca91db108a20ec3d08d2917fe13cc65b8caf1bda264c66988c103b6075c3878ffa80cb01245f58005193e012c01e80651889028e0118c870f82327a032c023190e036407a80692b9e1e6a024c6f902ad00f601e8be100922f5a025c6f90096133c348404b800a008c5f58c8718b2327c65780d90076012c87584af00d213f43ca8dcd17fd012e5f5803b0046321c16d8c4503a2012c28c84ef196d012e5f58023190e036412d400580461b9437187370df21bf4025800500aa13bc14782810cf606f45e280650a5254fc4bb86a11b860aa40518caf196e2fac6438c6d00c2146406c82d9014e1d8464f89f3188a074421a81a2814f012c002828f05021b8c37280550cf606f437c8bc500ca1bf4a9f84ef12ee1a840518beb05822ffc6368023190e0b646578cb70a324acc7618cbf188a074c71740a38df2133445c4065996255c2002c6e50dc60014340811b00ca028c33d847681470014032811b04961be434086e50dc61bf433d8f13014d019602583970236019409e80050d02028c25786e50dc61be437e816302d619ec05391c7023a067c09a8d52833f1be4592411b8502012a032c04b0502012c0b180050146019434084af004631746318bd9183631849008793108a067c6328d8f231e31ac9598c6e80cb04f4002868101461b94371811b0cf6008c60e82d917a200e425786f91846195497a8bc500ca08dca06419f8dca1b8c33d411b800a1a0437286e30cf604f400280a3095e012c12586f90df61bf405391c702d6046c00a8bc4823719543278be3194231042b4811b0c3504f60258281027a062209ac023026a307461c8ed918b904d606c92010f321f9409a8c170be230da0c4c02302d2058c5e78c07180a302c66a8c02827b012c239804b027a0a0405184af004606249598169181e301c6028c1501b233ea0c4c04b000a0a040118169181e301c6028d13182104f6002804b0d02067a002c0a3095e012c39e873f0e6e04f40c48169080e0b0c657819f000a0a0463640058046321c06c943d0f26363c65f87bd01e600142a98cc12566327a0cfc6e50dc6459a0c4c28f009504f6025828f17d5028e02580e3051e028a080d26f240d012e025813d17b9019616c95a10aed012e011804b05362f7464784b509a6038a025c283004631e43668c9680470404032868100461b9437186f900950406080818880cb04040324189850a2f72080c1010522323c08082910046038c25c8c930046038c25a8101052204f67308c8d09fa2fd2080c02301c603d4080945f025313f47308bfe8203008c07184c3097632ac27e8e6117f103d60368128807b00f401d8c4e81e3028427e80a3920601b603684b309762f82050cbff17f212ec5e6406d994213045f14065827a2faa025c67b1171008e11180a1050e008c03680a1095e1cfc39b86f90df6019414884610b32012c1d184d317ba30ec0128c8d191e324c0028c99256614b464a8c910c260402032c68d0141008e050828d050e1a34148806d095e1be437d85990746134c05180f5004630ec0128bdd1896322c6478c9303a2144c1564023987600945ee8c4b191a323c649822f08d6) (ReplayFast.packedGroup 6 0x2a1c9648b3d115e2af2032c0490062015c03280490062015ca7991d1008a092c38387271166205c0618a67115e29da032c01529e6474412587070e4e22d441092c90b2a038c250907f02d6164c7f281ff168622bc5624057802a1a1c2ca80e280930194018864b0e0e1c8c2048727116a005c032835515de012454b80310c961c1c40788211e7244ec1258b030d72165454f8b4b0f9e06649a6404980ca2b32018c06500d22b341aa806500d200c402b8a4f002e1acc024406980621a0488c8057802a1c8c2ca88b8806301943838727116a208403491d129e6092c0188a93178e4b245a388af159100c61aa91d1049653cc08987070e4e22d443e8821101e01b400a9181088e371414f84d7217e015c5a08aa9167a00c485d8b4280af00148c0871b258a190403c82b50dee069c2b885951b8a038c88c83310512015c279918c80db0d548e8824b29e61c1c39388b51042019454b92c916961ae4566406986aa019400b8aef14de2bac034817b15d101a60188a9880cb1c1c1fb8b3500ca4c749a5883480cb1b1c866405b80b60f64550405b8e022c0455082af26de0f3c37983eb26861a9421586cd20550136406880f219620cc3e2874a809710ac74893910d5a01143f54049953e2bbc5b28b2716961a0c3668831086e224441a881b21a900f60d6801e800b01a40b5800480470ac4587400580961b3c024804d000a00f4011806526ca48fc3cd880b009631a416c8302807b01340718023009201b414b868d000a01949b2923f0f2a1fa43c9805b009600f401d824d045e1b3c634403d860230d462a84350d92055401e406d80d20014025828f0d9a1b3c65e4069800a012c3678c9280cf3ce45924065809600143678be6809b012c024800500461be4257804d17ce2f640328be100ce0a5c5eb8691045e192c9578dcf0fe22f3442d84f717c62f94289843c80cf01340028be717c612dc9504065800a01345f384b117c501360028065095e32ac25d8cbd009a0a3c649404d8df2001465e86910c960124634802326ca012c0268c5480cb012425c8c650972019482f828f191d019602584af0092001401186f9052e1a44051864b00464d94026d5c3256d012e002802319062f6c032804b004605a463c404b800a008c6418bdb26ca01345f980670f2a1e840258c78809b008c603804d020201a4002802319062f6c0248c5d26ca1cdc240802318f2065c01c80670f2a462c39e873f02c630742f880f318f604840b5915b18724ecc30d8d5f18e20fe4a5d406980460e5c63c404d80462f6c0028c8326ca019c3c9919b009231740348681052e013434187ef047a31c2034c02318f2321c14783791891019e91f802300cb12e463f40498046012403282810e7e01a403682ca80cb0014649806700920194036c39721790196011873f00ca0b2c034406780461b3c63c406580460a0463c828105061b4464b40498092020400280a10046001404280650092192c39f8cbd195e517c0368c970502019a042c005010a09cc03280490c961bf40508caf1eb2517c03689eb18b200ec2bb8793108a334c65b8697013e31da050c68d05120282051d3ff18a9028610e80e2810b0124040406da8be1354071406785a6316427b803b0aee32dc936925080cb01240028023190e320c5ed8c7f09721a3407140498046012400286cb1905012e011816902d6301c24f8c388093192c02486d1000a1a0465584bb01c613540119365009600ec981931f0f2a32cc3d084f71a522fea025cc550502324a024c0050da22f9a01ecc5b189a4acc62b4005809200f4071806d0df600f427e8049014e1a0400280230df20a7414b88b904ee038c52781690142167c30888570396012c1e28bd509763102025cc0f09762f3a01ec0490d02001401186e50dc61ba439f86e7099a00f40258067010a019432580690596446434b8b9d014616645d640a380462fa46568c85216a32d2032c2fb00921a0400280230dc61cfc39b86f90df6332414e80150ec20da40324085800a012402586810dc61b9433a80230d3a42cc85e40678c46012c03380852a4a0122042c5270e7a1b9c054860480d31be4082406780921a0400280230e7e1be437d90b3002a019685e82cb1595012e0248681000a0192024c04b095e134c5f58005099a00f40118c870aee1e4c42280d9195e01240348623247646d46608cfb18da0be44f9806701ce02ca034c4d3195e1334652846b095e32fc28f84a70b06309c0b18c968097012c0718049000a008c37c86fb00d21a4487082971b72007407a4069810a01a42ed804b014e0014011864b014602d46258c3b18f2326401d80d703a60b746a3825a816b029c011828902c602d46248c391912317460e852325e2069205ac05b01b202d461a8c5b188e074c291826d24a6080205ac0b50a46146c6378cb91b9e13cc60040b581b202d461b8c1703ba08b205ac0d903a608b46378c1b05ba0692051c023190e3164622829d1982058c16e8523034a309a042c0a300d201240258005004614a494e89ab010a14a494e86f90df619b42cf839702c614a494e864b05fa029c01186e90e7e3364214842f076204c41e381cb0d2e02d40698c5118823194654851b0565034e06c851f01a630641168c1a81a7147c2c1822518ce409c61440b5804631fc60e8c2b204e3202051c0690bb6)))) (q (q (ReplayFast.packedGroup 6 0x2c4c00283d900622c9c86488b5116621f48658057163e173c3a1833900b6135c0b787210b5a002a025c001002e005407185d707ce008c45a88b3101e2084865912700962b4c5938b130d1205d457b808900164f4481485351645015e8fb826107d6199c54f404b81c61a2400a8b1907ce175c00080170e4e22d445988bf219620e402b934d03f2012c21b82ff00d201cc57789b7169501ce8a6842b0bb617ac3528327001501a657189b71679012e39388b321960224005806915de012c5714069a3a241643c44057802a00048b7801707d62a7c1fb934115de1bd4199833529e60d0c5c0404b8bd64532022cd731e26011418b870706ca20e476090cd07ee45dca0f82f7263a444429182dd03a6196413180dd038e03f47c54023a2b22cb200dc005219d000600a8593003600542ad85cb00960004010818b015203241d2401b81c6008400d80690002008c552870100ae48340054023800a174400080690042002c1c7804b00362c640398b0300461ca445a88b3169a203c41090cb029247ac922817114c501a62c9806880e735cc55040698096038c0108bad1632207456240018036008421980e3032e0f8410c85d900d2159c2c98137038605bc9db83a90002002c5d6860500e63c847e28f131ae60114079812323161efc3f0952923660272039c021164e2c4c1948b1e80030ea423181370b260864114855909ee46f4000843108b901a60258021159a038c34480050bb22bd410c83e10096481445a886b10fa433c5628ab5040e002c11484ed092e2652025c38f003647740ce804b01c6015c0108aa50e020c2c1d4806900e61c842328cc300160fac5c7407380960f7c1859429033a477400d8021071e038c0349287055e023c04a87b91a860464064800909c23394281406980420f7c02b8069164e2c3c15887010d1214e440e8b732826176c0c2800a80d33c4c6b98aa522b2092c45a82cb101e208414f8f0d0291015e1298b1e80970f7c18594290042477400d80e300ae2c7c5df8689240a4744a7988b30496044c16490cb168649140258bac80af1754071806900ae01ae907800a80af1754034870100ae038a034c0e3033a008400d8b27152e1c1c18b872928663c4c45a88bd0226092c43e88871b322ea413e800b0ab6156427b89d71039012e43a84f11685006e1c780e300364774569870700422bbc574881d0bca2b8a00dc38f1531002e005804b16b5002e0058a25003501368c680e28097005c573804b0b2e002a025c069009a002c5c4804b175e1674071806b173501a6026809b00162edc00d859b22ea2ebc5c486810d162e6c29c8bb31cb612845c3811326f6176c2418d5b0f762b0a032c68501c5013658e800b00362b0c5198bb700362b0c0268b4107e207f2026c01b145e0e22025c59b0017013400b806500362d6c573800b00962d040178ac280972edc00d80a51585002e00b8ae7145e01945ad8069176a006c90288b3117e432c561804b16820e24005404b87e2012c74b4069976a02ac58e806516b61a24618809a809b005c0328bb5049601a43448b5b009a026a034c24b00e62ed400d91d1145e2c7410488b5101e47d45a08389158501365da870101562c7457383f7009a3ce2005c01b07ce2c740328b5b014a2edc005953305ee2b9a032cbb500422edc0328b41158601a400b8ae7175e2ed403a80ab163a0ff47698b9a80eb2ed400d92051d224e4445a8113049603e2034c06903562c72034c01b0442174c0328b41002e2b9c5da8021176e1c041f083fd136e45a2032cac30616006c157944880931a943538164805f01dc1e1401b805e2ed42cd801a805f00542c9801b80922d6c039801b175e2a340ff802f176e026c29c8ddd176a1874445880f168254842cb8082805f07fc5a0836d1735006e5d78073151a006c017804900d22edc5ad81ff00ca203c0a5859700e901a63a2801b151a01245ad8bad1c150196419888b08720fac1fb8bb701363b2c29c86188037006c58e402f80362c7402480311769006e546804916b62ebc0328ac3000a39dc1ec81ff176e0cb40248ac726de0abc1f5841908363c6479290c7003600bc4018bb280cb2afc561404980ca01a456081ab009101b60028f3280d3001403485d1285901a65d7806580ca2ed4010806d176d01960248017072a52f43be86810b361674071806514da2b545748ae1010a041c5db40658b3601243be806500d22a2c5a189b3173101a62cd859d01c60124a5e8681072a02140348bb6810b1aa4a128cdb082643cc2ed86a508ba0bfc1a0406980921df4032806911162a34435880f023a54848b28b3a80d3166c3a2859d01c614e45d68614809301240348bb4810302e4687406d81822e6a034c01715ce00845db80d5173603042c98bae8093166c00b8ae70b3a038c024853900d22e6c5468ad1017e041c1f586a5168235bc561406997360eb45db87151a1e019454689b3168101962cb8b888093165c00b8ae915162c6c5c680e5173100c600b803116ae29ec3838adb1ae22d4c0248b5d219235cc45a88bd10fa221c2ca827d01c62d6c02bc55b26aa176c40e4049806229ec56d8d710b262d4a018c0150062192c39180490b2a1a42024c03100ae005400b80490b2a2b8c07184a120fe05ac2c992951fc9012638380310092015c39388b510424744a79824b00ca) (q (ReplayFast.packedGroup 6 0x2aa46de8495005a003a060c049022a008400a859501c62b149078acc817302c400b820e816b045400a85d50b2a5072024c0490163023c00a4049802a527c55180b9016a092c8ee8209116a20844078391002a165409d804901622d0a05cd1dd0042005c571801301822ba205ad1dd041222d44078021002e043405891f515c6030400940b180422cf40608b4a814b2a1c08e8b82811f1654000408b841222cc89388bb10aa02ac1aa84a122c6197c331858d05ce099c3e18cf280eb04ac071807502d201e6348819480db17545a24049a3fe044c007c0492a7e509c378800e8093155c0198a53034e05649b3800f01a605bc02492ad0cb5003e2ab85d506b2164ca0e80d30066294c0ac936702de064499f855f03da0a7ca73800e80cf1424456850280c71a4414e40498dd61c7420140458b7a002a018c7050a0d00be2ca80e3065a02ac1ed85d7026e4154391871d1ffa10747ff888f056a05fc1cb869101e20e040b0856f032900a600b8a98804f009c0178b6323ba2b2a013cacb0062002c5de8ba7004e2e4c0228b49005e2d8c0148bc9020e527c54a4027808a2d240a0802917922d540138a9480632e9c5de8045169200a45e48031020e2a52022cacb002e2bb45d3802f16c6063c59283170232477400582af00522f243858bbd008a1a9434f84d7268618e470f40458aaa3d4c97788cb02de21f444e87d0805f05045658029179200bc54a80450092002a017cacb00522f24081802917922e9c385804522ae1d3446588d1101e20e421b82ff005e295c16492870496022c033402f805201142198bc91692112418c8ba722ae1c2c81e874d05fe232c468880f104237ec8fa93a1152a092c14f8125159500a601787690052027c5654029805e00a40058769152a01b40588063169101b62c9802e80c701b4565402f80c62ef40178031027201e42ca80e3006214e430e888d1596214c5d3844709ce1c845e288b907fe043a03cc031152a005c5768b93023a2b2c3908ba70f6a2d22017c02f014a002c0318bbd002e2bb454a813900f22e4c08e8ba703420d3a03cc02f00162e9c2ca80e3152a018c5de801715da2d8c52b85dd011e45544098893159601e44f3402f8016018c5de8b49005e2a5409c8321174d00be5a4800b00c62ef400b8aed16c62b2c017824b23ea204c44380b501f22e4a05ac137275607e408d4063959602d452b80628163005c0588aec816b03cc00b8aed16920f7c3b5800b12362a549f480b1972602e41084045823210cc5e48031169211245d38045177a04e41b640458e1600c454a801715da37ec468874d0bb602c41a5816f008902c60188a9515da37ec46883190a9a156c3708b932a4220348ea86d4808b04042c98b928063005c57685cd14ae2e9c0188bc902322d24022873b15960a9435a86b701fa0712022c045016900c65d38105006204645a440318e1600c45b1801715da0ec41f8831901621d3446588d1104220e41db843903f203ea058c01715da0c640188b6307e217342ed812110420edc0b780b0824317bc2f6803116c60fc4308870b032e294441988cb087210dc3a580dd05ba0bca082c031020a2d8a018cacb07c2173452b8097013e04841c78123029a00c422b831f07c90486090821927562bb45a480fd174d00c60908b49013e295c22c845b0b165124125829f006205bc0918dd715d9048e1c7814d027d00c604f845b012e0f8418f858b0b9a295c4d680308243060c10c8b0a823747e45d341198e422b2a082cbbd02062e9c8fb88d1107210dc5de8ba723ee233c44385e50d9e1852081cacb08661d1408c8448811f221c5de85390c29012621985a1032e040c5a483d914ae0abc02487b90232041417f82cb250e023c77681e502de4bbc5d3411987d60fdc5638b24820b40ac3858ba682071d141d882a31529040608e866a81fb044c09b87b5172503ee5a4880f23fe1734089816f0f962b2a052c0a5159503e6017824b23ea2034409912d10de066a07ad07520e2168c7bc40b380b202ca021d1f523fe092c0214005800a0ae2079c00520a103c6002894881cb001498040d9800a4f8a06ac005047d034e002880281870014408406f800a01ba05ac005294502ce002874e815b001495d40a9800a3c1a053c0051785028e0028e8a81430014515409f800a437204ec0050375026e00292be812b00140814089800a51e2042c00526a101de00288c680eb00149df4073800a4a8a034c0052485016e002910480af00143a1404b800a1bda022c3e7159500c6788857e8047172c00540018002008c5ab800100462c0438380e3022a2d7439488b3117620bc0188015026e011400582290ab22cbc241887516ca111c5b086871ccd01162ee881c804700542c98017008a2b4c01180e31542012c0528689048e2bda025cb1f14ea07fc6ee40458002038c0188707032e01141f6872922560adc76688b5116622fc02e81cf1042205c41c8ccd2a6210dc07d82d9046a4b5c06e87ff100236fc8d891a103aa0544056849d10e5011608a80010046005c07187070e5222fc41c88b5101e00c40228aa91f4a2b5a022c0a504522b1455e800b0d12292a011c04b159a015c00b811500b6008c45988bf2196205c022405b87ee2ba47698ae280af2a84025c001002e0054025803114ea2b4c593805715ee21a48ac40578062) (ReplayFast.packedGroup 6 0x43453d8307040603c46984047873601846c2907f01e6041c023907680c30e6c03081071afa0e6c060c0d520f501861cd80611afa030483784fd0187398471b40618b360e6c88993f9292a293c06180d31af6360c27e84ef19a235fc0308111174a03fc2c188c11a1221840af81610f4e33ac24f8d2c8223194432a8d87004a0bec66440ff974a17ac5e0406189de35fc6c187190c82192c238851f00c24fe433d867504be09ec294811119e2152c6b48d2d019a13640e9885d10b6078c8e182db095a03fc6bc4107820e034c07d8d80820f041c6c24121824235ec078906e824303f40728d7c8037006c755411b8046024c2814119a0c203cc8314115a0e63604079907a800b176404b82ab2a1e0f6c58590e70792001466b410f800a3bb2086c10d2105006e67580f31d5900562cd85930036005c8ee8014821b421c2d18f7e82174d6c542854a820f03c484441058a4e1262081c0230126002a048c6b50122022caf240e3898a038a080c49b01c503f625880e281f712dc07140f98a66038a079c4b501c503c625c80e281cb12fc07140d58986038a069c4bb01c5032625e80e2818712cc07140c18982038a05dc53901c502e625080e2816b16842b240b18b424342057c5a10325002e2e0800a8157170c00540a18b8a002a049c4e700150246275800a811f16ec005408d8b6a002a045c601001501fe2dc800a80fb16dc005403f818a00fa038d53f00e101e606481b480ef1c6410d407581062e5201fc0bb007d01be1c98b0680db01bc128406b87ee20cc0488438806329e45388a7d00624a9a031c7331f7d01260d780e28087005c05084968063208440791f513d24ac2017c80f1042010a013c3f70dad00060008026802b0004202400f878e3af2000c0150b2600542ca80e3005e2b14000800f1b923772017c02f04ae093c00a808f015616543918031034e018c196806d00d605bc024857900e901b600a808f00c60cb40188593072e00bc1258209116a203c2ca80e3002e2ba45d0833f06761c1408986dd0dbe0c6c2ab808b1dda2eec0ac8a9c80d701b40318031001e00bc00a85930002023c127839704ae092c10488bd110e22d443e880f0faa01ac08985571dda1514775800b175a09f48aa8b5680db018c01880150b2600bc125808f041222d443e880f0002005c5378a8f150e0cfc90f81130016155c7758eec80c700c400a85930002023c2ca802f049e0e5c12b824b041222d440780e3002e0434031855700da0124529848302de4c2c54e807714de47d453b40778482005c10488b5101e043445d882f0faa02ac035807723ea0cec59e8b470dba1b7c18d808a80ef005c5718e6715d501ae0078017067e358456d4063802a023c10488b5101e1f54000800f002e044c095833f242a2b6c5378ad72aba002a024c02f04ae093c00a8031034e023c2ab93671dd900c600a8593011e0e5c017824b041222d44078001001e005c03e807b121a25b419f898b1c4100be00a813b002a023c035802f04e2018c0368031050e0122031c015011e0e5c055859501c61c8c2bc80788063005404783970b2a01ac3918062805f0054047839700d61654391802f0d220a52017c015011e0e5c2ca800100d600c405580e30e461a44017907f29ba15e407280af296a0962035c015011e082445a880f0156003c00b8279258a01ac18a807714a6155c1cb811302be0a4c19e837d05fe131c56d407782760052035c0150276005404785950baa00c413c871f072e164c79f86bb283a057c3218557052633fc12482bb27d100c600a808f0b2a55540188495091e294c035871f04f2016403b83970d7501ae00a859500621c8c3488049802a023c055859501c60e5c6d8804789fa23da018c01500620054047800f0e461edc08a8772806316543918691005f005404780ab0b2a038c1cb8194800304b400080ab0e4600bc37686eb0e3a1c7c08a84cb0c0a2eb43488397211900be00a802f0ae20054017848f025a0004055872300620f9c04b944d1b5e0722018c015025a0004017848f092a082445985d7002e250c0238a531b5e04bc0c0804b001618e4024806b15322aa40188abc80d70f6c044817f26f901260178483025a000410488bb105e02ac0718ac51592399c55e404781aa030c1968144805f0454017957509ae01fc9688015025a00042fa8fb9034e09c437a86f10dda3e54968812d0002042c19591fc805f0454017812d27f2012400a812d00021c8c2fa855b0bae01ac28584d700fe1edc292873b008e1bc4376800f0c0e1d840a1830e80ff005409685f50ab6002c2a68001041222d443e8bad0b4901ae1ed80150bae53fc09680470dea1bb40008093011a13cc0d38271072e47f4a46838305ea482474d4049802a175ca7f812d0e4617d4378800f00ae0124046877300e2152a024c0150bea175c02b855d0ab6142c2928015025a00042eb800f0e461dcc9fc8e5700fe25440db857c808f0f9c04b89c2805f045400a85d729fe00bc472855d0be900be1258047158a02e400580150bae04b40008209117a221c45a887d101e00a4811917324fe3b940178ba8808f44c400a4021865a012a007c00f031e02c2007c021016204540078049016a2b1456680150b2a038c055804700d5003e060800b009202c410488b5242a00542ca88210722005c0d881f71532))) (q (ReplayFast.packedGroup 6 0x5d412e805100e60a7439c81490106058c05991cf024e2bfc7ca407381c60a62028c0e304ee449433c403f81ae038c00b8217041a0144041813f24c200fc14c864503710146071801705360a7413981b8801334449e2801d1aca2664191869700e5001601780fb01ae038c0528739283a046c01993f9059e042c028800500120c12002c09701ae038c052873b0e72005c2c59449063e095c04a93ab000a049c19b810e812b035c0b38cf10f76553c04d4051806603ec167806b27f2035c07180a50e7250740ba80510012032a028c01701d601440b6406b81da02ca017c02f00d602ec07d80e3005e00cc0b2811b27f252540a584011dde3efc7e28583157901ae01780bb01f600cc086816501ae038c052873b002e1904a41854b1aaa05b412b8094805f03ec071811b021a2e3458f801715d205dc5c6811d177e0c5c05f8a3b14822e84040806b158a00bc0b58b4282ef005c5748147963e396c5d04119823235e204ac095028d05be062938a827b0e0c1be832d0279034e01180d280c71a040b780f100c505d606b80e3226905ce9d8829282e3007c99140f980a635940a381550085005600a942a81df005407c4061802a03ba000c0610001042e00a810a80c7018c000416f9c8e0002023c047000100c600a803082d7005435940f781ee00020b4c92d0001003e00a800e82cb00545074163802a05ca0abc0151b6905561fa800082a328cc000414d9b1200020a5c0151559052600a86a2828700541154141802a3eda09fc01521c504f600a9398827700545004139802a2a7a09bc0151d7504d69118000825b429c00041299e760002092cecb0001046e8898000822b340c0004111802a0fa207ac767000103a638c800081af1c5c00040cf8e2a0002060c01516ad02fe00a8b5c8167005418940a58e6a0002042c7310001020e00a88e680f70ebc000402980522a0a03ac01516c101ce7048000806700042ce8001002e165c019807b00ea011c08a8731003a27ac030850100e501ee000807500f600cc2cb80171b020a6c398872f009a036400e8f8f13d653b40428e610a0238ea03ac033051a01d203dc0331b0200ee14180c08067000400a803304be3fdc6c0803b052601ec841859b20f611c40528fc302c2059c07480831e3e3abca15826920cd02966c0908320f611c428c80d70882499a03dcd81009a13dc7308e3a806700940008ff70b2e360403a8287209a44043c9879510761e8483d804d1aca00746948e3b00f6013c27b8033210611a428c84d8810700046c0819700ea1cc404e80cf1c7501d60608d8080b7035c01c85f324cd012600080490d021ccc0318e4701e63ef2014c0010b3601d400a800116a62e345c1859d017602fa00ac001075600042ce810d002a2e0c08680fb002a2e3402d80f50002043407d8015171a02ec8cb83eb0dae01d200ac001023602cc0fc80fb025a00a408680151742029409b8b6702210056000811b016607e407d8125002a2eec09a8e1d27450056000854f0236049409880fd0d4e0054041856d2326465a08dc00101f6016c09c813b177e046c09481108277016c5d44139824a016c5e340b3800202cc3b7939b023604de55e8135824a03f4564411b80b62b3207acabb021a2acc086812501fa2ada059c0010ede4e6c041c0fb1589010671e87a50081005600a812d00520434040c231171901e60728eae801701bc005406d9fea3fcc0798d3e80b70004014806d02360434889876f0d1e02ec03c939b03f2187402d888b10d64c6c04140798002046c889868f01764004036810d0b3602045548083159201e455e90ab0166008c0498483208e140a036c001026a04dc08d859b025a03d4533805b00da04a45494137821a020a09ac12d150d046e00091130d1e166c0868081168604b454780010b3604345c6871500521dbc10887590906046c04980230123024482341318e121c2c5d2412f8d1e0002096ca25000100a60008a25005204ae2ce8000824b40040004029800240040928029002e2b8c5758aef01fa47745744125800204342cd83ad0102005c574802900b6049405d812b14e22e948558ad8825700042cd801715d2016c57181298176177438780b92932559a092c017021a2b7a07ec0bb165103ee2cd800081eb073400040e599d603c475640d59a8a0002064c0e501aa032407d8d9481cb03946ce80fd1b45039607280f1215101be03780f4824743a40264107820e35f4060c107018241fa088c023142904362cb800081ff008c05540f9a7f2283c121406f9a6603cc03740ef940202bc945849881c71a2c00040bf817e1b0c22940e185b603846f640c5818a457a069c0930a1102ce887884101720194071405b8046016a057c499058a0eca03bc10d1a6603c4037d07d1ef6168c83c4061808e1a2c02a871900c21bcc2cb809a80c30e6c0238283004a01dc00b87192a7e02bc12781fb1dda01840518999091e24241ef893f137e01bc50a956f2aca370c27491e30046143c69981d901fd02be02a87190165018600b953f0736011c141802500ee092c2cd8355049e07ec77682ed1332123c29d87b9057e034c2ec802309f655bc0578061143a095432980ef09320584765810d03b20fac0be80f91a6603fe6dd8e61054e38b2030c39b0b36370c274850504560182069c0570a121d9c0c34061955e) (q (ReplayFast.packedGroup 6 0x4ac08680030036002c01980f101b6007c78d800d210205bc83e80250a2a0774933825b0f260b543de883b0d7a053c296801109b241e2006c12b0006043400d800b003e359400e803301e2005c00683b30046003c01a8039006e125c02c8a5f00f238dc01e80aa801f000c002812b0036002c00f800d076600cc28b80f11e36036c1aa926724721e4c7bd883b0ea6136c83c400d8066145c002812b01e23c6c06d810d06aa41f40ee800d004a48e412d8f7b05c6003c81a40259aca007401980f1002e00d401c8037092e016452f80e51c6e00f4009400d8066145c06d812b01e200140f0906300760ba40068ff4803f04ac026400b803600140958003008e021407482cf27f25254664801f1cc2009427984ff0016015c0d99309065a0f041c040259c6a03cc71b401f825613f42778e611bb238dc00293f9292a38f40ee8355004a160ca6b885c80370014095800302b6057c0b0801f059e5254664801b09fa13bc97d8df70f2620ec0138e61004b009421e8e38804f3ab47df805b1c6d006e00f800502560b3c664815b292a05840af81590006011c042804900364ee43c9879510761e8424f8025004e41bc71b84f32b7a41e2013c0f31c6a13cc27f90710016015c46081b31aad00962878d470a96039c720401f82560134001812b006603c40b0815f000a05640ad8047021a03a403180e52772016c3c98e371076013c27b849700b2026c83c8469065a144426e83b3004d000e00280e9021a04ac01283b3018a39f40b790e9006600a4063852b008e35f40918d7f010a008c460885d10be21848d891a10f4e000c0af816119d634b446a849f1a3a3344027809b00ae0cb40d99564800704ac0028047010a03a40018143027a0274141828719a234fc6948d68800700141aa8d09233a3474095810d002e34b40b680df039e4c8c00f814f032e06b4001808719a100a609580051cfa43a401980bd018a032c69085e902b607bc00283551b0e34b46bc8d091a3a145c06f82e90e050096002810d025600941a28d83005a057c0b08ceb005200bc2a586bd1b8218840268275052600741b78055043d00be6c18d2d03a635f428f810d002e14a42968033041635fc06f8ae9171a11c408e84d9161a0812014c1610256043400280e9253a478c294804d0136013c014402d825600146be851f06aa34240ee858302a62e943df91b10202216c016944709b235fa016c0050256011c6bc81e104ea0a1c66486bd1ad200cc29680e11afd009601780050256011c6c18d8705060a346b4802d000a009416c8d871b06148c1aa81611a5a03740e98099035100be002812b06aa00bc0238d3f1b06361c04282870a46009402f822f05ce099c3fa87f321fe00fc0b08d2d03a6071c06f80d10066334416784ff00d60b1c02b403f800a03a41aa8d092a86333c1be919d00420bbc09b8d1c805f361c00283551b060a4c6b4852305ba00b40b083771a5a35e406e81d31ab210d40e0882d0cdd00b60958d09005a00146bd81dd00ba148c1aa804d1afa11ac2c181530f7e46c442d8d3d09b233442798d7e805b077402e82dd0a4600141aa8d7d0b06054c8d88d3d038e334427e88fa8053001409580470066018c01480f11b06082c9528cd0805341f471b86132549009e009930b01621764022401380ee0282002c12b000a009c07a80cf234e004c0ae93b7021204346b280fb26de0184004804c804f03ec009800502be05849db802707ce4baa013c005276e057c086812b0026009c01980ef021604246b2948b02720462013c10d0256005c05d802915d22e840408e5b163d004e07d8013025e009c0098005002e038c02693f9059e0574035802d17da4932013c00502c204340a58ac51aca57140ae8d4127f20524019820b01e20c1a009c12b000a005c086801302ba2fb46b280c900660b3c035829c80274fe4083400581f60014009812b004e1d145d28ba101822c4c35380bb07ee00cc167810b199241b2013c0fb002600bc00281310256005c01f802715d22eec2a780b9163e0c5c51d814700ca1a9c08f81170ff205e444a4027807e03f459180bb004d00fe05f80fd00e900be009810d01f62e34002812b170603f45c84013821a010c01f80fb005e004c095807300664fe408281290a5237942a580e7250e2af2021c0fb005e04ac021803300e702ec5d04043807e03ec00980f5019e04ac9fc8060807f004c07a80cf025603ec00b803f00664fe4039813b21d6010a039c12b01f6004c01f8033019e005c0aa8165008705b407c8008807f03ec0178ba1025602ea017c12b0026033c07d8017021a00fc02193f902da03e40178051820a0022017c013005e04ac01f80b9008603ec00b80cf021a05b407c811320fa00242ee8ae9028e2e32021c03f021a004c067812b002e05b407c804c807f043401f812b002600bc05c8d7d029a03ec0aa81410286280c061403f80260534095800501ea033c07d813b00c243ac045804d003a010c132801900aa0a841494013975204345938b95002603ec095802f01722efc72d811d00ca02ec0198a97021641fc8318085011204e2017c005005e01445d2803f1645014600b8aea807f04345c88e5b023a2a4c0a88ac8805f00145e34009804603d40498090800b04ac08680fb005e00142988009002e035c07180a50e72507439d803f0266) (ReplayFast.packedGroup 5 0x7b0006046c097800b001200040af800d021a0014074800f05260dd41bb809b009e058455780071a5d002e00180f5000a03a400091a7001a00240868d65003a002c07d80a313321bd41b980ff015e0492007c00301ea00140748001234e003c00580fb01aa0c1401980bb158900060028011199e000c00984250012003c006800b01f6005407f849900ee13f406a800102e50056005800f0022000c0028013065600240868d65003a03d4074899928de0a4c150816c8023000c0028013084a003c0068009021a03ec07483710136029c0278011025212640b6802321d600540468508802b008c04980aa8023004c001875b001a00240868005020603a41b880a700d2359405a816d00961a4c008401380060014004810d1aca007400580f501d2005c1c0837d065a4b34009816d00a605c404f81448027000c092800f01f603d400280e9029a43ac50180af01a50046007800d01f6395c009400f821a000c07d800f0a4e00cc2978009000a04d420e83eb025a02dc0068d650016005c3db832500e214ec3fe81511dda05c4033804f002a05b43a083dd155e0ddc17f8031013203c4013400f82d2000a006c009021a3594001800f001a022c0b4400d800603dc004810d1aca03d4002800d00223cac0c6401180060034004810d1aca003c011801d01ea022404f8011008a1bc45134011801204340018d65001e024a006c003001204346b2800f00fa0032007c0f7016205546ab400d804601fc0068005021a002407480030de6026c02780d9014e002c07d850901aa395c0b9816d06ee045434a82cd1a5e055c003c007001e35e402d8e32801f0044665800f1a7d00466b4805b1c59003e665838519a1001e7548e8d000e39fc1c28e9e801b0434001807f0012359400e80f5000a03a40108a37013e289a005c009003200ac0868496801303ec84d80050006003421280fb009a048406a800b016e033407580e70092003c0368009020a04a40b9837702da044c00883dd0a161a5c1664011821a0014001841d0022108c212814b03fe2af42ee8eb900823c82008c0fb002e2ba45c6917116850026026800301f60022007c005009a002c05b800301f60034212800f09320022007c005009a002c07380e90006046c00682830d7603ac07d841d084a04340948009016201bc27286931dda003c05a80a880170014026800d000603ec19581230015003e0028003083a043407a801702da02b405a802300ae142c088808f037d00360268003024a03ec9fc8050801714a4094400381f60014001812b01c6011a001c00506aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39423 : (runProg 6 (evenMask 217) (s39423,get4 s39423 0) p39423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h84 h99 h102 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,Z7559,(R u1 Z4 1)⟩,⟨Z778,Z4570,Z778,Z778⟩,⟨Z1577,Z6098,Z1577,Z1577⟩,⟨Z2441,Z6933,Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3739,(R (R Z7753 u28 28) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),Z5014,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1706 u99 99),Z6510,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2666,Z7073,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z418 65),Z4091,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1191 56),(R (R Z5437 u50 50) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u102 Z1968 102),(R Z6750 u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3019 57),Z7210,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z632,Z4330,Z632,Z632⟩,⟨Z1390,(R (R Z5697 u50 50) u114 114),Z1390,Z1390⟩,⟨Z2204,(R (R Z6843 u28 28) u68 68),Z2204,Z2204⟩,⟨Z3325,(R Z7359 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7605 u99 99),(R u65 Z24 65)⟩,⟨Z800,(R Z4618 u107 107),Z800,Z800⟩,⟨Z1595,Z6202,Z1595,Z1595⟩,⟨Z2482,Z6966,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z306 7),Z3830,Z7788,(R u7 Z306 7)⟩,⟨(R Z1044 u22 22),(R (R (R Z5216 u22 22) u50 50) u114 114),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1773,(R Z6602 u99 99),Z1773,Z1773⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7120,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4199 u22 22),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1253 57),Z5493,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u7 Z1996 7),(R (R Z6772 u68 68) u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3069 u107 107),(R Z7254 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4383,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1433,(R (R (R Z5796 u50 50) u107 107) u114 114),Z1433,Z1433⟩,⟨Z2295,(R (R Z6866 u68 68) u99 99),Z2295,Z2295⟩,⟨Z3373,Z7414,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z7668 u99 99),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z4652 u50 50) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1633,(R Z6322 u99 99),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7000 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z5285 u22 22),Z1108,Z1108⟩,⟨Z1834,Z6710,Z1834,Z1834⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7150,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨Z484,(R (R (R Z4231 u22 22) u50 50) u114 114),Z484,Z484⟩,⟨Z1319,(R (R Z5560 u50 50) u114 114),Z1319,Z1319⟩,⟨(R u102 Z2057 102),(R Z6797 u68 68),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 Z3209 126),Z7290,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z700,Z4431,Z700,Z700⟩,⟨Z1476,Z5846,Z1476,Z1476⟩,⟨(R Z2345 u125 125),Z6892,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,(R Z7447 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R Z7733 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4731,Z928,Z928⟩,⟨Z1655,Z6414,Z1655,Z1655⟩,⟨Z2635,Z7038,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z344 7),(R Z3939 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5382 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6732 u68 68),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7181 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4282,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1363 u28 28),(R (R Z5638 u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),(R (R Z6822 u68 68) u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3260 u125 125),(R Z7333 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z728,Z4483,Z728,Z728⟩,⟨(R u126 Z1542 126),(R Z5998 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2404,Z6911,Z2404,Z2404⟩,⟨Z3470,(R Z7469 u99 99),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,Z7585,(R u1 Z12 1)⟩,⟨(R Z783 u12 12),Z4587,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1581,(R Z6130 u28 28),Z1581,Z1581⟩,⟨(R Z2450 u107 107),Z6937,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3758,(R Z7761 u28 28),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1005 84),(R Z5027 u107 107),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6530,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 Z2683 56),Z7079,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4098 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R (R Z5448 u50 50) u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z6754 u28 28) u68 68),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u57 Z3029 57),(R Z7220 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z641,Z4339,Z641,Z641⟩,⟨Z1421,(R (R Z5762 u50 50) u114 114),Z1421,Z1421⟩,⟨(R Z2210 u44 44),(R Z6848 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,Z7367,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3606,(R Z7613 u99 99),(R u65 Z28 65)⟩,⟨Z804,Z4623,Z804,Z804⟩,⟨Z1601,Z6242,Z1601,Z1601⟩,⟨Z2488,Z6976,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z315 7),Z3837,(R Z7801 u99 99),(R u7 Z315 7)⟩,⟨(R u117 Z1053 117),(R (R (R Z5229 u22 22) u50 50) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1788,(R Z6630 u99 99),Z1788,Z1788⟩,⟨(R u56 Z2831 56),(R Z7128 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4214 u22 22),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1270 121),Z5508,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),(R Z6780 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7262,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z680,Z4391,Z680,Z680⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R (R Z5806 u50 50) u107 107) u114 114),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6876 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,Z7420,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R (R Z7690 u28 28) u99 99),(R u1 Z45 1)⟩,⟨Z859,Z4671,Z859,Z859⟩,⟨Z1638,Z6358,Z1638,Z1638⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7006,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3881,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,(R (R (R Z5298 u22 22) u50 50) u114 114),Z1119,Z1119⟩,⟨(R Z1843 u44 44),(R Z6716 u68 68),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2888 56),(R Z7156 u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z493,(R Z4248 u22 22),Z493,Z493⟩,⟨Z1331,(R (R Z5575 u50 50) u114 114),Z1331,Z1331⟩,⟨(R u102 Z2071 102),(R Z6807 u68 68),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7298,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z704,Z4439,Z704,Z704⟩,⟨Z1490,(R (R Z5862 u50 50) u114 114),Z1490,Z1490⟩,⟨(R u126 Z2380 126),Z6896,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,(R Z7452 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3707,(R Z7738 u28 28),(R Z163 u12 12)⟩,⟨(R Z940 u20 20),(R Z4935 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1659,Z6430,Z1659,Z1659⟩,⟨Z2643,Z7045,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z368 71),(R Z4056 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R (R Z5397 u50 50) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u117 Z1909 117),(R Z6737 u68 68),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2953 121),Z7188,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z4290 u50 50) u114 114),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1372,(R (R Z5666 u50 50) u114 114),Z1372,Z1372⟩,⟨Z2145,(R (R Z6829 u28 28) u68 68),Z2145,Z2145⟩,⟨(R u126 Z3293 126),Z7338,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4492 u50 50) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1547,(R Z6018 u68 68),Z1547,Z1547⟩,⟨Z2412,Z6916,Z2412,Z2412⟩,⟨Z3489,Z7481,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R (R Z7590 u28 28) u99 99),(R u1 Z16 1)⟩,⟨Z788,(R Z4594 u107 107),Z788,Z788⟩,⟨Z1585,Z6158,Z1585,Z1585⟩,⟨Z2454,Z6941,Z2454,Z2454⟩⟩,⟨⟨Z290,Z3763,(R Z7768 u28 28),Z290⟩,⟨(R u84 Z1014 84),Z5040,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z1749 102),(R Z6546 u28 28),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7090,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z436,Z4115,Z436,Z436⟩,⟨(R u84 Z1225 84),Z5471,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1981 7),(R Z6759 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z7240,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z649,(R (R Z4347 u50 50) u114 114),Z649,Z649⟩,⟨(R u84 Z1425 84),(R (R Z5774 u50 50) u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2280 108),(R Z6853 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3341,(R Z7381 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,Z7625,(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z4630,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1605,(R Z6266 u99 99),Z1605,Z1605⟩,⟨(R u108 Z2497 108),Z6989,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z319 71),Z3854,(R Z7825 u99 99),(R u71 Z319 71)⟩,⟨(R u117 Z1062 117),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1819,(R Z6650 u99 99),Z1819,Z1819⟩,⟨(R u117 Z2863 117),(R Z7135 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z476,(R (R Z4220 u22 22) u107 107),Z476,Z476⟩,⟨(R u121 Z1277 121),Z5519,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,(R Z6785 u68 68),Z2030,Z2030⟩,⟨(R u108 Z3114 108),Z7270,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z685,Z4402,Z685,Z685⟩,⟨Z1447,Z5821,Z1447,Z1447⟩,⟨Z2325,Z6884,Z2325,Z2325⟩,⟨Z3388,Z7436,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R Z7698 u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),(R (R Z4685 u50 50) u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1643,(R Z6374 u99 99),Z1643,Z1643⟩,⟨Z2619,(R Z7020 u99 99),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z336 7),Z3886,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1127 u118 118),Z5313,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z1858 108),(R (R Z6721 u28 28) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2897 56),Z7165,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z515 u12 12),Z4258,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,Z5597,Z1339,Z1339⟩,⟨(R u57 Z2089 57),(R (R Z6811 u68 68) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3246,Z7302,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4447 u50 50) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1498 u125 125),(R Z5962 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6901,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3449,Z7458,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z194,Z3715,(R Z7742 u28 28),Z194⟩,⟨(R u84 Z945 84),Z4947,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1672 1),Z6450,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z7058 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z387,Z4063,Z387,Z387⟩,⟨(R u71 Z1165 71),Z5419,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1952 102),(R (R Z6741 u68 68) u99 99),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u121 Z2961 121),Z7193,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z609,Z4307,Z609,Z609⟩,⟨Z1378,(R Z5679 u107 107),Z1378,Z1378⟩,⟨(R u108 Z2164 108),(R Z6833 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3306 126),(R Z7343 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4511,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1557,Z6046,Z1557,Z1557⟩,⟨Z2423,(R Z6922 u28 28),Z2423,Z2423⟩,⟨Z3500,Z7517,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z7595 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z796 76),(R (R (R Z4600 u50 50) u107 107) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1590,Z6178,Z1590,Z1590⟩,⟨(R (R Z2478 u46 46) u64 64),Z6954,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z294,Z3789,(R Z7776 u99 99),Z294⟩,⟨(R u84 (R Z1020 u68 68) 84),(R (R (R Z5202 u22 22) u50 50) u114 114),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1767,(R Z6566 u28 28),Z1767,Z1767⟩,⟨(R u117 Z2764 117),Z7102,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z457,(R Z4191 u22 22),Z457,Z457⟩,⟨(R u57 Z1242 57),(R Z5480 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1990 7),(R Z6766 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z7249 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4366,Z653,Z653⟩,⟨(R u84 Z1429 84),(R Z5789 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6858 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3355,(R Z7404 u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7647 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),Z4647,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6306,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6995 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z324 71),Z3861,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R Z5275 u22 22),Z1103,Z1103⟩,⟨Z1825,Z6670,Z1825,Z1825⟩,⟨Z2868,Z7143,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z480 76),(R Z4227 u22 22),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1288,(R (R Z5545 u50 50) u114 114),Z1288,Z1288⟩,⟨(R u56 Z2047 56),(R Z6790 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3202 126),(R Z7276 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z692,Z4419,Z692,Z692⟩,⟨(R (R Z1471 u30 30) u61 61),Z5837,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2336,Z6888,Z2336,Z2336⟩,⟨Z3415,Z7442,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z7713 u99 99),Z88⟩,⟨(R u84 Z904 84),(R (R Z4690 u50 50) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1651,Z6394,Z1651,Z1651⟩,⟨Z2626,Z7029,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z340 7),Z3919,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5335,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6726 u68 68),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2941 57),Z7176,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4274,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1355,(R Z5623 u107 107),Z1355,Z1355⟩,⟨(R u57 Z2099 57),(R Z6816 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3256,(R Z7325 u99 99),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z720 7),Z4467,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),(R Z5978 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6907 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3456,Z7463,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,(R (R Z7748 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),Z4974,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1694 65),(R Z6494 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u99 99),Z7063,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u1 Z396 1),Z4083,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),Z5429,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1959 102),(R Z6746 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7197,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z626,Z4315,Z626,Z626⟩,⟨Z1385,(R (R Z5687 u50 50) u114 114),Z1385,Z1385⟩,⟨(R u108 Z2177 108),(R (R Z6839 u28 28) u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3319,(R Z7354 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z758,Z4559,Z758,Z758⟩,⟨Z1563,(R Z6074 u99 99),Z1563,Z1563⟩,⟨Z2430,Z6926,Z2430,Z2430⟩,⟨Z3506,(R Z7528 u28 28),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7568 u28 28),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),Z4582,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1578,Z6102,Z1578,Z1578⟩,⟨Z2443,Z6934,Z2443,Z2443⟩⟩,⟨⟨Z247,Z3741,(R Z7754 u28 28),Z247⟩,⟨(R u84 Z1000 84),(R (R Z5015 u50 50) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1712,Z6514,Z1712,Z1712⟩,⟨(R u56 Z2671 56),Z7074,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4094,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5441,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6751 u68 68),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u57 Z3020 57),Z7212,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z635,(R Z4334 u107 107),Z635,Z635⟩,⟨Z1391,(R (R (R Z5755 u50 50) u107 107) u114 114),Z1391,Z1391⟩,⟨Z2207,(R (R Z6845 u28 28) u68 68),Z2207,Z2207⟩,⟨Z3326,(R Z7360 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z7607,(R u65 Z25 65)⟩,⟨(R u76 Z801 76),(R Z4619 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1597,(R Z6206 u99 99),Z1597,Z1597⟩,⟨(R u108 Z2485 108),Z6968,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 Z308 7),Z3831,Z7789,(R u7 Z308 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5220 u22 22),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1779,Z6618,Z1779,Z1779⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7121 u99 99),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4200 u22 22),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1254 57),(R (R Z5494 u50 50) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1997 7),(R Z6773 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R Z7255 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4386 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5800 u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2310,(R (R Z6867 u68 68) u99 99),Z2310,Z2310⟩,⟨Z3375,Z7415,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7671 u99 99),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z4654,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,Z6338,Z1634,Z1634⟩,⟨(R u121 Z2547 121),(R Z7002 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3868,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1110,(R (R (R Z5286 u22 22) u50 50) u114 114),Z1110,Z1110⟩,⟨Z1837,(R Z6713 u68 68),Z1837,Z1837⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7152 u99 99),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z485,(R (R (R Z4232 u22 22) u50 50) u114 114),Z485,Z485⟩,⟨Z1320,(R (R Z5566 u50 50) u114 114),Z1320,Z1320⟩,⟨(R u102 Z2058 102),(R Z6800 u68 68),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7294,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z701,(R Z4434 u107 107),Z701,Z701⟩,⟨Z1479,Z5852,Z1479,Z1479⟩,⟨(R Z2346 u125 125),Z6893,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,(R Z7448 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,(R (R Z7734 u28 28) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R (R Z4928 u22 22) u107 107),Z932,Z932⟩,⟨Z1656,Z6418,Z1656,Z1656⟩,⟨Z2637,Z7039,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z362 71),Z3943,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5384 u50 50) u107 107) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1902 102),(R Z6733 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2949 121),Z7182,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4283,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1364 u28 28),(R (R Z5641 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R Z6823 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3261 u125 125),Z7334,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4489 u50 50) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1544 126),(R (R Z6002 u68 68) u99 99),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2406,Z6912,Z2406,Z2406⟩,⟨Z3471,(R Z7471 u99 99),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,Z7587,(R u1 Z13 1)⟩,⟨(R Z784 u12 12),(R Z4590 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1582,Z6134,Z1582,Z1582⟩,⟨Z2451,Z6938,Z2451,Z2451⟩⟩,⟨⟨Z287,Z3759,(R Z7762 u28 28),Z287⟩,⟨(R u84 Z1007 84),Z5029,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1736 u50 50),(R Z6534 u28 28),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u84 Z2701 84),Z7080,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4099 u50 50) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),Z5452,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6756 u68 68),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3030 57),Z7222,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z644,Z4342,Z644,Z644⟩,⟨(R u84 Z1422 84),Z5766,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2212 u44 44),(R (R Z6849 u68 68) u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,(R Z7370 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,(R Z7616 u99 99),(R u65 Z30 65)⟩,⟨Z808,(R (R Z4626 u50 50) u114 114),Z808,Z808⟩,⟨Z1602,Z6250,Z1602,Z1602⟩,⟨Z2489,Z6979,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z316 7),Z3839,Z7810,(R u7 Z316 7)⟩,⟨Z1054,(R Z5234 u22 22),Z1054,Z1054⟩,⟨Z1790,(R Z6634 u99 99),Z1790,Z1790⟩,⟨(R u56 Z2832 56),(R Z7129 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4216 u22 22),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1271 121),Z5509,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2018 71),(R Z6782 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7265 u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z681,Z4394,Z681,Z681⟩,⟨(R u84 Z1438 84),(R Z5810 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6877 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z7422,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R Z7691 u28 28),(R u65 Z66 65)⟩,⟨Z864,(R (R Z4674 u50 50) u114 114),Z864,Z864⟩,⟨Z1640,(R Z6362 u28 28),Z1640,Z1640⟩,⟨Z2613,(R Z7016 u99 99),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z333 71),Z3882,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5301 u22 22) u50 50) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1844 u44 44),(R Z6718 u68 68),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7158,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z509,(R Z4251 u22 22),Z509,Z509⟩,⟨Z1336,(R (R Z5576 u50 50) u114 114),Z1336,Z1336⟩,⟨(R Z2081 u120 120),(R (R Z6808 u28 28) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7299,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4442,Z705,Z705⟩,⟨(R Z1495 u125 125),Z5868,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6898,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3443,(R Z7454 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3708,(R Z7739 u28 28),(R Z164 u20 20)⟩,⟨(R Z941 u20 20),(R Z4936 u22 22),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1663 1),Z6438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,(R Z7046 u99 99),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z369 71),Z4058,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R (R Z5403 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1911 117),(R (R Z6738 u28 28) u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2955 121),Z7189,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z4291 u50 50) u114 114),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1373,(R Z5672 u107 107),Z1373,Z1373⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6830 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3294 126),Z7340,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4494,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,(R Z6022 u68 68),Z1553,Z1553⟩,⟨Z2413,Z6917,Z2413,Z2413⟩,⟨Z3491,Z7482,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R Z7591 u28 28),(R u1 Z17 1)⟩,⟨(R u76 Z790 76),(R Z4595 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1586,Z6162,Z1586,Z1586⟩,⟨Z2463,Z6943,Z2463,Z2463⟩⟩,⟨⟨(R u102 Z291 102),Z3764,(R Z7769 u99 99),(R u102 Z291 102)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z5042 u50 50) u114 114),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u102 Z1751 102),(R Z6550 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u117 Z2757 117),(R Z7097 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,⟨(R Z1232 u120 120),(R (R (R Z5475 u50 50) u107 107) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1984 7),(R Z6761 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),(R Z7241 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z650,Z4350,Z650,Z650⟩,⟨(R u76 Z1426 76),(R (R Z5777 u50 50) u114 114),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6854 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3351,Z7386,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7636 u99 99),(R u65 Z34 65)⟩,⟨(R u1 Z821 1),Z4642,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1606,Z6282,Z1606,Z1606⟩,⟨(R u108 Z2498 108),(R Z6992 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z320 71),Z3858,(R Z7830 u99 99),(R u71 Z320 71)⟩,⟨(R u117 Z1064 117),(R (R Z5268 u22 22) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1821,Z6654,Z1821,Z1821⟩,⟨(R u117 Z2864 117),(R Z7138 u99 99),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4223 u22 22),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),(R (R Z5526 u50 50) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2035,(R (R Z6786 u68 68) u99 99),Z2035,Z2035⟩,⟨(R u108 Z3117 108),(R Z7272 u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z686,Z4414,Z686,Z686⟩,⟨Z1461,(R (R Z5823 u50 50) u114 114),Z1461,Z1461⟩,⟨Z2330,Z6885,Z2330,Z2330⟩,⟨Z3390,(R Z7437 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R Z7705 u99 99),(R u65 Z70 65)⟩,⟨Z895,(R (R Z4686 u50 50) u114 114),Z895,Z895⟩,⟨Z1646,Z6378,Z1646,Z1646⟩,⟨Z2620,(R Z7021 u99 99),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z337 7),Z3899,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u118 118),(R (R Z5321 u50 50) u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z1861 108),(R Z6723 u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7166,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4259,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1340,(R (R Z5611 u50 50) u114 114),Z1340,Z1340⟩,⟨(R u57 Z2091 57),(R Z6812 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3247,(R Z7313 u99 99),Z3247,Z3247⟩⟩,⟨⟨(R u7 Z714 7),Z4450,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),(R Z5966 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2390 126),Z6902,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,Z7459,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,(R Z7743 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),Z4952,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1674 1),(R Z6454 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2657,Z7059,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z389 1),Z4067,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5421,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1954 102),(R Z6742 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2962 121),Z7194,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,Z4310,Z620,Z620⟩,⟨Z1379,Z5680,Z1379,Z1379⟩,⟨(R u108 Z2166 108),(R Z6834 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3315 u120 120),(R Z7346 u99 99),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4554 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,Z6058,Z1558,Z1558⟩,⟨Z2426,Z6923,Z2426,Z2426⟩,⟨Z3501,(R Z7523 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z797 76),(R Z4602 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1591,Z6182,Z1591,Z1591⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6961 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3823,(R Z7777 u99 99),(R u7 Z302 7)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z5206 u22 22),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1768,Z6570,Z1768,Z1768⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7104,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z458,(R Z4194 u22 22),Z458,Z458⟩,⟨(R u57 Z1244 57),Z5481,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1992 7),(R Z6767 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),(R (R Z7250 u28 28) u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z654,Z4367,Z654,Z654⟩,⟨(R u76 Z1430 76),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6860 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3357,Z7406,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7649 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R (R Z4649 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6310 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2521 57),(R Z6996 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3862,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1104,(R Z5276 u22 22),Z1104,Z1104⟩,⟨Z1828,Z6678,Z1828,Z1828⟩,⟨Z2869,(R Z7145 u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z481 76),(R Z4228 u22 22),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5551 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2049 56),(R Z6791 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3203 126),Z7278,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z693,Z4422,Z693,Z693⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5838 u50 50) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,Z6889,Z2339,Z2339⟩,⟨Z3417,(R Z7444 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,Z7718,(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R (R Z4691 u50 50) u114 114),Z907,Z907⟩,⟨Z1652,Z6398,Z1652,Z1652⟩,⟨Z2629,Z7030,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z341 7),Z3923,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R Z5346 u50 50) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z6728 u68 68),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z2945 57),(R Z7178 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4275,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,(R (R Z5626 u50 50) u114 114),Z1358,Z1358⟩,⟨(R u121 Z2115 121),(R Z6817 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3257,Z7326,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z722 7),Z4474,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1536 126),(R Z5986 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6908,Z2401,Z2401⟩,⟨Z3458,Z7465,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,(R (R Z7749 u28 28) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,(R (R Z4985 u50 50) u114 114),Z961,Z961⟩,⟨(R u65 Z1695 65),Z6498,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u99 99),Z7065,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4086 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5431,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1961 102),(R Z6747 u68 68),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7199,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z628,Z4318,Z628,Z628⟩,⟨Z1386,Z5692,Z1386,Z1386⟩,⟨Z2187,(R (R Z6840 u28 28) u68 68),Z2187,Z2187⟩,⟨Z3321,(R (R Z7355 u28 28) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z761,(R (R Z4566 u50 50) u114 114),Z761,Z761⟩,⟨Z1564,Z6082,Z1564,Z1564⟩,⟨Z2431,Z6927,Z2431,Z2431⟩,⟨Z3517,Z7541,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R Z7578 u28 28),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),Z4583,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1579,Z6118,Z1579,Z1579⟩,⟨(R Z2448 u107 107),Z6935,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R Z268 u22 22),Z3756,(R Z7758 u28 28),(R Z268 u22 22)⟩,⟨(R u84 Z1001 84),Z5019,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1714,Z6522,Z1714,Z1714⟩,⟨(R u56 Z2672 56),(R Z7075 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4095,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),(R Z5445 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z1972 102),(R Z6752 u68 68),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u57 Z3021 57),(R Z7217 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z637,(R Z4335 u107 107),Z637,Z637⟩,⟨Z1392,(R Z5759 u107 107),Z1392,Z1392⟩,⟨Z2208,(R (R Z6846 u28 28) u68 68),Z2208,Z2208⟩,⟨Z3327,(R Z7361 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,Z7609,(R u65 Z26 65)⟩,⟨(R u76 Z802 76),(R Z4620 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1598,Z6222,Z1598,Z1598⟩,⟨(R u108 Z2486 108),(R Z6972 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 Z310 7),Z3833,(R Z7798 u99 99),(R u7 Z310 7)⟩,⟨(R Z1049 u53 53),(R Z5221 u22 22),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1782,Z6622,Z1782,Z1782⟩,⟨Z2825,Z7123,Z2825,Z2825⟩⟩,⟨⟨(R Z464 u12 12),(R Z4203 u22 22),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1265 121),(R (R Z5497 u50 50) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2007 71),(R Z6774 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7258 u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4387 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6869 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,(R Z7416 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,Z7680,(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z4666,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1635,Z6342,Z1635,Z1635⟩,⟨(R u121 Z2548 121),Z7003,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,(R (R (R Z5292 u22 22) u50 50) u114 114),Z1114,Z1114⟩,⟨(R Z1839 u44 44),(R Z6714 u68 68),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2884 56),(R Z7153 u99 99),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z486,(R Z4246 u22 22),Z486,Z486⟩,⟨Z1322,Z5571,Z1322,Z1322⟩,⟨(R u102 Z2067 102),(R Z6801 u68 68),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3211,Z7295,Z3211,Z3211⟩⟩,⟨⟨Z702,(R Z4435 u107 107),Z702,Z702⟩,⟨Z1481,(R (R Z5855 u50 50) u114 114),Z1481,Z1481⟩,⟨(R Z2347 u125 125),(R Z6894 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,(R Z7450 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R Z7735 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R Z4929 u22 22),Z935,Z935⟩,⟨Z1657,(R Z6422 u99 99),Z1657,Z1657⟩,⟨Z2638,Z7040,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z363 71),Z3947,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5388 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6734 u68 68),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z2951 121),Z7183,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4286,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1365 u28 28),(R (R Z5642 u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2131 u107 107),(R Z6824 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3263 u125 125),(R Z7336 u99 99),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4490 u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1545 126),(R Z6006 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2407,Z6914,Z2407,Z2407⟩,⟨Z3472,(R Z7472 u99 99),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R Z7588 u28 28),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),(R Z4591 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1583,Z6138,Z1583,Z1583⟩,⟨(R Z2452 u107 107),(R Z6939 u99 99),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u102 Z288 102),Z3760,(R Z7766 u28 28),(R u102 Z288 102)⟩,⟨(R u84 Z1009 84),(R (R Z5030 u50 50) u114 114),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z1739 102),(R Z6538 u28 28),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u84 Z2702 84),(R Z7085 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4100 u50 50) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5453,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z6757 u68 68) u99 99),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u57 Z3031 57),Z7224,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z646,Z4343,Z646,Z646⟩,⟨(R u76 Z1423 76),(R (R Z5768 u50 50) u114 114),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2213 u44 44),(R Z6850 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,(R Z7377 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,Z7618,(R u65 Z31 65)⟩,⟨Z811,(R (R Z4627 u50 50) u114 114),Z811,Z811⟩,⟨Z1603,(R Z6254 u28 28),Z1603,Z1603⟩,⟨(R u108 Z2491 108),(R Z6982 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u7 Z317 7),Z3840,Z7815,(R u7 Z317 7)⟩,⟨(R u117 Z1056 117),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1791,(R Z6642 u99 99),Z1791,Z1791⟩,⟨(R u56 Z2834 56),(R (R Z7130 u28 28) u99 99),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z472,(R (R Z4218 u22 22) u107 107),Z472,Z472⟩,⟨(R u121 Z1274 121),Z5514,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2019 71),(R (R Z6783 u28 28) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3103 108),Z7267,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z683,(R (R Z4398 u50 50) u114 114),Z683,Z683⟩,⟨(R u76 Z1439 76),(R Z5816 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2321 u61 61),(R Z6881 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,(R Z7424 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R Z7692 u28 28),(R u65 Z67 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4675 u50 50) u114 114),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1641,Z6366,Z1641,Z1641⟩,⟨Z2616,(R Z7017 u99 99),Z2616,Z2616⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨(R Z1125 u118 118),(R (R (R Z5302 u22 22) u50 50) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z1855 108),(R Z6719 u68 68),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7161,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z512,Z4254,Z512,Z512⟩,⟨Z1337,Z5586,Z1337,Z1337⟩,⟨Z2083,(R Z6809 u68 68),Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7300 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4443,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1496 u125 125),(R Z5954 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2384 126),Z6899,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z7455,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3710,(R Z7740 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z942 u20 20),Z4944,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1666 1),Z6442,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,Z7048,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z370 71),Z4059,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R (R Z5406 u50 50) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u117 Z1914 117),(R Z6739 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2956 121),Z7191,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4292 u50 50) u114 114),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1374,(R Z5673 u107 107),Z1374,Z1374⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6831 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z7341,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4506,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,Z6030,Z1554,Z1554⟩,⟨Z2418,Z6919,Z2418,Z2418⟩,⟨Z3495,(R Z7491 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R Z7592 u28 28),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),(R Z4596 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1588,Z6166,Z1588,Z1588⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6944,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),Z3773,Z7771,(R u102 Z292 102)⟩,⟨(R u84 Z1018 84),(R (R Z5045 u50 50) u114 114),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1756 102),(R Z6558 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u117 Z2758 117),Z7099,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z447,Z4119,Z447,Z447⟩,⟨Z1235,(R Z5476 u107 107),Z1235,Z1235⟩,⟨(R u7 Z1986 7),(R Z6762 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3045 121),Z7243,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z651,Z4362,Z651,Z651⟩,⟨Z1427,(R (R Z5778 u50 50) u114 114),Z1427,Z1427⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z6856 u68 68) u99 99),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3352,Z7390,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R (R Z7645 u28 28) u99 99),Z35⟩,⟨(R u1 Z823 1),Z4643,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z6294,Z1614,Z1614⟩,⟨(R u108 Z2499 108),(R Z6993 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u71 Z321 71),Z3859,Z7835,(R u71 Z321 71)⟩,⟨(R u117 Z1067 117),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1822,Z6662,Z1822,Z1822⟩,⟨(R u117 Z2865 117),Z7140,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4224 u22 22),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1280 121),Z5531,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2036 56),(R Z6787 u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3119,(R Z7273 u99 99),Z3119,Z3119⟩⟩,⟨⟨Z687,Z4415,Z687,Z687⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5826 u50 50) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2332,Z6886,Z2332,Z2332⟩,⟨Z3412,Z7439,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,Z7707,(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R (R Z4687 u50 50) u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1649,Z6382,Z1649,Z1649⟩,⟨Z2623,Z7024,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z338 7),Z3911,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,Z5332,Z1129,Z1129⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R Z6724 u68 68) u99 99),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u57 Z2939 57),Z7170,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,Z4263,Z519,Z519⟩,⟨Z1341,Z5615,Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R Z6813 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3254,Z7320,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z716 7),Z4462,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1530 126),(R Z5970 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6904,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3452,Z7460,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3718,(R Z7745 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z4960 u50 50) u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1675 1),Z6482,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2660 u99 99),Z7060,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u1 Z392 1),Z4071,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5424,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1955 102),(R Z6743 u68 68),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2963 121),(R Z7195 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z621,Z4311,Z621,Z621⟩,⟨Z1381,(R (R Z5681 u50 50) u114 114),Z1381,Z1381⟩,⟨(R u108 Z2173 108),(R Z6837 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3317,Z7347,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),(R Z4555 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,(R Z6062 u28 28),Z1559,Z1559⟩,⟨Z2427,Z6924,Z2427,Z2427⟩,⟨Z3503,(R (R Z7524 u28 28) u99 99),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R Z7598 u99 99),(R u65 Z22 65)⟩,⟨Z798,(R Z4614 u107 107),Z798,Z798⟩,⟨Z1592,Z6190,Z1592,Z1592⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6963,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3827,(R Z7779 u99 99),(R u7 Z304 7)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5208 u22 22),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1770,Z6590,Z1770,Z1770⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7105,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z459,(R Z4195 u22 22),Z459,Z459⟩,⟨(R u57 Z1248 57),(R (R Z5482 u50 50) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1993 7),(R (R Z6769 u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),(R Z7251 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z657,Z4371,Z657,Z657⟩,⟨(R u84 Z1431 84),(R Z5794 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6861 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3359,Z7409,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7650 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R (R Z4650 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6314,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2522 57),(R Z6998 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R (R (R (R Z5279 u22 22) u50 50) u107 107) u114 114),Z1105,Z1105⟩,⟨Z1830,Z6682,Z1830,Z1830⟩,⟨(R Z2876 u120 120),Z7147,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z4229 u22 22) u50 50) u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5553 u50 50) u107 107) u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2050 56),(R Z6795 u68 68),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u126 Z3205 126),Z7284,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z695,Z4423,Z695,Z695⟩,⟨(R Z1473 u61 61),(R (R Z5841 u50 50) u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2342 u125 125),Z6890,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,(R Z7445 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3665,Z7724,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u114 114),Z4706,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1653,Z6406,Z1653,Z1653⟩,⟨Z2632,Z7034,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z3927,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R (R Z5357 u50 50) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1897 u53 53),(R Z6729 u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2946 57),Z7179,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4278 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1360,(R (R Z5632 u50 50) u114 114),Z1360,Z1360⟩,⟨(R u121 Z2117 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3258 u125 125),Z7329,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4478 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),(R (R Z5990 u28 28) u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2402,Z6909,Z2402,Z2402⟩,⟨Z3465,Z7466,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,(R (R Z7751 u28 28) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z4986,Z969,Z969⟩,⟨(R u65 Z1703 65),Z6502,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u99 99),Z7066,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4087 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),(R Z5434 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z1963 102),(R Z6748 u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7200,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z629,Z4319,Z629,Z629⟩,⟨Z1388,(R (R Z5693 u50 50) u114 114),Z1388,Z1388⟩,⟨Z2200,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2200,Z2200⟩,⟨Z3322,(R Z7356 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z768,(R (R Z4567 u50 50) u114 114),Z768,Z768⟩,⟨Z1566,Z6090,Z1566,Z1566⟩,⟨Z2435,Z6929,Z2435,Z2435⟩,⟨Z3519,(R Z7547 u99 99),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R Z7581 u99 99),(R u1 Z7 1)⟩,⟨(R Z781 u12 12),Z4586,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1580,Z6126,Z1580,Z1580⟩,⟨(R Z2449 u107 107),(R Z6936 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R Z269 u38 38),Z3757,(R Z7760 u28 28),(R Z269 u38 38)⟩,⟨(R u84 Z1003 84),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1734 u38 38),Z6526,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2674,Z7077,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4097 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,Z5446,Z1210,Z1210⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6753 u68 68),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z3022 57),Z7219,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z638,Z4338,Z638,Z638⟩,⟨Z1393,Z5761,Z1393,Z1393⟩,⟨Z2209,(R (R Z6847 u28 28) u68 68),Z2209,Z2209⟩,⟨Z3328,Z7364,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7612 u99 99),(R u65 Z27 65)⟩,⟨(R u76 Z803 76),Z4622,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1600,Z6226,Z1600,Z1600⟩,⟨(R u108 Z2487 108),(R Z6975 u99 99),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 Z314 7),Z3835,(R Z7800 u99 99),(R u7 Z314 7)⟩,⟨Z1051,(R Z5222 u22 22),Z1051,Z1051⟩,⟨Z1787,Z6626,Z1787,Z1787⟩,⟨(R u56 Z2830 56),Z7126,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4207 u22 22),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1268 121),(R (R Z5498 u50 50) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2012 71),(R Z6779 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7260,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4390,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u76 Z1436 76),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6875 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,Z7418,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7689 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z4670,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1637,Z6350,Z1637,Z1637⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7004,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3880,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1116,(R Z5296 u22 22),Z1116,Z1116⟩,⟨(R Z1842 u44 44),(R Z6715 u68 68),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u56 Z2885 56),(R Z7155 u99 99),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z491,(R Z4247 u22 22),Z491,Z491⟩,⟨Z1326,(R (R Z5572 u50 50) u114 114),Z1326,Z1326⟩,⟨(R u102 Z2069 102),(R Z6806 u68 68),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3231,(R Z7297 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z703,Z4438,Z703,Z703⟩,⟨Z1487,(R (R Z5856 u50 50) u114 114),Z1487,Z1487⟩,⟨(R u126 Z2377 126),Z6895,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,(R Z7451 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3696,(R Z7736 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z938 u20 20),(R (R (R Z4931 u22 22) u50 50) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1658,Z6426,Z1658,Z1658⟩,⟨Z2640,Z7042,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z364 71),Z3967,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R (R Z5391 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6735 u68 68),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2952 121),Z7185,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z4289 u50 50) u114 114),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1369,Z5652,Z1369,Z1369⟩,⟨Z2136,(R Z6827 u68 68),Z2136,Z2136⟩,⟨(R u126 Z3291 126),Z7337,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4491 u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1546 126),(R Z6010 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2408,Z6915,Z2408,Z2408⟩,⟨Z3488,Z7474,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R Z7589 u28 28),(R u1 Z15 1)⟩,⟨Z787,(R Z4592 u107 107),Z787,Z787⟩,⟨Z1584,(R Z6142 u99 99),Z1584,Z1584⟩,⟨(R Z2453 u107 107),Z6940,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u102 Z289 102),Z3762,(R Z7767 u28 28),(R u102 Z289 102)⟩,⟨(R u84 Z1011 84),(R (R Z5036 u50 50) u114 114),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z1743 102),(R (R Z6542 u28 28) u99 99),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u84 Z2712 84),(R Z7088 u99 99),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u65 Z431 65),Z4114,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R (R Z5467 u50 50) u114 114),Z1222,Z1222⟩,⟨Z1977,(R Z6758 u68 68),Z1977,Z1977⟩,⟨(R u57 Z3032 57),Z7225,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,(R (R Z4346 u50 50) u114 114),Z647,Z647⟩,⟨Z1424,Z5772,Z1424,Z1424⟩,⟨(R u108 Z2279 108),(R Z6851 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3339,(R Z7378 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7624,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R (R Z4628 u50 50) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1604,Z6258,Z1604,Z1604⟩,⟨(R u108 Z2493 108),(R Z6985 u99 99),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3841,(R Z7821 u99 99),(R u71 Z318 71)⟩,⟨(R u117 Z1058 117),(R Z5246 u22 22),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,(R Z6646 u99 99),Z1818,Z1818⟩,⟨(R u117 Z2862 117),(R Z7132 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z473,(R (R Z4219 u22 22) u107 107),Z473,Z473⟩,⟨(R u121 Z1276 121),(R (R Z5515 u50 50) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),(R Z6784 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u108 Z3105 108),Z7269,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z684,(R (R Z4399 u50 50) u114 114),Z684,Z684⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5817 u50 50) u114 114),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2323,(R Z6882 u68 68),Z2323,Z2323⟩,⟨Z3386,(R Z7427 u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R Z7694 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R (R Z4676 u50 50) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1642,Z6370,Z1642,Z1642⟩,⟨Z2617,(R Z7019 u99 99),Z2617,Z2617⟩⟩,⟨⟨(R u7 Z335 7),Z3885,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u118 118),(R Z5312 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1856,(R Z6720 u68 68),Z1856,Z1856⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7164,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R Z514 u12 12),Z4255,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1338,(R (R Z5592 u50 50) u114 114),Z1338,Z1338⟩,⟨(R u57 Z2086 57),(R Z6810 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3245,Z7301,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4446 u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1497 u125 125),(R Z5958 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2386 126),Z6900,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,Z7456,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3713,(R (R Z7741 u28 28) u99 99),(R (R Z166 u12 12) u20 20)⟩,⟨Z943,(R (R Z4946 u50 50) u114 114),Z943,Z943⟩,⟨(R u1 Z1669 1),Z6446,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2648,Z7051,Z2648,Z2648⟩⟩,⟨⟨(R Z386 u68 68),Z4062,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1163 71),(R (R Z5407 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1951 102),(R Z6740 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2957 121),(R Z7192 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,Z4306,Z599,Z599⟩,⟨Z1376,(R (R (R Z5674 u50 50) u107 107) u114 114),Z1376,Z1376⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6832 u68 68) u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3303 126),Z7342,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4510,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1555,Z6042,Z1555,Z1555⟩,⟨Z2420,Z6920,Z2420,Z2420⟩,⟨Z3498,(R Z7494 u99 99),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7594 u28 28),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),(R (R (R Z4598 u50 50) u107 107) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1589,Z6174,Z1589,Z1589⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6945,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),Z3774,Z7774,(R u102 Z293 102)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5046 u50 50) u114 114),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R Z1762 u114 114),(R Z6562 u28 28),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2761 117),(R Z7100 u99 99),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z450,(R Z4190 u22 22),Z450,Z450⟩,⟨(R u57 Z1239 57),(R Z5479 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1987 7),(R Z6764 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R Z7248 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,Z4363,Z652,Z652⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5788,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6857 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3353,Z7400,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7646 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),Z4646,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6298,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2504,(R (R Z6994 u28 28) u99 99),Z2504,Z2504⟩⟩,⟨⟨(R u71 Z322 71),Z3860,Z7846,(R u71 Z322 71)⟩,⟨Z1070,(R Z5272 u22 22),Z1070,Z1070⟩,⟨Z1824,Z6666,Z1824,Z1824⟩,⟨(R u117 Z2866 117),Z7142,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4226 u22 22),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1282,Z5544,Z1282,Z1282⟩,⟨(R u56 Z2038 56),(R Z6788 u68 68),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3200 126),(R Z7275 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z689,Z4418,Z689,Z689⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5827 u50 50) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2334,Z6887,Z2334,Z2334⟩,⟨Z3413,Z7441,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3658,Z7709,(R Z87 u68 68)⟩,⟨(R u84 Z902 84),(R (R Z4688 u50 50) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1650,Z6390,Z1650,Z1650⟩,⟨Z2625,Z7028,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z339 7),Z3915,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z5334 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1871,(R Z6725 u68 68),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7173,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4266,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1353,(R (R (R Z5619 u50 50) u107 107) u114 114),Z1353,Z1353⟩,⟨(R u57 Z2097 57),(R Z6815 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3255,(R Z7322 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z719 7),Z4466,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1533 126),(R Z5974 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2393 126),Z6906,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,(R Z7461 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,(R Z7746 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z4973 u50 50) u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1692 65),Z6486,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z7061 u99 99),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z395 1),Z4082,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1171 71),(R (R Z5425 u50 50) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1957 102),(R Z6745 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7196,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z625,Z4314,Z625,Z625⟩,⟨Z1384,Z5686,Z1384,Z1384⟩,⟨(R u108 Z2175 108),(R Z6838 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3318,(R Z7353 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z754,Z4558,Z754,Z754⟩,⟨Z1560,Z6066,Z1560,Z1560⟩,⟨Z2429,(R Z6925 u99 99),Z2429,Z2429⟩,⟨Z3505,(R Z7526 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7602,(R u65 Z23 65)⟩,⟨Z799,(R Z4615 u107 107),Z799,Z799⟩,⟨Z1594,(R Z6194 u28 28),Z1594,Z1594⟩,⟨(R u108 Z2481 108),(R Z6964 u99 99),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u7 Z305 7),Z3829,(R Z7780 u99 99),(R u7 Z305 7)⟩,⟨Z1023,(R Z5209 u22 22),Z1023,Z1023⟩,⟨Z1771,Z6594,Z1771,Z1771⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7118 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z460,(R Z4196 u22 22),Z460,Z460⟩,⟨(R u57 Z1250 57),(R (R Z5488 u50 50) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1995 7),(R Z6771 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),(R Z7252 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,Z4382,Z663,Z663⟩,⟨(R u76 Z1432 76),(R Z5795 u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 (R Z2289 u107 107) 108),(R (R Z6864 u68 68) u99 99),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3372,(R Z7413 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7667 u99 99),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z4651 u50 50) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6318,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z6999 u28 28),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩⟩,⟨⟨(R u71 Z327 71),Z3864,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1107,(R (R Z5283 u22 22) u107 107),Z1107,Z1107⟩,⟨Z1831,Z6702,Z1831,Z1831⟩,⟨(R u56 (R u54 Z2879 54) 56),Z7149,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨Z483,(R (R (R Z4230 u22 22) u50 50) u114 114),Z483,Z483⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5557 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2052 u38 38),(R (R Z6796 u28 28) u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3206 126),Z7285,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z699,Z4430,Z699,Z699⟩,⟨Z1475,(R (R Z5842 u50 50) u114 114),Z1475,Z1475⟩,⟨(R Z2344 u125 125),(R Z6891 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,(R (R Z7446 u28 28) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3666,Z7725,(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z4730,Z917,Z917⟩,⟨Z1654,(R Z6410 u28 28),Z1654,Z1654⟩,⟨Z2634,Z7035,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z343 7),Z3935,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R Z5376 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1899 102),(R Z6731 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2947 57),Z7180,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4279 u107 107),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1361,Z5637,Z1361,Z1361⟩,⟨(R u121 Z2119 121),(R Z6821 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3259 u125 125),Z7332,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),Z4482,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),(R Z5994 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2403,(R Z6910 u99 99),Z2403,Z2403⟩,⟨Z3469,(R Z7468 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,(R (R Z7752 u28 28) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z4996 u50 50) u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1704 65),(R Z6506 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),(R Z7072 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u65 Z415 65),Z4090,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5436,Z1182,Z1182⟩,⟨(R u102 Z1965 102),(R Z6749 u68 68),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3018,Z7201,Z3018,Z3018⟩⟩,⟨⟨Z631,Z4322,Z631,Z631⟩,⟨Z1389,(R (R Z5696 u50 50) u114 114),Z1389,Z1389⟩,⟨Z2202,(R (R Z6842 u28 28) u68 68),Z2202,Z2202⟩,⟨Z3323,(R Z7357 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z774,(R (R Z4568 u50 50) u114 114),Z774,Z774⟩,⟨Z1574,Z6094,Z1574,Z1574⟩,⟨Z2437,Z6931,Z2437,Z2437⟩,⟨Z3521,(R Z7550 u99 99),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39423 ok39423)
