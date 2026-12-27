import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s36631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963856087935844363) (lf 7674638250666331865110) (lf 57349)) (node (lf 3020251149) (lf 8412724189696705167388) (lf 3020251149) (lf 3020251149)) (node (lf 114912724033677) (lf 8043735284817523802176) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 1130525564072607792) (lf 2023543) (lf 2023543))) (node (node (lf 112161729912964) (lf 1144039658134208523) (lf 882806692772347936) (lf 112161729912964)) (node (lf 105015777091735) (lf 8412679162496524402732) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 9150611993433217990732) (lf 14430134423) (lf 14430134423)) (node (lf 3252619) (lf 5903588682303826657288) (lf 3252619) (lf 3252619))) (node (node (lf 117659959222418) (lf 14630469690) (lf 909828291610361904) (lf 117659959222418)) (node (lf 141300197744825) (lf 9371927873127721943092) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321431) (lf 1103489669972656136) (lf 15101321431) (lf 15101321431)) (node (lf 3260721) (lf 891787499989942280) (lf 3260721) (lf 3260721))) (node (node (lf 123158188531868) (lf 139653412798566) (lf 936857581124190278) (lf 123158188531868)) (node (lf 98531217785703672605851654) (lf 9371972910223507357750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1103489671180615706) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 7674755338759085572108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 918833285130780683) (lf 8781541974282720559126) (lf 1335443)) (node (lf 4228243495) (lf 8043591158634331406380) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 8412724209487914467392) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 16845832296) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288604689) (lf 10469851164) (lf 909815092638990368) (lf 3288604689)) (node (lf 16711622839) (lf 7084369478396991160372) (lf 16711622839) (lf 16711622839)) (node (lf 16711950537) (lf 9371972926716181774420) (lf 16711950537) (lf 16711950537)) (node (lf 3244301) (lf 7674539163777948139528) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 139650862661696) (lf 909831590682116158) (lf 18143888187405)) (node (lf 5570650179) (lf 981884780365168694) (lf 5570650179) (lf 5570650179)) (node (lf 17248821471) (lf 1130485979237498892) (lf 17248821471) (lf 17248821471)) (node (lf 3506491) (lf 7305577262904345001996) (lf 3506491) (lf 3506491))) (node (node (lf 15369412771) (lf 8043591149838238384156) (lf 15369412771) (lf 15369412771)) (node (lf 57729796874311) (lf 1144019866924613690) (lf 57729796874311) (lf 57729796874311)) (node (lf 876589) (lf 1103490771094913056) (lf 876589) (lf 876589)) (node (lf 3244399) (lf 720657311219318804) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1155205) (lf 136347495383051) (lf 7453250302382673575962) (lf 1155205)) (node (lf 3959857203) (lf 864785690750566444) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 9371864833728054919240) (lf 14430150867) (lf 14430150867)) (node (lf 2056413) (lf 1130512371275055172) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 136350985551916) (lf 909828290939273254) (lf 14161240211)) (node (lf 12685058205) (lf 1144013269854797876) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 9150593986731289870426) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 7010510420318724866056) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638221) (lf 139651667968076) (lf 999913478834339920) (lf 103914654638221)) (node (lf 55531042086981) (lf 9150449851752004452406) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 1130488178797658132) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 828747003226963980) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952352403462) (lf 981870486714007580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 981902372551442490) (lf 13490495625) (lf 13490495625)) (node (lf 17181819088) (lf 1130507971215212582) (lf 17181819088) (lf 17181819088)) (node (lf 3539321) (lf 7674728321559367811092) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13422895236) (lf 116555346771979) (lf 7231871362397781671968) (lf 13422895236)) (node (lf 12148170901) (lf 7896107278036934131756) (lf 12148170901) (lf 12148170901)) (node (lf 14295916693) (lf 7896161338824648720460) (lf 14295916693) (lf 14295916693)) (node (lf 9445881521099734106302) (lf 1130534361642156102) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 810733704834072708) (lf 12214288438) (lf 7305703380186586021930) (lf 810733704834072708)) (node (lf 11732696719070832541742) (lf 8043699249423435006004) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1826911) (lf 9372063008604333998182) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 936849886690279432) (lf 3244321) (lf 3244321))) (node (node (lf 1826971) (lf 125358956118106) (lf 999903577860980798) (lf 1826971)) (node (lf 117111747289221) (lf 9371900852629469298742) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 1130507970141470742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 8191120057635816423436) (lf 3391829) (lf 3391829))) (node (node (lf 32438747504683) (lf 8412634117704157593628) (lf 32438747504683) (lf 32438747504683)) (node (lf 14631395522) (lf 1144040757645852730) (lf 14631395522) (lf 14631395522)) (node (lf 2007219) (lf 1130525563669954602) (lf 2007219) (lf 2007219)) (node (lf 13422362635) (lf 7674566193072293806102) (lf 13422362635) (lf 13422362635))))) (node (node (node (node (lf 548869) (lf 1026906483658555403) (lf 855785094336987158) (lf 548869)) (node (lf 12684992683) (lf 1026906484061798428) (lf 12684992683) (lf 12684992683)) (node (lf 990906280989769868) (lf 9150539929242110165056) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147447) (lf 134702926594110) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 98966515908636) (lf 101165808025632) (lf 647185)) (node (lf 105015642742935) (lf 981879283881033772) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430036119) (lf 1144026463994724428) (lf 14430036119) (lf 14430036119)) (node (lf 3449251) (lf 828743704423596040) (lf 3449251) (lf 3449251))) (node (node (lf 10404368996933625331722) (lf 868410) (lf 8191210149419573297200) (lf 10404368996933625331722)) (node (lf 106115288670369) (lf 9371954894725486215220) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114587355) (lf 1103492968507588616) (lf 17114587355) (lf 17114587355)) (node (lf 3424565) (lf 8191291192222633558024) (lf 3424565) (lf 3424565))) (node (node (lf 1400995) (lf 6641602571436743295004) (lf 8191291228506517274698) (lf 1400995)) (node (lf 127007083520195) (lf 1144014369366818870) (lf 127007083520195) (lf 127007083520195)) (node (lf 1621361843598311496) (lf 1130517866014703642) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3440993) (lf 6493929535256949604372) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 1144013269854748683) (lf 8781559988681230073878) (lf 1089541)) (node (lf 35737416605713) (lf 810742498040643628) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553310987325458780586000) (lf 8486529200181396406336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372063017957162926262) (lf 1103490773108179006) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1543675923) (lf 100067101294636) (lf 7010528451209908797478) (lf 1543675923)) (node (lf 16711688377) (lf 8486322028001467220020) (lf 16711688377) (lf 16711688377)) (node (lf 136353804878024) (lf 9371927891819419615318) (lf 136353804878024) (lf 136353804878024)) (node (lf 3162383) (lf 828750301493461000) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305586188) (lf 123158724870216) (lf 891820490707484740) (lf 1279039888305586188)) (node (lf 14161584323) (lf 100062672142390) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 1130496974353940492) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 666609717644263436) (lf 3350935) (lf 3350935))) (node (node (lf 1482885) (lf 819740897981153308) (lf 1482885) (lf 1482885)) (node (lf 44535120437257) (lf 1117002666804314170) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1103496268653133856) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 7010555462912068419604) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1613957) (lf 981890277923356683) (lf 7305793443383040573466) (lf 1613957)) (node (lf 12282405043) (lf 981879282807029804) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 8412679177889687191624) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 1103503967650562116) (lf 2105533) (lf 2105533))) (node (node (lf 29139004465157) (lf 105565196386356) (lf 1071957877524906022) (lf 29139004465157)) (node (lf 35738356244535) (lf 7896071253637961613364) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 9371972930014716657754) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 6494019600652427411464) (lf 3244315) (lf 3244315))) (node (node (lf 6936696433977169445004) (lf 125358553464916) (lf 7305793463174249873470) (lf 6936696433977169445004)) (node (lf 117111478853827) (lf 900819988146356278) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 1130507970007253012) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 7453178237092054122508) (lf 3342663) (lf 3342663))) (node (node (lf 126456052375714) (lf 1144000075715264540) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979623499) (lf 1026940568519524410) (lf 58829979623499) (lf 58829979623499)) (node (lf 17181573296) (lf 1130517866820010022) (lf 17181573296) (lf 17181573296)) (node (lf 3359103) (lf 891794097059708948) (lf 3359103) (lf 3359103)))) (node (node (node (lf 614411) (lf 117654858416139) (lf 8191102054232423186464) (lf 614411)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 954875278302806092) (lf 14295802005) (lf 14295802005)) (node (lf 17249067233) (lf 138002266128458) (lf 17249067233) (lf 17249067233))) (node (node (lf 7822230220957683957892) (lf 119858981978166) (lf 936849888971980842) (lf 7822230220957683957892)) (node (lf 17114325175) (lf 9371864822732938641460) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701911) (lf 1130485978969063432) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 7305766411889671651336) (lf 3227943) (lf 3227943))) (node (node (lf 999903581619568790) (lf 139652607492186) (lf 8191246189211708604484) (lf 999903581619568790)) (node (lf 7822338331541218279556) (lf 8486466144289054965814) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 1103496267982045206) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 855785093665898508) (lf 3539285) (lf 3539285))) (node (node (lf 58827831894059) (lf 8265096193911231774748) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167996997) (lf 7896107289032050409536) (lf 5167996997) (lf 5167996997)) (node (lf 2023603) (lf 138001058758704) (lf 2023603) (lf 2023603)) (node (lf 15033171979) (lf 828753600967917590) (lf 15033171979) (lf 15033171979))))) (node (node (node (node (lf 548875) (lf 94561892663303) (lf 1071957876451164182) (lf 548875)) (node (lf 846773498580123788) (lf 1116978477548781596) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 8486466149786613104704) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 134703463465030) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961593105863934033926) (lf 109961632350236) (lf 7305793446681575456800) (lf 9961593105863934033926)) (node (lf 9076626847213796245654) (lf 8486529189186280128556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150857) (lf 8412697198885266473044) (lf 14430150857) (lf 14430150857)) (node (lf 3178761) (lf 5903633718300100444168) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 116561118134336) (lf 7674737344151785357360) (lf 14698127515)) (node (lf 9445602264933595545760) (lf 9371972909123995729972) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332689952801) (lf 1103503963624030216) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 5682263784414951669772) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 8412490002516081475612) (lf 999913473465630800) (lf 12013854883)) (node (lf 126457260597442) (lf 954868679756480570) (lf 126457260597442) (lf 126457260597442)) (node (lf 7181459531) (lf 1130494776672829472) (lf 7181459531) (lf 7181459531)) (node (lf 3457381) (lf 828747003763834900) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409392645) (lf 105557411708939) (lf 828750302701420570) (lf 1409392645)) (node (lf 1369129474381430800) (lf 7379517379178834346028) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14027432137) (lf 9371981922920320254016) (lf 14027432137) (lf 14027432137)) (node (lf 25233924214) (lf 1103496270666399806) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659219) (lf 112161729380396) (lf 7010555472807673069606) (lf 10134659219)) (node (lf 1414164371814629418) (lf 900818886352912436) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909905947) (lf 8486529212276024311894) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 7453205256490795139080) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682651) (lf 139651399532616) (lf 909835988728627270) (lf 121506840682651)) (node (lf 15235342531) (lf 7527136373262611120182) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005126304) (lf 1103490769752735756) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506497) (lf 6272568601973985820684) (lf 3506497) (lf 3506497))) (node (node (lf 15369412741) (lf 8412535038512355262492) (lf 15369412741) (lf 15369412741)) (node (lf 114912455614661) (lf 1026932871938015290) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291535) (lf 134700912672800) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506547) (lf 891813891221798932) (lf 3506547) (lf 3506547)))) (node (node (node (lf 581639) (lf 1116998268757737483) (lf 7674737332057157451802) (lf 581639)) (node (lf 12282388627) (lf 7379562415175108132908) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 9150566955237920948296) (lf 14698569875) (lf 14698569875)) (node (lf 1153058959936684220) (lf 1103492972668338246) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10182981059645553156114) (lf 117659824472116) (lf 8191237165519779430438) (lf 10182981059645553156114)) (node (lf 69823350956087) (lf 864790091615698996) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853149) (lf 8486529217773582450784) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 7010555456314998652936) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 139652204838996) (lf 7453376422963449479230) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 8412634131997808754742) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 1130488178931875862) (lf 15369789637) (lf 15369789637)) (node (lf 3244363) (lf 7305631306099873546252) (lf 3244363) (lf 3244363))) (node (node (lf 12416589991) (lf 8265006121918684200988) (lf 12416589991) (lf 12416589991)) (node (lf 99740291179273090748661770) (lf 1144034160575987770) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 1130500274902138922) (lf 811091) (lf 811091)) (node (lf 3506559) (lf 936830093333495828) (lf 3506559) (lf 3506559)))) (node (node (node (lf 81000833945388945089052676) (lf 119853881704459) (lf 7231889376796291186720) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 8486421102795223040044) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 981896876067078220) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018049) (lf 138002668781648) (lf 17249018049) (lf 17249018049))) (node (node (lf 1252030384766599174) (lf 12214681654) (lf 7305793452179133595690) (lf 1252030384766599174)) (node (lf 1441187619047604256) (lf 8412670159695316156468) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913153249393756520526) (lf 1130494775062216712) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162411) (lf 7305793433487435923464) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293649) (lf 136354475212896) (lf 8191291225207982391364) (lf 53330676293649)) (node (lf 8412670172896167501956) (lf 981884781439172662) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 1103512760656707606) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 936849886958714892) (lf 3359067) (lf 3359067))) (node (node (lf 90068884532267569981440010) (lf 9150539909450900865052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 9371846814931498893376) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 1130511270421233712) (lf 1859795) (lf 1859795)) (node (lf 868363) (lf 7305676347593705472022) (lf 868363) (lf 868363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144008871808172043) (lf 7453376400973216923670) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 7379508371979579588652) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 8412697187890150195264) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 134704134553680) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 119857237147676) (lf 7674737335355692335136) (lf 5435957261)) (node (lf 12416639157) (lf 1035922479409578028) (lf 12416639157) (lf 12416639157)) (node (lf 16711868617) (lf 9371954912317672259668) (lf 16711868617) (lf 16711868617)) (node (lf 3293449) (lf 5903651732698609958920) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 125357211287616) (lf 7674755358550294872112) (lf 1286173)) (node (lf 1597507) (lf 900819985864540214) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 1130534357481406472) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359035) (lf 6493920523659648335884) (lf 3359035) (lf 3359035))) (node (node (lf 1417379) (lf 7084360458003596869660) (lf 1417379) (lf 1417379)) (node (lf 1646665) (lf 1026926274868150330) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 138001058627616) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342697) (lf 828750302298767380) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10000343173) (lf 119852807700491) (lf 6272640667264605274138) (lf 10000343173)) (node (lf 12953460909) (lf 8412535047308448284716) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 8412634141893413404744) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 134702925938750) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403111059) (lf 123156845821996) (lf 8781442903887011250214) (lf 10403111059)) (node (lf 12953559221) (lf 1008905279020417076) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224209946) (lf 9371981935014948159574) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 8781370829800298774536) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230797) (lf 125358016593996) (lf 1071965575314260038) (lf 121506572230797)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 1130525561656688652) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 7674521151578461880332) (lf 3195205) (lf 3195205))) (node (node (lf 10846928735012479320070) (lf 9371765730346996776988) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 1144026463994478650) (lf 114912455614601) (lf 114912455614601)) (node (lf 17047609574) (lf 1130500274633703462) (lf 17047609574) (lf 17047609574)) (node (lf 3424633) (lf 7674701299961603538964) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205138888510980100) (lf 1026932871938015243) (lf 6272640670563140157472) (lf 9740205138888510980100)) (node (lf 169328347856916) (lf 8043645201829859950636) (lf 169328347856916) (lf 169328347856916)) (node (lf 186922681647124) (lf 1008916274808094792) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563640382) (lf 1103503967784779846) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516339626117) (lf 126455917625396) (lf 7674755353052736733222) (lf 99516339626117)) (node (lf 69823216705583) (lf 8486403092794760036404) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 1144037459111002208) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 792708308187611144) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 126458199326806) (lf 8781541996272953114686) (lf 1564833)) (node (lf 125908377215173) (lf 8265096208204882935862) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 1130496975025029142) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 7453232280287582666764) (lf 3211601) (lf 3211601))) (node (node (lf 1450121) (lf 7822320292945868685340) (lf 1450121) (lf 1450121)) (node (lf 119860459299010) (lf 125351439925306) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023669) (lf 1103490771766001706) (lf 2023669) (lf 2023669)) (node (lf 12080021511) (lf 6125039690877872898070) (lf 12080021511) (lf 12080021511)))) (node (node (node (lf 112711552835717) (lf 1117015860944044043) (lf 8191147090228696973344) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 8043735273822407524396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104419007622332438) (lf 1008918473831350348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 1130534363252768862) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 13422362682) (lf 891806191687614506) (lf 12282159251)) (node (lf 106115691421881) (lf 8412679166894570913844) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195735) (lf 134702523547656) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 882780300735184904) (lf 3309867) (lf 3309867))) (node (node (lf 12953329821) (lf 136354743648356) (lf 8191264204709729747014) (lf 12953329821)) (node (lf 56630151028807) (lf 1008906379203444790) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108012517094375590) (lf 1130496975293464602) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539291) (lf 8191210129628363997196) (lf 3539291) (lf 3539291))) (node (node (lf 11544125602) (lf 8412697168098940895260) (lf 11544125602) (lf 11544125602)) (node (lf 121510062301387) (lf 8486421113790339317824) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 1130514568956166192) (lf 2040053) (lf 2040053)) (node (lf 810733698323546123) (lf 8781415873493153955862) (lf 810733698323546123) (lf 810733698323546123)))))) (node (node (node (node (node (lf 90117) (lf 981870486713761799) (lf 8191147084731138834454) (lf 90117)) (node (lf 11879686315) (lf 1008892085552283676) (lf 11879686315) (lf 11879686315)) (node (lf 121510062301325) (lf 8265096213702441074752) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523817079) (lf 134701986414640) (lf 8523817079) (lf 8523817079))) (node (node (lf 112161730035853) (lf 136347495776267) (lf 891813892027105312) (lf 112161730035853)) (node (lf 101717107859607) (lf 8486466138791496826924) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038151) (lf 9371972922318135263308) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 7453115184498247565320) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 15033172026) (lf 101166881767472) (lf 1269787)) (node (lf 106115691323553) (lf 8412724202890844700724) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114603743) (lf 1130511267736879112) (lf 17114603743) (lf 17114603743)) (node (lf 3309873) (lf 7674755336560062316552) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 16643981418) (lf 8781587036667273412678) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1035927976967716918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 1130511268944838682) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342687) (lf 8191264172823892541452) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597587) (lf 981883680853491723) (lf 7674755344256643710998) (lf 1597587)) (node (lf 7449468967) (lf 8264952087519248678956) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1008911876761583680) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 138004682702958) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 136349911810076) (lf 936836690403262496) (lf 5436088337)) (node (lf 12953526453) (lf 7379517383576880857140) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 8412697199984778100822) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3260685) (lf 693629116385280008) (lf 3260685) (lf 3260685))) (node (node (lf 1279039888305635348) (lf 112163608428616) (lf 936853188446388286) (lf 1279039888305635348)) (node (lf 6644392003) (lf 1008906378532044854) (lf 6644392003) (lf 6644392003)) (node (lf 15101321377) (lf 1130488178260787212) (lf 15101321377) (lf 15101321377)) (node (lf 3522875) (lf 7453151215494289850380) (lf 3522875) (lf 3522875))) (node (node (lf 1482925) (lf 8412526031313100505116) (lf 1482925) (lf 1482925)) (node (lf 44535120453641) (lf 963880277192015930) (lf 44535120453641) (lf 44535120453641)) (node (lf 827469) (lf 1130512368859136032) (lf 827469) (lf 827469)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 139646432919563) (lf 7010555466210603302938) (lf 13221601413)) (node (lf 3959873587) (lf 900814488306401324) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 8412670170690432434248) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 1103492972534120516) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 139649520484396) (lf 936849888703545382) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 7379562419573154644020) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 9371954915616207143002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 7305658325498614562824) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682637) (lf 117661971955796) (lf 114361558171728) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 9371810780636921724982) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 1130491477332590612) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 7010456379322219577356) (lf 3227975) (lf 3227975))) (node (node (lf 12282290339) (lf 1026906483658801180) (lf 12282290339) (lf 12282290339)) (node (lf 14027399305) (lf 1008923970718318650) (lf 14027399305) (lf 14027399305)) (node (lf 17181819056) (lf 1130511269750145062) (lf 17181819056) (lf 17181819056)) (node (lf 3187075) (lf 882786897804951572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106507) (lf 1117009263874179083) (lf 7305658338692754096160) (lf 106507)) (node (lf 12416622741) (lf 8043681230626878980140) (lf 12416622741) (lf 12416622741)) (node (lf 117112149942421) (lf 8265096220299510841420) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445881521099733975230) (lf 1103496271471706186) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 954848892909928580) (lf 105565330604086) (lf 7453277332776530870314) (lf 954848892909928580)) (node (lf 12953575607) (lf 8412634130898297126964) (lf 12953575607) (lf 12953575607)) (node (lf 53332690034775) (lf 1144050653250650218) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 101164197412872) (lf 3277089) (lf 3277089))) (node (node (lf 1564823) (lf 126458467762266) (lf 1071961172301643838) (lf 1564823)) (node (lf 125907840311429) (lf 8043744286519220420662) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 1130511268676403222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 765688909446594572) (lf 3424597) (lf 3424597))) (node (node (lf 58827026571307) (lf 9150503880653881835548) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 136347495776314) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 138000118644778) (lf 2056439) (lf 2056439)) (node (lf 14227767307) (lf 720658410730946582) (lf 14227767307) (lf 14227767307))))) (node (node (node (node (lf 286727) (lf 85769020735499) (lf 936849887629803542) (lf 286727)) (node (lf 11611234445) (lf 9150611967044938924060) (lf 11611234445) (lf 11611234445)) (node (lf 990904631520952460) (lf 9371900858127027437632) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 138001461477438) (lf 8523800679) (lf 8523800679))) (node (node (lf 385035) (lf 100066027552796) (lf 7231979448788838760480) (lf 385035)) (node (lf 7010591510958326464662) (lf 9150566939844758159404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650839) (lf 9372062994310682837068) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 7305577260705321746440) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426366930954) (lf 16643981370) (lf 7674728336952530599984) (lf 10404369013426366930954)) (node (lf 141300197695649) (lf 8486529193584326639668) (lf 141300197695649) (lf 141300197695649)) (node (lf 17114587351) (lf 1130514566271811592) (lf 17114587351) (lf 17114587351)) (node (lf 3473717) (lf 936823496263729160) (lf 3473717) (lf 3473717))) (node (node (lf 1466531) (lf 6715389547731715719196) (lf 936859780147445834) (lf 1466531)) (node (lf 127008023060679) (lf 9372062982216054931510) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598295112) (lf 1130525562596212762) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3490145) (lf 828744804740546580) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 100059450884107) (lf 936831192845123606) (lf 872488965)) (node (lf 11215908654132681342992) (lf 9371756731943835041836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 1026926275271098432) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 1130512370872401982) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 11543199788) (lf 7231889380094826070054) (lf 1812111379)) (node (lf 1116998273120780468) (lf 819754095341912116) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136354475983048) (lf 8412724221582542372950) (lf 136354475983048) (lf 136354475983048)) (node (lf 3211535) (lf 7010483398720960593928) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397525) (lf 125357748158536) (lf 909834889216999492) (lf 88521223397525)) (node (lf 15235326147) (lf 1116992771199549494) (lf 15235326147) (lf 15235326147)) (node (lf 17248821457) (lf 1130500272888872972) (lf 17248821457) (lf 17248821457)) (node (lf 3375425) (lf 8781316788803793485836) (lf 3375425) (lf 3375425))) (node (node (lf 1876149) (lf 7084369465202851627036) (lf 1876149) (lf 1876149)) (node (lf 57729259970569) (lf 1144024264971190330) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 1130517866417356832) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391859) (lf 7674638249566820237332) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73735) (lf 1008911876090232843) (lf 7674728324857902694426) (lf 73735)) (node (lf 12148170915) (lf 1026915279751823404) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 963880278534307912) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 1130525565414785092) (lf 2007261) (lf 2007261))) (node (node (lf 46732801187861) (lf 109963242962996) (lf 7305766428382346068006) (lf 46732801187861)) (node (lf 35738356244527) (lf 8043645206227906461748) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 9371981937213971415130) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 7305676339897124077576) (lf 3277083) (lf 3277083))) (node (node (lf 8117288054694580748428) (lf 126458065109076) (lf 7674728344649111994430) (lf 8117288054694580748428)) (node (lf 125907571876035) (lf 9371846809433940754486) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 1130517865612050452) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 828750301761896460) (lf 3457353) (lf 3457353))) (node (node (lf 1450151) (lf 7527136358968959959068) (lf 1450151) (lf 1450151)) (node (lf 58829979639883) (lf 1035947767908483130) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 1130525563401519142) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 8781541973183208931348) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155085) (lf 1144031961552699403) (lf 747685506053357600) (lf 1155085)) (node (lf 34638307680295) (lf 8043699245025388494892) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 9150539935839179931724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067201) (lf 1103512764146368586) (lf 17249067201) (lf 17249067201))) (node (node (lf 954862087519248516) (lf 123157516910646) (lf 101166479114282) (lf 954862087519248516)) (node (lf 139650863194294) (lf 7896161325630509187124) (lf 139650863194294) (lf 139650863194294)) (node (lf 69825498701903) (lf 1130488177992351752) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 7674701293364533772296) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 125359358771296) (lf 891820485338775620) (lf 1318945)) (node (lf 8412634141899923931268) (lf 9371909859828724056118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 1130517865746268182) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 882806691430170636) (lf 3359063) (lf 3359063))) (node (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 8043681241621995257920) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 1103486374122078256) (lf 2056419) (lf 2056419)) (node (lf 15301640199) (lf 7674593214670058078230) (lf 15301640199) (lf 15301640199))))) (node (node (node (node (lf 286739) (lf 94561892663307) (lf 855766399552307222) (lf 286739)) (node (lf 3288719403) (lf 6715425585324827770924) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 963875880487796800) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 138001998348358) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 112160655638556) (lf 7674728328156437577760) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 1026915280154820652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711868629) (lf 981901274113589332) (lf 16711868629) (lf 16711868629)) (node (lf 3211529) (lf 6493929528659879837704) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 117660629778496) (lf 8191246178216592326704) (lf 120407060603027)) (node (lf 9445602264933595480224) (lf 1144013269855191092) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 193520556818512) (lf 1130525561388253192) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408183) (lf 5903624713299868942348) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 774704904928591900) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575462789314) (lf 963875879145439290) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7181459499) (lf 1130496975696117792) (lf 7181459499) (lf 7181459499)) (node (lf 3457383) (lf 7010456383720266088468) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630618117) (lf 112155286781963) (lf 7010483408616565243930) (lf 4630618117)) (node (lf 1369129474381414416) (lf 7527091331768779194412) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101206733) (lf 1116998268758081600) (lf 15101206733) (lf 15101206733)) (node (lf 25233924200) (lf 1130517868430622782) (lf 25233924200) (lf 25233924200))) (node (node (lf 10403094675) (lf 116559775957036) (lf 7305703377987562766374) (lf 10403094675)) (node (lf 1414164371814629402) (lf 918833285130829876) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 1026938369899003990) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7674566185375712411656) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 116561923440716) (lf 936857586492899398) (lf 86322065875085)) (node (lf 14161633475) (lf 7822284278442500816950) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1130512367516958732) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 7231799293808627335180) (lf 3522881) (lf 3522881))) (node (node (lf 1026919682631024772) (lf 8486322014807327686684) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 13490512069) (lf 1035940071326974010) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 137999447556128) (lf 69826438291503) (lf 69826438291503)) (node (lf 3252619) (lf 936849887495585812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 1144019866924613643) (lf 891797395594592282) (lf 1122313)) (node (lf 819754100241744018) (lf 7527136367765052981292) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8043744303020015894674) (lf 9371927884122838220872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089087) (lf 1130514570432561222) (lf 2089087) (lf 2089087))) (node (node (lf 99516339626131) (lf 119858847760436) (lf 7453376409769309945894) (lf 99516339626131)) (node (lf 69823350956079) (lf 9150449850652492824628) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305045) (lf 1026943867457142880) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 7305703361494888349704) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615890572) (lf 119861129461846) (lf 7674737351848366751806) (lf 8117414157133615890572)) (node (lf 117111747322053) (lf 918834386655871030) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788370116) (lf 1103469879702585366) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293515) (lf 7453205258689818394636) (lf 3293515) (lf 3293515))) (node (node (lf 11879637129) (lf 8412580074508629049372) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385855918090) (lf 1026943867054456890) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 138001058709546) (lf 811059) (lf 811059)) (node (lf 3539327) (lf 8781587009179482718228) (lf 3539327) (lf 3539327)))) (node (node (node (lf 81000834017446539126980612) (lf 1144034160575987723) (lf 7305676353091263610912) (lf 81000834017446539126980612)) (node (lf 65425170161687) (lf 918828889097732140) (lf 65425170161687) (lf 65425170161687)) (node (lf 47834326425623) (lf 9371927886321861476428) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105569) (lf 1130534362313244752) (lf 2105569) (lf 2105569))) (node (node (lf 1252047976952643590) (lf 136351656640566) (lf 882798992432857130) (lf 1252047976952643590)) (node (lf 175926223028272) (lf 954862084163272756) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357932669026382) (lf 1130496974085505032) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3195179) (lf 7453367386077380771848) (lf 3195179) (lf 3195179))) (node (node (lf 1297071879269613584) (lf 139653010145376) (lf 936856481612562500) (lf 1297071879269613584)) (node (lf 1630279) (lf 9150566945342316298294) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 1130534358420930582) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391835) (lf 101164465848332) (lf 3391835) (lf 3391835))) (node (node (lf 11544125602) (lf 8043744272225569259548) (lf 11544125602) (lf 11544125602)) (node (lf 5436448781) (lf 8043699256020504772672) (lf 5436448781) (lf 5436448781)) (node (lf 1859763) (lf 1103490772168654896) (lf 1859763) (lf 1859763)) (node (lf 16643981319) (lf 7453250300183650320406) (lf 16643981319) (lf 16643981319))))) (node (node (node (node (lf 1204357) (lf 819754091852234763) (lf 7674737329858134196246) (lf 1204357)) (node (lf 3154468903) (lf 7527082324569524437036) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 981890278997311552) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 138002669437008) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 123155772080156) (lf 891800694129475616) (lf 2214731785)) (node (lf 136901614297269) (lf 1116987273641803820) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101239497) (lf 8486529211176512684116) (lf 15101239497) (lf 15101239497)) (node (lf 3326217) (lf 6493947543058389352456) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 126456722931776) (lf 8191264192615101841456) (lf 18143888236565)) (node (lf 4765294659) (lf 918834384642457654) (lf 4765294659) (lf 4765294659)) (node (lf 193520556703776) (lf 1103463281961631756) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391803) (lf 828743704692031500) (lf 3391803) (lf 3391803))) (node (node (lf 1482915) (lf 7379508363183486566428) (lf 1482915) (lf 1482915)) (node (lf 44535120453701) (lf 1035933474257109050) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164155175485482) (lf 1130507970812559392) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391851) (lf 7010483405318030360596) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122437) (lf 125351036928011) (lf 6494001596149522546714) (lf 1122437)) (node (lf 1581233) (lf 8486322023603420708908) (lf 1581233) (lf 1581233)) (node (lf 5839167571) (lf 8486421118188385828936) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 138001460822078) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 125355869110316) (lf 855785095410728998) (lf 12013723795)) (node (lf 12953559213) (lf 1026919677798334516) (lf 12953559213) (lf 12953559213)) (node (lf 1558295504352788506) (lf 8412724223781565628506) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 6272640657369000624136) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 126457528238156) (lf 936859785516154954) (lf 88521223348365)) (node (lf 46734412161093) (lf 8412580088802280210486) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 137998105378828) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 675616916899020812) (lf 3227973) (lf 3227973))) (node (node (lf 10847144907794593103878) (lf 864776894657544220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 981901273039798330) (lf 13490512009) (lf 13490512009)) (node (lf 17248936145) (lf 134702523793446) (lf 17248936145) (lf 17248936145)) (node (lf 3449251) (lf 855765300040679444) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989884648439812) (lf 1144026463994478603) (lf 6494001599448057430048) (lf 1188989884648439812)) (node (lf 20669964308) (lf 8412580083304722071596) (lf 20669964308) (lf 20669964308)) (node (lf 1531270608053633044) (lf 1026930673317609544) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563509310) (lf 1130525565549002822) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108525670533) (lf 12080463924) (lf 936839988938145830) (lf 117108525670533)) (node (lf 11732417495893935570990) (lf 900818888634728500) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14832803997) (lf 1035953265735155812) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 855785093397463048) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 14362165334) (lf 7674755366246876266558) (lf 1826977)) (node (lf 117111478853765) (lf 8412670160794827784246) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 1130500273559961622) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 7010528436916257636364) (lf 3244369) (lf 3244369))) (node (node (lf 1515657) (lf 8412616103305648078876) (lf 1515657) (lf 1515657)) (node (lf 13691871426) (lf 1117018059967332410) (lf 13691871426) (lf 13691871426)) (node (lf 2056437) (lf 1130512369530224682) (lf 2056437) (lf 2056437)) (node (lf 475143) (lf 6272613643467817746454) (lf 475143) (lf 475143)))) (node (node (node (lf 112711552966797) (lf 1144037459110920203) (lf 792721502327144480) (lf 112711552966797)) (node (lf 101717107957927) (lf 8412670155297269645356) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248573974) (lf 9150593979034708475980) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3187075) (lf 138004682096744) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 13690830906) (lf 8781541985277836836906) (lf 14429642899)) (node (lf 106115691421873) (lf 9371909858729212428340) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862875) (lf 138001058430984) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 7453376393276635529224) (lf 3178801) (lf 3178801))) (node (node (lf 15100813469) (lf 139653278580836) (lf 909835983359918150) (lf 15100813469)) (node (lf 56630687899719) (lf 9371954895824997842998) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720617126) (lf 1130500273828397082) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162463) (lf 7453376395475658784780) (lf 3162463) (lf 3162463))) (node (node (lf 1400994) (lf 981870487788011548) (lf 1400994) (lf 1400994)) (node (lf 114912724082829) (lf 918839884214009920) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 1103496269726875696) (lf 2007269) (lf 2007269)) (node (lf 85765799510027) (lf 7231916392896497319958) (lf 85765799510027) (lf 85765799510027)))))) (node (node (node (node (node (lf 155653) (lf 981870486713761803) (lf 792716004769005590) (lf 155653)) (node (lf 103915728511147) (lf 9371954881531346681884) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989769924) (lf 8412670166292385923136) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147495) (lf 138000521297968) (lf 8121147495) (lf 8121147495))) (node (node (lf 918828892453707908) (lf 139646433312779) (lf 909828290536620064) (lf 918828892453707908)) (node (lf 135802102669463) (lf 8265123224305089069100) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038103) (lf 1035940071595622476) (lf 14967038103) (lf 14967038103)) (node (lf 3318163) (lf 5682263782215928414216) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 15301640250) (lf 7305766433879904206896) (lf 50031738724379)) (node (lf 141300197744817) (lf 1008905279691817012) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202699612375) (lf 1103490769484300296) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375413) (lf 8191264170624869285896) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 17046683754) (lf 999907975907491910) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 9371981917422762115126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 1130512368456482842) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375457) (lf 909804097522712588) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597603) (lf 1026919677798285323) (lf 8191264178321450680342) (lf 1597603)) (node (lf 7449600047) (lf 8412526040109193527340) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 9150593972437638709312) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 1103489673596534846) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 139648446742556) (lf 6494019617145101828134) (lf 5436219409)) (node (lf 136902151184565) (lf 7527091336166825705524) (lf 136902151184565) (lf 136902151184565)) (node (lf 123159665344712) (lf 8486484176279750525014) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293453) (lf 6125039683181291503624) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635340) (lf 116561655005256) (lf 999903583229689918) (lf 1279039888305635340)) (node (lf 13356277955) (lf 1026920777309962294) (lf 13356277955) (lf 13356277955)) (node (lf 15101305041) (lf 1130491476795719692) (lf 15101305041) (lf 15101305041)) (node (lf 3244351) (lf 7674512144379207122956) (lf 3244351) (lf 3244351))) (node (node (lf 1417349) (lf 9150395794262824747036) (lf 1417349) (lf 1417349)) (node (lf 57729259986953) (lf 1026930672914726970) (lf 57729259986953) (lf 57729259986953)) (node (lf 827437) (lf 1103492970118201376) (lf 827437) (lf 827437)) (node (lf 3309935) (lf 7674593213570546450452) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1220741) (lf 954868679756480523) (lf 8191147086930162090010) (lf 1220741)) (node (lf 3959840803) (lf 918828887084318764) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 8486457146985404858440) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 1130514570298343492) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 100067638165556) (lf 999900283486847014) (lf 1220629)) (node (lf 864795044384964764) (lf 7527136372163099492404) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9224371956933029609626) (lf 1026940568922259546) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 7453232278088559411208) (lf 3162395) (lf 3162395))) (node (node (lf 103914386137229) (lf 119860995244116) (lf 1071971072872398928) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 8043681236124437119030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 1130494775867523092) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 7231817308207136849932) (lf 3260743) (lf 3260743))) (node (node (lf 15503515811) (lf 85769020981276) (lf 15503515811) (lf 15503515811)) (node (lf 936859236700815496) (lf 1144031961552699450) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973613744) (lf 1130512369261789222) (lf 15973613744) (lf 15973613744)) (node (lf 3219847) (lf 7453376399873705295892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 221195) (lf 1144030862041055243) (lf 7453232291282698944544) (lf 221195)) (node (lf 12685058197) (lf 8412616112101741101100) (lf 12685058197) (lf 12685058197)) (node (lf 14832804037) (lf 8412670172889455689804) (lf 14832804037) (lf 14832804037)) (node (lf 17249067257) (lf 1130517869235929162) (lf 17249067257) (lf 17249067257))) (node (node (lf 954862087519248530) (lf 116560447045686) (lf 8191147095726255112234) (lf 954862087519248530)) (node (lf 140200686117047) (lf 918833287144243252) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690034767) (lf 1130480481410842632) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 1071957875511640072) (lf 3162407) (lf 3162407))) (node (node (lf 1826967) (lf 14630600794) (lf 7453376426261984362564) (lf 1826967)) (node (lf 125908377182341) (lf 8265105215404137693238) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 1130512368188047382) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 7010555458514021908492) (lf 3473749) (lf 3473749))) (node (node (lf 58827831877675) (lf 9371864809538799108124) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 139646433312826) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 1130534359763107882) (lf 2023651) (lf 2023651)) (node (lf 14362001419) (lf 6272640665065582018582) (lf 14362001419) (lf 14362001419))))) (node (node (node (node (lf 155659) (lf 1116978477548142603) (lf 999900282413105174) (lf 155659)) (node (lf 11879686285) (lf 9371972895929856196636) (lf 11879686285) (lf 11879686285)) (node (lf 990906280989720716) (lf 8043744292016778559552) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800663) (lf 134703329247300) (lf 8523800663) (lf 8523800663))) (node (node (lf 647179) (lf 10469457948) (lf 8191210140623480274976) (lf 647179)) (node (lf 9076653869361651925158) (lf 9371927868729675431980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 8043744303011894837332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 7674512142180183867400) (lf 3547567) (lf 3547567))) (node (node (lf 10404369013426299748362) (lf 17046683706) (lf 8191237171017337569328) (lf 10404369013426299748362)) (node (lf 7121298999747529801888) (lf 1026919678201331764) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1144037465621479638) (lf 1103496267042521096) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3506485) (lf 999873891047030792) (lf 3506485) (lf 3506485))) (node (node (lf 1859747) (lf 7379472334386467536924) (lf 8781587038866296668234) (lf 1859747)) (node (lf 127008023044291) (lf 900825483422728250) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449960523) (lf 137999044902938) (lf 7449960523) (lf 7449960523)) (node (lf 3514795) (lf 7674521155976508391444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 864791188308672523) (lf 8781587010278994346006) (lf 1409359877)) (node (lf 1369121227842879504) (lf 819749694074175532) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502292496) (lf 9150611986836148224064) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161192) (lf 1103492972131467326) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1812127763) (lf 105564659515436) (lf 8191120071929467584550) (lf 1812127763)) (node (lf 34638576115755) (lf 9371765743541136310324) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354475966664) (lf 1008923971389489238) (lf 136354475966664) (lf 136354475966664)) (node (lf 3244303) (lf 7231844327605877866504) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397517) (lf 13422641224) (lf 936856486981271620) (lf 88521223397517)) (node (lf 13624729795) (lf 1144014369366425654) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 138001058463756) (lf 15101206689) (lf 15101206689)) (node (lf 3408193) (lf 5903633720499123699724) (lf 3408193) (lf 3408193))) (node (node (lf 1876101) (lf 7527091322972686172188) (lf 1876101) (lf 1876101)) (node (lf 57729796874249) (lf 954875276826345530) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076833871) (lf 1103503965234642976) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424627) (lf 855785094202769428) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 1026926274868150283) (lf 882790196339834906) (lf 188423)) (node (lf 12148170899) (lf 94565114003500) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 8265123239698251857992) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 134703328591940) (lf 2007229) (lf 2007229))) (node (node (lf 10182836931262867980292) (lf 112162266251316) (lf 855775195645329446) (lf 10182836931262867980292)) (node (lf 69823350956091) (lf 8265006135112823734324) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 1117012562409242714) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 7453250292487068925960) (lf 3293467) (lf 3293467))) (node (node (lf 8117414157133615939732) (lf 14227947604) (lf 8191237178713918963774) (lf 8117414157133615939732)) (node (lf 117111747289283) (lf 8043699250522946633782) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258181) (lf 1130525562193559572) (lf 7047258181) (lf 7047258181)) (node (lf 3162443) (lf 7010483400919983849484) (lf 3162443) (lf 3162443))) (node (node (lf 1515687) (lf 7822284264148849655836) (lf 1515687) (lf 1515687)) (node (lf 58829979607107) (lf 119853881704506) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 137999850209318) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 7674755343157132083220) (lf 3408255) (lf 3408255)))) (node (node (node (lf 42334217805837) (lf 1008926169741606923) (lf 6494019613846566944800) (lf 42334217805837)) (node (lf 34638307680279) (lf 8265060173910305767468) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761367) (lf 8412679180088710447180) (lf 1761367) (lf 1761367)) (node (lf 2105593) (lf 1130534361910591562) (lf 2105593) (lf 2105593))) (node (node (lf 1237015) (lf 125356540198966) (lf 7305766430581369323562) (lf 1237015)) (node (lf 1581121) (lf 8043735278220454035508) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 1103469878763061256) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 8191210127429340741640) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732817) (lf 126458870415456) (lf 7674755369545411149892) (lf 35736342732817)) (node (lf 8412670170696942895236) (lf 8265123229802647207990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 1130525562327777302) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424599) (lf 891813890684928012) (lf 3424599) (lf 3424599))) (node (node (lf 90068884478223274941366282) (lf 8486457122796149047324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996941) (lf 8265042170506912530496) (lf 5167996941) (lf 5167996941)) (node (lf 2056403) (lf 1130507971886301232) (lf 2056403) (lf 2056403)) (node (lf 15301640203) (lf 6494019608349008805910) (lf 15301640203) (lf 15301640203))))) (node (node (node (node (lf 548883) (lf 981879282806915079) (lf 7453367393773962166294) (lf 548883)) (node (lf 3288719399) (lf 810742494819418156) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 9371909865326282195008) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 134703731900490) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 116558702215196) (lf 882793494874718240) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 9150611975841031946284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255881) (lf 9371927890719907987540) (lf 15101255881) (lf 15101255881)) (node (lf 3227913) (lf 7305586267904576503816) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 119859653066816) (lf 891809490222497840) (lf 14698111123)) (node (lf 9445602264933327044768) (lf 9372062981116543303732) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 193520556818464) (lf 134699302060040) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424567) (lf 6124985642184786214924) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 6715425576528734748700) (lf 12013887651) (lf 12013887651)) (node (lf 126458200129735) (lf 981890277923356730) (lf 126458200129735) (lf 126458200129735)) (node (lf 7181262891) (lf 1103478676466827296) (lf 7181262891) (lf 7181262891)) (node (lf 3228009) (lf 7231817312605183361044) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630683653) (lf 116553870163979) (lf 7231844337501482516506) (lf 4630683653)) (node (lf 12953460909) (lf 7822239236948668891180) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 1144019866924957760) (lf 15101206729) (lf 15101206729)) (node (lf 16712130745) (lf 1103503967247908926) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013707411) (lf 117659287601196) (lf 7453277330577507614758) (lf 12013707411)) (node (lf 1414164371814563866) (lf 954862082686664756) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 9371972927815693402198) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 8191075019440519381000) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186389) (lf 117661435084876) (lf 999907981276201030) (lf 103914386186389)) (node (lf 15235375299) (lf 7896071254737473241142) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 1130514566540247052) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7305586270103599759372) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 819740901202378780) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 112157300195386) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 1130534359092019232) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 999900282278887444) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188959098322862084) (lf 954875276826345483) (lf 8781541976481743814682) (lf 1188959098322862084)) (node (lf 1482805) (lf 7822284272944942678060) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 8412724213885960978504) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 1103496271203270726) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670547) (lf 123157382692916) (lf 7674737338654227218470) (lf 117108525670547)) (node (lf 34638576148527) (lf 9371810779537410097204) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 9371972933313251541088) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 7453277314084833198088) (lf 3440925) (lf 3440925))) (node (node (lf 1319067) (lf 123159664394326) (lf 8191246185913173721150) (lf 1319067)) (node (lf 125907840344261) (lf 9150503894947532996662) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1130491477466808342) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 720652913172807692) (lf 3342667) (lf 3342667))) (node (node (lf 12416508041) (lf 9150449837458353291292) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 123152416636986) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 1130507971483648042) (lf 679987) (lf 679987)) (node (lf 10469212171) (lf 999880488116797460) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 95118293049477) (lf 1026943867054456843) (lf 7010555469509138186272) (lf 95118293049477)) (node (lf 65424633159703) (lf 9150503889449974857772) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 8412724216084984234060) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105537) (lf 134705073422430) (lf 2105537) (lf 2105537))) (node (node (lf 1252047979033059334) (lf 139650191573046) (lf 7453376411968333201450) (lf 1252047979033059334)) (node (lf 175926223028256) (lf 9150539922645040398388) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913288357932668993614) (lf 1103478674856214536) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3244331) (lf 7674728314962298044424) (lf 3244331) (lf 3244331))) (node (node (lf 1297089471455658000) (lf 126459138850916) (lf 999906876395864132) (lf 1297089471455658000)) (node (lf 47833655337027) (lf 9371927874227233570870) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108016365720846502) (lf 1130491477735243802) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 7305766414088694906892) (lf 3440987) (lf 3440987))) (node (node (lf 11544125602) (lf 8265105201110486532124) (lf 11544125602) (lf 11544125602)) (node (lf 5167947789) (lf 8265060184905422045248) (lf 5167947789) (lf 5167947789)) (node (lf 1728691) (lf 1130512369932877872) (lf 1728691) (lf 1728691)) (node (lf 16643981323) (lf 7674611229068567592982) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 1335429) (lf 98959939239947) (lf 8191246163922941165590) (lf 1335429)) (node (lf 4228243499) (lf 7822230229749414133804) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 9150566950839874437184) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 138003608961118) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473609) (lf 125354795368476) (lf 8781541979780278698016) (lf 3288473609)) (node (lf 12953526455) (lf 1144008871808679980) (lf 12953526455) (lf 12953526455)) (node (lf 16711950549) (lf 1026937270387376212) (lf 16711950549) (lf 16711950549)) (node (lf 3178765) (lf 7231817306008113594376) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 12885770304) (lf 882809992917844030) (lf 18143888236557)) (node (lf 5033730115) (lf 954863182198292534) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 1130484879725854732) (lf 15101321437) (lf 15101321437)) (node (lf 3440955) (lf 7010429357724455305228) (lf 3440955) (lf 3440955))) (node (node (lf 1876131) (lf 7527082315773431414812) (lf 1876131) (lf 1876131)) (node (lf 57729259987013) (lf 105560230330426) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 1103489671583268896) (lf 876645) (lf 876645)) (node (lf 3441003) (lf 7231844334202947633172) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221568645) (lf 7114014727) (lf 828753601236353050) (lf 13221568645)) (node (lf 1466419) (lf 819749697295401004) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 918844282260521032) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 1130534361105285182) (lf 2056411) (lf 2056411))) (node (node (lf 14161207443) (lf 126455380754476) (lf 882806693175001126) (lf 14161207443)) (node (lf 12953559197) (lf 98963160514612) (lf 12953559197) (lf 12953559197)) (node (lf 12765570287405265141786) (lf 8486511200076538052698) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 6494001586253917896712) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638229) (lf 13691076684) (lf 111063023288394) (lf 103914654638229)) (node (lf 55530505183301) (lf 8486367065097252634678) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024035) (lf 1130534357749841932) (lf 6913024035) (lf 6913024035)) (node (lf 3342661) (lf 8781325796003048243212) (lf 3342661) (lf 3342661))) (node (node (lf 10847144912192639614982) (lf 900805692213379100) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399365) (lf 1008922871206674490) (lf 14027399365) (lf 14027399365)) (node (lf 16040730801) (lf 138001058676774) (lf 16040730801) (lf 16040730801)) (node (lf 3473785) (lf 7305793440084505690132) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1188989885118226438) (lf 963886874261880843) (lf 828753601639006240) (lf 1188989885118226438)) (node (lf 101716973740181) (lf 864785693569187884) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922681532436) (lf 9150611991234194735176) (lf 186922681532436) (lf 186922681532436)) (node (lf 140203773386943) (lf 134703462809670) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117110136348821) (lf 136351522422836) (lf 999890383721447462) (lf 117110136348821)) (node (lf 11732696719620923932718) (lf 9371846808334429126708) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 14832738461) (lf 1117018059967381604) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 882806691161735176) (lf 3178785) (lf 3178785))) (node (node (lf 1269911) (lf 139652339056726) (lf 8191291221909447508030) (lf 1269911)) (node (lf 125907571875973) (lf 8486457137089800208438) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808365607) (lf 134702523662358) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 7305676342096147333132) (lf 3342673) (lf 3342673))) (node (node (lf 12416589961) (lf 8486403079600620503068) (lf 12416589961) (lf 12416589961)) (node (lf 14631403723) (lf 1144039658134208570) (lf 14631403723) (lf 14631403723)) (node (lf 2007267) (lf 1130514568553513002) (lf 2007267) (lf 2007267)) (node (lf 475147) (lf 6493974572352735019030) (lf 475147) (lf 475147)))) (node (node (node (lf 94568470126724) (lf 125351439925259) (lf 8781442900588476366880) (lf 94568470126724)) (node (lf 101717107957911) (lf 954857686116761644) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038163) (lf 8486529206778466173004) (lf 14967038163) (lf 14967038163)) (node (lf 3195139) (lf 5460866824533992112136) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 14227767354) (lf 909820590197129258) (lf 118209782145171)) (node (lf 106115691389105) (lf 8412697181293080428596) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321435) (lf 1103486371437723656) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 7674737322161552801800) (lf 3211569) (lf 3211569))) (node (node (lf 15101075617) (lf 15435907174) (lf 8781560015069509140550) (lf 15101075617)) (node (lf 56630687948871) (lf 8486529194683838267446) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 138001058578458) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244383) (lf 8191246158425383026700) (lf 3244383) (lf 3244383))) (node (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 9150503900445091135552) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 1130517867491098672) (lf 2007253) (lf 2007253)) (node (lf 864776894657298443) (lf 7305703369191469744150) (lf 864776894657298443) (lf 864776894657298443)))))) (node (node (node (node (node (lf 286725) (lf 1008892084880637963) (lf 8781442895090918227990) (lf 286725)) (node (lf 97318390292621) (lf 8486529180390187106332) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 954868681233039424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 1130534360165761072) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 94568469331996) (lf 936849888300892192) (lf 385041)) (node (lf 100617327796375) (lf 8412697176895033917484) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650887) (lf 1117004865827848268) (lf 16577650887) (lf 16577650887)) (node (lf 3350935) (lf 5903624711100845686792) (lf 3350935) (lf 3350935))) (node (node (lf 10404224881745549475850) (lf 15435874362) (lf 7453340386469849055280) (lf 10404224881745549475850)) (node (lf 106115557171361) (lf 9150593965840568942644) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070935) (lf 1130512367248523272) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 909801898499457032) (lf 3391797) (lf 3391797))) (node (node (lf 1368227) (lf 139654620758136) (lf 8781650087062056714310) (lf 1368227)) (node (lf 118210990497987) (lf 1116992771199942710) (lf 118210990497987) (lf 118210990497987)) (node (lf 1621353597059760200) (lf 1130514567479771162) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408225) (lf 6272568606372032331796) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106663500726404) (lf 1116991671687872523) (lf 909809595080851478) (lf 106663500726404)) (node (lf 1450033) (lf 8486313016404165951532) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 9371954901322555981888) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 1130511271360757822) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 98967589650476) (lf 828755801064947750) (lf 1204243)) (node (lf 16711622837) (lf 8264961099116549947444) (lf 16711622837) (lf 16711622837)) (node (lf 136354475983060) (lf 981902373625217110) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326221) (lf 6272613635771236352008) (lf 3326221) (lf 3326221))) (node (node (lf 1279038238836817932) (lf 119860189937736) (lf 104465953521726) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1035927976698921014) (lf 13624713411) (lf 13624713411)) (node (lf 15101304993) (lf 1130494775330652172) (lf 15101304993) (lf 15101304993)) (node (lf 3277119) (lf 8191020978444014092300) (lf 3277119) (lf 3277119))) (node (node (lf 1876141) (lf 9371756723147742019612) (lf 1876141) (lf 1876141)) (node (lf 57729796874309) (lf 109958276907066) (lf 57729796874309) (lf 57729796874309)) (node (lf 630829) (lf 1130514567882424352) (lf 630829) (lf 630829)) (node (lf 3482023) (lf 7674611227969055965204) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 963875879145439243) (lf 936849887898239002) (lf 13221666949)) (node (lf 3959840787) (lf 963864884029112364) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 9150539933640156676168) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 1103496271069052996) (lf 2105565) (lf 2105565))) (node (node (lf 29139004465171) (lf 12080070708) (lf 101166210678822) (lf 29139004465171)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 9150612001129799385178) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 8191102041038283653128) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 123159530176596) (lf 122058139566174) (lf 121506572181645)) (node (lf 112713432342723) (lf 8265042165009354391606) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007331) (lf 1130496974890811412) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 7305604284502109274124) (lf 3293511) (lf 3293511))) (node (node (lf 15503646887) (lf 1116978477548388380) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1008926169741606970) (lf 1663051) (lf 1663051)) (node (lf 140753461969072) (lf 1130514568285077542) (lf 140753461969072) (lf 140753461969072)) (node (lf 3416479) (lf 7674737328758622568468) (lf 3416479) (lf 3416479)))) (node (node (node (lf 352267) (lf 1008923970718318603) (lf 7674593220167616217120) (lf 352267)) (node (lf 9002857885867424759956) (lf 900814490588217388) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 8486457149184428113996) (lf 14832803989) (lf 14832803989)) (node (lf 2105599) (lf 1130525565817438282) (lf 2105599) (lf 2105599))) (node (node (lf 954862087049461892) (lf 117659958689846) (lf 891813892698193962) (lf 954862087049461892)) (node (lf 17114341567) (lf 9150503893848021368884) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701915) (lf 1130484879457419272) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 7231979435594699227144) (lf 3211559) (lf 3211559))) (node (node (lf 1827007) (lf 136354072559706) (lf 7674737355146901635140) (lf 1827007)) (node (lf 8412670172896167502018) (lf 8412679167994082541622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 1130514567211335702) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 7453277316283856453644) (lf 3490133) (lf 3490133))) (node (node (lf 32438747488291) (lf 8043735265026314502172) (lf 32438747488291) (lf 32438747488291)) (node (lf 44535388921869) (lf 1144050653250650170) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 134702523875376) (lf 2023635) (lf 2023635)) (node (lf 14630469643) (lf 6494001593950499291158) (lf 14630469643) (lf 14630469643))))) (node (node (node (node (lf 286731) (lf 1144000075715018763) (lf 101165136936982) (lf 286731)) (node (lf 12684992653) (lf 9371981903129110954012) (lf 12684992653) (lf 12684992653)) (node (lf 5436465227) (lf 8412679173491640680512) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 138001864130628) (lf 8523800631) (lf 8523800631))) (node (node (lf 647215) (lf 105563585773596) (lf 855771897110446112) (lf 647215)) (node (lf 9076653869361651925142) (lf 1008900881645305900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255893) (lf 8265123246295321624660) (lf 15101255893) (lf 15101255893)) (node (lf 3383707) (lf 666607518621007880) (lf 3383707) (lf 3383707))) (node (node (lf 10537361555) (lf 109964048269376) (lf 7453376415266868084784) (lf 10537361555)) (node (lf 9445602264933595545776) (lf 9150611980239078457396) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 1130517864806744072) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 5534689831825006821388) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 8043555121041219354652) (lf 999910174930747466) (lf 11476983971)) (node (lf 117661167575234) (lf 918839882200645690) (lf 117661167575234) (lf 117661167575234)) (node (lf 7449960491) (lf 1130534358689366042) (lf 7449960491) (lf 7449960491)) (node (lf 3539297) (lf 675621314945531924) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630585349) (lf 1026920777309929483) (lf 6125039693076896153626) (lf 4630585349)) (node (lf 11215908654132681342992) (lf 7084369473998944649260) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502259728) (lf 9371972915721065496640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161192) (lf 1130514569895690302) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5570224147) (lf 109962706092076) (lf 828759099599880230) (lf 5570224147)) (node (lf 34638576050203) (lf 864790088797077556) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 9371954913417183887446) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7305631303900850290696) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638235) (lf 136352864600136) (lf 107764488405060) (lf 103914654638235)) (node (lf 14161600707) (lf 7379562420672666271798) (lf 14161600707) (lf 14161600707)) (node (lf 17248821409) (lf 1130507969470382092) (lf 17248821409) (lf 17248821409)) (node (lf 3440961) (lf 6124994649384040972300) (lf 3440961) (lf 3440961))) (node (node (lf 15369412781) (lf 8264961085922410414108) (lf 15369412781) (lf 15369412781)) (node (lf 12101532530700077023300) (lf 981896874993221690) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69826438324303) (lf 1130525562998865952) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473779) (lf 882806691967041556) (lf 3473779) (lf 3473779)))) (node (node (node (lf 319495) (lf 105560230330379) (lf 7453376403172240179226) (lf 319495)) (node (lf 12282388643) (lf 1144008871808286764) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 981894677043822664) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 1130534361507938372) (lf 1810621) (lf 1810621))) (node (node (lf 10182981046450943836164) (lf 116560312827956) (lf 8781505954281794551846) (lf 10182981046450943836164)) (node (lf 35738356211759) (lf 8412580087702768582708) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853197) (lf 1144034160576118874) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 765686710423339016) (lf 3326235) (lf 3326235))) (node (node (lf 8117414157133615939724) (lf 136353669906516) (lf 882809987549134910) (lf 8117414157133615939724)) (node (lf 125907840311491) (lf 8265060179407863906358) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 1130534358286712852) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195211) (lf 7231844329804901122060) (lf 3195211) (lf 3195211))) (node (node (lf 1368201) (lf 8043645193033766928412) (lf 1368201) (lf 1368201)) (node (lf 99739700883462732043010058) (lf 1117012562409111610) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 1130534359494672422) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 8191291198819703324692) (lf 3441023) (lf 3441023)))) (node (node (node (lf 80999653353768227677749252) (lf 1026940568519524363) (lf 7010528447911373914144) (lf 80999653353768227677749252)) (node (lf 30239992635415) (lf 8412634126500250615852) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470535) (lf 8412697194487219961932) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018081) (lf 1130525566220091472) (lf 17249018081) (lf 17249018081))) (node (node (lf 47832446984211) (lf 126456051843126) (lf 8191210146121038413866) (lf 47832446984211)) (node (lf 35738356162593) (lf 8265096207105371308084) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 1130491476527284232) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326247) (lf 855758702970912776) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 15033253984) (lf 909834883848290372) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 8486484158687564480566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 137998776467478) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 909828289194442764) (lf 3490135) (lf 3490135))) (node (node (lf 90068884532267570048622602) (lf 954848890023739420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436448837) (lf 8412616123096857378880) (lf 5436448837) (lf 5436448837)) (node (lf 2056371) (lf 1103489672657010736) (lf 2056371) (lf 2056371)) (node (lf 15435874315) (lf 7231889371298733047830) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 548899) (lf 1116987273641295883) (lf 7674728322658879438870) (lf 548899)) (node (lf 4228259887) (lf 7084360466799689891884) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 8265123235300205346880) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 138002266783818) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 117658213859356) (lf 7453376406470775062560) (lf 3288473613)) (node (lf 106115288719541) (lf 9371972904725949218860) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711950551) (lf 8412724220483030745172) (lf 16711950551) (lf 16711950551)) (node (lf 3260681) (lf 675614717875765256) (lf 3260681) (lf 3260681))) (node (node (lf 119857237680274) (lf 123158187999296) (lf 8781541988576371720240) (lf 119857237680274)) (node (lf 9445602263833815416992) (lf 864791188308705334) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457250336) (lf 137997836943368) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522871) (lf 6272559594774731063308) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 810733698726395932) (lf 15235113123) (lf 15235113123)) (node (lf 126458200121538) (lf 1008911876090232890) (lf 126458200121538) (lf 126458200121538)) (node (lf 61030076801067) (lf 1130500274231050272) (lf 61030076801067) (lf 61030076801067)) (node (lf 3309929) (lf 7305604288900155785236) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9463472261) (lf 117653516009483) (lf 7305631313796454940698) (lf 9463472261)) (node (lf 1450157) (lf 8043600165833586163756) (lf 1450157) (lf 1450157)) (node (lf 123159329734856) (lf 9372062987713613070400) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249018041) (lf 1130525565012131902) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161191059) (lf 119858310889516) (lf 8191147093527231856678) (lf 14161191059)) (node (lf 1414162721943142426) (lf 981883680853540916) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 1035945569153761366) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 720650714149552136) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 123158993305676) (lf 108864000032838) (lf 103914386186381)) (node (lf 8338874188302428700867) (lf 8043645207327418089526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 1130517865075179532) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 7453160222693544607756) (lf 3178821) (lf 3178821))) (node (node (lf 56628540203047) (lf 9150404801462079504412) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 1117004865827602490) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 1130496976098770982) (lf 17114718439) (lf 17114718439)) (node (lf 3408249) (lf 101165002719252) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205138888510980100) (lf 981896874993221643) (lf 936833391868379162) (lf 9740205138888510980100)) (node (lf 20669964338) (lf 7896071249239915102252) (lf 20669964338) (lf 20669964338)) (node (lf 186922681647172) (lf 8486511190180933402696) (lf 186922681647172) (lf 186922681647172)) (node (lf 1720444884563640414) (lf 1130517868967493702) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117110136283283) (lf 125356405981236) (lf 8191246172719034187814) (lf 117110136283283)) (node (lf 69823216705591) (lf 8412616116499787612212) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 9371981940512506298464) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 8191147077034557440008) (lf 3473693) (lf 3473693))) (node (node (lf 1319063) (lf 125358687682646) (lf 891817186803892286) (lf 1319063)) (node (lf 112713432342661) (lf 9371864823832450269238) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616135) (lf 1130494776001740822) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 828753600296828940) (lf 3178833) (lf 3178833))) (node (node (lf 1515697) (lf 9371810766343270563868) (lf 1515697) (lf 1515697)) (node (lf 120410282221763) (lf 1144037459110920250) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666396739890462770) (lf 1130511270018580522) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 11543085067) (lf 5903651740395191353366) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 112710479093893) (lf 123152416636939) (lf 7305703374689027883040) (lf 112710479093893)) (node (lf 11437512784544503578662) (lf 9371864818334892130348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104422856248672326) (lf 8486511192379956658252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248821441) (lf 138003608305758) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256777044238822162438) (lf 12885426234) (lf 7674737340853250474026) (lf 10256777044238822162438)) (node (lf 175926222913568) (lf 9371900851529957670964) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913288357382577635406) (lf 1130500272620437512) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3260715) (lf 8191237149027105013768) (lf 3260715) (lf 3260715))) (node (node (lf 1297089473536073744) (lf 15301689444) (lf 7674755370644922777670) (lf 1297089473536073744)) (node (lf 47834058006599) (lf 8412724203990356328502) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071983720075411622) (lf 1130494776270176282) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 7453340366678639755276) (lf 3490139) (lf 3490139))) (node (node (lf 1409195) (lf 8265123215508996046876) (lf 1409195) (lf 1409195)) (node (lf 114912724082885) (lf 8412634137495366893632) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056518695862450) (lf 1103492971191943216) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 17046683659) (lf 765694407004733462) (lf 17046683659) (lf 17046683659))))) (node (node (node (node (lf 1597573) (lf 864790088797028363) (lf 891795196571336726) (lf 1597573)) (node (lf 7449468971) (lf 7896017206044386557996) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 9371927879724791709760) (lf 7449731143) (lf 7449731143)) (node (lf 17114783959) (lf 16443179112) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957257) (lf 126454307012636) (lf 7674755349754201849888) (lf 5435957257)) (node (lf 136902151184567) (lf 819754092120686644) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711852233) (lf 9150611997831264501844) (lf 16711852233) (lf 16711852233)) (node (lf 3195149) (lf 7305604282303086018568) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 136352327729216) (lf 891817192172601406) (lf 15944730714125)) (node (lf 5033746499) (lf 963870381587251254) (lf 5033746499) (lf 5033746499)) (node (lf 15101321425) (lf 1103464381473275916) (lf 15101321425) (lf 15101321425)) (node (lf 3473723) (lf 7231790286609372577804) (lf 3473723) (lf 3473723))) (node (node (lf 15369347235) (lf 7822230220953321111580) (lf 15369347235) (lf 15369347235)) (node (lf 40136939708425) (lf 1116998268757737530) (lf 40136939708425) (lf 40136939708425)) (node (lf 876621) (lf 1130511269347491872) (lf 876621) (lf 876621)) (node (lf 3457387) (lf 7305631310497920057364) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000375941) (lf 7114014731) (lf 7674593216869081333786) (lf 10000375941)) (node (lf 3691421747) (lf 9371765739143089799212) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 9150503904843137646664) (lf 6107619411) (lf 6107619411)) (node (lf 2105595) (lf 1103490773510832196) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 11543593004) (lf 891813892429758502) (lf 12013756563)) (node (lf 12685058221) (lf 1116991671687921716) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1008926170412744794) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 828753600028393480) (lf 3277079) (lf 3277079))) (node (node (lf 121506840682645) (lf 136353133035596) (lf 1071967774337515594) (lf 121506840682645)) (node (lf 55531042054213) (lf 864791191127326774) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1130485979774369812) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 6272586616372495335436) (lf 3162439) (lf 3162439))) (node (node (lf 10847144912193109417990) (lf 918820090991296540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 1144030862041055290) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248690353) (lf 1103486373450989606) (lf 17248690353) (lf 17248690353)) (node (lf 3506553) (lf 7453367392674450538516) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13490004101) (lf 1026937269984591883) (lf 7010510433512864399392) (lf 13490004101)) (node (lf 12685058227) (lf 9371810775139363586092) (lf 12685058227) (lf 12685058227)) (node (lf 14295916741) (lf 1117002666804592712) (lf 14295916741) (lf 14295916741)) (node (lf 9445881521099734106334) (lf 138001997692998) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117110136283269) (lf 139650057355316) (lf 7010555475006696325162) (lf 117110136283269)) (node (lf 11732696719620923899950) (lf 7822338320538517733428) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 8265136760400524181660) (lf 1144039658134257764) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211553) (lf 891813890416492552) (lf 3211553) (lf 3211553))) (node (node (lf 1564827) (lf 123159932829786) (lf 936853183077679166) (lf 1564827)) (node (lf 125908377247941) (lf 954863183674900534) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 138001058545686) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 7453250294686092181516) (lf 3375445) (lf 3375445))) (node (node (lf 101166882275464) (lf 7822338307344378200092) (lf 101166882275464) (lf 101166882275464)) (node (lf 119860459299010) (lf 126450951569466) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007251) (lf 1130517867088445482) (lf 2007251) (lf 2007251)) (node (lf 12885426187) (lf 7231844335302459260950) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 112160656171140) (lf 1117018059967332363) (lf 855785095008075808) (lf 112160656171140)) (node (lf 105015777091751) (lf 8265105209906579554348) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134471) (lf 1026932872340865100) (lf 14430134471) (lf 14430134471)) (node (lf 3219847) (lf 5682227753418909384712) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 14362001466) (lf 891813893100847152) (lf 14429905047)) (node (lf 106115691389089) (lf 9150566944242804670516) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862871) (lf 1130507969201946632) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244337) (lf 8191246156226359771144) (lf 3244337) (lf 3244337))) (node (node (lf 123708011454621) (lf 136354877866086) (lf 8191291226307494019142) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 1026920777712959542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1130507970409906202) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 8781541968785162420236) (lf 3277151) (lf 3277151))) (node (node (lf 26941055131661) (lf 9371927859933582409756) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 9371864829330008408128) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007221) (lf 1103503966308384816) (lf 2007221) (lf 2007221)) (node (lf 954848888546885643) (lf 7453277321781414592534) (lf 954848888546885643) (lf 954848888546885643)))))))
set_option maxRecDepth 524288 in
private def p36631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b229a0d30926754cfe20e92c8a677013499e821325924ce472d8d13267639da99ec04d19e6378c6ed933b874a017299cc41d0832341c9988e52a66f18f42f585e31aae36dc6c88dcb0af2013410980a123ca4b2420c8dc6a633107420c9318a66b028469252eda6724cd40ac81b503ee17ac2f1863b266e025c05280a10b7234946d592ed0af14ce699a815903ee4c2499bc215036a013c2f585e30c76059c2dc815f0af24abc1b9933725924cb420c8de0a66f0854027863b0b7215548f192d0a66b089c952531184824c42999c1ed01224a4c3795331a6164cbe0158054a65b18f46ee91e51bb54cae31e83dd26160f8c994c02b00e14c9e3d986e8a64b1b84991c7b30d294c8608d8172a63f18f468591e51a0d4c7602793008f4301943d0531b8c7a106c20f93199b8e47946e25317809a024495b80f6a62b02b43d0531381221aa433dc67b0df608c2988c257242e0aca987c7cb0e314c362ac855f1cbd1e860af8d768d031ba434087a10b694c2e31e91e507ba34cc1fd8e56a613028404e8ceea60f491431752bda57a1a7a982c6f3257b4af4116530380720182980c02d00a94bfe1209247a48e18ba97ec0a125914bee6e3855f1ca54be63e2869ea5ef18f46bb8d870abe47946c252f58d520242979c04100f94bc6033804f030a4b440f686e78dce4bbe3e286f2a5db00dc975c3b900c14ad695a86e8a5d305fc18b52e7809e4b42972c11d012201c4971c6a90f861a72970c03700f94b7e03086430c8200dc01c81508d0f1d2404886870d651a1637286ed0cf61a1434887470de14b763568090a5b7024435486ad0cf61a0434887430de31bc402c52d98f661d0a96bd2b104594b560dd92d3830607ea968c185037549ee31e927aa59f0c7c23a8384a59b157c1c052cb8c7a106c20f8df923ca37d2964c0910d5219ec37d822c8017019c0ff809700154b1e8f28e5aa58b1af407852c3815a057c6bc52c19b0a47946c352bf80aa001407852bd8f8a1bf295dd2b701214ace9598090a5731ecc35e52b78d7a4ad63d986aca5671abc8ec80f0a5631a1438146f180120e02005c2190c7a08ac93786fb00160134028867b1ab2359437891e503da16646b352af80ca019c6bc52ad827649aa955c7c30d714a36026928ca5530154936c09124da1a42953c7a30d954a9631f85c2831f063c0fd52a384fe0baa942d2850dc949ce937926924e54a863e186e4a53f1f14363529d8c864a6e1089299831207ea94bc7c30e7d4a56208805101221aa4356867b0d021d5c3a1842909c60dfa949c7c50d554a4636e81748cff02b4026867ea51f19ec3488054a51b02b4048867f8d521aac356867b0cfe1a0436e86c70d7a05d408484e301e54a2e35f87a30dd54a260788055250f1ae4942c7c30d214a0e36f92818f8a1ad293fc03723a549f611d8316a4f70fec1ee52798d0a1bb293bd1e509191e6e3e3879aa4eb1bb404886850d6149ce0ad8e78a4e306140dc526f8456024437d926d8f861aa26a7c119023604746a78d3d24d700fc03e52698c7a107420c92679cc247947365265a34618b2931c5eb0bc6071c2ba51a78c06469a930c63b0b71497e2dc85c28e2f199c2db86608d1b1a3438b525d84b2485e90b8718832706440c985f6a4b718542fc82a923e1496622c92578ece18c4345c68b0f7d49569209226a4a7180c9249241a4821f22911c23b0ee319d42e4468fa4461a3c38c877124a30acc2ea84b6a49f18142c1862ca49b0414091524b8ece0904345870d04b14926301865aa413482438c524784b249163db87078f8e1c1a921c7b70c6148ee2ff923a8d131ee4344872f05e5490634787b50c6148fe33d8757085548f6308837b08ed48ee1248266a473031412c52378bf219b431c52358baa0962919c6030c6148c68eb8026a45f05bc28a472b8d1e1caa916c51508761e24915c76308b148a621e84b6a44f183c32d52258d1e488e39582f48e231f2c38852218a26487e3b087c70f0d48760b782f4a43710fc25b47098e120bd4344872ea4331f2490bc7cb0e09485611f8258a427133c32847ad8f5a175a3b1c7bb0ec5484631d86150cc1483e3bb878d0e4148363af920b8f961dc2904c7cb0f69481e344871504f148162eb87750f761eb2901c4770ebe1dae3e5876aa4031b548ffc7bb0e1147f601080230a9147ee0cb81f4a35f17ac2ee91aea3f30af432851f78c5a47d628991f38f721eec3c445538bf6154a8f8c6650c7147be30782d104ed47b621d8456a3d7006c0118368a3d3062410481f284c3098405a80e0a3cf0cb41ec51e5865a0f82000c007000208540dd91e3845a1b943e186faa3c318ec33591df857619428eec3910c460e3a8edc74523b31e8c35f51d7831606342fb51d584c603828e9c3c300c1474605b8452a39f135420451cd881e10b28e5c3c100c11dee3e1877aa39302c407151c789aa10328e2c63b17c9470e3e18756a383342c2598d12a3730c9c8dc51bf876246f61928390a3770ee41c843bf877e01828dcc3f707b146de1dc838ea36b06c40d08026a36713741618650a36317b42ef91af857a46b626e8650a357063c0f951a989aa19428d3c62f234b19648d1c7b523431f2c3e4519f8c0e18c28cec6090c61466e2228447004d466631885cf04ad465e12182c9056146562719193887e12d21d7c37b075d) (ReplayFast.packedGroup 6 0x4c060ae81611ada4e8c0af8d61044205546aa809b00964e9c04886a90f861a449a793011a7d4e9e03380631ab24e969c98d20a74718f420c841d1ace47946b2408b82aa057c025863d04e24d446cd809b00aa1a4434987c30f8a1aa435c869f273e022c10a821b1bda37540fb939303f607f4697802100de4e8608c8116a73f057c0aa8d9b0136058471b804b0c7a4e7c6a480a901e611d471591e51c5e01a420c8090a73f057c0aa8d9b0136058471b804b0c7a4d3c0598d2f022e018c08c80910832104c20e932b1c5d4e766f682711ab54e6e95c86c8a527006404892930cf91be635881eb0f021be29ccd2991ba1080e9cc8d8e831306241015399855e37929cbc3e11bf11cee3d9873aa72b1acc1c187498e521d229c9c20703ed4b8e9718090a68f1aac04851c3812210bc8e186a8819b00b4025809b0236015c9a380cca723026c0aa8d90a71f02ac0548d7702ba355a9c6cdd1055e37b2951c63b25454e2e9b782f69a5b046408e93711a59080e10181f8a7134c940b953878096024c0378057270b4c8c3505383815a03c29c0c43f09c612da9bfc15502a54df616682f2a6f7100473753798f9a1c6e3e3871aa6ef012c04d817301e24ae437046f78f461bda9bac75d0e521a9a9b9c7810d494dc610692f2a6df1ee4397536d91b64d9e4a680cb11411a2e3458766a6cb47cc28a535b8c760bf417552fd8c0618ba912c7cd0ee71f1c3b94719a44a1c623dcc7bb0f714bc63588090a5db35fc0ae8d608ec31f1c3b051e384820962123c63d048e4d9c8f192ed02ba4d6c6f68d61009a05546cd80a102c238dc9788dd503f6063c0128dc107c20854717806908324b22978c0a10c76019c10992fd1c7a16e42aa92c925e210746e0856f1c554bf6210821300ce4bf29afc1fb1ba94d6e0ae86430c7e4d7c9b2935b26d54d962f785e326994d7e2f785e3269a4716176936526be47129b4c63b149a2a741668a5ca5db478c6bf93670c8618fc9b68d7725da0c3c189829d26d14db60e68d7ca6d74d945ce53698c7a18ec0ab815b02fa35446c5827117122dc42738b78a6c3013c93881b925a635e2976d1e326d24bb49b053699aee35fc2f785e31aa20a54138936516514bb66bb804f26ce35ec8f18d7f042e091c31e85ef0bc618ec17780a1173a213c60d8c3526ca49bc14a84ef02ca362a8f1d367048e18ec952815f1af64bb46bb804f042a4da4175926104d205642aa8d75037e02848f15369a6ce091c0af8d7b25da4a941768d77042a013c31e815902ce35d49a08d8b014247946c38069083249ba976c1cd25d94d9e1238237117d4d9631d936505920b5c61a53658c762e241668b3ea6c70bcc395c72b0e314d7e1688b28a6b7055418942ada48a095a123c909055a057c1238d7c99c71834274865a848f338c12387190f961c1447882990d6b4c7446d42ad855a1ad46f681d7055a382a35acce3055a35fc0ae8d6103fa07dc6ea81e1048e1c643e5870503fe34bc9a78d4901521ad498ec24104ad338e15682470e321f2c382824319c6057c98e8dc126ab0734705531d82be382c0fe825703b6075c67f8ded263a34bc0ff8dd526a706240fc531d813a4d440ae8d61269e3524054931d268e4d4a671c24304d20ab412387190f961c1431d8d7f05d635f41518aab84ae236a156c63b055a090c16b82c9186a0b1c67142ad855a091c38c87cb0e0a07f49ad9355059a2aac0fb8dd2a6ab0ab4163935502ba4d7a555caab053a0a6412b8ad095572cfc12b8aaaa6b70ab416385ef0bc64d6a123c5ef0bc6091c16382ad056e090c9adc24126be05749aa82cd26b607345558295167d4d7e0fe81f71af10ab60f082ad26be4d8c1668d7d03b607340eb8ceb1aee35ec025809d24e219ee33d86e4a6c70b1c31d8b8926aa35f431d81d7053a35ec61a82ef26c3055c6ba535f855a0b1c321863b0c7e0b5c1648c351afa07340eb8d77062609c40ab8d50855b0b1c321863b0c7e0ab416b82c9186a05549aec23b0625338e321863f26b218ec15482a319c62c4c12b8b878e1e1cd43e0919c855b057415682c70bde178c9aa82cd26b6073414a8b3f15560aa45c382570c064d5a9adc15d0c8617bc2f1863f051e2cfc9acc23b061d4d5e38787350f8218c29aac5ef0bc618ec5c4934d851e073414a424785660ad412382430482078435ac6b5269a057c67581db1af94d366bf8cff02ba358402680f10d7e1e8c3759271039e370235ad34d1afe1ad40aa8d9a8d6b026c9a8804b03fa015434886930f861f1437286b524e237049a98d2f03fe072c6f653538c7a4d3c6a480cd0232045c00d807ca69f18f49a753518c7a00ac0168d2f1a924d3e0598133022d4d36025806702be058c0b381591aa2362c6ba809b01e21ae435f87c30f461a443578091083a106420993311b0d2aae14e82a315554d2e12182d705654d2620080808f931f2c3e49248a68f1ad43e28692a68b35e42cc8d86a383470467542338466089c321863b0c7e4d1499b82eaa68b08cc97685ef0bc64d0e0b18290a68317ac2f1863b0af216e299cc213042a36da976c227254a190c31f92ed266f056418b52ed8c760bac0e39260846707dc113863b0c7e4bb4952815902c6057c0b385b9255e1724211933703aa071c2b7930905d60bb411986ff0f661a549a08d5919d235b4109804b2672)) (q (ReplayFast.packedGroup 6 0x178c2598dcb02ce0a546e091c505960f2c048408b8c7a17bc2f1815d02be05840aa808b274e023407a8295272237046e58d9126764e7c6db81f703f607f40108025022e0f8408c8dc700d20b6417793b51b724ec49c987a31a4e1a8c03742d9a6764e440b993770dc64e3c3d18d450d464d3c0378d2681eb4e9c0aa816102be0574321863d0c7618fc0c7930103c603d420c842108261074934932d0b7215bc72f8da31c56395c72985bd07ba4c2c93d83f7062608446fa84311c820bbc0ff83ab14a1078e320863d0bc618fc2f6806700c601a46c98d291bba4cb48f2927b08ea12342988ddf0a22219a07ad301031e02349d3815502c2057c0ae804b01ea37546c9809b05b2024435681e30f66001496242d9831e364c32085e30c7618fc2f68225042e37946e885b90b7a15bc2988ddf091a376c2888475195e0b645e141e382aa063c6c9809b0d3d03d60f1808d274e057c02580f5000a4d44078821d257503d60f1808d274e012c31e80f5022e029c94441e382aa014c04d93090126078c6cb40f582aa014c07a93c102be03d40f48e1380964aa20f4c21d042637b207ad301274e040c123815502c2057c0ae804b0c82178c31d863f0bda03d40f1869f0122087410f81e91b3638f42dc85bd0ade14c4719848d1c56144423a8bc28d3f012c94741e38206091c0aa809b013e36ac692927b1c26369a07ac1190206091c025809301ea078c95440f581264c0404693a702be012c03793870d421a7c1cc87b30f8a1af435580f5012211b423a821d043e38ac71e856f07294c060c7808d274e05540b0815f009638dc6d78de10136019c10e93d101221aa435687c30f661b7435e930105de38740e88e00a7a3063c0b08de100ce18f49e78e6723ca0f8472d8023064e104420f81171c9639bc73c8119005e0e7c93d8d390b7a4e1c0ff8e00811b022c0b0808d1b96073470e53cf8c76105c20d8e5b1cf24f1e2b785b8811b022c0aa815f009618f404693911b8236442ed933b273e36dc0fb81fb03fa0084012811707c204646e38069278e1f1434f806f1a4e4e4c6dc82ef279b085c93753c78d561b7c04882cf02e54e7e045933b0bb6057c6e093910096019c10e92a8a67700ac0168d27269e351298cc04b005e0eac02b45db8c7a4c62046c63d0c76063c2ed808d08321084209841d24d24cb42dc856f1ca6397c72b83dd07c24c2c1fb85bd004600ac7208df5022e0eac0ff8119270d384e2cc85bd1b69176e0e6815f274e063c6e98e130e8a1e8c35f87430f661ab439f87c30d221a741348103048e05540b080530c7e061c0e481cb0bb6385c0348599278e15bc2e48423279a366c9cf8ded0136078c99d53cd809608746cc809b01214f2e0c7863f0b8615bc6ed8df51b4638ac10e809d27930bbc11845db82c2057431e85e30bda4794246863f0b92176c2f186390c7a0f7421884330955384e134804b0c7a4f240c381cd0392385c2aa91e507c238847098319074a0e029e4c18f0206091c9e48599039a374a9e4c269274e012c9e28555259e4f1c2b781cd1c254f1e0e68e22a78b061c0e453a78116040c123815502c2057c0ae804b1aae35546b08d6d031e026c9d18d5900ce087404886a90d5a1f0c3d986910e864e9c13493c51ace16643788d72a78b012c31e91e507c235940128319064e07246b18555275f0e7c1c053a782ba05846b693a302be35840458d57031e356410e81551aaa026c025806701221abc3d187270d5a1ecc3a186a90f861a443788d730caa0b7c1778d5f03a2356a378c04b0c7616e42b785551aca35bc1d286f09a871444217408b82aa05840af815d0096022c6a18d551ac235b404d822127464ebc9d380910d5a1ecc37493c3a4e206e49698d58a75f05740af8d431ac208840aa8d550136022c2f785e3036a0a5402586430c7e0c4c6ad82ef105a4eaa6a1c15500a6350c9d793c181364c246cb53af81164ebc9dfc221257d4ef693881b9276f4b4c6c952bf80964afc3c086ed0372004c00392889a87022c0b0804b275e08846a193b7257e1e04376927103724eee9698de0a57f012c34c86c1257d350e9d7822101160554025809b012634949a793931a86364c054927127734a2c07853b7a75e0884045804b0c764edc3d186af0dd606e40df800f0aaa02442dc842124d14ede9d7808b02ba057c2f785e3036a0a54081824702aa4edc9d893b9046e4eea95ad2b5037d4eee31d8b2d03ee28fc0f28d92a773022c0ae815f0bde178c0da829502aa058432085eb0c7618fc32a84ed09ce36d42dc85bd1b6615e46d58531075a2d941c58b46a76f4ebc045815d02be17bc2f181b5052a18f49da823b166d4ebe045815d02be17bc2f181b5052a05540b0804b0c7a18ec9a88d9b1c6e026c02a86910d2a1a5c3e187b30f461ae437093b101e203d45ba80a709d24eba9dac63d0c762dd41668b20a767369c8f28da2a7631b8c35f804b0c7a03c407a80a709c64ebe08b811902e94eb604882df0d5e1e8c39353a18312364a980c04b0c7a03c40b980a72741022e045815502be057402586430c7618fc6aa8d61013608849808313273a0bbc9d5883105ae214a9d5c15d02aa35540af8d6105de05846b693a326254ea66b585bd1ae54c060ae93011a4200ac0b08d6d2746057c6b0822102aa355404d804b274e4aa2947d28f0d51) (q (ReplayFast.packedGroup 6 0x47941f08dc5091a009423a81fb1b6e0abc58f82d117891ae631e863b276a0b241688bd081eb02346c8815b1b96176c07681591b8217bc2f18295011635dc032804b0c7a03d46db81fb03ee00940fe83e11b8e12cc33f82391b7202749e6467f8c7a18ec59b8c1f05ae2e5207ac08d1b22056c6e580ed02b237040458d770c7a178c31d85ed055e03d45d08b95096613b46e39277172503d60468d9102b2370410e815b1b96176c0bc80f51b7206f61848dbc81eb022c6bb80650096027493781fd03fe4bcc693408d811a06f407a867f0d7209a49ad8dbc8d7319fc04681bd01ea059c6e585db262a1e840458d770136012c9c193770d721afc08e87c30f46349c36e86af272605dc0488db70a22087c6e485bd1b9d19fe0de8167011a03d46e593150136012c2f585e30c7618fc95285b91b9a17242bc842500ba015498c8399005200ac0168dc31a4e3514200832508d20da2212c6910d2a1f0c3d986b90dc203cc5e1817681eb059c04d804b0cfe03d437086e30f661e8c34a86bd0dd21c0402a804b000a03cc236809b009601741cc84252732380410d92d108ea15541ca8df4884b026c69640f58cfe059c04d804b02ee05cc08c80f50d721f0c34886fb00aa00a4015802f1a5a380428884249a5b085411844259a5637c49c78dfc81eb026c0b9811902ee18fc31d80f504d20bac321816b0cfe0c5c0b3808b0096350403280ad023a34b407986ff0e062f0c3d987811c0234e434a86b1042a010403f805500ba0244017842526f6392a6a0cd8b178603cc05380a91a82352602291d49a5b04640b380ad023604740798bc31c0234e46a68215045607f49354bc38c7a18ec27184e912d119fe07a826902ce4d6c70e808b1afa019404d804b031234b46e981730cfe086c37180910f46104c20c841d0d464cac70b41bd811a022c0de8bc310ce35246bf8ded015a4ddc08c811d26e234ba6a4c1bd1786026c9df4bc3837a05ac076808b02d202340258d771b8202b49c1930126ee1af4693811902361ecc6a2872524d6082c6db821d04db0abc16d41bd82d603b4045816909c2023404d804b037a35dc6e0827304da4c046938bc30232046c6a2926b041636dc157931b1a9223da98dc08b1aee37046db82af043a07f46a28dbd00ca012c321863f1b720c4c1318aaf04b21c3c39a87d30c762e84937931b0cad4ca699186fe97874c04693808b1aee023404d804b02e62f0c37182d5055e1e8c6db870103ee4e4c0fe822b1b714c060458d7700ca023404d804b023a05cc5e186e3055e1e8c6db86a303ee07f4015806e9a934e4c6db82af1786046c6a2823924d52f0e05680651786041a0dec16b0c8618fc1388e0b037a4c040eb8312837b022c1388d7f00ca4ce404d80ed00964ca46a48e3326be00a4015802f1a5e389c03e807f26e207f41fe939d1c5e0854207926e811b026c076808b009618ec176808d04d20bac0de82711afe0194980932926723524719935f005200ac0178d2f1c4e01fc9b883fd273a38bc10a840f24db49b402e535f811635fc05680650136012c31e80570d221f0c33c86b9003203cc18c846d07c238bc18e831f1c4e38ac9a8c3b3071d3526994808b1afe02b4032816b01da05a404d804b0c7a18ec99d80570d221f0c33c86b9003203cc18c846d07c21434717850f1a914cee014802b005e34bc9c78e269a93022c6bf80650136012c02b86910d2a1f0c3d986790dc200640ba831d1a92389a99cc183030a4d7a994c16b01da022c0b4863d0c760e6499c8e332652389c1cf8e2b09064cea99cc3a32672120c7155329811635fc056806502d603b40b4809b00964d4407986b90f861a7436e8d4902ea143c21b83e308024ca46974d49823604746a48d2f007e4e3e200807ea6a318f431d846d2677147c2865301811618ec13482eb04e235fc056816b01da05a404d804b0c7a046498081750dc21ecc34a86bd257603cc236850d2672147c719533987320e8c1d48e2b1c4e4cbe192838ea603190c320816b0116053c31d826905d609c46bf80ad01da05a4025863d0a1e143423680f30d721f0c34892bb0732120c715839f0746389c71992c5880210da95dc09b2513012c02e4bc38c7a18ec36486c70f661f1435e86df01e605d4236850f0a1906f6176863b011a09a41758dc105920b44486408d813603b4045804b011a03d46bb806527061ae435f87c30f461a4435781bd0122026c0258055005200ac693937100fa36e410593388d3f00ac94441bd8c7a17bc2f585e30c764c6c2ed8dcf1b9616e40b382951b824ed48e283cb1b8e47942bc40f58136022c43380f51af6062434f8d7881eb219c07a809b00964e0c35c87c30d2206f49978d2a90cf026c10a92be837b012c9c186bf0f461bac35c87c30d22026c31d8867257e01541118007178606f4947c5550b714a2608e806e978706246f2486781361a7e10d92be85b316e4703408d811a190c320816b0116053c07ac04b01ea4e0c35c87c30d221afc3d186eb0136012c31d92bf00aa085410d8223000e4e640de93930aaa16e46f240f58136022c95f8215043635ec9c98d78811b190c320816b0116053c08c809b01da012c31e8d7700ca02b49c186b90d7e1af43e187a30f661a4435786c9020e04240468dc723ca0f7493d83fd1b8a37246e183a3005e015a046c0650bde) (ReplayFast.packedGroup 6 0x88c07a8323013a024c9d28d5a87a7002c0458d51011a35b41378d591aae07dc9d1822b00ca012c31d85b90aaa0c841918215046e356a191d275037509be005808d1ada4e8c6ab822b01163544032804b0c76086c1378d730b7215540dd86ed0f021ac40488321813a027c6ad85bd1ad509be0058d57043602346b693a30456022c6a88065009618f431d826f1ace12cc2cc8ccf0caa35840ac8d550136024435587c50de61d3c16dc1ed0b4e0f4a137c22b01163544032804b0c7a47941ee83e11aca0f8c011801f06320c9c2af8d63005e0e7c1c0873f0e821d0c3e187c50f661cdc33e86ad0686006404884550156026c0498d3f1aaa348409d80e2811b002c0b28d570456022c6a8806502ce3584110815b1aaa026c2f785e3052a012c31e85eb0c76023417791c50d72356c1378d730b7215542de81bb0af235ac37691e50f02359c358840f012109be115808b1aa20194110809b009609bc37687810d621a6404883cb082a107c9988d6684df08840dd80f58ab235ba046c00b02ca355c115808b1aa201940b38d610442056c6aa809b0bde178c14a804b0c7a18ec04681bb0aaa09bc2dc8d5b1ae6157c6b291e51ace106c04886a90d561f0c3e2869d0de603d46ac82af0b3207c2137c22b011635440328d550136358402586430c7e089c189936b1a8a35cc2d68d4c8457060c0c281fb1ab10236025800b02ca059c6b0808b1aa2355c0ad8d550136023411086e50f861bec1158231273908ae0b2800b02b6355404d808b1aa201946ab81671ac2088402586ed0f021ac404886e90f661c9437a86a50c7a17ac2f1863b01ea35640c282af05ba07c42d78d730b7216f42bc8d6b23ca103c6b340f5811605946a8806502b6355404d81f7272607f434f8d20811b0194110863d27861bb437286e90f021f0c3d986b10df61c9404882db055e35640fd81f7004a07f41f0822b1ace356c20d840f2751002e2f785e301da023407a826f00160b1c14a868306410b7e31e86ed0dd21e043d986c10e4a03dc16f84e909da19fc0be8b6c864309c419182c701da022c35f816906422cfa35fc27104420c8c025815b0d7e4ef437487b30e4a0b6c15793a0967f0b1c04581691c3a3804184867f17422c5a341c08d01ea09bc005827101da17bc2f182c7052a0c8c110804b044e027433d86830d7e2d0c73c46bf84e20c8c16386430c7e056c189867f0d7e2cfa5a1c065044218f431d8b431bc20abc5908b2d17862ca25a1c63d03f607dc01281fd07c249bc20d8e668d07012c1108271013a19ec19180650116350447086830caa10849d64683a4e6080c0fe81f68cf718ec2dc85550cf606fa191c22101161e849b086ed0dca1ba43c087c30f661ac434c86fb0e4a0b7c32a8d8f064635ec04e82308647022c02585bd1b12363404f8413075a02440018058864318ec47082af27320c84184867f1686041427389ab02f62ce2190c1891ba5002e04583231afe02346cd80f5267203b42f785e3052a09d4696826f009637f4705800b064238f4341939d013a3512341c63b0b7218f42f585e30af2479471784b3172a306c11b81f714b207946ea4321811635fc032933901da012c31e8223084235349ce832103761bb43c086b10e8e024434180931c5e34bc2599393183616646ea4d4d8446012c04e93128017022c6bf80652672012c0bc8309273a027410a8d451c7a108493781fd03ee375400592f31a5d351610a863b0b72155433d81ba8647023413780f5011605646ba8d450646085410d8d971b261c0611c81f68647012c31d8d9905fa365c04e83231b6a16e42aa82310dfe1ecc37481bb25a24eda366c1fb1b250c8e2d492a484df0234045870104ea09bc6bf81591ae909d60ad81671b3509be076808d0e0234b417680f50bde178c6a282951b3637f41378215043635349ce426fa67202b4032804b0c7a18ec1378e33013e104c04886a90d561ab43e187c50f661a4433e86c70e9e1ba40dd85550b7238f42af8e2b23ca38bc2598109023209d418c800905e30e441cc805884eb012c00c83cf005200ac1f1807f1a5d09be6cd8dfd04ea09bc99c80ad00960c8c0dd86ed0f021d1c3418e2f083212cc17846838c7a47941f08e2b063211d420e8384864718ec2aa85b91c7a0c862ac8e3a85e3019402586b10d061b340488109013a046499d82f100321cb419083230f571f1c3d585d69bfb4ce40568065009618f431d8df103721bb43c086b10d8203dc23a8e2b23ca38bc20c84b301222dd404f84e91c6614b45b64df1842a086c6f68d4d831237526a2c0f5011a18ec0ac82eb04d2350410a821b2742365a6a0c04b277a1bb43c086c1270534b671b81591b5d1c0607a80ed0bde178c16382950e012f0e31e8bc3037e1bb43c086b101220f2c2d78e671cf247949a04bc38c7615542d585b91cf12e86032822100960abc0828de103f607dc9c9818303fa34e40dc8093005601bc9b986ec8d7f09c4110815b015a0194025863d0c762f0c6d18ba11b56147c286846d01ee1afc3d186eb27792e860ad804b013e10445d04bc382b60194025863d0c7647942418da70a1a0f2c28f8dab013e2e8604886ad0f661ba49de47a19b16056c6ba470184e218ec47082cd11e903d604680ed011618f42f785e30c7617b46bb8d9102b2056c14a8dc11b9603d435c84b31b8e)))) (q (q (ReplayFast.packedGroup 6 0x8cc189810b05b60bbc5208a5f05ae071c51742db801618ec2dc856f009638ec71583a5045a1c0c02e87810d3107a617782af148103d60b5800b031e022c32186410c7a18ec31f80f50826108420c841d07aa49a499685b90ade17247298e5f07ba49ec8dc930b0862053c1088e41023a07fc1d5898c81eb18fc2e1808b0016063c957804b01ea042c04886a90f861bec9e49354821707a410b8dd481eb002c31d85b90ade022c0c792af009603d495182ed0216084c989410b80164a8c1768163031e012c0298d592586109499e40f5801618ec0b1816b031e190c31f831705d609a407a82131ba503d6045800b031e4abc02580910d521ab43e187b30d221d0c35e86f1270635f2046c18f1bc6084c04886a90f861bec9e482311c760bb49518e208017022c025808d01ea058c0ab82db001635dc6c88dc11b96176c032809b01221aa43e186fb02164f246dc410b81ea055c0058d910136022c6bb806505b6012c0468dcb0bb6024435487c30eae042c2de8dcd1b9214441d6842e80170b6c31d810b0b72155407a8157011a022c025800b05ba362c6d7806501361a7c3528e0105de35140c181850d051a9631d85b90c7a17ac2f185bd0af239bc8f2840f1ccd1a7e04886ad0f661ba419192d127751a0e0fd8de085bb0b6c31d810b0b72155407a81570116012c31e82dd1aea026c1ea868303f600940c183e1064601a46c34683a55e35e40c2832287ab18f420c841d25810b7616d863b021616e42aa80f502ae012c31e806505ba0f543418323083210749d94683813a027c6cb85bd1b550f560c181850d990b76032800b05b618ec08585b90aaa012c31e85eb0bc6026c2bc837323ca0b740c18007030a07ec996841925510b7619181bb082610643728e650f8616f437d93c91bf1002e16d863b021616e42aa80f502ae058c046800b00964bb46cd93391c6e019404d83230c7a106420e8e2f23ca38aa16dc0f502c60b6c1108df085b703d40b18dc1043a085c6db81891b71042e07a8163021608ae1158223044a3702115cdcf044238f2085c22b01ea055c0b1808d0116012c321863d0c7e0b6c6e78d8f1b6a38f473c926900ca024435687b30dd2042c6f281fb004a060c1f08e6d096606e413486b926ba19fa085c08b1b1e0194025926901221aac3e286f30d8e18f4157818503d607f46a781070216005400284b31cda47941ee83e11cc20f8c19392e51c9e34f41cf927b252a39ca16dc22b01ea058c046808b0c7a0b6c6e58e371b164a646f082af05ba106c20f82f1a58e399a16ed2991bc206140458d8b00ca012c31e80910d561ab43e287b30de61d0c0f885991cce47941f08e5b06320c9c2af93af1c950b6e11580f502ae058c02586430c7a18ec31f842105e20c4c16d83d500ca024435687b30e860b743418d911b82371c6dc86550d3d1a0e341863f0c86058c0ab83130c7a18ec0c1933903f64e6432a8d931bba1a7e17784b3183d1a0e210804b00ca024435687b30dd21aa43e186fb0c7e190c0b18157062606e413486a50caa1a7c3418da709661ae2352cdd51bda07dc0fe822c8d3f195434182ef09e61ae2341c065084218f431d8c1f1a9a13ce2598df887ab18fc32180f502c6055c1898421011618ec6bb8d7f1aea35ec32a82ef10a6353216dc0f502c6055c17884210116019c16d8d771afe35d46bd82ef1a990bc6210822b0116012c31e83d5048e35dc17892af1af24d14048859923ca0f8435692f71b0a0c6419387b31b061d0c9d742f18116012c0fd9393004a060c69180630056024419186a90aaa157c3e18d850d220bc21eac421045603d40ab81630096019404886ad0d5e1ecc3d187430dd21dfc16d82dd07aa36446cd8da71b26195425981fb09ee00849de846d04d204021eac4210456012c03280910d5a1ecc3a182db05ba1abc3d1877f0d521f0c34e80f502c60f54341865509e612cc6ee81f7272607f434f8d348d0701946ea81f7272607f434f8d2e89e717ac2f184f709e611b428881891bb6377c1db857507290f56210822b0096019404886ad0f661d0c16d82dd0d561f143a780f502c617ac2f183730afa1a0c6e384b3063e16341ea46838842012c03280910d5a1ecc374855f25aa0f4e31e863b1baa377432a84b319950b76025863d078e0f840128319064e07ec6eb8db707a64cb216dc4210456012c03280910d5a1ecc37487430d561f143a786f30d521f0c34e80f502ae058c31e85eb0bc60b6c8f283dd07c215f41f1831905ba0c9c211927b0d061afc3528d33023a4caa35fc0651b86349c017811d00e11a96025855f25a11a0e0258d911b46367c1e9c55f275d0b7631e80f502c6055c210804b00ca024435587c50de61d3c16d83e10632479435687b30e860b746c88dab1b460e8c96642dd811a03d40ab863f0c8214c431e81630842012c03280910d561f14379874f0d5e1e8c39382db07ba0f8c8f286a90f861d5c34e863b07a6195415782dd17c22f5c0b785112656157c6e443d39c6638ac28883a308510b6e032842107a6370499c8e2f0966166416d43d38c761954157858f17c909be2cc8bcc845703d40ab8163011a022c31e809b013a024c04f8d751b3636bc6da8d971a4a36ac9c9927b1b26369c157859909662f3207ac08d0016022c0258d511aae35b4032822b274609bc6ac83d31ae6) (ReplayFast.packedGroup 6 0x3ca1e6c72702b2002c02e809d013e023413a8321055e38f4049930b1c5e16646978e331c560b7431e83b70a5a313c21b84011c4e0eac71d43218016017404e809f011a09d416e872702b605640c7863d0c7637546ed8de11bca377c32a8321076e314c1c783251bae0eac6f143218016017404e809f011a09d40c78de50e4e05646ea815b1bc219540ab8d59015a0b74044804b08da13dc3be87b30d7a03ca13ac2751bea16f472b42dd811a1c9c0ad800b00ba0274049809f05ba1b340ac86bf26160c8473386551a6a3994729818f0d3e0abc31d83b70a5a2eac21b84011c8a0eac7344321811a1c9c0ad800b00ba0274049809f05ba1b340c7869f02b21afc15784b30b32396c02e809f02b639bc0498d39076e14b45d384370802392c1d58e7685bb09d42798e56811b1c9c0ad815902ae017404f80930016063c31e85e30c7617b41b9848d06420b7439b873f055e2f345e08bd10efe166432a83cd011a35b23bfce7908ea35ca39fc5ed0bc60dcc246863d1c6e358471e8e331a5e11d493d8695194d1cde2f685e306e6123431e863b1baa35646f08de508ea195465442dd864217b4393815b0bc6055c1b9848d02b2017404f8093013a002c0c787370e7e0b74157808d079a12cc3bf8e00811b1e840468d3924f639ba046c63b01191e8669e927b1ce50f367368e670caa0f323bfc1cb00150b7671b8e331a5e12cc16e473f8de2348493d8d6a8e6f37846948ddf096649ec6ee43218bda1c9c0ad85e302ae0dcc246815900ba027c04e800b031e18f419087370e7e1e842de938d0efe38023d0c63d1c6639bc157877f88ea2f0239fc00b031e017404e809f0e6e1c9c0ad8159012613cc71982af0e7d13ce2de8d2b1c0249ec279473f8e4e055c02e83210bda056c2f18373091a027c04980530c7a39bc69b8e71096611d41d28e6517460f741fe83c48e6f37442de8dde8e4f017404d800b013a072c6cb47039ae638f405682af02191ace0048056845f1acc04841ef8b3208bc0f746f19ada12cc6b346cd9cf212cc36646e588da0e3a366c63d24cd1afe31e8e2b1c6e47942598e2e8d3f4cb42598de08d2b166471746838c8218f403e8083003e010c1f084048bb718fc2e0442581221aa43e1869100b10f5602580f280bb002c0e5805c879b17b427085e306e6123431e863b17a22f1425984751acd0e16005818f0116091c9a28d8e85b718f431d8655096627fa16cc5112385042e991875a80bb002c045804b0c7601746bd810b1bda058c0b392a51ab638042dc8275015a15547028df5074a107423a80f323b60e0a085c00b031e01746e8808b1af6190c320863d0c7e0abc08592cb1c0e09d42e48e051bea0e9420e84171c0237e40ad83dd24f6365c218814f1a5604744de410b8016063c02e8dd1043a022c6bd82af255e012c31e80910d561f1436386f30e9e042c6fa91e51bf208bc13a8e070b3207be0f785a707a109d631d93c6845f08741578015002e04341e681f08217022c005818f255e01746e8821d0096024435687b30e8618f470283a502160e0418c831f272d042e31d85550aae0b62046c4750caa2f1202ec08b0016063c957804b0c7a18ec31f805d254a16e42aa856f0b92108c0468217045e055c0ad810b01221ab43d9874304ea03d473b8d6f259e11d4734838506320f8207ac3a501e909d6045800b031e4abc10b804b01221aac3e286c71b0a396c6ed8d65055e02b408692c9096607fc9858e52821718fc2e484230016063c04586430c7a042c6c28e5b1bb6397c20c82af1ca60f74985927b237210c40ff82111c820eac521410b8c7e1724005818f0116190c31e841d082e1e846f08e771cce0abc1d283dd24f610c469c8211021508be04682170c7e18ec952800b0b9216e42b7855500ba022c0c792af0c8618f46ba8d931b66368c15783a501ea105c6d383dd24f610c41088d25021707fc52140f580964b6a046d2a5001618ec2dc856f0aaa0174045818f255e012c13a808d1b26366c6d98da31b5e084c0b183a5083a355404884752729023602e8275254a002c31d85b90ade1554045818f255e012c0ab81591ac2042c71d8e2b1c6e0e9423a841d0d0e0e0a02ec63f0b8603d4045800b031e4abc025863b0c7e16e42b785c9045e07f416d821303fe02340b38e771a72017493d86911cce1f0c9e792f4811b08bc16d81ff03fa18fc00585c90c7616e42b7808b031e4abc02583d500ba397c0468d3b082e49ec73443d5845e0b6c0ff82130c7e002c2e4863b0b7205ac045818f255e012c34886950f861ecc35486ff01224f2c9e484171a5e0b7693d8e2e80bb012c02e931900aa0e947208029269234ca16dc00b0c7616e42b780f5031e014c6f0816702ca042c6ea8d5927924ca499e422f8c7e002c2e4863b0b7215bc07a808b031e4abc025864305ba084493d822f1bc2376c6ee8167082e042c964422f8c7e002c2e48643031e0b74108927b0c7616e42b780f501164abc025821307aa059c16d822f05de36146c3841724dd0f56005863b0b7215bc045818f255e012c72d8e67082e4b22117c2130c7e002c2e48643031e0b74108927b0c7616e42b7816b01164abc025863d06260b6c17782af24de08bc5ca8b9d0dfe1bf41e587b30f8a39a472986950de60e940f5800700b10b76005863b0b7205ac0c786430c7e)) (q (ReplayFast.packedGroup 6 0x190c320863f05e219540f793930812053c0ee83111a6e0f320f7c0650d2a0abc27b8e791b5e39bc20d859903de028c3e286ab107a024227bc4b3167e13da32ac5ef0bc63532178c63f0c8214c4005863d0c7634648e08d131a1e33bc32a8511198506f610180650c7616f42dc8555037a371c734804f04420bc46b380ad04e21a7c0c293b903811a7e0c48ddc8d0709c40568221009e18f431d82af030a2c8459681c109da358c37642f19cca0dcc0ab81651b4e34fc73382f101221aa43e187571a860e641d38e450afb0c94279c489071d06f60c481bc879b19fc1e981051ad906f62f785e3079a0a5431d85b90aaa16f4101806517be06f40ad84f30afa0abc34f8d571b92364402680ad081e028c04886ab0f8a1b1c0838119046e1a0a34fc15b00161a7c1388d6119d11a7e0c2804f0c7616e42aa85bd0c8218f41e98b291642070420283cb0dda010c3c086b1012234ec1da80608afb056c0328ddf1b2636dc6ac840f0146013c13889bc89e7190c3208409029e13cc15783d30d3e09c46e48d910afa349a34fcd551ad615f469044f39bbe364c6db8d291ab20f9c08e8271135906f62f785e3079a0a542de820306e6002c3208169037a13cc33f91c10d3e348c01b82af07a6472c20244f38b7a05e411c8682837b1904378840909e60abc1e98d2304e206f2279c63d1bbe36dc694869f07ce09c45a643cd831205942de815704060dcc0328bdf079a1a5415784f30de6372c0c286a48de7055c321863f096619fc0ee83108d4b013c0b281570c7616e42aa85bd0d4a36bc6a08e6e8d2b18fc32085310c7a18ec6ef8d930d3e37842888b6d19860b5c5e3457d823a0f9c4df44f38c7e1904298800b0c7a47046898d0f19de14445e343d38c7a2ca459083c916350f360b285bd0c7e19040ab85310bde178c07f828d03ba002c8e08d1319e60abc521420384060c860058be48407178c9a085eb0afa17bc31d82031b8e39b497d8701268239b497d85e30bd615f432186410c7a18ec0ab81651cce19541908ccb055e04146ee8a0f2726053a101d3410bc617bc5a18295079a056c10181890bc617ac2be86f309e637146db8dcd055e166434a42038bc617ac2be86430c8218f46e78d731cc209c473d855b164e2dbc10181052726053c4d943cd8bde178c5a1829526820f341e9877f03ed2d0e2f193410c8617bc31f815702ca2d0c0ee828d062234cc33f4701852a359c1388b27170a0abc1668ddd0e022cf2279c27109e60abc6ac46f3994e0abc37947a1801633cc15787a0837b06f433f43d387a637823bfc77f1a4631ca3bfc5e30bd615f431e877f1b9e37146e58dcd0966155c5b7477f8bda178c246863d1a7a2dbc5b1930d0efe398269ec4b31cf24c3469e4d6d8c7626e44d482cd13552d0e2f185eb0afa002c31e863b19e2346468391c11686344a639c2350cfd1bc632084090c7a18ec3788d6b1a420f9c5d78c7305ae2d326b2d2e300e5358e3c086c101ed35860ee8d5e8613348c137867f167e0c247114d2389661bc41388dca97cb2f9467f49bb93520b444dd44f384e235946b98d2309e51e860058cf119d21e8468c4d518c7a18ec6f0869f1a9f19545ba4ca79bca17ac2f18ddb0afa329c69ec58d17052f960ee8e0a973b17bc2f18295001618f46788ce919fe47045ce4bcb823a34f227bce790c8218fc5e543cd855e18ec1e6859917ca195427b43cd8bc617ac2be8e611cf212cc1e64bcb8a6239cc31e82af167e2f1c2888db4879b18f41578b3f079a2f2a6a6c1dd0519350605183229a7f39940518da69a77002c67780a31a1d0f4e6f285eb0bc6376c2be8ca707a52f7e5ef821d043637025efcbdf1ba934de134800b0cfe47040ee8e171a6712cc70e4d2f85de05ca691cd231ae534b621a85c89a4b0edc2e44d238b323562653cde50abe36da5efc2211b6d2f0e94b86909783024491f86a8974f0bbc5ca4ba383fe292233fc6b90cfd2e86177867e973b0abc1388b20968719542af8cca967f18f431d82af0caa2f42137c63d1cb6378473c91e5055e09bc7334a438c7a18ec5e88bc709d22f024ded2b50121263610d927085b7047416d474f8f8a1d3a178c63d0826103c17840598096024435487c30d2201640038322879b0f346e7485387c610aa3a1c091256e03ca359c0910d521ab43e187b30d221d0c359837e8f4309c4379c599165107be36386f30e9e07ba3bec4230b911cfe1d484288e6f10cc2e446bf80ca1afa0f7c2af043a01940f7472784e24afa381c217044236e235fc0ad04e24c5a34ac55717bd13de6e58e790bd6178c72d857d09e7157c5ef43cd8ab639ea1c2c02b00e50c8673685eb0bc618ec2be92fb17c103d604e841701e90b76207804b063e0e8c1c04289813a10742ad80f484eb18fc2e441e983fe07a2046c2890af1022e0fd802500bb18f41f0400b8116017404e8093013e002c6bd8d231b1249ec2de83848017017404f8093013a002c31e872702b2056c046930b05ba09d419083cd1c6e399c73c82af04dd0f3619082dd00ba024c04f808d26161c9c0ac863d0c760f345e68bd109e6195434a44f38c760b7431e83cd17a2002c02e809d013e023413a87271ce613cc5e084e90a5a2f1a279c08b0016063c95782dd0e4e055c0ac832100ba027404f808d04ea1c0c36487b30d7a35cc056804b08da) (q (ReplayFast.packedGroup 6 0x1e343b7473d8f1a1d9a36cc78d0db11ce63d3879e8e531e9c3c947258f4e1d2a38bc7a70f2119f63e5867c8e071ca43cc47018e521e0a37cc7290eb91bde394873c8deb1e043d246f38f021e5a371c7a30dc500663e280188de31f1439c45d78f62175a376c7af0bad19f63d485d6803319f400c46798cf2006202ac09b00960152374c04b013a00b408d80548d9b013c4c646cb815a03c602680f08d8f010c9c746c58c761c5a35ec5f923e1098602282608cc318ec330465f8c76197a331c63b0cc5130e31e84c2898b18f426244c78c7a131a260c63d098111ae2fe846a84cf17fc13346398bf218e2264c63d0991063e1e3818e8d73002c98f46b1865a0e3a357c03d23951ab60058d128d57002c68746a98016342a352c00b1a0d1a7e0058d028d2b002c67b4683801633ca33fc00b19e119ee0058cee8cab002c67445db8016339227bc00b19d50f4e0058cfe879b002c68b4055a71201521dfc0650156046c083414ba6ce2af20a4c14b0c9e0522190c3c30b910c56027827127050c363ab842c8613012c02a42e18a5a0602136c6f70d9507c6110804f04da07c4938422b8c8e193c187420384420abc93882e103e31ba43d9872483df0c54324830c831f02440af8091031e18ec11d82ea83d31ca43aa418f8122178c2f7934303ba063a0e9c4310809063e134818f0122059c005863d238225920c7c189031d06f63e186c4831f02440ac81dd001633c4679821b0b3207bc68c4091831e385c0488155037902460c78e0b031e09bc0e781bd020617bc2f1815d031e0a3c123863f03a6190c187867f079609bc034820304561c0c0f483091bd20c846cc929901420bbc9378091162e1ab40f287b31a8e1af40f84321837a19049a7840903d6102a184c15d1aaa356c05093aa831f06f40e9818f0016076c685418f83b601a4081824702ba002c32185ef0bc618fc67f8cf719d2055410b804d06264c24677830905de07dc0c781fd052a49bc1e58ba0861301a40ae800b19ee4c246748cef009a0bbc1848ce701520584689841901221aa435687c30f661b7435e817701e203cc13484e30cfd0c260058cf319ee190c9a78ce5042207fc2ca936883e302a407841d3801607c40e881d319f50b7e011836e83e306f40aa81f0845708ac6af426f801633ea0f8c00b03e22f920f4c1e90cfd07c60de81d903e107a61e48d5f03d208ae1388dbc83d307a45984203809a013c6ab41f18206091c0ae800b19e2342c674822104e207bc68c8599031233ca0f7c069009e002c2de8d0f1a76103c04886ad0f661ba40f781c1030606140fd8cf283df18ec94741bd837a073c0de800b039a33ea0dec1bd1afa002c0ed8cea83d700f41df41bd837a382c00581db19fd07a631d83d3059a2d5a0dec1bd03d24a920ddc04f037507a60de81e903f607ac0c1801d0e0617bc2f1863b0c7e055c2dc82950aaa07c40ad8157001633c48e08d1319d2013c35c81bb015a09c416f41eb83d207ec0c181bd03de07ac6e341ef8c7e06f40f481f703f6060c01281fd0bd6178c31d85b903de080c11585c90af2120c8db422b801633c46779309009e0bbc6a24203803a002c2f585e30c7e09bc67b41ef8c7e190c189801d0e0601942f585e302d2080c137800b1a2610640f74203804a002c2f585e30c7e33dc70084b30b9215e433f80ff236d07be0058cf119de4c2402782ef24dd07a60de85ef0bc618ec2dc855503d2371c6ee81ef02ae056c14a8d670d06399a0f7cddd030a07ae0278df91b4e0bbc0508d4483d318ec2dc81bd0bde178c31f81e902ae056c14a81eb03de2e7401b81f1a3a617220f7c15b02ae15543818db71bc2356402784b3015a09c435c82df037d07ae0de81eb04560c220f5c00b19e6080c6f041e98c7616e40de86430bde17ac2f1863f062607bc0b2829503d207ac15781f1006e09be2e492eb0af107c60058cf119ee33bc67482ef04e22c5a0f5c165064107a631f8643037a0c4c2f785e30c7616e40f78165052a19fc2aa870300ca1904108814f06420abc13781eb1b2207a469341eb809e4b440c2804f0dda1ba43c087b30d621bd40f881eb079607fc99a809084df17bc2f182951b72365c9ce826f1a550c863818dd11b6e364c6ac804f05de0284138867a84570abc0de870300ca190c31e8211064208ac0ff80971492204452684b30796372c04881850df10c86005863d23822e8c672430982b6002c1848cf685e31abc04841ef8c7e190c0de831305e207bc25981db1c390c261018e0085e3002c31e8cf319ee33bc8e082af174d08ae69c8203896607be0ed86430bde178c31f828d061e19fa0dec1bd0016076467541bd864206f40058d0b03ba385a0dec189045617bc2f181ef052a06f410185eb0f42176c1dc857505b7120c1ca426f823a26a2115c5ef0bc607bc14a81bd04060dcc2f58169045607ec01285db04de15d48dd426f801618f431d8cf119d234648e08d1304e2353a115c22b055e0c24178422b9bca36dc6ac82711aa107be0de820306e6055c0b281ef04560ee496f8061003a00dc0fd863d05b60abc1e6826f167e27045e58db4879b12cc3668daf1a72166408e89c485e318f45948b210b321b3216dcde51a52364c16d8de08457002c32186411a3247046898cef167e33cc9c9814f05b633920f7c16502ae06f4115820306e6) (ReplayFast.packedGroup 6 0x4b2e22592c7866a17da961c4bf23cd26a6023846906dd1a06056811b135116662cc8680a58335cc31952bf866a0f6a95ec17b24f94ade46b889d256b032c4a452af8b6e187432f52a58c0a18b2951c441252b189c2fb51df8cee477a947c5cd0b9e462293ec4d70a6139e631082e51cf149ee22484c106e2123293bc2a9240d49d629f85529ba7154c0248dd286bb0b0c03d821086970d2c1ae802685bf006c16f527385a20bd2938c043010949be75f90bd073e42fa934c617240d340e6818056a4cf0b1c362c61d0d89495630c8638a47f031422c522b8c2e18e2912c31f2525481e33886388baf175c39e8456a3e3137420451d5847617227c8cf991f22047478d51cb8f6e1c1c8f14717a6ae0962385c7170e152e1e5c38258a38b3fb413890a4a3832e1c8f151bb85ae469a8d7c7b70e0e4c728ccc43d08b1462622c917784b240ce38787689cf319ac331468d9cf21a327c9c6091f2539e673c8f9b023e3d3273dd2070f9d1a3673d903284f31a3413c4f9384f218c4346c68d0f8136ce2ff8db29e871124263476f8ede1f3a6f1c2bb1bc539ee7c981211e8539e608d811d1e3939de30f86629ce74c6494380f09ce3010c04041978b96174423b4195832a065c2fb4e6f81020b0c03f4e6d815a1d0a733c3db07c2133c0754e6580d210643a64e61812e02847404e5b8e5a1cbc72bc7070f724662729c03b00c11f263e487b49c9f01245ef4e4b87ce0f9478f4e459ae6467269fcd3f06fd390691284b69c7b10441d18d3f070538ee01583e700e138ce25983ce9c5f01140734e2b8ade0722713c66f0ca1041e05681069c474e140374e1d815202b4788401980321a4a70bc72d05e91d0e02687429c0f01240134e058a8a380631285f69bfb107c2ab83809bf3092416082669beb123c24a83689be347fc3974ded85ae49526f4c4dd00f6054a6f2c75d0fa1378e11a83169bbf19c43284ddd89a61942075c44909850396075801b01c9376e1aa85529baf17e46eb4371865a0e421b3c367003e0dc26ebc66d0ca1375602183fd1ba70c9c1b44dd189ce145225ec4ed0979373e3b084569b9b110c2354dcb859a0ad26e4c35f08d5371e313848c9b8b189c1474dc38cea08ec2e14dc1847607ba6dcc4e90a2936de11f82d104f136d62f8855300920ca41b44db3857219426d7c71d23fe478a6d5c4e10985369e33986509b471d8c38e4d9f82fe0c426cdc5410aa536663c385129b2f19242e04d9389ce12e26c8c06500d2356c21e922b0ee9363e2ea82b69b1719d493e4d898cea19426c2c0db08d51e5e2a187969b07173c3184d7f888613026bec5fb0ca135ee21985c09aef04442614d758c3e057c3314d73a6de0bd26b7c0cb024d35b698786d09ad7090415b4d67846a0c3a6b2c06500c6358e0b781249ac31c746afc7b90c61356e21e84ba8e8f013c3a392d924f24b7400781ba9aaf133c2634d55864a4d42376c7290dd93546021807e9a9f0f741f08327238d353697c87409a8f00bc04e83ab00ad351626b81529a8700bc1cf8d41870234fe5e180569a7b00dc03f4d3b889213025f2c06f17ca05d269cc449099613e42604d37a5ae1b02699c20d010105060a086509a5734ac209841d22ed34ae8c4841122f1349e01180b5016e0e5c691c5650ad617da690c5490bed346610692ac9a2f136c3284d1389120edc080838f1a1f09f41428d0b86620cbc2fb4d0789aa1012681d28503750c561388315251606e267fc32b06d133ee1db839499ef12240804cf387760182678c61f0cd213fc3314cef80560ea41f8805719d74e140384ce9a5564a42340c68125cd16fe2df865099cf024c015830899cb13643284cc386360dfa653c04906d131ce0ba807117cb4be436f4bdf86560db25e5c6b70d412e9e9928174974709041584ba1a63a485c1584b9d87e201c25a6c2570e0e1cb41794b43841e194259fc147080601fa180c3010ca12cc61928368963700941b54abd8c921722521c74d252126f601081b2935303cc9cd81088cbb1974175498d864a0e5a41ed1d70365204602b92850d991f2e2ff85f905551f1e18d83808f8b10c42e447c3828201f23ddc355235e154a3d0c2130f411d2e3a585d68f6701bc3d786a08f634c8c94447afa6460c223d6c11b005a01523d4c32506d91e9e96b869886570cac19485f68f4b0c2494386ca882b105421547a38e221c123d0d30503d91e7e3ae85128f2b025c3ca4799887a0cec22b47978a82009a3cad2bd00dd1e4e244839485274c9c0dc428b851617a4149479180c63592191c04f06451e360278d448f1700e48e940f580d203d2144c21505111a1602886848407013c101473f813e1cfa3c1c4131a85078e27081e28f03085c9e446bf84421afa066c0ab01991dfe0319386870b018c1c247778016470202dc04b00b5015e0258056820f019408341b9809e06e2039c06300e507b603381ec82130194084410d80ca04321c0c051070101be031806e87a301a41e8437f80a20dfa1c1c0510705070602781c0837f013c0df40f7809a03da079c04d01e50f3e03483ce80e3018c038476f8f761eb23b6c7bb0ed91c563dd87148da71f1c36947678f661e5235bc7b30d6d1d363e192f48cf31f0c33c47358f861d32399c7350e651c8e39a87228e1f1cd438746db8e6a1b6a3aec78d0f151d563c687768e97))))) (q (q (q (ReplayFast.packedGroup 6 0x518ea3194650b4a3272a32c5a128c729ec2ce8a7c962718941484ad1945616845894993942e16845684991932216744c9499193222822a15d42b2339264e2d28992a8c3168452d545f8b3a26462d08990961b19b4a2c4a29886614c2512ca2514521694586545d82de2352a2dc4310b81516630d82a10c7128962ce85a11449277e4ef859f13dd515e30a865e95e728742d08af2a8ab108c2d485c0a8a7108ca28c5a90b8d513e0208084a58f089c2e2433386664b1a53ac59f0b4229d263fc66d0b81286e2d0859f14352a4e0b5916694e7089c3be4a6f94de2a4c2d285a314e52a4e54985a718fd321e54d85a7190d29be2cf859d0b4229ba572ca290b4e2b92a26c04100fd512e11f8256a89315fc9525447803e01fa9fec2d127f95116a218cd30b4631e2a21c59f0b3a31d2a18d43119b951062cf859d190150fe10881a500fd50f619a854895bf167c56f543b819650e694793f4a86f50241ed543595c6167c5865433846e1722916c4e9245950c62d18c86a85f188c2b9542d865a0f6a4f0c59d0b3e2782a15c23f055950a63fd8d6f106935b66b78d6d278136460658d90a84f18ec30f85f6a84b05bc4b553f5a7ea18c2a11c0d5004d49169228632a84305bc4504d8589b20d846c24d5f8c06357aa0fc29d0515377e15d8ddea83b02cc070541b859239129e8c66527a1091e0828246a41f483c15b4d998ee63662a0cc023003e039a587c59d161d389e2fc8e26a7174e2c31854178b3a3322a0ac60f05a21962a09c6090c5d504619a83e0a67b14ec302933ca81f483c6ad540da3c6491497e540b87c2502619a83270aa5501e0fd802507c1501690c8658a8070d5493a54018f6e1c1c3b09234a7ff0ab431953fd8e1248529fdd2cb07c14fe62ce8b10a7ef032c45253f5a6721eda9f9c44d0bed4fc622680fd1b8d4fbe065888ea7db37c417b53eb814a2f0292cc43b24b14fa62ce8c20a7cf17643284ddf8bf2377a8f9c51b23e618ca90bcd6b242e4c729f2c53b0b56166a92cc0cb0c0e49629f1c35708194f86218835507894eae11c93aa9ac3180c6b053df8196226a9eec2cd26214f6e0659350a7b325e49ebc59d13054d469a8845ca7ab05bc091533b8c0e18c421d823f26754f4e2ce8c06a7a318543314b0596061674582537985ae4d2c9bc8658a46b48d422c43d188360f426f6c60f1bd92f9604a8be4a6e702549b94009813e002271ec09f1c790c561108314a763108c9d8537b81564dea77ac3a51de94a8e2fe92a2973b02645ce44bd887e12f2696c6731a5933be04c8cee8f07028c3c141e381da078a3c0c0a10f011dfe015877ea753103c9d4538780624e1a8e5c4dd23954f3e33a8de29cc302747304d8785a2489a1c2c093070935e603280691b0e019c0458d78a79b18f408b802307c24f2e0af8090a76f19ac9db52af8cce4aba59fc03f167d48463329210a79301040d953c787ba0f6c221832708d54f0e41d93c180ca019c6b553bf890635529dec0c504b54eee0bf927ca773185c93b53b785ca1d4a6a0c5f30af11a166a086849f370b240b78f9aa76b141407553b38cd2198a670c6110c0e183467053b187461c024edcad71886032c4ed47b380561eca9d7c44309854eb62a38026a4cb180c9328656a75719d42e353a9863a0f941e747b381261eca9d3c4d70586369a8e1c217014a470a9d2c04300f94a4e03280ad25254e8e00f838ea74313740a9539f8a5a4e762fe85f909594e6e26c846aa733177c2ec848ca72f04b403f5395887a115a9c9c43d1b9d49069208656a6e700c49b9539181421d0a8b9c39f22e51a2e21e868aa6b7026c016935aa71f11d407947018e020ea41d59180a71b0eac71f538981364d6a295c5250a554e1e090809500e14e0e3138294a6f700c408f80cea6ef1adc3645373824231ca5e5c031012a2f2a9b5c5530be211aa9b4c4d9088211aa295c52b0ca14d8610a93609deb0e8477a536184363b229afd1b109ba11aa9adcba706114d5e3488308a2cf19cc2984701a2ce0eb48b544f189e21c04361535583ca465a9a8c7690e1e096a9a7c5f50bd21232345c68b08ad4d160c28322a5cf086c97347c98f924bf20c7c18f0d514d069ab91e2a67b18b499dc67d0f693bd61ce8ef4a5c717fc971472784421c9a99cc70704b515ee1af84ac8aef15ec2f28576a66b47d43195331873e44b2996c5bf03bd439e87381ff21fd2f2e0908bca9e8f3d1c81b811f1ea13d1e090811b1e8d4cae34591eca653199c328531f8cce35f298dc44109b2372298ac6030cad47e633a91f8a39701ec2064e87859a4922742c31f079d3a068e586329cff39fc7438e7d023a3a1273fce7f1d02047c74c4e7f8242046c73f4bcb80e22f2c0675313a60a3b7a3a2c5350e89350600b80071a814c3629d8744a61700bc02b83450de21a4a982c3a3075244a26a6cd4d00e10a7e30d829f240d4c0630c9276969b08fc5a64d438636350a97dc6f106854a2e0e0928b01ed4bde30b92368f3f1e7c3e852f585e64bb639987d29bd30b0c6f452eb8e0e0962972c271211d4b8e16091aca5bf1344328474b8a7e15e235ec6150d791d16308874b2479002634b874507460dfc0048056a5b7085419146858d0a06ea96bc03700c14b561fe92d1864e0f62967c0ab023e04223a9c6210cc10f461e885b50dea1d4a966c12d00f9) (ReplayFast.packedGroup 6 0x2e3e22583368f671ecc76d4ac3958648cc3db8707263a2e5c5ca84e7171d32e66708cb8aaa706c4aa95405859a501498e4a5d83ca372a52ac4f901d5294e52e859f14a508ce34a82330bb5294652a8a510676294aabdc3dd012155e61a8844508d52ed62d385a1176955de91987b523421edc3838a45059a4c749248a2309ce2882522ca4d0b3e29125fdc5a70b422fea50bc7b70e0e285a9f9c62327e555d63248152aae719242e155118c7a5442ab8c2d1059a28b2ab7c2cd05655446aa19294962f1c6c3838aaf26964c745504aaf955e50ac58b4a1794824c7450b53938bce4e4a089c1132a214a562249294aadb01242a9423383ee08cc0ff8682973b00cc5ce556b9216260c46e88c12a9f079490b4d2b864e009a5dcc0a901e52b7620c8d2a8f331c1c3b08799263a553c57b8add06762ba23cccbbf17a22eac3cc8bb8aad300940af956780ba0242384c70904ad559638d87ab09620acaab1c4330101554e1609552948f13a45235561821e05340ab80c29b6f183c6db555f97ce0b245c5555d89ce2e52aadc2cd05e92ffe1388202966f2cdc2738b388d172ffc345555989a21144089955787b6131a910c3db24411e8ea2587a31b6d390621b85c884f3180c13c9232981b18c43da91a12aae2c846068e40aaaf07f453b5553a36a0934aa9555598be167c61f55398c4a550c2fb5521aa4254e2aa9c0d304cd2c661668b18aa8f180c31892410f6a13848d09547164155460168056aa9f2bdc9ca8b00aa9b0e841d68edeaa97034c013424d849609340135543849e550a9a4c0432691552624584810bed551e2249220aa8b14048b3554384a2009aaa0c5b90b8954fe74b84751e0154f693085c2a34b180c8d2459984461662920c603248154ee2e68456aa732e7c16b8b40aa6f109c28d5343a6860a32a9ac0912a6705640af814caa63043c0a4552f869654b6313844d04a217da606c6590cae0b5c6064b218cb22c8432b4da789ae369a9c1c1670a1a05949c14b21a82a0b3459184e716412ffe5f88bff0676302aa95c07b23e12c7e16682d1163d1a2e61b8c3117e2302c60f868b249d54a616682b0aa4f0b2448654dba9b6257c2768954aa4b25a4a91c4e312b9548616882cd1655547e0b2828aaa3b134408884c6aa3703fc6e34c25983a139c61255178c36545a720cb351c822cda713c4d71c4d546605a80b70bed545e128828caa2b056c0a6551389ba102a910c4d109812e46120823f16452e3e5c68b95171e48845c84c0d981a2e5a563d1af25f92b16a568dd709a20f62561cacd15862b2c5628ac709ce4882a88c4510985543e28080ff09192b2656584ed159132e63028cb8aa1b113c1ed550b9a9e473aa84c6230ae9541e1928392aa0b394c0ef55038546362aa80c2d105e51a26344919ca9fb0d04a7e54ffa5da1962720c60d09da10fc72086569527138454954fd867e30fa9d6c6230bee151e2a293ac83a70d4c0e941c58a8e0712a7dc34d08d553e60518bc0a9ef10c491153598cea4d626afcce31abe1f3aa7ac6070c122d8aa79c19b0352009aa78c625038e1514a77c3890af151ce2ce9472a9db16846154a95952a168466e54eba6ea10a2a74c167255d539e39a869c953716942ce8a9a96f316745bc54e58b4a167454453a180ee4e82a38d47119bd538e02289bca9c3037413354df8b9a12daa6ecd872432512aa6dc4e709d2254a606c4e7181953666f88258a9af0ccc1f054d5804a114aa69c2a70d7953462e494cf83b20f12a34d4690c7153360a6814f299700fc07354698aa60ef4a344e3d88ea38f28d2d1a50c61515605e810095b71e1c3e69454943328642d08adaa99318e430c84a4a4430cec21392212729515630684e928a9531e16393d0a98b010c0a854c389a2375aa60c34b0aa552fe0e68578a95b13746eb5393889252a20e2c1c50af147d6270866298d318941c58578946728cc2d3859f147928ce5a985a114652b968fa863094fb2b942d3859f14f92b9663485a114d1286e50d8ae49c0302040a84a6ba72629aa547c5fb0a7e3802535d4ad0b3e16845354a6d94da2a3a5aec6090c0a2d72545ca8b199952f611f860904ed52ee30186090c0a2e126ccd38109c63662a5cc95b079224d2a5bc3e1081552d68fd85f6a507033c9418174a9670d7c644c32707b52a76301871694ef2a742cf85a114ed2a7654e85a7191152c60e68638990f138c6cc919494eb29d4643479f89d21e7c98a54af8c4a071c29f8574a95b2a242d38c70a47310e42ea9238981b13a460652f5a5ea1962a55c4ed262929b62d0859f14d952a61c78578a94f0d6493a5239a47211aaa52d2e10789528e19a8552a8af1994a2b54a18c0618245c45245a48a096aa4fc977293b169445f4c798b52170a547cc790b4e2a3aa4dc5a514b952662a18552a92f0b4467154958c4a151c2fb5493884e144aa48d2e10819523e31185f6a91b173c9ff548b8b3e2d42a44c59f18d9521e0b79272a90b1334221948380925206022846aa8ff1a24317547da8120f7a2e3c5a9044e171a5a6c2d11699515632b94550a2551ee11b8d2ca8f301241b654778b56182c32b4a8b8b422a2aa3ac43123954ff60b793fca8e7169454e54718b422a5aa37c5a90b8951b68bb845ca8d713a432b546983ae1722a30c59d28c1519e11f86130cf9519660385a114a9)) (q (ReplayFast.packedGroup 6 0x582c8188f40ac1f0fec01f8080816f02cc05b84c2ac1b136c2354d078866341ab05c1211e81582611081be986308542ad80109737188c0e295d3004d2cf66188b9b05ae2cf2a6fc09300ad4d8e8cb82c926c5195e27391a12416537c32b50358cd63d3e17386629e8b3d1408f811b1e9d3d167a2812120693d2e7a58f209f2f008c1c74f4b9f3e04747cb4f419e96046c7a05031823e40c2b03c0ad01e55816a8c80e0ac0702b40845601857a053a7eac4af25a13e3e7ea8f8eabff00ac9c44fd59faa11d47e455fd87ee32220f9c19503e557ee9e684f68d0b156c34243b187624cbaafcc31f082e0e02af8c01b2be157de12182b2abeb019c0328f3eabe71544aec55f180460daaaf7c0250046094c19555ed8dee1a9aaf5c15702991d1e01c80e6802f0cb41cb40118e8e0e040088017064557a627495e7922605bc44b48a5924225cc0b788a4abcb132c27d84c2abc702c408055e1899a4ed2aefc09d0f4e015aaeec1670d89576e207842aabb301240d955d7886a19cc2e055d58c360a6c91b55d38a8a0e342bc55d181ba37e2acec2432b3a46723b7c76f0cb5530e31e94c2ab9f1da43b087330f0e56aaae6cbd305ae2ddaae5c4d908191bb63768560a75716a49d555c9852e48eaae3c2bb047219d418955c5809234aaa63c4e1298e0bd2995d32b2465463620c8413084246323d1c60f0f4539ee3078e7b244d50c6a2094308283050c0a0442580961092ae1c02d0156046c04d810914a2015aae0c417063e0dfaadfc0ab021156f61e1851f086d56ee1fd807f003e0f6283cd07920ee11d47ee55a7ab4e1cb29d7c4cd275d47d68fa8514ab7319acadbc2bd0bfa345aadac2c723e956ce2708514ab63199c33155af8c0e4d0254ec241153956b623684a6ab570bdc539ca730a3556a6164959eab4f1c6cacf55a58c56129aad1c105270156860659214ab3f0904159559da4120aca992c09b02e64c9402b559b82064d2aaccc3590aa5565e33a82390b914d969b2924eab2b032c22e559388921414246558f848219f2ac5c4cd0ca1006600c8056ab0b090c1648276aaef19d411c85c2aad7561c2f98294aac706540fd40098822002256ec4e115b9544e03d9512aa070ae4a8141d389b2074a98fc63b263d4eee33b93baaab319b43e24a5589962952089c4d102254ace02692b2a51b01949464d3f875200bc02b400580120e8c8ec83d5002a001469f4e6d80ca39b2aa3c43307b5551601d9230a7db4fb48f14dd38cd2132c6e95531808e47ac07154e984822ca2a6cd4e90d890d2e2a9819d0695526606591e2a8fb0afc3285221808e0da2900d20123c535ce6b9862e9c0319a431d86509ba713ec2984ce1a9b2556a606c5b90b812b0e27392268d1706ac3458ac319c20d7c6064ce18ce610cc2e092750b71303634584dd158610cc254817b2a892b0e34581ad09ba0674256835f15852fee07e82909747179c2f480c2966f0d7c2a9468b834e1a2a58bc625038e52a2564c54106a2154a50bc2bd02fe362a3ccc1e517451a2e0ce868b0f3206b458b927506a2285c33985c92ac611a42968149021e009a50bc68b162e49d41a881ad033a556458b8b37286e16a493a868b08d2117c3cc958906a206b40ce8ac90a7e136c2fd8e010206057c0488027017e17dc54786010c4629d46068a770c6255dc50b4b378f32338258bc799293219cc55785c30b5229d453b91a51ba6294a564c6491c812abe2dc8dc28f331e640e592751ce21a2c1a8853f0476089c2348aaf091e52a4312817b162d2abe255823b0f3249d4345846903ae072c0ce8e7106ca0d4429f82270c465424aac85790b5251f42448ac902b2488453a8a7724824694aa38b3705ae2aba564c149162e057c1454799833a2b24ab5868b08d22b24ab587991ce21a2c1b28351004e05eca984a5397f6294aab5c5530396075cac2522183960a2a564c68b09b606b40ce8ac30aa21a2c1a881d903ae09bc2fd94991b4e06b411d822708d20204137848f162e18a40b5845f0a5a148c2fb8d97244208f42d48a7714ea48cc92087b70f821c1c399825705ee2b22a4cc19d035a1a2c26d87991587154c2f88541284611aa3ccc1ad0d16136c23480810b72562a345c5fb0f3252640d692750aa615043458ac29ba70b34522cbb514892b0e2f58dd3158619cc92f4dd3857a19d46d38e408d171e642a985e50be6072c0eb93430f32154c2f585fb1b6a52640d692750a82089c11d8ac31b4e02042f2868b01ce02c42548dd32a6b16e46cb4dd38722147c246468b89ae2c5c097868a94a34a7c349468b82d612a452a868b14ee29d491987c10e660bdc5fd8a50958755645614d458ada17da535c2bd02fe35123ccc4ad1ce2374c26b91eb1b6a55fc5358799025e50dc2634a6b8672563a3ccc11102911a2e53587990e5a0bdc3454dd38ce6135c8f585fb0ca217acabf8dd32a69553e31184a8962f0524081956b162e24344c288c32a9e237a58bd2330f6e1f0458b873305e65404ac8c2cd11c1563e53b8a6b94ea48cc3db8a6b14f9563629f81c72b0e06b4598558b886e365c9bfd37f02a1562633a8e40958729dc53a9233158655dc3db8bb50e0e4c7450d55878c4a15e2ac2c5f30bca4d0aac1c153029e02cc7175581886e5502abfc04701cd5566aac8026aabf557c61b557d82b20522670c4370b89) (q (ReplayFast.packedGroup 6 0x5a2a001c555001a3c8478d8f1507663ca478f8003005e3cac212806900ca3c8c788801702be2f8216cc02f084900360088f25001a3c3c0ab8f130146057478880651e363c5402781631e3a08840b28f27062a39f41d182d8862b0c5472943238736330a18ac0111e4a0034787815d1e22019478d8f15009e055c78980a302c63c7411081651e4e0e6416c400d80223c942088f1b1e2a0c8c78980a3001a11d4793816702c23c747888e1d044209c403292b2801b004479283231e26028c2088f1b1e2a013c0068f1d02be3c4403286bf062a4b7496c967f07050c5678d8f15042a3c640088f2506463c4c20880a3000a0c5235fcf1b2cfa3c52006c0111e4a0c8c789841101463c6c78a82212cfa0032191c0111e4a104478d8f151a0605540ad81591cfa3c447938f1d013e11d435f4315acf639f2008d6911e523c6c78a801101363c4c0ab815502b23c3c7888f1d04e24d5c18a86c123b2001c93c86972d1a1554b0440119bea3c6c78a83231e42156c1d2801104423c74b478d1ba50e4a22191cd1b1e4601a478d8f150e4e3c9c6fa928b1e56347498c83091e3e001c8df855506464b6c10d8f1903123c5a68ecf1b1e2a013c3488d1d1cc9346e1db8d1a9a3b08542de8f188007088c0014d1b865a3c6c78a8d1d1a360dc435891dd0aaa4b4c78f802f0756015c34892a125ce3c5c8f284492ac54b4e1fb942c9beb02243938f27083a10647908f23065a37d41cc83ab1e3e0fdcaa384369beb02243938f27083a3c84969869108323c8c1968057005200bc1db8f1f0d620fdc6fa84368e4f3c6c78a816502ce3c3c3938f1ca5a74a840478f1b1e2a5a642aa92e703764b4c78b569b876e1ac2b4cd2ab01123c6c78a969b1e3a5a6479381650e4e3c3ab4dc16302be059c7878e1d1e4e0f5420c846d002e3c8ab4cc4191e465a5e1db8370ad2b15bc3c9c3b70f255a4e1fb8436ad23340c73e4f1b839a3c6ab47c16302be059c7878e1d271e3c9ab46c30900b6027c1d583a51e4a3c7c8df8f20a6af055c0aa9356ad17058c0af9357a6ae3c3ab44c3ad013e104c21253a389a611aa9abc6cb1e214a2e02582230ab20c8c3a6800726ad07062b7839680270eec007d3a300c100360268271001a4b7498b932700260702006c00d001e4a2a2ccc41b0b315a1e942805685b3104c16c5685842e1d32b41c067043a4b72b40d285037d06e60dc9285251146de19691b69c0f0cac703567f87423ca2b3ec55b1e5159ee0ee8f1a885f029421756658ab606ea9a2c067268955c625f91e48007156400196649a07076c78d40038006003c6814daf9b5e567a4c6c56f131a55c417485b8acf31694b3bc5a311613e467c89668ac571104b1555718ade4f127c8c5a5256d3d067a08f90931b15bc4c6801717c334942dc4b27945e2c9c2d28b3a967b2cf45f082c917092cee5c08c2f05922f72593c5a514bf297c59d82d71731297e16882cd1649293e59e82d1164d2906243847f0bed28be5278a2f14820b5c52f4a4faae228fc1648a4eaa4f5644a938920ab23564447a555faa42557a5cbd19d17012ce659c82d7172d59d660489d501962b4ab37d2e512a159a645988870196229a6bbc4d11aed3496333961a931b15bc2dc86672cd215bc1cb801f072a2634b378d250b7a08dc040807d2ce7137420256719142167444e566facd215bc1ca8d250ade59a41cb898d0662154c2de8237080e29ba725ce4b1f8159b6b368fcd07d63c92b36c3f107ca3c8ab34c56f2cd259ae33385b8acd315bcb0d85b8accf0c6c6fe565780ce595a1b7c04906dd03a602380e8abb70f94aed5665844601629bad3750855598e00a837e8a5314a421b5591ab22238a972d3f711bd30567f192e520d52c8e16682d11645224e44e85a311252c661688b18977f2d845df82c918152f165e28b6b0592305290fd21f2331598601e8060964f0b345934ef987460e6c77c565f82de4932b2ec441291d596e0e381dea41346749049196acb318ac2564b17891e2c5a6d9c6751b65595e10e92b2acab08dc2e15653847634b2b28c02b0b16537cb27c7030d351e66987879899c30904670564d874a1c02912c52b0b91439e20b92249e97439c7b64f479e8e3d2aa58c53f0c2e52c42bc4d418bd23502190c23b0cea0c82b25c11d02e95926234836cac8f0aec6b3564588921322b21c64928655906218864f0c920d54b1fc40d26e21f12b0bc53f0a8212643e283972c2d58f6012802304a5588e2279622a9ff0b34a7f955aa70b0b34ad3955a870b4e141c2563b918a2394065888aac7317e42fe84a8ac6f19142e453078c124c1ca255635a9b225b2b19c2370f8958c65e1805aac5f14d4a334d3f813e34fa468c8d1112e032c4a15525a9b654944b9562d8c4a0a52b15c48d09220e42b14c2a326b1345e2fe82c31a2d2e861208ba0ac4f120c35856258cd60aec1728d66ac47355cb10c16109812c6e00e8b1aac3f25acb0ec59d12dd586e30f850b0cc53a560258e94ac330274b0c50b9843e086c10990b8ac3302840528eb29d2b01340288e94ab17084c17854578bfa18f4ac55211a8ae059c908531589ce4c52b0bc1d927c147de30384e323ed01be0908031012a01bc2d39386a50702a494156158c9e0842b09c037010158460208080ac17559c1938090a40747b421d9202a0630b5c12182b09e83) (ReplayFast.packedGroup 6 0x19b4a2d5699864a0cbc23544f189e22ee2b32d3c503bd48c60229230ac970254b254305842a599217dc2fb060a1942b48c3b723ce0cb41c78a55086d599e1ce9666a6274c4c8994f198bca17cc2f58f18ad1f036c06a8546ad1b0d542025421a8422472b0bd55b26de48caa4bc3552c2e154aa11c6190a0a4f440b1927a8a870d7c56485530be2150cb068d852845379627494971bca48bab45c7b70e3657da188c66b06214ede2db93b6acff05e4b3ec2e72b8d59ee15e867502f24d72b24c617039a1d2a994c63b2651582615e867528ad57b61618dd6a5db1834166937d25da196aa0fc1c7283d5636ac69274999717f46654a298ce6135451455dd86be49d2ae4c5031819564629a85810ac1359e15d86751acd55f613280e48247032c091557586ce0db402191cea9371674a4d45638a7616ac2b1553b9816032c4eb55278a0e35daa47c0bb04a5523625384350951362e15d935902b2362a183c13d060e0602a3ec4691a994cce0339332a82f14b421b5357808e59229a2c53f291d4ce6b1e8d0aa5bf18f496f52db808e11a48f580e694cf167453343118622198a969c2430f5510ae208842aa59b00cc1a195ed00e139ee73d87cd0fa61c1c38d873323c6556c340956ea58f46bc919468780a21a1a959c2cd19c54a2e0e3856d001a064c1294da39b46567a002c411000949e62f98251049e5302936cbbd0a9247f400e80e0a4a319b4b2a524385ce3492188c66b02b60c4290cd24923ab1f3438d877324a146d6b1081169a9b011ca0c836c85bb02640158d4d05b946a6685838ea1cf007401080e29e87098c717494b913e252c06588d897bf010c5ef4f2baa7618c2794c40d099e0f842034f2785920b5c5f84e33883238ca792c14f007e0532791c06921cd3c862d1859f19bd3c7e15d94569e3b58847a14f1b807e01fa14dc29b24753c6668583929e2f261426c859f12813c5632391d49e27114422791b4966b2c7c59a4b8baa422e2a788c4fd1aed3c3e01281f88d0f599c20f86869beb577428643df866a0f7a6cfc4d91bad333e33991a8999719cc6ee4c718b461674638434b869632f60d687969953512c90c941496db0d849cd47998c8e1032385c70b0f32181465e86c50c121e645b682e90e151e6638587990c0219a4281865e951b0b0c0a6470b8f322a322a7c70b0a9d2a363018605199618245ba860719522a345e8c38b1603071c2bb4a8d8c06367c5808a8d1992314c2c2948c96df15141c68572951b180c3048b750c0a52bc66547998c0e181430486030b9e18045b78ca916ea332c6cf8b01199e37d493a8049038e069c0ce95d3151a009caa180fd04ae4d3438282c70f322f426fac603282d367e304860316ea0a643018605199618245ba86010492071c9a14cad864e0f82652c1e521d52dbe30386050c1216dc5b78cbd194a0ba46784bbd8046007c0704b4f8bce17d41474b478cee0af46cf4a8580c6084c0ff92c894ff086c9a245398196492c22e42798c7a133c136c5ff28f903be4818b471bea188c30e80ef05ae549492940ef81de179c26d8df504da2d1a077cb471bea179c13c84d101de2ef4136d2330f6e1c6c78740ef84f2179c6fa826d0c4a2d1c07785390bca2d3a29cc4d117a6573491992530f6e138438d959b098509e613680ef1bea189413c8cbb09da573492942799bea48cc3da91a104da2d1c0d3827909da492416b890284f32a145e387b70e3640c40f28cbe84db188c0778cab195a069c2d08a7e81df18049218b471bea0464300871b0b4a251c5ea824305ae3c4421d923304f2494c8d287ab0f6a03bc27685370a721c4413b822320624d2c0f6826d02113c46311895497ab16745ea4f0fa6960b5c0818dab24a538760f2903096f348cc1688b658f82469439985a9258e0bca5a3c625168e2de25a7c55306724caa5a3c61d0c2e1a2c6fa8b4725fa1edc3b086250c462d9430085e50bce500c5a78e1d1e222d625a3c6250c3a185c30085e71e1e2d1c5bb868b1e230d64b0680c501ba4fd45534e7d877a58325a3c625168e168c5a74b479e1e18943118b650bce39f45bb8585168e0d4cb06919f018a03743db9339154d3c3e312862316ca37d42f28b5924661edc3b08e1d169e39f45bccb7916ed39f630e86171ce3500c3454e1d8876115c19c83410aa62dda6fac61d1c3a2c240d58df49c3b18743128b7b047e180415686309beb187466a859d19b135161a984aa9a3b009c8cd834d2c19346e02092cc9a075644a9382d105ae23da679c2bd06252f8601c8cf28f8f191caba472782be55f2360c3fb0102007c1ed46bf85725722041c3fb010515c61fe8e708ad3012c9364567874e576a143c41107361f1a0c8c191050e0722212d1d90d2e016a1c1c69725110c562448016836f0f841ed84cf098500462b485710bed00362b38d4480075a4400180111e4a0eb4794400380223c940db800308263c9c00687271cf900360088f250006103c79184131e4e003479083bb2c4d000eb4880031e26004479281b70e4e3c9c16cd2890d361be43c140598df210a2001c0111e4a06dc0018f1b1e2a340c0aa81591cfa3c4478e8065044201620dbc09f2d21000e2aa800d1e42000c73e83bb001a3c841c8801f00c1000e2aa800d1e4206dc001839106e20c947918f1f00d20b620dbcf1b1e2a08840db8f1d1a36)))) (q (q (ReplayFast.packedGroup 6 0x5ac27087b70ec24e5419d8a29133905b627f8b59092e0afc24780eb058607f454e88d3118e23741668105243213bc30182cd0fb2585c31891a502da1edc38d956f056a091410f858f26652a7654e8b4101962b9c139810512892a765df894f153a23f25dfd43912ce242c8cc8241020a1d7c987956e89ff123c24a849701d60b0c15f864917ce31045df80cb2872261c30f84ff0cc60b1c4b3890b233204146d14bbf977e0b1c6788950977f25144a788fd12a2249408284ff2b3e1c748ff87b9177e478a620c8cf18822d04972861f09fe198c46988c7058e0414174959d1189310646388df0c3e13fc33182c711ba234c8cc81050ebe1cf498787bf1b060aca5f3c2c3057e222415f84970586125424780eb112a22646208be7138d310663d8c41168131ee925919898830904a1c93f709fe22441568bbfa49e4abc4a54b59891e03ac5ac4ba58b2a236a5c5c4e11ced2d6615d82bf058623244478915122223dc21e80cb16ab492c22c4b41929e228c06588dc9657030c2a34b09812a01ca581c2c92bed2ace16682c9137129560b7955a935f24ac4d3c59d125923364a4859d129903ae28380ea91170cfc29c42739ac2524a12ccb03134605bc56740118c9a190c008829481d70964224864f01d605746e384c1285a233413984f98c9258ca139c649161a12b411b873684b3193c3248d75119a0b0c15f82bb04e62cac4d3825905920b344dc8bbf019650e45c58499169614e419f81a714bd09660fe82bb057e0b0c5d288cd04e6269c1208b2b05d6193c65084af08da19244d7816b1116143c52a8d3909f2125c298810305560394acf9009224a3eb438e966f09e24dcc3dc80891ed248cc12c83fb16a9222e4d782bb058622944d789a716560aec15f82c3119a09cc22484af08da193c584816f02e22d04acf810309861384559888a968307f415d82bf0586233413989a704822cac236888b04b31c6c39687230fa61c7438a91ff1b6e47bca0a825905e62ee41118d3696130904257846d11d62acc27080eb020656a438e872323fe1c543e982591b6e505421084f0935f0aec15f82c3119a09cc4d3824116561124257846d0c9e0bd439687310e0e1c6c3ae82592b3e040c52a84c309c2145458480cb140a2acc4d74b0999322acc5ac49a7857e231415d82bf0586233413989a71682237a4d3cb2b05760afc16188cd04e60bac6208af7134e2c5424b80e525ca06047cd8b0898830afc620849711b9310615f88d5057e0b0c44488dd165605bc30782bb057e0b0c466827318f653fa595c2bb057e2cac4644b418c1e0b5c32792530c6213843db80eb0e36566a595c2bb057e0b0c46682730892193c59582bb11c60aec15f82c3119a09cc6208c8b092e30dca908b409917193c62080eb02060afc16188cd057609cc48f8c8b1816275c9fb88a519c348040914c8b85ae183c9a587230fa6196463dc5a924a1310615f82c3119a0aec13984f9046e138415d86490b92069c2118bef0a261e148d0969f186b30bc2ce8c3497df4fa46114b418576233416182bf2cea2d04120864f01d6040c92e95f696572cac4d5943b16652cae304863126821edc3da953b0e36468416b934b1b56489a139c64f194223dc13988c7153f243457388e112064ff4446427385d6125c1558273153e2c745958be795ce50e2139c8c701ca08fc5738f8b1f5a09cc16896a717cd2b9e44680cb11f92ace16482431cf6361a466c4930c9e19246ba864f08923c7455988cd089208dc9cd864907ee1722559c1a709220afc0628ab30b3a24b446d8983121226142c2940c9567235c4bc897b153a2412466c4910926069c5d2844905860afc15d864f17de123c63d846b018a2b9c49c88cd18822ba42c29244919b48cc3db87071566478c4664ab384b62aca63dc1a70c9e31ec193948506d531ee2248f1c95cf2b9c4f18bb717fa31ec6708c8aad5b088410e90a6ad5750844b753b58236556a5d2c1a7174949ee16692529aeb14146ba93b4993b328493d4bdb94aa13e40aa8530974b167c15f88db0b462e9415f82c32d564adc24b84950b3e2f6ca1c8c9c97b7282c64f8bdb2d5a3172b55cba505860afcb58859f0b465aaab58c49907c61924b57c2371c815ab619d853899c305bc6704ca1890a05740754b3b994250ec5064a5f94be2ceab55ca0911b63374a1d8c9c974b0afc15d864f174936ae0818daa974b168c1f18ba512f62fbe22485052bc2187c6bf815d285a12325d2c4930922123c2d1897912d62e9427080eb0206235c2d192330f6e1c6c5f7890529270b34acf4bef8b4624625d2c5a324a648cc3df875d174a524c1668bee974b168c5d2949317a55aa62f485e10bde17d4ab156a78e2e2b02b52d1b5098d5a8e05f811688ef10fc2768476ad430b5c671569f85ae489ab4ec6090c062daa62cc59d18b1597665d859d197d158e3058562a8d71834a354ef987423be2b11c5fd2cb90f5e1eb9622a72717c49c94e85882e3a12b12c3b7282d3c662ee8f189e3f19d478f432388220c8a5b7c62316dd53ee26c94fa84674a7411955f3853a58920c6c18d2be5537e01594deaba7188cae955bf823656fa65cc62b197135fe2668d7eabeb018cafa45738bd6178c2b9863f076e1702949c04d25254e4e2279392a52b18f494a4cb98c0632e2a87c6272a1d52561279494a8b7) (q (ReplayFast.packedGroup 6 0x5c406885cf23c61c3c3e08273058648cc319924f0b0a227c16181a729b22832139c1710b9e034407582c31332200c8e082730a2e124444849bb935a168c4d84517a3c61c1c396870d0eba1b64324816f243a2954b2f82c709222d14629862723e909ce0b880d10b9e200c8f1870d0db2266407582c304e6597c28b427381a205c44cc880301d60b0ca1c85cf13b226ec13989ea8a2f1924a1c91e30e0e1cb4386875d13ce05bc90e8a5527da0b1c64a82270c3e198c270851708462af24ddd1e30e1a1b642ce89ef2cbe324a401c0eb05760b0c4cc81710b9e034432488030922243a401d43923c61c14987920b048230044e689bb020a189c40149bba3c61c3439e824123322e1c5994999834e05c42e7824101a205b407582c3057619244cc8c211402315465d810523c61c14905930f05662c0ca4982c716ee3354313866309c212dc21e8491192d26660b682bb0c92168c4cc8bed2c662fd24ccc5a302e2173c068816d0c92478c38787c12892266463b963318ad26660b880d10b9e478c382930f0b3a05b407582c314061df40828cbe8efb0904a4982b3058e1b1466c45cf82da240c15d88f7058622340b880d102de1df417b938b0e5a173c975477d82de1924113825b0e1a1d743be851a932b2c645d5490d8cc61d742c94789a3324834914417182e205b407582bf0576034432488c711a62354464810502de4f5436d86d90f1e1cc452a82f511be0b1c30f86630b2713849174245864e399a0b8c2bf05862222060c1592c35004608b80c100460042068c90d02e203ac16182bf01a213bc4d040d1857e0b0c0b6817111aa0344313824505762324444878902de237c2c982bf132a536446c4995857e15fc494c1a711ad03460b880d1057e2312486c6430c9e0aec15f82c302da18ac06280d102e212c448640118c4e5a8c0ae81612a36057c0088390921b236c2ce88d68fb3167c57144b189221104235957926360d94486818109222a9c5518aa505562654550816f084e10dc843417181a2031415d864f0c8605c425887d9088211ac248957906ca238c486c4412a864a8c5478797137605841c8951a9007567c15b82c7121a200c25c47d9857605c43ec8910921b1654603480389c2139c3318c0a8fb30aec161817127dd13ae8d78632896305c415d8919057605c42ce891c82e305c425884910196069c32492b50b4658cc49942b1859a2a72139d64113bd05c616184b1092222541228241058609cc21e8171113e181431887b70ec21eac9ca85330a6a0ce42a9889c84e703ac161889882e35364122816d058605c49638a0482e30b0c075816d048a05c425880d10c921e244dc82730c62181450782b1141a58cc2d189e485631934321819f24ea14fca97427385860914075816d02e21e2432487bf0f821d7439995ab058605b415d88a482e30904401880513ee27fc166961724f648cc275827302e21edc3e080ab02121c6c39992a70562562c9be478989ce49ea2c9c6330f7e1d7432492c12b6a1452272c6d523fe4c7210fc16f0e5a1cc436987730eba358c25c85170132087a25ad5a705e912c616184b1048a090425a81a7113912d616184b5112112c6258824501a2031432480cb02de585c2728593034e23b44bd86270f12160c9b295b525811e260b7961712f653644ba46819276167c4be45939256249498d85919246167c49644e58a9626bc12084b58b0a4ffa258c245048205b407582c312be24a444d810504e625cca6c896d0b064ffa122c16d12060b0c07582bb11ee09140688491096223e432488e1111a2404313816f09ca1384273890d255e198c48382c70969139628a87871cae1e2225ac583258112c615f88c6848b0afc161824481a30b0c068888d0576034447b826902da1924481816f1c8a0b1cb0d8d0281a303ac15d82c301a20afc25884b52856266225ac0cb1596041421e82430c1218c43db871b25a60adc2c988da896305b407582bb0586034430482bf0c9e192431887b70ee612c496984b51802273408284bb0b22301a25ac64f05760afc161816d01a219240758441096a2472258c439096a12c4a108c228963182431887bf0eba1edc38d84b12bee4d2c163961b124112c627289d1139e12c428a44e5820a245225ac62b018a182431887bf0eba1edc38d859d0b3e1a0425a84e5020a30045f9931b1831139613482432bee0adc9a582c70b2a139460187d917161452272c46b03020aac6569084896b12d416382d709c91a064e689d31b92272a272d61b114912d6304888f0c62046cb4540d18486182423681fd059213948ce8e451f261edc3da87c101522ee438d87730e221ccc35d91972bee09dc17992ef2502019c08d8681043606149c881ed079612d421e942b01a1139623682c9048646747228f930f6e1f040548bb90e361ccc95c91972bee0bcc37080670426046c34080a1272213940ba4a9d85ea4dbc97e49f195fe49344d249bb8be617c407e80c293572fac2c28c18933b167446d499b820a032c670499789322faa3eccc1f15aa302ca9d8c7a8f2313fc4dd458f8332069401344ff9566275c16b89aa89df251406588d2848b2b9c463421f87e6103c3c8416d81d60b0c15f8497092a123c5ac84ff02da087c12292c7111909164fe8b4113e231ec4e3421f934226944cf89971336180cb0b927b0c62) (ReplayFast.packedGroup 6 0x23cc507c5a514cd276e4ed9438853748fc14d47c380861f0a506ca0d1872167461e4a0d8b46167c62d47538c421d4c505c1670cbd281601094d4940345d48b784b3209927fe62394fd18b927c625489e98c3e32724f3c0d92a95279603d84dd1bd205540a849df86360d0a4ecc4d30951274e33b82bd25d1274621d92d2939b476400445d78876175a4e5c0dd2c19266e2668dcc933310441bf4997a2c6433c2ad9158929f0534737814884db19cc136492f81ba0b04b0689018bea099a47ec0472989065e3b6819691ab23547859173230123ce62d85a114c923569d88ef91e0123160b2816327a1226e1af84d926d5118e2fe951908c648c2447c2e91a49222eaca80cb22ed200e03180691e911fce303969c8f4f019c03180691ebd1e468cd846a8f131e2480c841920391e2620e841720491df631e85f70ef7114422780268ed317c4595471d86f63d1a0f6c185043607b238cd5bf14a20bda385c3b306e11a3e02b94df005a000a2b3c0a50acd173e032874c8a2f02740258219083e4aa228ac215013a0004aef45139876319c19f8c7c89ff02743d38d4689f31e4427f89c889eb46bc31644e58bfa339225ad19d23465052258c15b0cc5116e1759122888f476cb0342f7805a026c1844273873e09ca159c06704264b72139ccc3005e58c2122c06700c63d7210fc4d50866048a0b8c2991bf105b61518a168253111422394f2824b17a42f98574824710249d2840481d72a6c54a40c9977a4f1a063c6492ca900460b882c301a200440d38512802305b4068817112e20044068817101d633342ce81a7198d0046063810305660044065868f02de03440b8864f020a03243b487610db61e1c094806b02462ea428a95370a3613845db842308120914206412382e2034427c8bb70b3e2f8a064c0110566032c8cc40c785660044065868f02de0344075817102461b548ff8763233252645e74011802203440b8894e80231a3c06880eb02e2116c00880c7020a259a063c16f0b9e23ca008c45b08821a3c0b7816d01a20b0c0758171056609cc23682bb0c9e19240fe86270302124400889670fe625fc3fa892f020a200c06280c9018e11ac25a9385058e0b2c4c38663237a1384242903709ca087c7eb8379024a0bdc04b874288b705c4068890a82e31a3c159849308b6145c0b884b109ea032c21e84590ed21b6cb2f8b0d11c113d658688e4896305bc11f84f5096223f227ac43d096f032c8c4417182e2145a22dc0eb02da0b0c249868f056607f422d89f7191e2f1c24c8c4d1116069c65d445b8926240c22d89e927be31ea22dc947020a11b421e80cb13365264382870d24164c3c36c873d1ab612dca498d6f08b610641f58033161213d43bd869c8d1f03ac15d82c3056603443478c1d139e2e542498c01034e306444589968d1f069c068868f057630b42ce8c328d1f1a3c15d877c8d1f0aec16182b311ee4fbc63d4657a0664662258c1050b9d0ace32b816d01d60afc16180d10576193c32189a5160e2b4c57f8abf02de041415988db0d1e1b4c38d877313e22c0c91480c515ea12c4587468f81a20afc15d82c302da0acc56989a5160e1e1c91742b3857e0aec0b684e10c9203440758aff160e139c58a861f0cc60b1c16189a515a605bc70b82bf157e0b0c4d281050e361dcc15982b50baa2e9425d427381a205b407582bf0e161c645838aff04e6138427392af162909ce15f80d10e161c6455f827301d62bfc08282bb15a605b4583816f0d1e2afc56982c7059a1b1458a471982da034416180eb0e1609cc31182bf0576192438c8b9f183a0904082888f2cea302438e82b3058e1e242708c250cc630da38ec71d0ec64662447c2bb01a21c2c38c8c330b3a167c61695dd17f9200e900965e8e3309cc07580d10e16259c485810502da25c40b79385096a499c4c3470b8e16195c139851705761c6440180cb0ef9200e63d877d8926244238cc51704e61c2c32b816d05860aec38c91e3020a1c14386930f0db2524c92694d911491c66139865702da032c24989470cae09cc06585170e1604140b78493270a53644a8470b8cae05b416182bb0c9223dc24994d928b22a7a32bc2bf118e0afc15d88c9057e05b413985170c92516446a810502de23142e7c2c90e322c0a28bc49904e603ac15f81a70926234c480894512c2222c493427381d60b0c13988988a27282c2ce8a1084e70b0c06888a302e3126415d82c302da226c4478493034e0b0c15d86491122227444a843d067e115c2ce94212b9d034616182bb01a205c42e782730a2e144c0d389d30b0a3a02289c0eb0a2e09cc0b885cf01a21c2c74082bb0b06161432b877d020a144a3bec1a71831195e15d81a71851144e15d8649034e536411b8c2f0b92170c27384230b52144c32b87848e17145c13985cf02e203440b680eb0576305c082870b0b0a069c610470b982e1c2c30f82410c92478c97f87050b9a482c98784b72b6a0aca385d40d184d145e0b885cf048203440b680eb0c92478c382920b261e145c401877d281a491c2e686010e1604141598d6b096e12ec16384e10b2a198c66c477d84e6160c32480eb01a205c42e785171006478c38787c10e0a4c3c905824102da4d0491985cd0c021c2c08282b31ad612dc25d82c709c21654331877d19ad200e8f1870d0eba05bc53993ec8a2f))) (q (ReplayFast.packedGroup 6 0x1224aa293e08af715ec62389310b062602623c1250af60674b2c8ac9035a466caa180270c5612ac31380fd188e0b1c9a64c53913e05bc4b64c4d8cea08ec72049dd93ba3114a1d8ad8988f494c27083911b8d31062cf88da987b329c2a942fd8cea0b1c17e8c79234930eeb3485a126d930e60138797186f0d3c2a94c338c4e059c9a64c2989d248ba2bdc62b095618ac0929275009214fc2fd857b095a2b24220951107b254e431f8e4100c2071c0c7457b8af649d260bd1fd2a31049660b812514cf140c5334a078e6e281a53dca7b0b4e3192548c89d127201b445d49e18b3a25f223dc5b908f504964f08c170cce18ec0928a911866345c2488c0994de199c21881d306a61f1400b94ce9523278460b86670c7604944d785850b06336c6048d170b422a42604cc170c56223c2514a078b3e31f24f0cc17181204944f08cd10b0626bc6698c330cce281ca21843109b2074c1a9963317ef005ca52840c940f302409289e119a2160c61c49e19812305c333812517ee281c504858313c226ba603c59f12712fde60b8c0917ee18843338c3b1852301c6594c29985230dc4d786210c0a05bc333938b180e167c11387c518d930a63108667024a30a261dcc1718122fdc61b8c39935e12446194c378c42199c0928583111e30a66588c07a33e1efc3e0875d0e66307a5fbcc071812305c33381251852160c5fb89ae93c3517cb1989e0986718ac253888f182d2fde615859f28c258cc5fb4c2d9522168466d4c09982e16144d7857f0cce04946049633184b168c2ce8c84984747f4a964c1fa45e56d490e4c17982e25ec60f88d70346308645d85a112ed307e9638904982f15fc09289810afe049460b88d90346302260bc57f258e241a609c4cb0ca1303e0ac95029813169445e4c0785c6370c092829d047607bc0ad8e790b71300e220848c980349b4b024bfd8892549a5f7c3bd08d50c3e55e830e8ae717f433a82bd09b605e467985bd0ae616fa5f6c443099a2f7eb5280b3098d2f46abb85a9234a0b1c0be95c6979f0574b224bc7831e08ca5cfc5f12d1e39f25b2cf2119052c0613a963700192ac606f8bc693570584263490f880a2f7c20448cb886655d4683447b8ce635ea092c12508f62e94465858511ad11eea6c847a91f3180c2738ae48d7f24642c2890e8b6f089c2e1447b824a11ec96388f888f704945fa4479a46211aa092c125038e0e2c5e88d410b6e11e42808507270511e65cf85f10716546a146cab10b0a2aea092c28d0d7e2d945f78bed08f6071c5e7812524661ed43b591a11602180c31291a529560b1c4d584790996130426186b102ba55aa5e7c4e1024a49025b2c6bf17de2fd45b281258b5204925b2d1a5059a23e6482858511f1248631584a8824b071c3129263024a15d42bb85dd23511afe35f8bef051a11eca3d8ba514491afe35f8bef051a11ec490849b12224fbca1c49218d7e2fbc146847b1802248235fcbef051a11ec21a86bf058e2f3c5fe8b6524652f3e21a867302ce4af235fc6bf0c062fbc146847b1802126c5e788cd112e032c9fa4bcf97de0a3423d86bf1802126c4669259179e2272600c4350ce64af427092410b52575a35fcbef051a11ec35f8bfd89362574303895127ee4fd235fcbef12ba2fbc146847b233e1edc3838435038e19cc95e862502ca0a5411e8256851b0a7411d8d8b2cb6394c01d829d038e1894a7886bf051a06ca5f7c2e90d892e9614c8ba497d34fe446d4b01981e16145f4447b960211ec607859d182511ee5fe8b0117de071c23d4bfd986a2c063158b01095511ee91987b50ed646843018d5f28d613a4163847a97eb25ec2c2893096032fd491987c10e662ff416391a505e616a41138b01076e17125fecbfd12ae16744ad4bfda4661ed43b591a10c06587c0e3946b09d211ee2d48b01024a0dccb1680ed08f52fd64bd8bf18b3a26125f6cbf10b0a30ba5d4d49b17510a3612782e305192fae2d288b497cf0bcc396872f0ec21ee42a68f2a97c7085caef4bcfa33e1edc3b08bce852f0a5cae84bcf8a9a47b25e3c0d7004d11e631284390be217d4ac3829506e603b423c4bbfa63a37c49be4bb781aa1e425d5ce5b05e52ea6a768a5a974b071c312824926851afe12486bf29e602c41484b9f838e31a225bc43b096d2e3664d8b0b2876281a5c5c44b27592e1e05980e280eb01d41b54ac385ae2b0c273810523a92d6668b815f253a3c94030816700f60f743bb4b4b857258a25a2c675047633ca599c2c300f613740a74b2f8b3a2d2258cc67702fe33ca53fc2d70486180c25a919d28361edc3da87c11bda1c6c3888733084240c413b937d014229fa4cac995165e26547938b8c932b26541648b191695032606483da961f09040f28b0e965757c43c84b158a124f440af93ae961f0f2421f8105241e12ea584c44127592c1e0618b6d004d27a628289e89607402476d912522463eb488f802d1c792bd657a8b0307ce0f947b54b03a2560fc47b74af59ee244ec1f5912c95cf084c8534ad38c7656e255fc15f2c352ace0af8cf2954f57bc1b54aa58b4222ba3e3c7c70e4e198a551c15d2bd52a7eb1e91a891232a7c44849db93b62b5a550c21727d52a7e06588ca953b0d044914a9582c61232547c4fb2bca29cea8684c494cf188417493b294cb168446d4a51846e285e94c835c91e7) (q (ReplayFast.packedGroup 6 0xab411b862b024a0a4c06884410c460bac52f85fd055623b470586092ac618c410887b525ae1c440ef81b5297a09dc121828c8a730bac52f862b03020aac476907f28560962156c2ad08c718ac25542ad8192362c14981cd04720aec33a8f1f29b21614ae983e1055a345c26d809102b20bf45ac8cc8855b03246c59577039a08e415d867505260bb40cc81db034a07ec108807f09ca1a0c04881590cfe1a540c293090f190326231853903560a4ca6c92750c561a2c29f8b37091e52cc0648bf50a7e2cdca6c8125055a2dac5568b75165a2d5c4dc8a3f161e2e22156c53f166e04941568bc729d2286a064c4d30886588406444638a7206ac52d862b0a725364345829309560494a6c82eb0c560aac0c092750a7e2cdc9388ac90c4652ccab38a2d2c46118c11e96a3055a3d04452899f1392506c4eb4a5b8a720a4c11d853f166e5622516c441099a3c724cfcb570b4e28fa29cc53929b216142aa812511da182454b86310f6e1c6c4cf8a2b94fe24124cfca5b185638745cc4993a84a39124c4cc0712ed032626984430192131a29ccc0f18ed0a4e14981a7052606ac29c479f95ee50ac5b04539a9b214e40928af328562c749638b608a730a4c0d585388aef0ab42ea8c0a855b48cc1568a1a8a730a4c0ce85770ce653643cf862b0d1649d419c81251312264c2d4899f0fe614e4a1588db145a4cac2d08a1e933f49d4024853f0c462dbca848bd1187a072c1fb85c4932714e4a1588db13262b5456086bf145515de315829329b21a2c3cf812524ea0ce44cf87f30aee16a429c8993145b311ca15843b15f5264e25a942b132515de2e181cb0aed267e315868b058a0bac93a83390a7e17ec311960b1afa57bc61e8ccf099e26222bbc5c1076215da3cfc293034e0a4c33a812529b228b411d85c90846370c2d481ab033a267c3cf873714f91e7e617942b15d62bbc3cf8af6933f0a4c93a85c92bfa18aca6c868b0d8e012429f81250c462f745e88c2f28562bbc57b899f156a2b0c5764c2f946a16845af4a2d8526069c33a829324ea0ce431594d90d1604940d5823b145a1cdc29c8bf5a856286a516cc670526069c3118675052649d402483390c565364345853f024a06740d5823b0b921b1cafe8bd117ba262629c8989144750ac46d49898b4250ac5158a231442285456189888a7328b429c4bdd8c4649d402485fb0e6e0da4ae995ef039e08ccb0545399652236c29c89b4945b16845168a130a72262a5e8c5fb0c7a11243be95ef04a630f405f8d56965f19cc39b4a97985e337c54b8bdd0d7f07949044293a9b21afc0d182928d7f2fd435f8b2f2856235a597c12511d91afe35f8292941f05e4ae346bf941e18ac11b8b2f0d7e12d42d485c30ce612b2597d2330f7e1d742c295971b16108c17e95c702d6146c5e88c58941f16140928b2e85270a4c5079470852730cc50785550526303e6078b4a852704941498c7914b629fc5254c798b4230ac53f8bd8941f16145074c3398ee283c6198ad698ef16145128c33824a50ac14942e982f233ca149ca390b422dfa092c12505260ba46194291839e076c14842e98c42199c93c82e9269a05943314c3398660a4c3158a67095531a60ad81ee98cf18ac251474b8a7e1d2c19294a897572eac52947538cce1d4a4c6d2bf131930ce4478292931b141469d4301846a274a17cc2f906010a4e0928293131a34b421a9279186619cc6064c33869618940e381d7186531961608da694bb132c633498d824a069c4c68125052631943398c0d15922972633c4fd0a6111e600d836508f131960928293131a10cc5648a5d162e160c62ecbc71259316e1628cca962f2f1c54ccc850b4e2a6252ec53f162d11e656485fb0aa617c42f585e508f1263609281a7024a0a4c3398a5d0b8218ac345898d0b71297609282930c561a2c4c68a5c98af09f467f4a5d94ba2482619c0f90521297607f8a5c978f167c2d088b0931b189493a853f038e56341a7898d2951117622e87b6959b2f1c0484a5d886636d428f8dc7072246fc6cd498d8ce626342e4937124ea012429f85fb187a54446a7821e931b14fc2198db5187a0e34a87457b81aa5832149c57b024a0d2c07c857b024a0a4cacc85e506b20d2ca53802324f212444c68a5d0522076c5234a5d839e291e1cb83c4931b0a4c2bd8125294e124465c81ab034e18ac6198423148d0a4e09281a70c56129c31581250af630cc1a58a5d131a0a4c93c80fd0c4e4d340eb9541076e059c9f8498da4f2189c1a580fd0522371400d844d02b22b340b3951b131a02041db8d970b82191c0a74a5d824a069c3158a5d094d117661d845c94bb04940d5857b024a0d2c22680fd0c5630cc62b927901ca030c0818a772466286c53e87b7287250ec38d966926da4fbc52e888c959b057c6e24ab995720b345664c57869649e414e823b05c64d640f782bd2afa055c0aa8b4f01850a4e2bd812524ea18940e383b30e95001e116800705261bfa5daca1b258e2912523ca1b14da29dc9638ae5176a291a22ec76108ba29f256fc6310f6e1d8422e93f515be236a623d25708ad302e91987b71b9e29f2574cc4115d12b5660589d728762b52619c355086206b40d38ddb0a823ca403e96730a860d2c93c84a7188e315461993f098ab47942418112988f129c6ed85410bca17ac2f885fb01fa) (ReplayFast.packedGroup 6 0x16e22bbc11501ea09640bc95c702ce058c0648d8b28f606940e695a50c460e2c5cd844d091903d607a899311b615dc3ec4993824a15dc3b8c0fb0e1e1f0431884c98c1218145be40fba63a512c59240f584b213245fe8125022a536417580c907ba024411b8259058613241c5862303320694a3d81fb0422264c2dd877101f60f0c07a477188461dc207ac5550bba52fc07a40fb8ca2050409c816901f6009c1298b8a81eb379c7088cf91c2a03d47044993824a03241c58623084650bc2f8854701f612343b8c4e10ee21824a50879f8b3a23b23b8c63115ca1edc3838a2d263a2c12264c0c90992045207ac21701e91326a3d95a484b304540648237034e13243339633096a04540d18115046e03240d384c90cce1724211963329b251ec4cf86310f7e1d7409285771326146c12c942b0ee1132608a81a3022a032426489b308620394092862b0556045411b85c50b520324a3d81810f3e049468191a4936704540d180c9022a51ec0c0862b024a0aac07289b30f3f1e7c45292e51f3126ce30181250c560aac4d9854d0b3a4db456f49b381ca060495b8f9927ea09624c9d44319a51dc64dd943b16b51c4651c91a48d1310c4503457f846e4a6a2bbc57f1849132611b94f7096b12d40cc81fa896b0aeca1f445d949e2cf208ac0c9022a1244064811508ba11e425a85771811117608a857701921afc24d8a6d024a15dc06484b5022a199c264845d2b3212442bd81ab0d7e179409286310f7e1f045298bf50eba1ccc60f89da899303242bb81150d7e12d4092965304761174acc87710bca490c21190350af613845728a6c88bb03242bb8711022b1a240d584b501921a2408a8d2d0696199c21a80230a064af44c884950aee0e5ca678339024a15ec22e8630822b18ac2538689022a03241a581ab132612d4226861f0aee199c2648d250a1603ec163848d076e17241138bab1435132621884dd06aa1f14b4694cf18aa005a08ac4b501921a2433389910696008c1ed8993022a137c98f81ab058911461d9848c822b114428481150991264e25a862b2486129a4c8c43106aa376c3e293710a823ca2344c9910d1212d45138a6e8d1356945378993096a199c06481250f8a089c69282c717521a244e44993a48612d24c8ca6f0aee032425a89912ca6049433387c5092a089c2bd8503145205ac9c58ba8932329bc25a80c90cce1f141138a350c562644163961b094d2646092899117522724a318be71325267e09286090c0a2d744d9943b155115ee302899e896b032425a8a5b08f229cc09281ab15a250ac47a447989b656641ac84790be215ec3cb4a738aee03244eb8a5b03562ed452d84b50192376c2a0843109ba5a3431584a714e32ff41f04a5b8aee296c2bf8c2094b722f42d0897c9473049452f857f149d12d60648577096a275e3398435181927160928b810afe2e12388ca6f0d7f10c424884d906a62fdc0e944b593ae29dc4eb8a39024a15dca5d86310f6a294c53687110d7e296c25a82d11c8a16ac2ac816f2b0a271252dc6310f821ccc09289db178e295459449db935a167c4da49d7947215dc06481251476276c51e857f13ae2e1251eca971701276e0648a3b086228e409289da947710c41a5835500464bcc7944a398aee2aba51ac0c929ee29ba518c23b2cc915dea6c857693cb0d6c1a4824c8aef03242bb94a714de04940648577294e10c4a7b89e4945f17ec8fc49e78352066c4f349dd822229cc6bb4577a9b227745179275067206ac2bb8a76945f277453749e78582279c1268266945b2f545e94a07868e0e241e249dd93ba53640648431280604944f2c9c913b6275e4eb8c3493b7276c5d449dda9ee03224edcb791391275e8ce8a6f0f6a10c48d089d7044e17142d4941528e62a5a4ebd19d0f821ccca8082f3152e169451749c9939228e42ce8a3c939316842d28b7e93734cdc11546c585ce1b12149ca350b4a2d6a064c0c90526068c552892c852703240d18292933f181c3048b68852703240d589da81930a4c064899f15b215fc56b81a71371267e4e481a7135e0a4e06482930b0a160c58581a70b0623ca35fc99f1532167c5388bf90d7e2eca149c2930192069c2c1858512e91cde339843306be1cdc9b891c68527276c064858313ae182458b8293113603149fa49d78b06275a4edc5830b0a03246164293852626e44ed89dd058618ac26b8a19135d27763158a31135d276e4dc82930192276c622857f034e310a4edc9b9052603244ee857f034e276a149c9b9019218ac4f282930586135c50c86730b0616140648cdb046e281a4f2c9b90b0616140648a2d147627940d38b0a9477160c2c281a71935279631589e5146317ec345863b0cce46ccb5749e58586160c2c280c919b650e42cf80c513ca31f2516c9b901920a4e0d382928a270cec2894a278ce610cc28192bc94334c7c34549d7824a267a4dcc9b9143227264dc942b024a2d242d08a309373160c06488f3024a03242c1942b133f2e0c2d08a3a91e7236c2d08a268527160c2c28b8c81930a4c0d380c9135d06860d0919a852723cc06482932bba3172479c0c911e509de27d815f2765032606481a7019209dc3398585046e1cdc4c442778192069c06481a304ed1e362fe8b08855b593477a8ef1074e3bf2146d54d1dc20e9489942778c5612ac2c280c929b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xecc1e094371ee644dc77182dd2279092e2d6947b049606ac39b49218bfe319239bc5ad28f62ea2125c079010a18ac155891b0a762ea40ce824b12224cec46445ad810a5692125ca5714a62e4a042c08511e2092c0d3808508e71684454424b810a23c43cf8085810a092c0d581a72856150c50d424b810a1cdc125857b00f218b449d8473124228f42d6853b09b6296a490c5ad139511ce49d808509b61cdc125857b0c560b0c49081a30556281c51a80790c5a16743da89750a76264ca3383b3201e11cc89b4a3589b601e4316859d132625d429d8a34940f281c1a9859d2911281e03c862d09b6281c29d8a5b946a264a49dc0850e6e092c2bd80790c5a1edc383893b0b5a1dc44e5c129139516b61a98a6e810b1cdc03c8085034e16b452d85a11159296e315849b030206ac155908928562226a2e88888b5b01e439b80850c56126c0c096ab211206ac155408594b616b40424a5b92ee52742d6c5ad0c5601e439b81a30556126c0c08209211116b62ce8a5a86fb14ec2d6837d0ac1296e0d180790c560aac39b947b03025aac8444a5383ea3292527c395226d235e31687b70e0e1674a2588d6949716845404a338c76199c68b4a2d8e0e512a503c59d196124ee125857b00f218b43db870703461dc6a2588da8e6f1dc449d862b139228cc39b84aa927718ac2558771145a288c5528a07145a092c03c8a230b3e18ac1558ac90e6e0e4c49d913706f624d251ec59d12e928e62d3893c946b1edc38387b52472519a516c1ab0ee22724503c7710496281ca3080790af618b43db871b1457167445d93551209289e2d08a4a940f527c3b8c1a70c561dc425549dd8f3e23c23b8c9af034608dc125857b13ba16743b888d693bb19cc03c862d0f7a1ca44bb895b12fa0dec2d1893d2b2210cca2849db8cda525a08ac5f502291cde2a1873688ef183423b43358be20cd2002c09b0009271621991c687af133c1eb49bb8a8230da401c065100526ce22294fa933f04fc23380e48d670144359401980960062499c0511e45025e04b8a848d0b0e9434242dd87ce0b7238bc0a12d090cd619a81b680bb0174562424b80da05a431582ab0e2e529c125899f11e2167c2ce893316a1267ea5381692856264e46d8a250b3e1674571893386a651d2490d5e31545231e4539355118d1c5e03685fd02d218ac15580791c4212ac9d3824b29b21a2a036c1690c560aac03c806d01ca1c5c7db84a726da51ec3ecc5a12cd11c5e490806d82d218ac155807900da126c0c09089294e1c46b55859d04132274a12891880db18ac2558169041218ac155807909a601b4710867304b30b146be406d80da0824042c59d0b4222ea036c169041218ac155807911b618cca4f87b72bba06b43838085117e512c7b989b500da2d4a104c62b095607f42fe81690c560aac03c82370ce617242e18e21220614ac296851f041242248a38e532a0a43ac0508ee30ade019c109804b267e44da077c0dd0546096407745d5a2ea46141cf8f0c8ae7455c777839f229d14e61ed8bec896b0cfc19e893282d3068c0d58ba502d1092ea6c824a84b304a4a7d89e684970bac03c8b27224d05a660781688363112c24641698aaa53645d489c902d206862ce949c82d328ac51e411584962ac45b6824c81eb0374b0681b1034103be16084d7054605fc4e98b4713ce08d400f808102be053a064c243056d01e608a81a300f203d408a80c9024a18ac11b80ef2b2e590c2e481a70cce06940cc919b055605a412c80d52c1a0f04b324259819204540778237024a01e4acb81990b8a03d42e481a70cce069412c8647297616a42c783490f22031431887110f6e2714383921515d105a6323863f066e47f40b481fb287d05a62fe849106a618a4a8c879081df032408a8079086205a4abb87d901dd05a608a823700f20324092862b05560f0cb3240d1842a577a03cc115034603240688431022a03d426c8353081a01e48e5812529b212443f994f728f6529c0cc85390f22167406293f511b5034608a81a3022a03240689643046e17142bf85a90b92191cacb80f5294e53642aa81250c5606940cc919b055612443f9944d0ae62c040ef83c10fe6466c175960d018a578c09d813302d218c427087b7248212d49fa85d30baa2b049698aac8ae718ac15582eb047a094c05a80bb017e54543c883b3078218c458187b714be1c1c2ce8aaa896b1c5c5f4433781c2009c1a4879081a3045407a80c90346034415d8d8b0cea03bc26d8b9f2b6e15cc2f1953301aa0734a77858e81df08dc25a40d181920454a3d94d9084603d42fe812501a2136c24881a5173e1fcc0cc919b1cfa03542c7825307120d2419b83dd13ba1df42708ae501dd0346092811529b20bac064947b01ea0694a268199233615fc32780d117de06040708bbd2bc602cc1ed816917da143212cc431046e58ccb3585c481eb03d412c8a51022903d608a81a301e915de2f885f30bca030c088c16502c6198a07ac115034e045411b80f50b8a16a42e486670c8e565c12c81a5019251ec16181990aee04443bd84c71aee0f6c0ad8023299915de092857711b64fe43019233234a49043da8ab92342139c5908aca8aef04942bb89932856168c5ab49938c0648cc96392410f6a46845168b212ab915de52f91a512f503d608a825901ea55dc2bb87d9acfe) (ReplayFast.packedGroup 6 0x99408a864f125d28ae2348a2a84cb099408a4971964e25c2511c1150c92288c10fcc0f057e06ac10041a9835606a41b3836d064e087a56bcd2b239d2b560ae8165275d2b0e25495fd17b632b2497c12908d50f4e01181b684cf15245204115822a303c49785ff00da19cc1758ac315aa333c2f185ef246e099caaf80dd07a612a40ec87c4958b1dec2614ac3925e1254607892f0bfe01b424b955f05d619cc5618ccf0866296c04883d325ae353a561cc0f125e125c0d589af00da557c24782eb06ce0cf488e49e79d522b14840492f8346279c0d5892f1586516c53749e78346303c08a89e70d1608024f3d237158217a4a7045598ab2155c865492f981e0bac08a892f15c6024456b84dd13ce0c9497185bb08092b5e56b92370c2e16e2571c32d13cd24be60782eb022a2b5426e892f0122375c97185bb2a56279c4dd8200925f2b5408a892f295a178c91b492f822a2b544f38327125e12b421883c5094e16e40e795d295bf16746664ad997ae309c1648b7a95af068c607806d14e92b560d18ad495a32b445e24ad5835629ba04bc41d012d2b4659a82d7163e2e4a53dc5830b0a326a534ca7b0b46169453449019dde457c1d19156867b0cf464f833b067e320219ec33d067e31aa100c06d01d5045608a8201094251ec4804ac381d6176e607806c8403303c0d581a30bb606a40cd81f9246e178c03e8200862f340c17581810a1a549418b908d21de0794b5542019a060bac0c08a6f0e22375c7a6906f099e080418b4971acf225c2548cd0312e30bac0c0820920fd176e60781a315850e4e4b8816f123d045672981a3022a099c2f492371201045608a81ab145624042ed866f144611ec48085db0cde288c24b81ab181e04540d4944f01c6008c1c98a0d05d6340c2b98ad112ea2a444ab837b1ee92b462c089e094b718f46094901981e2b0a08ac1a30bb6134c52d8901035604545374a5b88d2176c24e848f09a6303c175867300da557c52d83d31af9296e2ed85ff135e296c5374ac5873e420a2edc1a30bb5295e17581811a060c5c34685a11141176e560819b035606a452b85db136629ba561c06d1181176e0d4807d0356303c0c08ac32606176c56284ab1b3e10da562c06d09264f622edc2eb07a657ec33d85db023a13e2561c46708d206ac2068a6e958312942568619246d2ae6629891a918323044c14ab59306167c49f4ab1a356077a556c16302ce1232443c59d12f10c5e4548887115622e445b8ac3118503be72980ee8573325c19d8c7485470cf419f8c6281df0ae415180ef047619dc0be831681df0a8c13780ee94e3190431e80912c1629c2077caad260203ba4dcc67513712ab62568c4d09b236ca555c4692a612aa62598f06954b428c1d1909a954718f4abd4a99a50e2ee2152cf471cfe0e7c7a28003054a04747ca4a97a7e62e2c0134a7f9e723fd40ff900094fb59b47258fbe854b3e741cf8f9e846710141b882ac82db008c1b640ef94fe08cc077816d054a29f2547c4db09ba0d9a53fc23301de0a94497816d82da1292077c233095203bc2554233854608ca52dcccf1a0e10cc3588a5a8467394c1194a7d8572481c2f4846904cd29de53f8ebe846729dc53e82b9169608ec0d481a300fa08cc6654a7794ee12aa52bc24d14ad2406480846a950b13642054a81950215642ad9138950342fc2ab90c894ff42fc1d190c294fb394c25482a514ef49a414f8a3087f30fe421b4a73a24a403413890c4930b256c4b284ed130929c620683dc94db008c00f80e29183168446048d5805a00ac0014177813605da156c2ad11a9296e355869f07361a92146c28d14b528f69898a3d26623b8208ac469069a045252dcee322860e8c89b4a579562099a529c4cb151d28f6982839b1db928d606288cc9457011c9ab802301c5288e30b82a70c71281e3cb95432545272e1f08d06932710cc49dc50322cd23ee1af84d92af252dc0208791033e01f23cfc4430f3e0c9c26348e39c0a151ca9c48d78c0a181c60848cd9a8a266a464c6212b61231eb1a8972914f524c9da91e29113187cad847d986be266a08ac11504cd1e7e22195568ee31674a4547378b3e23ea136c63d099609b2304c2eb1c1516569f7891088e7036c06a87968487179c9d9406d80da23c4121806d08e5090e03681a70f3d01b612181ab00da1654a4f45ad982e038a2cac1a3048701e4304806d0c5a1edc383877080db01b40d5824280db16542d687370c560aac03680790fb218ac15586090c5a1edc383848f03024224a2588888e6f01e4304862d0f6e1c1c39b47d981ca1f647db4737a89623222d6c1a70485165612181ab0c5601b412181a7033a07e403c82ab21d6165489e940914e1090e12185ad233a1edc38d81a3145516b60d18ba885bb167c5d8424380f2182446b40858b3a301a036c06d03560212036c06d11e201b4511408580da527c3158085048612a2036c0850c5601b42544243a8f6129a036c0850c56129ca3d847300da16742d08957034e22d2036c08500da05a403c82dd035610ec8ce87b70c1216b412192d3267a14dc4ba45ad8b3a241216ec1ab119901b6315806d233a1edc38d808500f2129ca3d9307118d092e2d088a680db021431584a911c60214125806d0c56129c03c81690556388470f81190aaa4e9ca469143175249d4a0181ad0102)) (q (ReplayFast.packedGroup 6 0x6b461c4aed8b56236a575c62524ea071c3a54ae984760b946348e7895c70af41884ad983665764a40434f869e0d8caa14ac38586530a54ec25117f52a6e07f815b169e371a54bcbbd136528ae11d8a2b26b216e4ab94a91878211aa47ec4db01b623f4b064765867e1d9253dc5f52685295e12880b114ad29ce5978a4d86ce0ab23b2c37b0c2247b4901876509c21ca4526865e94db1ac4997840a94af071c5894a4d8b525642515c1ef02ae507a511c24f03864d0a507c24d00d9281e085928893ff00f41b649e989ba01dc9f149e5812a31ca495c199034a2edc2c7424d81a6093217fc67506a64d7a126c0790499099e18e9292849b091c495824d02f227fa126c9e5048e24ac26e82bd0c56099c0bf867509ca58244f491b11b0a09341a9806104de0bfcb05424d89ba4e6c09d8157049a102c255815b23ca300a133ca0713ca24ac1238491057a283c33a826709c9283e06d93a0940f281c5a28246940f091c15e892b1446031450787f30b3a281a511c4dd2a65283e4f28ad3048d281e46d85a525fe29324ffc07b09ba58040af95c693d3178c9f349e59256279431594f709592796123892b02fe28a411d8167163124ae4958247136b0b9cb3d48f18b3a23c2495d6792aee24ac2d48247234e0b1c507455fa2ae157c866424780da091c2c2854b135e53dc49742478b3a034c46d89b5125e06849838675057650ec5af8f1f09ca2ca41238b70936b26d498388da93af008c5c549bd808a26f407049cb963657624cac2c71191264e3db87c10e0e1c6c39988a692e3004416249418196096a389ca2d0e2524be2d1892e9273108c9d5492f8b3a24f2495c5a31281248649c8949067624aa289c4b50a2523ee578921516b5238626a89928f3f13343cf437d8c220df2451c15b02aa1dda41ec9b3160d1f66069928a8f87034c41e4687873a1a1a15cd31528a623e2151c2a305711e5eb1e83328ed30af496f471d834e0b12277c4ef113111ce2f884732c190d961b28351140d1b9e0488d168d9b2a5c01385f5071a123235fc5051cf10c46172862106211a360698a1a8bff032c94794010c590e161c28ce68bd32b444ca837b08b9176e3398a5a8b5b19dc52d4573855a0f144d7432b86560fa2280ca05032511ee267932883db1b3437381ec87d3475c69043d7808234ca1c3c63b2ac50d5e2f98768868f031418bc7d911f506ae3cb94c08347199c4c84115838e03fc58940d381a62c3406994d3022903ae44e89750e3a255a069c1a30356034c0754299803a01f20cdc1cf051505c619e89fe82d33d1c1d28e7e82472c6c195854881bf056433140d982be058433140d38346034a06bd26b296d034e0d581690bb6049414c8a6f07d2034cae886bf09b2189c12485ff01b2037c06b930300fa048c1a6840b079a4b2a091c19b004d03664d9847a81a7176c1f48a6f024a0a64069812302e2248406c849504cf01841e6412389aa10cc12485ff0246099c5158a6d21ce0c5c4e540d38bb60fa43138a6f04920a642ff835702e2034ca798ac108620d1c1c3967329a218fc965435787d229bc2ed81250532048c56042678c4e09242ff923b08f6190c965890e8247189c12485ff0862099c09185ff07ad099e218801d06ae017c1e283cd04cd048e09182490bfe01f4206834708f6439c18b8cac88f717fc91d8643184653ca1f4ca6f08f60fa42ed447b94de176c14c847b2ba21afc231447b94de176cad283e994ce11ea1ebc6410c9e16b491d4267870e099a1c9c15f02ce130a18bc3d70a924a5216fc07d15090a66607829900d90a9e266849113d104560d58114840307742e441158346303c08a82a704010afe56c8b2316710996a208cdc84bf0fa49b9424d88620d4cae5423398be30fc1e48c50843f04849c441a98726228a094c5830ae5045608a8a230356087c09484312a6904a61198115057e0b043248129049a06a4a64424d8356087c1268433022a0afc09482330c9e192412f87c31586473a12fca290a0212a2126cac1025309940d5821f0466288c6078115057e0b0409492372cc259949b881cb0312066c68189af05d612740c085e90c32117c4d9824d160e0584175953507ee35fc18b952514e62382126c15d02ca2b543469525113e22742c09160825308cc13281ab043e0d844d98a23022a190c2ff82df091e18a4094824d04bd0b7e607811503560afc1608a9100da2a6a10fc21f022a0afc160823324e20994607864f125e0b7c4b884a1246e179c0cd95c52d4a46d452b4971981e045415f8200925f288c10f849f022a124431482330692190c2ff89e50252097e2fb819b0a91087e119821f03560d9a10fc11504660afc160927104ca303c175864f0c8617fc0d58b1b2be204a40fa825f2b8a381cb5291b5043e186424e81811a060c5c346888c843f087c08a4233822a0b0411986490c9e24bc218963e925f04541608c0f057e288c0d5823313ae25c2119c1ab04ca288c08a82bf0582193c3248c0f046648dc30c85e708d653241ca8b271ca624bc21991c714d34dc4597492f85d6449c2c185132239160e2c18ee7074a45222c1c3ab073a3ba2289c925153a24aa119cc0f022a0b0415f8a23125e2b044d7864f0a2610cc8e392e10465144e4d78b2705d629a488e833d14f6160c2894a69964e0bac8a789af096a29a419d8938925f) (q (ReplayFast.packedGroup 6 0x340a223c447064524fe3708b2d25b21af4ad683228def028c2888a2325210e0e1c186288d970f8c1f88f1b1ead0e0e00290bd1a7e1a5c371905d014603cc6de811919de3d5c0a2814702ea14448628b691bae129a002d05d0c5200145cf8fe8800b0d0c1d990bf07823afc051839901e600142368475094e431435e83830a1a12bc08c92a72c06058481e462981e62dea1ead0c306860e6407983d5217a011c1e083b31d7e42fc314815b01c6472486280a71fd211d44e6938e8c53430c75f809f023204ec0958f57207a00aca6f86910d2606f497c80711c760f8c86083271352554c59c80a71faa04221eac343073203cc1ea8ebf17c242fc069841101ca046409d8f5700660fc45cc43d58096027c69f8691255606f40ad90c502ae05540ac84131fd240f485d9607015a1b2c2e782d51206138c086434381e62b0218cc3e3086d0a1e33686bd24563032074c0d301d103ce22a83d52186118423490bd01e6124449f83e306323afc5f08467217e259c143849f0686155419194d10cce18a437b4967a5b21d6c20ac1d9215e029421543438a86069ca48431992ce36ec6de809f005e34fc349869b0de21be44ef8343217e0c6418e90c1002e10548648d270ad648c2079c3d521862f041ea90c308d242f44b3845526063afc0178d3f0d221a4c95586f113be0d0c85f8015063a4304358846d091203cc7f4496787360ea485f8be11d7d24fe49f8469217a0f54861849107de24d249fc3d5218611b44b38bc1093e24fc03c90c6978311a41f790bc92cf11a485e83d5218611544b390bf17c21ac475f90c1075200bc69f83e5063a2f024b3c469217a119c1ea90c30736259a5e0d2fb0d25259e6de892309560fc47ab803f1e3657b404043d587aa259c21b4bb5a972254a56cd0bf07723afa4b3c469217a2ed41ea846108ce124424f90c7178243046dd8079127e260c1f583c91eae2b644b34bc18dee26ac6bf4629808a11846dd8dbd15aa3fa423a90c502b6059c85d828b0c521f0c9e78d02976b11a41ea8437218e2c5c24f807928611bde286952521890f565da83e308aa36f43c584691d7e42f401783d5178242fc93789df0dee1a6ca6f80571eae027468c90ae978311a426c83b709ca04f40c0815b02aa05640778d67275e2a5c95694b687ab42f43c58ebf20ba0f545dbc3ab218d0f5604d8bb7005e015c348869325561bc44ef8343217e0c6400a838f08da12241ea8fe8976f00bc1cc83b700ae42fc34986f113bd2ed621884d9260619246dd8dbd26592d760ff8b5c97670e948634bb1ad5a5a225d5c6af21792e960ab905c973f034c0588b38973302649ba807097270e9c8634ae7823e2b9a5c6c1571fd12b9e0aa903c9457056c86240e787c602040ec90af1456082c57340e1816603840738119026611547ab83f125992e2e0b190ba970b40f40328165218a394c1cc83c30776430c85f8b0b0a2201440b190bb23862e0e0ec90ae96fb0f040ec950496f7034c0724b7982ba40f25bac0d301cd0ace025841305662dbe99192ba96db0fc4a758b9c96d3120c5b490be96d7103c8604b6988da12140028fe896c3082c9a94b5da6a6429a3e4c12119d22ee2037c69325f201ba3bec4851fd10d8e4a3816f11290d3e09287c8830f186c2fc863d24ea500c29f8363069e17dc3be81872725249630b954e912322444924b59aaf619425abc29d1bc52d4e04d8a4296834adc5078b4094bf557c5078a5e9697034c46d4b49897e0f625a2c31d07d638cca738070967b4e9c21b40c38be217cc0614b3988d255fa59ac4cf28450db622f836c954b2a9459a83a507423aca59ad099075a3aba2abc1d91dca155c7714b2d8dbe4a7c37092b9015a581c084846d165312bc2864b27857a17ec31d866b23592c8ea57806c92831c1c4a04a61964629844d381a718912c8e2d08c4a8e270aa46c545ed8e2647ba222c5e7093a060426d84450882110c2f885ed08be127ca5494b7086e375c324863903a22af2453c7330e1e1c8c4534aa5954a3ada0c5c18b291d2c8620e8a90963f17dc8eb80bf2b892c761ed95fd29452c5e2a9854107b52bce3368c0c95d30144034841725b9054e0a9814f01661d1a188c311073a0eac757435586aa1a2a07ac35901e92b8e1758090953f2a7c1c74ad9808239bca26866725bd2a4604e82150d0929ee20783e50e7d10ae1cd842a945702949648bc103fa0f8cb094a23a5564a5c23a841d2cc64e3a4dcca0523ad1e460ac815b27a10cdeaf38954862342441d28eac861f0eb41d08ee882db006c0b642e586660f62171ca85007e0b7a147c29d15d22bca115c64f1371070e14e8ae880bf017cb29830e80bf0a7c253830f0456017c14e82e30c420c441728ae31446193c19b81c304a202c414742e385c60a7451541c380be1e440e18a7b15211e461e08790845708ec1154a7b8bce29ea115c2e3053a077c14f84a7053a359c14e8b17169e070c1158ad8962f0a740ab81ee861f0b8c1874b13a74612a2587c021003606ca187c29d061e3702585d0bf083a4312187cb0b0a5a08ec5858677053a0c3a585cb0d09552c2609291a6960f072c108430385760c0ca1f4b058c7a133c6ef4b03a43e374254ec62715392c062fc863b0cca46ca57dc1672a3d2bde30d866f0c71264633794588f7719d43dd899095e70b8c5154aef833a) (ReplayFast.packedGroup 6 0x598475f400981320e0c85f80051f4600c4236800900ae4a9c34992f907aa40f408f92cf00e212bc1f192d0868700147d181210a220d0a1eac46d064e42fc1c18099000a3e8c01880570d361be42088691252e0dfc00a83b501c50ee654090c6876b00248ec84112c0e4e3c81e90c510a62d221c1c42316fa29da159c2b3285a0e64358846d07c60ff47ab82c105a712247f442c1800a3e8c5dc86bb02aa4be49c3905c85670acc1cc83271cce1ac2159c3992c4d04fe0028fa3207a047c75f80ab217a33bc861969124de537c34881bd0212047625783dc822f00147d18bb90d764be41f69386821700147d183fb03c23d5c35086a30d6e4ae43718117207a042c0ae91b71fd211b45dc4117812a00147d18121041e0f0c9bd84551581042e0b090bf000a3e8c08b90c4807342fc6dd8dbd021600e475f83c32b7a10dc862811d1eae00dc04093a71a7900e608590bf000a3e8c029809b02ee1a4434b92970dc600e408c81211eae56ec36384bf24de431451180e280730acc85e90c72cce43242de90af027e00e2159c3bd086e083e287817482ef001417b8fa2821742fc0b580051f4640f4055811b02163afc016809b041e1b8436f9323253e015c084817724dd083e0b590bf02163afc04d80051f4600b481e811b08460f1c0ba850f086e0e641de80572b8642f43488c87252e4aacb038cc31fd20594585410ba07a00141e195bd086e4314292810b1eae00dc4a7807e83c300147d183e307f64e1c7ab4177895e46e209fc0a11a5d0476287811d0a5a417208ec0051f46025409081750dc24ae408bc15d1fd211d45dc410b800a3e8c0188063083a014428780ab023e14b482e80952c962f9452186df03fa4a7c08483bf095e07841ec8f0f214d03a623a80e382ba3fa202cc4b3259d004e009832500b20ed41c74059a186004c19283b30d62430402c8ebf013e00147d1802d0a1e47343d7875a80b30f8c1f3836900863d5a009c50f218600147d190bd00263afc69f809f0d2e1b8c02c8413218a148c0b0905d207a046c0ba4059a1863afc69f869b0df2143c1d4873f085e0f8c1f890af07ae3d5a023cd3f021629ea01cc15f2175001601c80051b7636f402c80e30706045c85e804708d20c9407487a9244202d426a8a6d072214fc9f94117800a00e409f8ebf01c63d5c015809302ee430c296851f20ba431410790c108320c741f5811d207a045c1598750822f02cc8608039079e12bc08b42b3a646339a08ec11d1689083e0028059070600e4358848f16f505de1c18059000a00e409f8ebf0582104c20790c52c4e4302071c00500723c6c26a926b027e3afc6dd8dbd26e2082c10780e3168642bc853852b218a14bcb0c90c320ba0acc05bc3ad218d01660028039027e3afc28790bf070602dc8618a770822027c16090bd08d201641f1842901c21d6a071c51d0a422d0a02cc2c1217a027c01c80050a1e35449108f57064e537c860869b07ce016205bc38302ee42f401c86c71eae11a402380050a3e4314296905d0a4a2aac5c380e307ee40f405b90c1023a12cc44c4177800a14b482e851f218a00e409f8ebf01362c2c1c190bf00a2143c1cf802f00ae1a4434b9323252e288c3718cc31fd205dc23695e302c61f8453390bb25ba0b4c4984383800a126c01c8b7a858300e4002850f0d9634fc085873e827f4c0c24d8b7a807336f46dd800500723d5c01f813d00723d5c00281451b7636f4667413da74e0202079c3e307fa2dac2144039800a04642878039217a03cc75f813d20ba04fc81e80b305820d0c1cc8a77064a4d5caa98b388687024c5d394de858304fc81e8135000a36ec6de852a827f04f482e80f31d7e00ac0498039217a01ac00284d70232143c081964b029e1b8436f82c126464be4a6f807107320f8c96d413d81e600e485e8119000a04ac81e8b8d0a5a3afc86190c700560eb401994df07c60f9c34890c1037a3f54b0140f3975600e60798099012600e486140f38232001428780f30f162f8498190c3217e0e642088b6c81e704642878ebf19de430c296905d02ea1b849918045a632431a01cc78b1d7d00cea6f809319d5001600286291b7636f4019905d027e04f43c5932c8067431c00280391eae18a408c8383217a0d0c1cc8033217e0c6c3c58ebf29be1dfc34881fd252e37f486485bd16ba42ba019cf57012a00cc08c839907723afca6f869325f20fd403840398c52001401c8383217a0d0c6dd8dbd167e583c09d8145026607f482e86510b7e40f486385bb215e019486480a1043213fc3438ad8807303cc1ea80b1007201140714039870642f407983d500723afc01790c106860e6408c84471eae537c04983eb19d5111e1ea80b101e6034ca6543d59fd243041c190bd000a0d0c3c583b71d7e42fc20b8273000a0d0c1db90bf009a11d41ea90c48597056c82e4107805e013404d932526321a440de874d02ce42ec1658161020e40f21eac00506860edc85f8417070642f43c58ebf005e431c034839907aa1a4494b95f91502059c85d815b20ba1c5c2de90ae87ab016c75f4383800a0ef41a141738146281a01cc0b100722dd2070c7b11d7d00168618343073203cc1ea905d0146001485e83831d7e2f8401c90bf01a60c6c072874701c20464058903d1fd21bdc862893f02e60bb4223846d094e1af40b390bb2a2e)))) (q (q (ReplayFast.packedGroup 6 0x42f4035838101ce006404d80a1215e16f42ab40198012430400990bf082e0c7c00c90bd019a00e436f86bb000a3e8c0288069268e05947f480a901e2059c0b090bb207a0b3c99040e78012430400990bf063e006485e80cd00721d6486180a32bb5033685e80190012430400990bf082e00147d1850f0a3e430c05183e5008e10a475f875925f24e1c96b8f5680d7006400490c1002642fc18f84170e824b643ad80390a1e147c86180a307ca10a201cc6f1000a3e8c01a8009218200e4861843707c600da01cc6f107ca00de4d38344803300641cc80092182004c85f841700a201a40028fa3077a0f048618ebf014600b402b80e10d221b24955816721761c5cb41816102ca40f47f480ab02360efc992936301e100661cc80092182004c85f841700d200147d190bd00320f0c75f90c702c2059481e8fe90236041a00cc013217a0e6485f90c7078a002486090c3000a3e8c00c83e5006a0c7c3ad873b0a9a0d1200cc0092182159c5c140138012430403480051f464efc85e8035063a00cc86180a3081e004c1cc83bb1d7e431c69f86910d3606f437c81610ace40f4857818901560efc709801903ce429a009c0050066120c9df838f065e00dc9d18012806f120c1c7832f05b6002401c80370d7a01164d5850c8073120c25540378c8e48aa019c4830a3e0edc21b838f05b60f54267969925ee128a004c06b008a3d5c01b905d000a3e8c09080b7001242f401a803907c6042c75f926f006501ae01b905d008a3d5c0028fa3024202dc04a83b72d3611b4244820f1fd21aec3e492f90a1e078421b4045808a0fec861803720ba04fc86285110826028c1f1806b01ce0c32035c04507f6430c01b905d027e43142888413019a42fc05183e300d61ac421483bb02e63afa09fc0cd217e00dc82e80051f46589cab88399077640f475f95c3095e4792066c03720ba01141fd90c307c6002485e813f207a019416c83ed019a059c85d96ad042e42bc103829903e90fb601b905d027e40f403280cd008a0fec86183e3001242f48e582d902ce42ec0fb96ac85b30e6c208805129f104fe0b080cd808a0fec8618009217a0e6c208803720ba028c1f180051f46431409f851102ea10a408d875b207a4b640748322808b01148618009217a00147d182d9019a11b42418485217e3fa4208839b1986476c5dc40cd85b20114861803720ba00147d1806b019a42fc8f386b1258612bc1dd903d2b863afa066c0cd1d7e584c69e82d9006e00140b08a8d09a20f72066c0452186104400490bd0636014403582d909c200dc82e80a3000a3e8c01a83c71a7e350c3489297037a0c8c3088161207a0194055811b019a04241df8679232610fc120853d24090f66032811b16a50b6601b905d008a430c0518009217a4314288813f02ea046469e8ebf07520b6209fc009217a1b8436e932301ce34fc75f813f217e0eec358413f8dba039c0358009217a1b849918d3f1d7e4b64862803720ba0c8c0748a23021b2e147f4406b801242f41cc839b0d6242fa022c03720ba002485e80051f4636ec01c83b72d22479c1b88437133649d42ed851301a604dc95b4037800a3e8c00490bd006a36ec6de80451eae00dc1fd9625282e42fc1cc83c3218e0434864806b2ccd04361fd85bb0282511c1ed406bac623afa01bc009217a430c01b8ebf0096027c69f8691037a01ac09f90bf065a431c0ab8fe902b605540ac90c5207a39cc85d84130b9e0b540868343895e0f8209fcb8d00d6002485e80371d7e34fc34892ab023f4e3c515406b800a3e8c0548b8c806f01147ab8009217a00dc03083bb217e01ac1a1811f2556055c0ad8fe9271e431208fc757082901ae0228f57006e01841dd90bf082201441cc806a81cf11b400490bd252e4aac191820f217d01ae1f19397207a01940734045801200147d1811f008a01ac57380b680d714b41e1941726d22b02022c11f00d6002485e8ebf012604fc10791d90d2e011209fcebf08da002485e80051f4642fc937868f0d224a5c9558cc316162ee43be411f801200147d18155207a047c05b803b027e0e64358926e827f00140048fa302aa40f408f80b700763afc85e803500660f8c09f403b8076474a1c1c39d218d02669c784750d861d246614009800a3e8c1ec8f5700120acc85f8383218602dc04c812120ba1abc75f8a770d1e1a440ab8fe9144628aa1c1c3d91eae002415983bd07050f661fe8c88876b1d6c3b3858a868700147d180a901562de47f440b7a18600147d18031016e0d0c1ec90bf175610441da43d9813200147d18031077612247f4820f01521aec97c9281173a01c406790bd07c6115401e8b30868702dc8618099000a3e8c018806b068642fc1dd86b121820f9c20780710d3a1a9c39a86f9085a1abc28783bb0d62430486190bd080e4ea425783d5218a138c49a43d59bea0b6a1a1d0c3000a3e8c0188411068642f41dac3f107362e621a1cb7d016f430c0028fa300623afc05b83f300650ace1d986b0816f430c05b8ebe841f00147d1846d09122ee47f440158a5a083c82e4009864e11b4004839907660f041de90bf1d7e430c04f94df08220384348875b252e0dfc00a83b51fd2121486283431749002623680051f46002415984891fd22ee48ec869729be2df475f40098012430c1c1c3f70072505c82e40098012) (ReplayFast.packedGroup 6 0x56c0ac90c5176242ea019c0391d7e00cc85e8bb7006e00147d180391d7e00b40098425041d00de01b8033217a00e45db8ebe806f00147d180391d7e00b402d80092182011c01990bd063a00147d180391d7e00b434986f1006d011e02390c300260e3c00f8033217a00248608dbb1b7a0f8c1f580e91ead011e00490c1006642f418e80391d7e027c1d483e5134e4c2a019c013064a1b9401940438dea16d2019c013001e417400490c1000a3e8c6dd8dbd008e430c1d8806b1fd2010c7ab80332c4a43141f1820f05821aec81e929f00b1010e200804301d101ae0838012808f431c01c8ebf00260eb453082d300723afc86383ad000a3e8c016809f1532015a01cc03b2186004c00483bb0d5e4b5c85e8af5080e2e4c4914013801e41740ab8012802b060c0134013a17e003c82e8fe9002611d451540138026002486090bf00721aec3a78e85002a4314259903d001e055482e40399fd200145dc8fa2802b003c1654013800a3e8c7f480a90012430485f8417001e417400990c3002a42f41f58f5724fe49bc04c8a2a802b3fa400990c307c6003c82e83bd282d004e1f180092182003c82e83e707ca3d5c85e80431aa24e5c08c903d000a3e8c054800f20ba002486080130d764a7c08484b31455004e0028fa3015242fc007811f20b9003e009800f218600e405185111eae011c85e806b07c6354408c81750dc2021c00780391eae011c85e806b07c6010c0408015064a069c1b5406b808e42f400a806b1fd202542be8087802a003c01c8f57217e021c96b8a76810f0024860831f26464b6400790c3014600147d18999010e554475f4095801e004c861851101460024860875b239901ae0028fa30152011c85e80150026003c8618511014600248608419085a1d6c95c8bb9271e11b499790be808f005400780391eae004c861851100124304023806a802b004c00790c30a2200248608095217e005485e804707763afa04ac399012a005485e40958012430418f8013001e430c28880a308320f9402384291d7e1d6c04392d9133100561cc800f00723d5c00990c30a22028c1e080e10dc21d6c05b8174801f002486080051f46033485e8035001e00541cc83c3076e3afc85f809b00ae4c8c5744015819a42f40098009218200147d180ab019e00547ab83eb270e097c35084e325722ee40714015819a005485f809524fe49ba00ac0ab002a11540078009218200147d18013083201a46dd8dbd01ce11b4244820f1fd2476402680a905e24e4404d90af03b23afa04ac00f000a3e8c06690bd006a0024860809515d24b64991810a819f02ac00a8455001e002486080cd217a0c740028fa3006a004c20c80f11eae03cc85f809515d2033c96c93230e9e0f3c19d810b80ae57040438ebe81e700248608419000a3e8c6dd8dbd01ce11b4244820f1fd21aec278874f0a1e0c641e740f1863a0fac9c394e7079d039e1c7832f003e008c074840301ce04dc8da40e9886e04f403f40e78a56194433684a2819f003c00490c1002610640348051012a4d1a055c0150012430406690bd063a004c0028fa3207a12ccadf86cf03d238cc1f5833b1eae570c035d2d71d7d00560028fa3019a42f401a801300124304035903d0156046c2598015019d01ae06690bd001243040028fa31b7636f4035850f04be3d5c073809b01423afc85780e90a55039e071806b0a4a143c00780051f46033485e803500124304009841900d202a49418743023211b423a90bf071e008c19791b4812b025404d8f5724fe3afa035c0cd217a002486080051f4636ec6de815d086e3fa4054806b1eae100c073809b01423afc85785bf01d308dc09b92e081cf00147d180a9009a0f8c00780092182033485e831d0026106427080690e864d1c23684750e9e42fc1e7838f072a138c27689b3255e326200ad3772b7d003e00a8ebf01ce0f0c2368087001e42fa043c01301d211d40864015810e00147d180cd217a00d400490c10026106400a839900ae1a441db80f1217d005606690bd176e0334073846d010e00147d190bd006a004c02b86970dc603cc85f838f065e042c00a93a30232034c448410b886e26cc25240f3800a3e8c01a808700ae1a4400490c108320dcc078cd4314463fa407890af0b7a0ee2073c0e71fd203c485785bd219208945c540f1842e2e2a073c009218200147d18bb901ce3afc08b8f5703b242bc1098b61214d039e8ec869702ed03360858fe9000a3e8c00980f317724ae437080cd01ce021c0ba850f01e20e6400490c1022e4b147ab40e78026042c7f480f3000a3e8c05480092182106403487432722025407340f388da11d4079410b81e207ac75f90c7074a42fc083c489076103ce1d890be81e303cc81e815d002600147d18fe903d63afc016809b00ae1a449558a2301e103ce0098009218200147d184b32b8607ac75f40f1977242fc23683b081cf3d5c8578237269103360028fa3023204843638f56816f04640798d5080d70fac5e540198f021c5c37d40138032431400990bf00d60e0c85e406ba18a006400990bf16fa2ecc75f4019800a3e8c86280191d7e00b404d80570d2206f495580092182004c85f841700a201a40358fe9015203c43a6816102ce40f485d82d5077d01ae0b290c4807300147d18121016d00665be80092182004c85f831f082e)) (q (ReplayFast.packedGroup 6 0x167c302837d0a364e2c55092c080d7017c1ac94a70c661edc38384910cea034c035808708624c7439b890880bf04340c486330f6e046c24881b3010a227448289570ee6568c4b0863d099a36cc02f40858366046c248895703120a5c043890512ee56bc06282ff010906ce08d849112ae043431987b5234224640d9897b256624120d9c49b021a046c0c4849112ae06cc5198c208367246431987bf0eba2274104922f1b724b04270899512f50626036811b092219d40d98957294e0d64035895b086206220d9c6750366046c086849b0922127c303862d0f6e1c1c0de94a706b201ac21191f701a6021c12d944b018a266c47441bd8c0e18b43db88ed113a1dcc38389052b46034c4b080871e3e485451a8a6e8367046c086849100da11e44768957233e468c56989052d4225ea08dc49b0922127c49781d30236034c0438a9707c223340628e81023f1674484411b925e10c41a991cb0341043624d811b12d6529c4b695990bca17cc29984790922255430380790c5a1ed48d087bd0e5225bc08689730b56158ca3b811f234e158423788eb04d64cf2086c96f0346043208fc5ab0ac651dc8d381b529b60b1c56a82948237126cb0e410d8b3e24da085c0d3010d041e22184c313365214a0e40eb8c2e49d4336874b039a48aa04cc037086a0d9c4d7863b0ce614b428f92af0132198c70080d902c60b9c5338971153e03c407592b7129616040a9851322d503c621a8e5281d751340728367054a03c40758581113d03c67c788968133185430f84a8806f03c401b8099086a19cc52e4099806e132c04c810b020e13f42604107a812041a085c4431b69041e04c83da81c7038c75780a11da5038e04e809b20ed025e04b8419084245f204bd1790836461a01bc10b01c619cc01b8097018751649e240978216038c04b810d092e02649688107006e030c08f8a61074a2ed44ac855b1d89041e08f809901c6042c01b81e7021602642c840c3823e046cab68099012e4b440718497021a042c08385fb079a00dc24e81bd0366079c06181e1231d079e1bd868083c311d481341bda3d6125c0808af70c36315a0d9c95b0313167c49a417384fa04020a9c89112960dec4684037813219cc01b411f81c602640858673023e00de24e8036823f038c4c8811b2ada02642fd810b01c6043424b83950d4a054c24e811f012e05cc31a80d32bde0da20b9c10d0d4a046cab68099012e4b4408580f10bf6143c89890831dbe00b4061828d0a5639bc10f8f6c82a7025c085809901a64b6a08fc10d01c6125c08583950d4a046cab68099012e17ec24e8fb106d2034c4c886352bdd046e2a880968187249c49683c91245025e07184970c5604340858107013203c42fd854b0ce6143c93a8553072a17ac2f283df0c72034c08f852b0a4a075c061815327a207348f4816305f23a540d396110f4e0b1408c817302363c1477d8e831d9a025c76a411b82ee59447b3811b1f0505de1d283ab22c905ce8508f072bfe3e120a9c67301c649d42a985e50c72075c92f413f919e24444a88ca911c9030e0d3867301c649d42a985e50c72075c2e185b9118a038c085855301a604f424e810701324f440af80c3018a04fc45885a1127904fe09f83c911b6242463d894c827f251449388d306764d4209eccbd0aa5047e0718497021619cc2a980d3093a02641ef9275072a043408380f10b9249f415683d701ca224453e892281c702640718ab482373dec1448f58821328444fe83c913c5038e0d3810901c603c404c80790212041ca6c867302160b9c3318cf10bca18042a98339023e108c31687bd0e4a046a08fc9d90a6104260848aaf023e042404c80d3027a123c03c87f30c5a1edc3838dc30b5204fc47a944b11bd04fe03c9265178e261209ec53f2ada49d408f80990216043403c83cd01a617ec1b4963d13ae12a208fc10b0132047c557810982161a2c0868079079a034c0848c5b01c9047e575848f2b190426069810b0d1619cc0868079079a042412c411b978e31744ad83af12f904262fd86730c9e134c91281d702123eda08bc0d30e390436729810b820e19cc078843524fa34b424d83990a96034ca3d80e50212075c7da8fb31f6e3e643c18079076904260698c3a820f034c0838d2d2ca6089c28184a10396075c57d806d130e247c46e8bbf1215041e08386730a3e026424e80372b91041e339851f0a3a026428185c9046e488c06985fb0d16059c1628b5881e742741779158813303c4219809909aa24ea04cc43301e6125c63f8287013216e2079c4330ce603cc34583551ce2125403540f381e210cc3398a6914ba542a078c5270ce614b42e481d703b209bc6be81a70476034c0bd82c481d30564b0540e785d6298456880a281c7299c03640e182b605540db40cf8bf64d12066c21d216102de11d82e703dd02ae11d8b2e81534b5c0a940a392020c3c8a983a51dd5027e0b792c10c660b1c48687be813314fc2a980959aaa5922043c8db0496236c2ce892880d717240ec855329a20cc452340598be215442354047804a007c0d94039844e16a497a40378c2e49d431c964900922cc2019c1052695004e1668b08801f05740b29455098500260b080c3004d001601980051f4600e475f802d0026003c82e8009218201a41db83b32186431c85e8d3f0d361be42b390af0312) (q (ReplayFast.packedGroup 6 0x1ec9bf407589b6124c2488011143100f6046810905d6124c08f84412c1a046424881fd06d601d401e87b31ed10456249806d088258344d9835128610426249808d0212045403641099466042408ac4910c76004433584e5091e0622084c61f0212199c06c4109834a187c069863b0bfa04242f9960501a6123c046811f021206a40c08123002217f408a807e824708f47a089a5136e27544e382c90e1104262fe8441284e5784247808d0c3e034c31d849100225364084811589b24ca2084c1a90302047c1ee9085046604240d3812324da0fa47a08d0b065103fe0aa8ab2811b124404640f78cea345a046c08d034e03fc31384410bfa04540eb80f7065618fca9e40f7822a124c0d3808d01ee075c0c780fd024a25fc50b814e831f03dc26d862701fe069c08a892b03b617f41998d0b2a26071c0c741cb8136028476c41c78bfa03dc26d862701fe24ac1999513091e10da08ac0f7011a069c07f8627088217f408a92a323ae0fa4195943d0662123cb069513260610dc0c7c2ad1419053e13285812aa903de04681a7092603fc31384410bfa03dc0a792a307d20cac24780d324da2a5c23582370439053e2478181022a076c33d80fd024a06a208ace5304dd03de04680ef01ee18fc5ab8159040d03de0d380ff0c4e11042fe92a3065649b407b40fd9c42076c1e640f780224da40c7408d834a071c22080ff0bfa023431391d7022a072c07e8291039e082c0a785fd0c4e03fc07e829509b22a7417c848f030211040d381d7002213948eb82690e2207ec053855503fa0e4c23693fb080a16ec07b8eb91d4a3ac42cc8ea681ef03dc82c906120d6416c85c84fe81ef08340df86eb264e476437f80f71fba0274116420d842a088c83e420b81fe023495186270396071c07e829502be0d5a0e7c4d901fe035418c41cb811a03fc3c64115888203fc2fe808d1c0a189c0d3836b022a11ac91881a7088203fc2fe808d091e071c24980d514ae0c3c31380fd052a059c9f88d23059e108c3889431288a04948f9411589b6513422085fd011a189c8eb811503ae07ecb0a411581fe04520c7c235289a4a6a046c4410c82520c0c7808d0046072c13781cd031e574c04641cb839e2e6a046c5eb0c4e559c0b3808d1805063e005863d01fe189c134846d06e60e348f2956702ce057c2448d790522195435c826f0d5a13dc13f8419015a2b3433f818f041605649b0869526124c5a03ac0752c19053e951968f062103fe24880ff04c2136c12180db029e5aa41ae848f00c20834b2d81ca841b098426d80ff091e090c06d824f04a2009c0a796a906ba09ecae981cb946656020a7c01103ae072c106814f02be0574145426184c2090e1218011088258349b48249a89a15fa121c049049e094401383490bde0d94124947d0092093c1288027064a03fc00884410682090c26d814c8487012412782510486009c1a6807e848700442bf40ff834a03fa09dd30308d503fe2f780110bfa03fc6ee813b0bde03fc68b8180827717bc00880ff09ca0a7468b96a90606591a07fc48f2a8619d41a280110302090c09d80ff02b25aa4583828a8487191c1a2969904850d16128824f004e09f4323862708820d4cb4c834486a70c2c0c0813b0022075c94d434582b612320cdc1db03350d060b0951a86534b5c4f3431f84ae021a18cc4410022558468e431188d22dea187c29d14ad0c362828bcf2b250bfe2a08b8e85e351540b985f6855f0abc078407d8082513403e84031bbd0b6605d93f285ab167465b42d38c92190c68b82bb030214b4b2142cf83ae1712165d4e31a91037e334850301be24ea160c02f01a10aae14c834104110a661b18910852f19b4a194289a63a240a08fc0d3055503c6078811f12090a1e092862e84ef049431940f1834e22ac2d089088133047c01b89048073097c04c80f10cde125c45a8277117a0e542c0837b1cbe44dc6eb8b0d055200e44618615093a1d944594039915a22a445a861105a200e4219967684ef026424b88b504be536424e88c3117e22cc3068537067e175c11f8b0d115103c626a9676813312742fc854b04aa026416193a709ae03c4219807b239635349bf40f18a96097c25a83671c1e076c34f40998cde0954389826b161a08dc92885c90a4a125c2a5836704be12d42fc80991a060bac8a780f10d3e160c1ca856b153d09ae11b8b2e84bf24b42d088af034e26ba04ac66d24ea0254915406b862201aa12cc6572429092e194836c8487056454d4173817605ca10fc6230d9908763238e40841f049497e40399b2e00e42e44207853a591a0f3c4f51205078623c868a837b0e448de8d9a831308e472040f589f64abc07a411b9d3a0e7474f40f589f603d40c493d102be046a0c4c0f51ba6062427d84cb086a27c46bf95fd1335062607a84fb145206240de827714a506f627d84cb0bce13040698bbd07b506260c48f10836739741cf8e4c831319a42ef8189026a4b7a0c4c0f5023713ec5148a52821b024c711868e81eb13ec0aa815904865792035d09b212a0e7c75b405f80be127c460805f093e01ac0d3897880d7127c9eb805f80f2017cacc85f106b218cc3db870700d603d4b068085a77a021a035c05f00d6529c08686330f6e1c1c2488399010a4c7408540858c661efc3ae87bd0e5223dc44689090fba241c3ed88ff02de) (ReplayFast.packedGroup 6 0x61c249807d100a201c3fc8801029e465203ec12701a603ac03e8087021221b44248d650da24c3c07f410980fa1f7c084812701ee1fa403280691aca05bc36886d924161cc4a6384b8830f034c04380eb030e063c3f1418781d6022c0328069100a1ffc6ad814f8ef21c8c9e087fa824f03dc24e80f700ca01a409386d124164c3c0a78d5b097610fc24b885c829f034c07580ff1045049e069808b0faa053c3f141098fee042409387e882f3207c9e08830824f073c07b80eb024e061c01b8178830f019403488711ab612f4430848f10d105e603280690b3a21bc6ad849d10bd049e07b808b00ca018c3bc86db0e4600dc0bc859d024e127406992b682f301f40328067109e04566e5883e821303ac045806500d2045440788051b261de43918108822b03ac03e81151aca05e436840eb81e2022c3ea80eb01ee061c0cf81af093a21ea0d7c0f50fd1067e0c3806500c6067c06980f5010e35b44a3419f81d601940318865035e1c8436c8d6f033d06be07593c1033d061e075811501ee01940338d650da24c3c9e082b5058e061c0cfc0d31051061e6b286db0f1e164c9e8411580fa1f7a075c1fd01ee01f40328067039e03ac41f884f1b961c8436c8d6510ee00dc13684a110fa00e446d40eb81ee01f4032806701d6045433681871062207c15a90312baa067a0c3c06500ce372c40e859f04f220ca08ac0eb278204542ce883a822b03dc07593c100fa20c40e7806900ce00dc4818d650dae1b642cf87390e6220cc9f294870fde061c41540eb839e03dc032806900c6019c38f87210e721b642ce93e50fde06bc0438d6f022a20d4075883a835f01f40d7884d1aca09b443a41cf8116019403387fb1016167440481af242e1fe2084c08b00fa019403387fb1b961ff207bc08b101a01f442880f710f23594368930f02122102045c08b1082022c0698827022b01940339216811701f404581148267448484282ef2201045608a81328353168441f419f905a0b34415408187f602020c4d4d72c7a0f8209cc161033d045608a81a90272200c0cf81cf1586045409c8803035201a40318f8303c6124c24c8155086e3d4c7c08511031221ea0f1c11500c601a409c8ac3035254947c141cf80d204e403181151a6a0b0ca56413983522b0c08a81cf2bea04e40cfc15f27a104e616195f500c6019c694815f1eb652b403380632bea05747988f611a52479c09c824508ea067a0e7cac3280d06a6561811500ca018c03381611006501c79f419f908e21ac1668836822b0b0c2fc81a90cca4b7c0d4866501a604546bc807b033e345c0f181cf0b46215a0e7c06500d2073c6ad41e38b4621520e7c1cf0b4620820e7c7790e464f042d18832833f06a433280d3022a35e40328069033e20ec437882527821c8468b87551ab6217a0cfc11500f6067c032806900ce0f740fd904083530b0ca6181151af219b468b807b00ca01a40d4884310e6216c4328d5b0ef2168c3918881278206bc41441a98586530c08a8d790cda345c03d818902f21d7c0d488570b3e21c20d4c06500d2364c27387790eaa1c8c3e881a9106221149e0969f087a207c14d882c835301940348d930ef21c8c0338dcb0fb90626032806900ce212c4368903128e503c6e541158cda04520bcc06500ce4c3c0bc884910e6372c41c4179a61e482c032806900ce364c25d8d8f108504e60ae91e70bf218649a782e4822b04e416185f9022a1942045c08b0586389c08acd792ad205540fd8d7902ba019c6ac81e302c23782045c7d70b4a00dc3f6407d80fa0454250849d01de05e415e817f09ae02a403480671c4e1a0c04586a882f301f408a84a101de062404381790cee1f5c15d81a8838f4f346bc41a98bf2296c3ea818f9b221f9a0c4c07d022a12743f14179893a1f8c25080ef02f207f424e87d5057a05fc26b80a91c4e019c0fb868282f3053c36a91ff0ec6021c0659234829f01940318d6f010d045603e80f781ee00dc43f4109a782042203ec7e900fa1fd406980650fce053c3f18493093e1f9412f843f09c64e043ba876d247a04520a7c08700d201946ad87790e464f043ee40ffa78220e203ec07d01fd04569dc87ee81230aa4048407d822a01f2075c49f092603aa03ec07d029e2c14099414f8e2629ba03ec63d02662c14acb819f163a07ec03e87a682671f5c091c5a10fe1045615e86710bf24b7a07fc63d01fe203426888830b3a28bc43f40ff81fe0426069882681ff03fc40b85a1110503fe07f8f1f10c503fe03280631ade1b4498793c1108103de2ce888281bb0dd41e84091a4d22c341908a3080eb021c8f180f0807b01d426d80110122054403d84412c1a05343cf92d1007a03740ac830b0dcd0376220849100ea004401e88fd00c209bc07b403d807a0246084808d01ba024417540dd81ba024604880f681bb11a42478011092201d422088fd00c2024406e8493021202342fe811f00da557c88e8edb04be0ea41cf9123223e10dc2438483267206dca894091892601d40848491011a110424784690122047c036955f0c11024631e85e3260603fc556809107ba05e459940ff8d3e13dc31e811906e6122424191e50d7219543bb95132c0610dc36786ab03d24ea203ac23700ea04cc008929a80eb00f433a823901fd00f60468115011a01b426d849302120044aaf8075007a))))) (q (q (q (ReplayFast.packedGroup 6 0x6a4002400f876612241cc800b0832104c044808f031e15542b585650ade003c731916d21b20bc401782692d02015a007c4130832002c0c783890ade12240ae8399011e13848f2942d036e12bc26793af001e02f40ab80f30266428c7a18fd12b86415a099c2690aaa06fc3778703030d03ce833903f2b863d0c7d240818016106420e84130842138407940418016106420e8413084213840208081205a03ce8a2918d2306063c244832d02ba06dc2f385f128aa0a0c2ba40818082020420e842102ae04cc1db80f3227104ce0058419083a10842708133227e025c73581af89123e5c68941338842107408a913902ae03ce0b180f303ae445a040c041084210648149011010204260eb9006810307f43608f3d03fe4d4c7fc40418832107427081af0082020404481fd02663ffc7fe83b706e215542b790051fce4d4c7f692e725421a4408493191ff504267ff83f7021104ce0fe81330f12067e0e38f37269240541db9611204e067c1c880251376034c9e441c783fa07fc9a98ff2826707f4099814f829e4d4c7f8414f83fa07fc3608f3482670edc196839103fa1b04afe93530266067c7fb81ff1e7504ce79981ff1fdd020602081af0016014c20c841d039e04cc040814f21fd02060fe8ab1010104ce0ab81630265020604081271e9502060ab81fd0102058c00f8123038e420a0e7c041035e106420e84e102ae073c0f181e903fa47ec839909720ee07fc95f83fb1ea107a60f181e9040f057419a41e9a21e058c0e341e3876e15942448f18839f055c005841903c6073c1db8489072a1ac40b9856b1b4a46a20e7c00b05da058c0ab8419083a13846d0909720ee073c005820702ae3684005954904fa047c24c8497086e426c1fb819f2121078e00582ed02c6106420e81e903c6071c6f9820b0902552416c87d91a81082e0058207840e0a0cac341c785de071c8a841e385da058c1db814f0ad612241c782ef03c61ac47168d0e83d31e4c0b18419083a07a488782ef22a107a600582ed02c6107427081c71be6073e0e7954903d2081e0f18635023d07a627081e7919216e20e7c16304fa047c9e885b8838f0bbc0fe81c70d823dd20e3c1fd03fe4d4c8764041835e106420e841309c201040e381cf00160c540c7913a838f022404781c72232058c8ad815705de427a0e3c1c7039f44440b1915305de055c84c41c78aaa0bb40058053091215bc2b585651aaa1ac41cc81c7005e015c348869925421bcc0e781df03c71f2c17841cf84d206fc86d81250b11071e88581632296055c177909280830bb40fe90012016408c80d902b008215542b78feb03764a8434881c71a8e355480b41c78aca15ac8159001001611fc1c5819f202e35a40fe9353163e29fc6ea93af25a906ee97393531fe9067e6a383ab033d01068158d692002002c0fe870b06e2005c80b83990932121c23f8d47023e1a6409286f30b16152c9a987c3008229fa0d7c4130b7a06bc0eb900a835f07f42de8419083a104c044808f03ae44cc89d8489065a1ac400b8d5503820e642aa912d000a00bc0d4c0570d224a840dd92e7030607d4874419fac9e061a0c7c489002e0e5c73180231a1e33da0c3c55502f301e42c4414f876e1224358838f220237dc0118d12824f0cb4091c3b709e5045624486b080df01bc17b41099ffe50b47fe4107810e2e4418f40ff83ce021a07bd4c3287d03ae307937881af00dca1840c9930600dc443407d9306221c0d388c080d3563c382931c80cf069c13180c514ea01e49228a1a80cb0d7c2a189bb020e035a031c0630b3a01943db80f680cb034c38d80fe80c701f403182ed00da01a403280670192221410787b70e360452034c07d00f201a43ce87b90c6501a6075814f00fa01e40348067253250dc87e40eb80fa018c176806d019203ac3f7862b00ca01a403381090a66172c2e885d3050e1edc383871b0ee6048c2fd8e71038e55b44dd84bb2a720adc12b81271e262072093c0d31045048e0318067110254a441d410980fa018c176806d019203ac3f7806900ce166c2d481091102048c3db820e8247018c03280670e36372c41d410980fa018c1768b2281d701a403393e5110216840d38818819301f403182ed00da034c07b87b70e361e6ca6c87ef01fe03242d48752819301a4033812680c701f4064806300f203ac0849413105d03ae03e80c901d609342ce820f110a4edc0bc410980fa0324107812500c603ac091888080c701f403c81a700c6019c084961126a63d8a084c19d034e0424034806713760f840fa90fc82f351243f7410980fa0324084820f02f21fda084c0eb021219d42fd876900d2018c03381a7244606740c381f51ec6020c87e418780f201f2084c07d01d60934064810882f301f409280c901d6048e9db92a50fdd04268ce882e819303ac06487b70e36034c0918108829f167c42c41238e36167407f4109a7862092064c5fb0f6e1dcc369806500d2018c06481230cea00dc48180d3103a042415d95f31086364c41c876928ae50a2091c0d30245049e29d859a82471edc38d93c1010d04260d4881281931c6c383806500ce034c08493c10192206a084c0d3103a512c41540ff91b64f0441f40eb81ee03ac3db40f780fa01e431940eb8e36034c0bc407d824601f43eb408b8e564df203ec0f7011601a407580d3024e) (ReplayFast.packedGroup 6 0x2b4c03384cd1336110c5ef94090a72068c93a82a7006e2cdc25585e524ed019e1738066810349dc255406795a6502c03382e3062d019e0c88667006e12c46e18ad3244616f421b808103de154c24f806700b106462f28552831f01e42758a4480c72eb42ff89be8033018c00c418780c6145a0b9c0630e2d053e03185688267018c359412780c61d0a091c063045d045603192dc8213018c978410780c64b22079c4ab011a12b206fc167145102f60438ba1120502ee0eb9236817316845b840b38b3a27ea058d563140a07ea04bd25b12d1015621980de801f25a40078055011325942ce896080ab097c0d38a8b12ca276c5e3402b84760ba2007c25f001e488c0078dc30846003c02a924305ce19ac015807901a616f40449035096213840b281ef039a18cc3db8707077a154c2f9829529ea2b9408340898bca020e1de85528103068c173866b0c9e137c18995990bca12c202ac9af29ee070c1268080805700dc4d784350056140c9dd402b892a00ac0e1824c805700dc0698bc915fa27e46518241093612dc648400f801e034c0158c4115c100ae02a802a810331bc2cf8cc480ab090403c93fe801f034c02a89af001e267457e400f80f2003c0e9808101062f22040c1d300f202040418b948103126c0e980790102020e1f08e81018a26ca040ca0f0c42169433389031492294404f89c0801f199c040800f0b4a58cc53c943b131d003e0078c9081032944a72806f950e16846624055834e01bc26e80551bb610c4a08968c80ab069c02a406f8346015653185a1189d010631787b70e0e015412d83470081015631787b70e0e4c744e0943b1775010603c862f0f6e1c1c98e802b979a167c5d7400fa87627e2005c48128a900167a185fd2461000e02080050006003c2de800a8053191432683130f95002e20e84e1083200a4093802b0016179c142848b02ba0f4c080400b883a138420c8029024e07f401581f70d820154005806f02ba0a0c19a82f10902552405d87d9032101be20e84190052049c03785790b7604442dc406f89c2107420c8207005101566988dd903fe37ca015c1fd26a607f43608f4a8053014c01491312d2a077a014c00b005200ac05c80b1209e3f140ab87ad212d00ae0058029221e00ac02a815d02ae413c84b86e91e863f1202ac00b005239440fe80550902122c03781f321e901be72881fd03fe3dec9a4961124624da202ac16322a23944005815d02e6055c080904f212e09a4141828521a61ba40f88fc521ea1184a5a402b804a002c01481fd00aa1204245802b003e39440fe81ff1ef64d2417f87c280ab00940b1915102ba040482782690506434c0f8802b83ea43d2014c3b70912048c01196391a25003e00180050082002c20c841d084213840078029083a1084093911700aa3f2c0ab802b213901560fe960f1efe07fc9a990fa8053108420e802903ae44e2015c7ad02ba4152014c421083a001400184e10832002c093800fa27e025c73583b7035d000e002800b0832107421081fd000640a48089021076e0cb435891dd08fe1b0479e8d7103fa07cc7fc81ff0211000e002800303fa13843c484190b7a067c7ff4003800a1074001800f0b7a3ff2007c1fd029d000e0029697000a13841db86b108fe000c29683f923ca0554261400383fa0104002800b000615bc2b585550052003c7f14029805a0014020800b03fa003c6a98fd9005207cc7ed4029811207f497392a10d22015c1d58fdf26923cb42de81ff1fb9003e016800b05ee01bc02a869102324a840418d1f1e5e4b9c0f98f30800715942b5832d000635747c583b72a321ac423f923080070cb41db800f2a8e16f47c4802900060fec21b402983fa07fc9a98f86801f0edc358847f0aca15ac196800f0bfa02ca007c1fd076e0cb400785531e86098ca71400f87ee4882002c0410016106420e8413084202240fe84e1000a402c811902d20360cb40078f8d010200a4015802f1e72405c1fe83b308d24882040c32d1ad2005c243847f010202cea8c9230810335a419a80b3246100a68158d69001615542b585650ade54647f581bb25421a4402b839907561ac480b8a4104ba2ce2007c413084240b420e901b0832408c6b4800b011207f4270802d001e00a47f080810aaa15942b78a411fd61ac40dd808f87325a1a040c32d002e1c2c52092bf066a346c7944029a04600a4815400f88261084816841d20361064811902b03fa138400781551fc200a6014801706e2126403c807c805315542b78feb05ee4a140dd400f8bea0cb40db40058016106420981fd000a003c2448115072a0e3c8c6913b1cc615ac2b28d0f05e1003e0fe800500161074209842101121384899918315ba3954014815d066a003caa4815d01a658f473340299caa002c141828104fa0a1486a833303ce00a40ae8335295100a61348e55001607f424093f12a92525447191fb005243dc4088e070e01001620e841309c20204002913315ba023c05e816303ce003e0ae800f20a102f6270848b093202f408f90350b7102f614081e6811f023c72a80bd0016057419a8d412a9102f6240800b001a02ec3ec408f9caa002c0ae8335011e4354141856d05e1023e0da815d20a2561c007d5e302ae3f1c3d69098800b02041cc84190826022404784890766003c89d912d065a005c01781c10aaa)) (q (ReplayFast.packedGroup 6 0x12e00185f90bfa045402580ed8a3e12b2025c5fd0bf212b42fe85fb009603b4728404b8006148c6d0850f1caa02546f9809d07c6012c20791cd0eae05cc0b38e28822b097c00183a3273a10cc29181151cc6105c6d480951bf6012c001801902ce38c208ac5fb0bfa03b619394788007000c2fe85fb01da17e408f813306cd03b608f8003273e03b412f8123022a0eac0b18db10bfa17ec2fc825f08660cf403183ab005e0254322809b0316170c2d483090d324ac43c091a50a2625ea0c5c0951c05058e001939c822b17e42fe8115026710cc2564115822a04cc20c942d1c8504ce9cf8d9d022a02546f7825f0096192c2fd85f90bbe393400c8e2502be130c6c096911c8612cc03e858512c1045606c825e81db000c0918e7504be17ec2fe83a50756396472480b7864a51e2001c123023e02542fc85fd076e0ef40018dff1c9239d46a38699256202dc9cc948c816f02546ff81631c6a1e040ab8dac800702541de83b7073217e42fe948d08da4e640768163000637bc6f9802f063610741bf87490d36015c04d81571b29000e025809d0006107408a8e4d1c72330c10b80b6822b107408a8e2519862f0c6a34115883a027410b8132800702740258e3f1cba38a46a38217264613fc00181148313047c2fc85fd2919048e08f85f90bfa5234091811f0bf617e42fe9399076e062421983671a0205c403c8d1483130edc9ce41239a22025467a811f0bf217f4a46846d09123414028841d031212b41cc83bd1a02330c0b1874919fa085c09180a102ae33b20c4c5fb0bfa10d4219825f06ce030468a417d9c7e391c1d18d00823f0254b1b40ff8ece1bfc11882ed023d036602981b3018303049c68d0481830e741d28d00816f1d2409140958bf201f403c81d71c3d020e6818e08810316745a540658a9a4f6a031c06500c5019e0d08c2080cb0194315888f094d01965338063805601b201dc63b0a020722015c02b034e00ac01b802b00ce26d401581ad033a00ec33580d901a6488c0729659035615dc041403b805600dc01d860100f2187c31687b70e0e00ac04086210c3a179431580d300ca018c6ed84a28077180403c862d0f6e00ac59380810c42187430f80d3031e0192015c66b00760b9c015403b8386034c01d817d0d8a01e432980b70732003c12684c90182034c24880790c5a03fc3db87070ee602544d1818b157505f636280790076194c05b8399001e034c0e1824d0992126c060c24d0c562d0431687b70e0e1d8412d919915e102de05b967d0c5619ac0be80c1095502de0c48503031205f40c492430c56034c51489cb016e40d416585e71625062611d81888317568c57c4189a9b2070c12684c90c5619ac4b584ab0c3e06242118ae509c23d3a0c4c66b0b9104fe069863b031100ee284803a812b4c74a158b24807704fc04a818b007639e40d7c24d00f24c1c3b88b7e831719ac0c5413f812a19ac09f818b899e47842ec8f4e827f39e4126803b01a650d204ace790076034c03c8a25260e2722032c57b11b623cc2d0853b1426285450f89d1143900ee01d80f50c56129c25686bf0a0a112403287bb0c3e263495f830d076e3c52032c61f0bf6034c31d85530bee062c228403b834e019a004c0d30076069c004850b00ca04fa004c09500122abc0d74009807605940b0819d0cda00dc24f849913b60d2c28694370036008c3bd951d01ca00245d19468835f00ec0b38095034e19b401b85fb037a16e44dd85c32ace06bc2869213058a150c2524095807619b404a922b090659220decaf3006e10da061c1bd132d00ee01d866d006e030c24c81af8926075ca6440c3818619b401d809503ae18e42f2813f0cda00dc2528c0d166e10da09fc1a7006e045c25240c3834e01964ed81b6807719b42e4803b00ca17ec33685c9076e06742e18b0d1c56030c4dd83910a7e0e3c0d3927526920fdc5668a41047a4abc23f83ff098257740ef82a9067216a409f810b04ae03c4386873d08ae4e542e68969280a2452061c66d0b920edc0e94065835e50241ed81af03c619b42e4803707ee019406184a480cb067406981a7035a466c26c80652735078e33685c90f8a0ef458b41af835e069c33687c5036d04fe069813e835f19b4a5881af035a154c0d380370186129423982df1c81030e3368b0d2962030c15485530be218d424688c502c6340c094825e83a700dc72041af8cda170c93081ae818719b406181de835f19b42e483bd0b86069c01b85fb035e16e4024861527a2045c67f8163269e12920d7c66d0b920ef42e1803706be12940d785b88297251c21d93df16a9018e03c931d04b6052c2cf8062833f199c0cf41cf8512021a04fc621024a027a0e3ca33022d070616a8cb1034e2a0c2d08cb6837b15642af4191834e064403641bba8ca4f4c0d38c04836f2f1c51c88be835f276c30a81ae836b142c54a961a835f536457781bd089a2314285848c8323199ca2c8037111e129c08bc117010253645648d250a16058cb1541178102064403384790cce566431d85fb0696045c06c865108ce15da0d4c6670b7a067e505866083230644333849f033e00dc72081d70d79068e1d2839d1ded067e033866701a618ec27285430589020630a80670c4201b42f28b3714e9019e04080670c3e18541ac8191806e12aa040d24300ce00dc1ac808080cf) (q (ReplayFast.packedGroup 6 0x7a40ee86bc83d3128424e836703cf0ab412f41e38c2a034c31d9459035507862d18956803b007400d801f013e094c0e3c453017104fe31581c703c1000e001813e8077000c01d41df80061e5a0e9c00308f502c600180b08393000c60041c38006305a0dec003154d06ce0019338835f000c59e41ad800626e20d5c003153d06560018e4e8327000c10f418f80061da20c5c003070d0626001890e82fb000c471417380061f0a0b1c003274d050600195628267000c17d41238006333a006c0030019047e0018a40822f000caf74115800646ca082c003028103fe001949481f7000c29540ef8006477a076c0030325037e001819481b3000c2df40c980062d0a060c0030ca102e600185f6816709ec6a040a582ae052204fc01d003e152204bc02b006e025cb2c4099899e003a04bc02b034e01b4015811701a6025caee889b00f252ec062862d0f6e1c1c03a4097805608ec33a81d2805700ac03640898006520c3e1408180c600cc3db870701f501be031897a805700ac1268c20806748cc5cb402b8102097c019806f012e00ac1268089049a48cc3db8707013250eca258b7716a22d6c2138f1f11f2003a04cd42b1361025e037802b049a00cc04080ef12f625ac04c800f05763c7c015824d256e2cec91987b70e0e1d8447d9199012e003a04cd2330f6a468447c89392629025e001863d099e3622044d42b170101be015824d12f600cc12686030c621ed48d0806f12d500ce0198089046a274c17e8b18812b05fc33b82bb1666057c9ae4089806601e4126802b0006337c0bf82bb0bb64e9cae3800f01be0f7464183c91cd100ce126802b12f6000c03c82bb010202242d6800f012a4bf43db871b006603c204ac0030102022415d81af0b5a003c26a91df279a093403c8b25020a3632044c079049a26c4504823f25fa1edc3da91a100061c6c30182bb0b5a270c00791bb2d3e0b5c81885972ac90206077808680df000c15e867504720ae496f800e80a328f412f4041847e0b44384400f81120104007805112d2018c0e38081146601ba040c0510082003c4b480631466071c2d2808080a30144020806d012a168404b8099013e069c5e4409f808209dc3db8707263a02640698097034e2bf204cc59d0129025e524805114b2010409282b104ee1f04399937d014220540098219012a16bc0834095808209dc3db8707179a034c35a4081951216745434051808200ac4b480d300a2020457e8bc9258e0102040c08100820934092802b12d22b1c2ce8bcc80a30104015896900f2003c0d380510d161eec041cac7148901460d380d300a1010656f8095198d003e00780410192020c2d280d3010e003c02080c9116e51ec01c408d867e097a007c09900c6025c052800f04ee25a4046899304ee027c3db408d811a02cc4fc400f824a029404c800f139e17fc0dd4097808200dc04b40a58082034c05c80d30132003c565806312d2010412382770f6a1f042d191a10e662b8421984d5156e556c5498e868133026463880c08133000c0608247001e09dc08585a50f8201042698915113222dc04c88a712d2029499440c1808200dc4b040b9806e2bf2052c2d311c1027e4a08bba811b00dc020c04101130024044408380122582020c00f0106307400780d31596273ca1d81bb00da306c03c859f0b4216745f98a5918320234aee88d70081020e00780d30106021c4fb8cc100da09dc052809f12d1029600781912cb9027e4c989028107020c04f8bcd0b42069c524409f81062f342ce8bc88107034c04189a115fe05bc007806d00f20ac44b48667013d020e120931d0e1a1c1c3ae872d010627f40b78a550e1225a416382c916e656cc4644083a63a1c3c3e0800f04ee01b2007c28f0106003c04bc24712c1003e041800f198e003c56f40838106003c04ac1a71515020e04181a700f24c1c05c8a368107034c0078aff048e2bf40d3805194ca2882007c0d3010e014424b849d001e097c0418b6313e6323411f800911160cfc651408381062264474823f096d020e028849d128901460288493001e0aa4560405192a6025c4af86530a1a003c274825f27720aa44b1837b072a44d2007c49f094212641cc800f0ca6143406984ef01ca0aa44a9895f09d23ed2025c26900d900a611b82c48033028408340038032076c0014019800602542fc85fd1bce006401483c307760f0470c8e111c1a0294253846d06464b643ad83ef085500a69ce80198bf617e42fe811f086a10cc12f8e1f06ce383403c833c800700640b380028033006402585dd0bb200a42bc8399012a17e40288cfd1bd638a46df809d042a077c71c855b12fe049450780ff0b0d01460c480030a0e025400c8d2d0c8a17843268029000601440ad938306260302028cd25031100a6028802929b24f12014c05100060254326864502ce056c1898029010503062fd85f914bd014600185d90bc2059c0b2934c809700641db811e8033012c00185fd0bf20304682825f003234041cd80ed1a19006602585fd0bf60d9c0608d0500a2025467a80030c8a17241fb8d0902ce105c67e8019273e33b2025c04b0183000c2fc85fd023e120c28f84a28097097c00184e10bf617e42fe804b06ce030406c83a9073e0cf472a851f266a0a8a06cc25f0bf617f41b381148097097c02580d8822b000c2fc80ed02f9) (ReplayFast.packedGroup 6 0x10da01fc059000e536430a849f04be00cc002806327a213840018395001201b421b84d9081600fc96b8439025201e606980f1010e0904037807912ea4c344bb407981a6021c120874513c101be48982c911cd01b612f81db055900fe30a800929b2034c31d8d9f09b24e6c01f840a80c7001c30a849f00125364069863b00c6117c03681bd163657c404f820680db001c02c94d9093e0e54031966108ca04e4033c3e30012034ca3e825f0c2a0014333863b01ea07f459980c90e22019c0b4967080cf3adc1c28f5480c7076c0038059118a536430a849f072a097c019800f00120014069863b0ae601ac21b81a90006367c542813902ce067c2d4803f273610e407880870482018c580807703ee466c0c1802b01de00d42ea8a01073e3b3ca9f8e971db23a8c10981cb1cd900d61d2811a8057038c015811b075605dc8b484b3209100ae2ea8a011f924454015901f22f6414c20c80350426099a031c2092d562ae419b853706f6160430886ec807f00fc0a281c880b3496c003404981a638ba019c007009200240198a6e8097021c481814b13e90126003804b29b2001459a80488097001c30a80bb2ab100ce0038033009610c414b404b8066074c00384cf0c76377c0698667022a25c40028049962a1292019c237000e00cc07b80070c9e06640d281390a122b1201ec297000d00ce00380330a124f42019c005000e18540c5844303ee112401981d3040a55642524033800e18540c581f702ce057c22783db098a193c2688248805707dc87c4005800a001e003807c8027160412f4007805600f409280d3000e004c033803301fa316a01ec06f006500ae019803d005600f4003801301a626f4025803300be034c01e80072bb2093c0c680490496118c31380b8809700f4019804b00be4da4231404b800e29ba01ec00700ce00cc0318191024a00f403680790aa6016478b8083009501e603182770f6e1c1c09280330c560d642a8807904ae08f407e92a3095501e601e804a80db00f403182770f6e1c1c062825b0097001c346403d80c609dc3db87070066034c042889a800f01e401e947b0026019c0c081c3034e082411b8399009607f4844907b039a076c8358eb7042a034404e8006807b00f40d3809704ee1edc0e1870702164c740fa403d806607fc315805f04d603ca009c0dd010200cc26d862b002600f4161807b14da01b41ae81d903ae04fc07d406d810204fc0d18033031e07ec22f80de8027020404b81e902c609dc3db870714ce4c7406e843300da020404b806701a6070c5678013162107a603681c303e5058e03681c312ee168403681c30066058c01e88ba8227044c00741a38346037433984330b82020404b86210c4a16e20d1c081012e189c231418f8066020404b80dd031e4da4062803d00da070c09281a31d0207ca0d1c06d0415063e0b180dd0102097c21989c51a0e4b5c35882ac82db110c00741638102118a06ec0dd006618f4040862b02da00f40b184aa82db01b453740dd8102019c31580dd03221a2a06ec00f0066020404b827701a6070c5379435007a28cc5b280dd0b3e46bc5ec40dd812e09dc12f81c301ba31b205cc0b9027f025c09280fc8103017c019406f8936025a036c13f0065019e147806383fe00ce01981a700cd00ce01981c312321fac031897b120a0b3403681c30102042a019c16d0386068c03380630cea063c0078d8b2b2e0a74abb8423006616a43da91a100de180c47c95cd0cb1068e033809502db070c106894880db0494301806703fa2c241a78d7328fe10840b6406780ce50ac085406780f2019c13b87b70e0e068c0854067985e018c0338a3f0b422e22033c0630216019c0f4862b158e1a2c03694f7148907a6033810b2876262c2d381e9135908360e180d3256e50e4085420b81a62892103c253017107fe02f809681bb1ed48d087b70ee6037427691930b1a52aa0fac2dd17b107ce5138bd883d328ec04b40138ce6004a0f1c99b001d05b6050816c8387283c06982770f6e167438388db03474c74078401384ee1f04399937d0b8e004a0b9c4c1001d05c69d7800e82db086408340dd8f6a1dac8d087b70ee652ac27680dd044a492206ec43f08ee48f406e91928057017c01540ef86ee0de40e040d78676097a04ac1a701de126c18082a902fe19dc5ab80950056035a077c301057a135c0bf82a90cee2d5c069809528f600ac1b380a902e21a7c077402180422caa045c08b292503ee12f828d01f612aa002c503000901560048366800b002424b8615000a128433792af072a01540f485c880ab135402a40f58092092c0b9400581ea05b424b849d01a650648e886150a3e18ec00492af0d7a070c002416d8a5a147c51486150a3e078c0b6852d2c221f1a08dc1f3034612cc08d41a383463bfa0f9cef3073a3bea0f7c08728da22ca0f1c16d0c2a034c31d9277058a03ea0cace9d09663bca0b6c16d03b61af20b6c1a7093a034c0f1852d0a4a18ec33780c903e203d425084970c2a06b40f780d30c7605b40ca8a6704a507c6161958283df127406980e50cde128424b81e30a3e14b429281ef0c76032412f843302720a9444941efa55e0e520f1c66f0942125c0f1863b093a128412f866f03de032426a8009149907be31d80f5092e185424e81ad0942097c0d382ad06ce01240b68ad683d3)))) (q (q (ReplayFast.packedGroup 6 0x3f1a04acf0309663c22037c493000d018e031806f001d0086010913a8017002c0074037806e001a01dc03b124100de250849d0552034c01b84d702fe0af405489d3168e09bc0994037892e128424e93b90552034c01b80e500973edc0258faf2a0e3ec404b96611d11012e04183951f6100de064809501a600dc0258f908167018c0b94095818a05fc26b82bd029a058426b80c502fe0af40a6809514d6459c36080b327960362059c17f09ae031415e814d02be2c62053cf0d15523a8a019c0332132428c04b8eb2806700cc05180ab1d6d00ce757809b213500868a084b3208d003635280ab0d5500060038009000200340034001800203d401984db019a029c2a3968f17de008420080a58a8e043c0528356814f001c06686170af2073491b40739dda025c8aa4033819a001c30b844123360ec40e2400180be0002006c4930761000600380cd0c2e49dc22f84652bfa000403c816101bd0006003866d01ea00cca2c80cd000e185c24983b101a607149e68103093a000c0f5818108d2117c36385550846115421b815f07c60d346cf8027014e02fc0a082c503fa031c11b800d00e6000407b407395a2366415f4001816639840008215045a1bfc37e932725f24b9c0398f5a81673d9483a8bcb1f5100ce00380cd092612740018b2903d657f41d892f70302034c234845f0d8e03d42aa877701e610dc6cf80b300060b140fe82eb09f208dc01981cd1cc203dc0278001042a08b43ca86fb1eee39947bc40f79d82025c86540b3816603fc0be80f9107903d6003835b093a0d8421b40f39cfe025c7a340df80ce05ca066c007077a124c0048003019a09a406480d303d6034406f895712f6021c48c80ef92d6038e27494dc81bf004c06ec1c1000626044b6800304d2117467187cd0e0e512c46c40cd961a0332068c2a91461033600488ed019a0ef400940cd961a23ba064c49d000d02f6476801311dd02ee0519142817312a433780b18952249431c405b8732016a056c39902f102ae1d0825e81470e8c12f409f8752097a04dc3ad04bd025e1d2825e810b0e9c12f4083873a097a040c3ab04bd01fe1bd825e801f130c007407d898a003a03cc4c7001d01be283800e80d713440074067899a003a031c449001d016631e800e80af18ec571404b8e26001a024ca7304bd00fe2a381928077152c2894035819648b2014c0ab00522cba019d107208612cc8844003800600ae5868006803b01ac12f4015a60611ac2524003a9b2001433380d30c76194c00380090c2a00cc0078059007e005401d801d2422000c3c88139022202c401581fd006a108c67d85bd00920e641e18431077a3a54033804b09c2059c02b806300de3af47618ebb1d8a0284109807880df3a549b0806f1d923b2c76680a100f3105c083406f9d2a01bc74d8e9317fe3b42037c1850142041c11687a10dfe0f2c9938f07060a3bea031c09b00c601bc03c821b00fe026c03e92bb04e24c8c8828ae9220d01f68028ffd1ffe105c342407980f2471486f407981a2145401790f30ab643c2037c06f215642a4852802f17c501be03c806f20760abc858406f813601fa031c09b00c601bc03c807d00ff08b45b786fe80fb026c8598fe7207642d485880ad082e595a03cc213019901be04d90ab20723f9401787a480c7018c110821b042a437a031c09b00c601bc87090e3082e053a037c0d110ce00bc7f74063813606140dc40578ca614643c3877300ae01f4031821b00de07b403c859f243648a4630406f80fa305403f827100dd01fe7ee84ff1fbd01f6835906120b6417c10b84fe80f3018c101821b211e01be84584ff20e9018e83682c120e1015e7528e911d4e3a645ff8eaa8097002402580571d623a642598eb480af018c02b8efe80cf021c4a381cf087a1c14463896b2c5e23aa02bced71d8e3c1478680a1082e30c2025c6670c2a198c1638e9503fa0024a6c80050096015c04d806f00ce01e4872910d2006446c822821b030a00bc056893280f3034c20e8063010e240c4a380bd18f64c4410d83d880df01bc85b903b096642d2037c09b00de434485690dd042613fa037c0d3083a018c08382130179015e02b806720d240bc259906480cf034428a802f0ab6280202bd07b20f2416c2ad81c0809707f4004800501a618ec071804b02320b0caf68211028e019c02b906301a241da033c02f005a3ef202bc0570d2e1b8c0ba806321ae0344889406389c6078449a404b81ca01fc46a8f47021a012c7be8f5109c6579a024c005002a00fc2524035807a00ae00386150c76034ca6c8009006600fc00a81ad008e2c3c1298549038d005600386150cce18e40ed866729b2001c004861501a6126402c88c50c76019c031847d0cbe22243c8806f007e11342fa844b00662afc73380790b7a0124002843703ee097c007947900d61c4439394ad00ee005424c825f00d611b44b8802b023200d40e585d5140210741398ecf1d2e3b647518213251901e630a86670c72097c00480050c7601b41b389ff031213743888aa480df001c30a80d30c76536424c806700c6112c226858e80cf06cc1c84063800e185433381b4807f001c24980070f22001c30a923729b2001c24f839504be0164019800f0012018c9e884e1027200fcb308067014603c403c843f00dd019e24f966108ca53641ca800500ce) (q (ReplayFast.packedGroup 6 0x34c064803b01ca0434088804a800b034c064803b01ca04340888005009659bcb1d82d10282021a01dc0f7007602e4088810d0292014402580b10a5a0464002850f025a016a07bc0050139016e76d935b20fd014606980b1022210cc96d403b817204340a480f702f6058402d85e50aa604440b28051019210cc01d4165a25e44a404b8edc82c3044407b8cfb05b649f205cc0c9021a044405c41498222394a07cc161029102c6064810d022203dc05880f8801f003c09680f52249058e89496611dbd057e27184ed12e5037604889ec806f00dc06e415d806e17a20a7c0371571015e01b82e0807300dc02b40078072001a073c03701cd053600380370889052e01b8336828f00dc15f4145a46e001a0a0c0370b2904fe01b8710827b00dc5d4413babda001a09cc037284104ce9288006825b00dc6814129806e57a2092c0371149017602e8006823f52b4003411b8d7a001a089c0370589040624c800681ef19bc00340cf8c6a001a05dc619000d02de30b8006816b00dc61540ad806e244a054c0370375027601b82ea812700dc0c0408f806e2462040c037122d01de01b891c80e300dc48d405b8c72001a02ac0371159011e31b8006801300240ed8007008e1264746804700aa016c7e8806f010202dc7e040479fa2024c0388fc7013a3a34023808100ee1292023c08f01e6001c0388fc701a60e5c14b8046811f023c7d58e8d00e23f1c2aa83b31f82351c34c86f3015901c60478fab06e6024c03880a8813b001c337808f0b91024e0ed8008811f075c004407782363f02038c007006e127c07980091fa20f147e382a11d1a02740388fa5042a2c842ad8a911f9e107c20b81651fa63f347c6865d064e3ee41b7827107fa06fc46a808e80e30734004405b800e12640544055800e126405480071fa23a3424c80811f82352c0ce81a70aa2047c0fc823d1f4e001c7e88e8d0932020403780d3010e03c40f7935103ca2532017c09113d500860488894802f00dc07b400b800e0a840ae81650015002600380370012126425086bd016a005c0ab818102aa056c0ac806b001e2d3c02a4017800e005c00484990d7a034c0438021228200bc08180f1077644cc02d815d08ea402a02dc03712264f744ae4055800e00dc35e8d0308b500be00380212282002425084990d7a02d40698171005e044c03594cd001e19242f386388043001c01b86bd02ce448c681816502ce066c00bc007161a001c01b86bd0042001c0048017078a44cc25084990d7a02d424f8ee101a645040178113167204047d9900b005a11d454c805a805f001c01b80d3010e002435e84a10932060407290871f660cdc14c88a509d24f7a00bc007006e002425084990d7a02d424f8ee1076644b4017805b0d221cd400d86390bce179430b801722760c7402a914102e6106403583cf0aa60604155908680ab001c01b86bd0043059c6819122803719b40034009806e001c06980771f66033c004801b0302125c09c839502a644ca00dc021000e44b40679143010602048998ee125ae018400d801f027a00ec3cc9255071d008600480cf00ee3ecc3578ee1005a1abc770811902b601547b88dd5028604b40104055800e024c673869325f201c41f180548013001c06781290cde04e4004927d05b644cc05d8007019e04a409c866f001249f416d9133024a44b2004c007019e04a409c8497001204cc8964139800e125c05c4133819e01dc7d980d302a6541c8994009800e04a424b80cf00ee3ecc069800925ee00ec0a98a2905b644ca094cac1019f001c03b8fb300de127406681332266033c0f18051016a4b5c3c88f71210e04840948139029104ae09780c0825300dc19b807f113d033e0668133226602eeb3080ba819b4bdc00340b581ea033203bc129228601dc234912d01022f847704077800e450c0948e1b01a6039409586170c7219bc252847f016a44b493a808100763b843cc807700c102d659c947d016a033a095c12901a604aa099c06f072904ae1ca839100de5062094d133260602ea010c02100f904960419142823701bc99740d19bae001a048c0910056043c0688037128e06ec6f28c290f0a4684a3585a9000e00249288292821f043c088c4a1000d043e0038009021625242d28038817f4cbc358838f003e0cbc03080bf02e50246048800700122522086c497000d02460038091128e125c4a141078542001a048c09101a3000c4a8409181a600dc0dd802b0b3a236c5af936727f900de00382a9000e024406880371581029e305860d03810256053810701560252083ceff1df612cc74f40ff800e4bdc52740d181fe488c0f58007161a034207cc0bb2a0e03e2068c0072772034207fc23b000e49dc2f393b905520a7c24f9665045604ea05fc6b102aa027a042c3cd0d3e0214355400d801a0f3204fc09f017e03fc0838081012b02547504107a2da12cc82540ff813602140ca40bf817e026c0428ef6817f3c240409170813f029c500809f017d03e676f80bb01f244da07ec54d26a103ee4b6898109d2070207ac0f52a4625ca07ac4ed01e903e604d913281ef04ac0c040f589ce2552079c009000d037e306865b09c213b40b840d9a5da022c27084ed020605c2066cb292281031e0b680de817702ec04b80ab1dc102ee05d8ee2817f415c8c884b3231502a67468fd1012e) (ReplayFast.packedGroup 6 0x24c26d806f02b604b400b809d00360e54002801509c601640958170802b00dc8aa91610d5e020c8a6400580de2572000c05f008e143c04e806f00660054000930303d601840f1801f071e04b407a9161229a020c8aa400180660074000806f076211a400a80d3008e143c04e812d01e2021c002803722ae423c7dd8eef015a239c4ae80f5005a1c64045818701d5007600a8025013a01bc00e812d004e38dc0278036804f011c287806f01ea009c01d403780e6458200ec02501a6007433d81aa804f034c02c8171018e078c09a81df00b90056096806f008e143c0198b2900ce05b4025802501a601640d58015003a11ac02281df018a01bc06980470a1e027403a87052342012406a80db004e03b40e285b9018600dc47740498a1e0494671814a8067011c287806f00922ca4033816d0066598400a403380de009402480470a1e2ca402c804f03ce00cc234805101e604fa028c06f165205b40338059003603e402a805100f1015609b80c0809f034c0d54049809e0122028ca8d0ae1013e012806f01a61ac401c81aa8093011c04e8049006604b4027851122c201448aa404fa2a6457c04b8eea8093006c01185c8808f011c0648146808f01bc0698049015a03246578047010d012602f80490192240c04e806f01a625cc0438025000a013c06281e31652057c8a69161010638dc0d59154809f36bc8f181030e0a468406f400580de119422f83b10002455c025916102be11d4002901280975a4c0224049821603240248b911206027402f89730c1a020406c804b0c1a10fc0af876f22c2457432d80ab032e1f3a025c22712e6240c0b881032b3e1c8c3e9946f0cb10126270825512e6183432d87cd0e0e073a023c047026616a465480f300de014c5b34047808e03cc0378a4b0b3a011e037895a807f02444f7400b8b5204cc079802b1392034c0058aec8033153ca25400b808e00fc02780190b6216cc168800b145a1cb201fc23f0bda00fa023c5ab00ed00fe00c85a90266015200cc5a50b56006407980b480330b4411f85a9003247bc38a872f05e6006c2db40198c1616cc2d880190aba08fc12b87a329ba2d3438282290cfa02bc2388126803316a407981331175002e17a801905e500160058004804b033c002402383ba0012004c009004602ac04d8e8a804700947474017802e024c02b80c9022203cc01186af0a4e043429180bf0092001405b801701260324079811100460d9c02b8527021a148c05f81d10af217c42a280e1119500960518fc88047001400b80930222015c293810d0a4602fc036401782f6001408380f3008e05ac038804b00de005c19c8367151e008cafe815500c600e408a9463027a4e54ae7961e80470014025806f00e203cc00b80d3008e0d9c0838a8f0d5e02dc02d8105022e056c0aa8e670811005e0ad800500e2011c00b84dd00d614a4098811d0402027a00bc005009601c40838047016e005c21b815702aa008c733838d0361008e01c81050815005e02580710046055406980171cce01ea011c005004a008c00f95d302ae00fc0e8827480f70014059809f25ae077455e8150802f01bc00b94191cce02cc00b9303013d014605580971e11012e002807100f610dc25284db020e000c0ac815b00961abc6448d5508be05cc073815f02aa02540289191012e45fa025c005094a041c06980b7009629c40d581e7029a005203dc00500e2129426d8047016e056c03e815502e2021403d92d70096041436088a2810b001408380d3081a2a141e383431366077c3c583cd0d72020c34f407d800a05640238071094a136c07980b72c16117c08a80888097055496b804b03cd01c603884dd01e629bc01e800501a601c40a1899f016e0edc0d280a5297d01c603e807102b22a8c09d4071800a011c038811480fb06dc0028071008e04040ab80b7023e1f14218810513d247c4183812f03a2103415983570af101c60028107016e17ac01c81592ace0cb42bc81d50d11016e074808480a7001408388f0800b00ac0024051812a028c04d917b230a12cc829404b8d62355404f807c800b03cc002400f80d604ea002c051000a003c0668053014e034c043804b11ce23b447788e50a6a10ec02d404b81a6021c25280a7047e012c05880710a6a006c0568081015210ec3d58ada8163006c069808729ba168c2d2807f09d222e4b19893680ff006c45a96331269012e06980870096255a007c0d3010e01bc0298005001e255c476804b81de023a007c0d3010e017c03780530ca60334002800f017a004c03880fb29b9003e0a285e3001e017c0378053019a0014025896d12aa01fc07f404b80be01bc32980b100de451c02584e909b604ec5f540b185b6059c89b815d224d003e029865300de001404984db000a05640ad814502aa179c00740538006014c0a280bb12b9014e058805308da01fc4bd801301fd02c6069808700be046c080805312a225ec47a895d00d310ec29a861300b701a40784053800603344c0405181760512025c11b2112451c01dc129024900d603d81f0806305bc01a40058172043408883950192034c01d804b000a0434088850f0062021c0a98edf223e00b40ac90832712032c08740318192034c01d804b000a0434088815300760324088850f25ae014c88f8f6d006205640b190830242225406b89e48097))) (q (ReplayFast.packedGroup 4 0x864050804d00860422003c005130100060008009000e0d9c04380e5001a0244065808d01fa3f0a006c007112500264c480078012001c44e400980560004003802f010e032c009800300120034ad082590e1a1c1c02c80990e7a1cb406884590876004465593fd19690046008942524e651c2006c0870026032c0018b77170205bc01889c916062d9c0088059003100260008007005e23b404380cb04b201640148122800f001c00480930002001406e8087129603940a780fd1f4100260038001086600140868b2f072a008c4a580e50011001e0438017002a1354219810d165e28a4011801b001a034400381fd0225006e9df86b11a0d005600080150b3a00fa00ac017010e00542ce8065114100562ce8087002a032c00080e5027e3e8200ac001010e280c09c936701ca3e82009c08f0b3a01da005c00109ba00d2002c0010036002c00a8003010e004c05485a512a2001400388b3001e251c27394dc8033026406840138036002c0098087002a023429a80188017000400d80150006021c00e80a90016254200ec0690202000c4ae800b0159006e0438015000603cc4bd808f0017002c6544015805603cc4ee400f80b2003a002c0210003000c015806f013a011c0008017025a056c02f8395000a0054273815502e1001600080470a1e) (q (ReplayFast.packedGroup 2 0x25ac4ab88ed01c625ea003c001000604040038bf100a600042d285a301c601fa003c00101e60444b0f400581e6004a000c0d301e600246108001001e001400b80068013001400b80010342003c003c02b007a002c08e8039035d0016001800512ea014c003808700260014a6e8b4d195201042ce87a30842) (ReplayFast.packedGroup 0 0x101e600ac00281010222034c0438003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36631 : (runProg 6 (evenMask 217) (s36631,get4 s36631 0) p36631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h82 h84 h93 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s36631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4087,Z7243,(R u1 Z3 1)⟩,⟨(R u54 Z1086 54),Z5036,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1963,Z5609,Z1963,Z1963⟩,⟨Z3018,Z6524,Z3018,Z3018⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4691,(R Z7445 u28 28),(R (R Z296 u69 69) u72 72)⟩,⟨Z1373,Z5279,Z1373,Z1373⟩,⟨(R u108 Z2219 108),Z5741,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3322,Z6716,Z3322,Z3322⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z7691 u28 28),(R (R Z543 u67 67) u76 76)⟩,⟨Z1639,Z5396,Z1639,Z1639⟩,⟨(R u79 Z2434 79),Z5998,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3548,(R Z6867 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z4897 u12 12) u76 76),(R Z7825 u116 116),(R (R Z810 u72 72) u76 76)⟩,⟨Z1788,Z5498,Z1788,Z1788⟩,⟨Z2669,Z6262,Z2669,Z2669⟩,⟨Z3756,Z7022,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4271,Z7277,(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z5200,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z5632,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),(R (R Z6564 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7477 u116 116),(R u7 Z342 7)⟩,⟨(R u84 Z1429 84),Z5314,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2285 108),Z5778,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3375,Z6774,Z3375,Z3375⟩⟩,⟨⟨Z663,(R (R Z4837 u12 12) u76 76),(R Z7735 u28 28),Z663⟩,⟨(R u1 Z1677 1),(R Z5423 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u108 Z2486 108),Z6036,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3595,Z6894,Z3595,Z3595⟩⟩,⟨⟨(R u82 Z899 82),Z4944,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1824,(R Z5520 u93 93),Z1824,Z1824⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6322,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3821,(R Z7080 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4415 u93 93),Z7337,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u57 Z1242 57),(R Z5222 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z5662,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3198 126),Z6604,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4782 u12 12) u76 76),(R Z7591 u28 28),(R u65 Z431 65)⟩,⟨(R u126 Z1545 126),(R Z5339 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2342,Z5821,Z2342,Z2342⟩,⟨Z3428,Z6809,Z3428,Z3428⟩⟩,⟨⟨Z692,(R (R Z4858 u12 12) u76 76),(R Z7760 u28 28),Z692⟩,⟨Z1729,Z5441,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6108,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z6922 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z943,(R Z4971 u93 93),Z943,Z943⟩,⟨(R u108 Z1859 108),(R Z5551 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6416,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨Z3864,Z7147,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4575 u117 117),Z7415,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u82 Z1322 82),Z5249,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u108 Z2166 108),Z5708,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3259,Z6652,Z3259,Z3259⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4799 u12 12) u76 76) u93 93),Z7636,(R Z487 u76 76)⟩,⟨(R Z1579 u15 15),Z5365,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2401,Z5868,Z2401,Z2401⟩,⟨Z3471,(R Z6843 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z4877 u12 12) u76 76),(R Z7794 u116 116),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1756,Z5472,Z1756,Z1756⟩,⟨Z2634,Z6200,Z2634,Z2634⟩,⟨Z3708,Z6979,Z3708,Z3708⟩⟩,⟨⟨Z1025,Z5006,Z1025,Z1025⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5580 u93 93),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2953 121),Z6484,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4003 u12 12) u76 76),Z7197,(R (R Z4003 u12 12) u76 76),(R (R Z4003 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4099,(R Z7248 u28 28),(R u1 Z7 1)⟩,⟨(R u82 Z1107 82),(R Z5043 u117 117),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1974 u118 118),Z5615,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3022 57),(R Z6534 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4735 u12 12) u76 76),(R (R Z7451 u28 28) u116 116),(R u7 Z306 7)⟩,⟨Z1384,(R Z5288 u117 117),Z1384,Z1384⟩,⟨(R u108 Z2224 108),(R Z5749 u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3333,(R Z6738 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z7702,(R Z621 u15 15)⟩,⟨Z1649,Z5402,Z1649,Z1649⟩,⟨(R u79 Z2443 79),Z6006,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3566,Z6875,Z3566,Z3566⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4921,Z7834,(R u82 (R u65 Z843 65) 82)⟩,⟨Z1794,(R Z5505 u117 117),Z1794,Z1794⟩,⟨(R (R Z2691 u20 20) u56 56),Z6276,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3760,Z7042,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,Z4311,Z7282,Z35⟩,⟨Z1196,(R Z5204 u117 117),Z1196,Z1196⟩,⟨Z2052,Z5638,Z2052,Z2052⟩,⟨Z3069,Z6574,Z3069,Z3069⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4769 u12 12) u76 76),Z7569,(R u1 Z389 1)⟩,⟨(R u84 Z1438 84),Z5322,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5795,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3382,(R Z6783 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4842 u12 12) u76 76),(R Z7741 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,Z6056,Z2495,Z2495⟩,⟨Z3613,(R Z6899 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R Z4952 u93 93),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1831,(R Z5530 u93 93),Z1831,Z1831⟩,⟨Z2825,Z6330,Z2825,Z2825⟩,⟨Z3833,Z7119,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4439,Z7370,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u121 Z1265 121),(R Z5227 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z5674,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),Z6618,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z457,(R (R Z4786 u12 12) u76 76),(R Z7596 u28 28),Z457⟩,⟨Z1554,Z5343,Z1554,Z1554⟩,⟨Z2347,Z5827,Z2347,Z2347⟩,⟨Z3445,Z6818,Z3445,Z3445⟩⟩,⟨⟨Z699,(R (R Z4862 u12 12) u76 76),Z7769,Z699⟩,⟨Z1740,(R Z5450 u117 117),Z1740,Z1740⟩,⟨(R Z2556 u117 117),Z6136,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,Z6926,Z3651,Z3651⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z4978 u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1879,(R Z5560 u93 93),Z1879,Z1879⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6432,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨Z3880,(R Z7156 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4607 u117 117),Z7420,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨(R u108 Z2177 108),(R Z5713 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3293 126),(R Z6668 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z491,(R (R Z4805 u12 12) u76 76),(R Z7647 u28 28),Z491⟩,⟨(R u79 Z1598 79),Z5372,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2407,Z5964,Z2407,Z2407⟩,⟨Z3501,Z6849,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4882 u12 12) u76 76),Z7800,(R u79 Z754 79)⟩,⟨Z1760,Z5476,Z1760,Z1760⟩,⟨Z2655,Z6214,Z2655,Z2655⟩,⟨Z3715,(R Z6992 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z1038,Z5014,Z1038,Z1038⟩,⟨(R u54 Z1930 54),Z5589,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2957 121),(R Z6496 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4023 u12 12) u76 76),(R Z7217 u28 28),(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4197 u93 93),(R Z7256 u28 28),(R u1 Z14 1)⟩,⟨(R Z1126 u118 118),(R Z5052 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),Z5620,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z6542 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4739 u12 12) u76 76),Z7461,(R (R u7 Z317 7) u15 15)⟩,⟨Z1391,Z5298,Z1391,Z1391⟩,⟨(R u108 Z2270 108),Z5762,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3351,Z6749,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z4828 u12 12) u76 76),Z7713,(R u79 Z629 79)⟩,⟨Z1655,Z5407,Z1655,Z1655⟩,⟨Z2463,Z6018,Z2463,Z2463⟩,⟨Z3572,Z6885,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),Z4931,(R Z7846 u116 116),(R u65 Z851 65)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5511 u93 93),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u54 Z2725 54),Z6300,(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3780,(R Z7058 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4371 u93 93),(R Z7297 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5210,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2068 120),Z5646,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6582,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4773 u12 12) u76 76),Z7579,(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5328 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2308,Z5802,Z2308,Z2308⟩,⟨Z3388,Z6787,Z3388,Z3388⟩⟩,⟨⟨Z682,(R (R Z4848 u12 12) u76 76),(R Z7748 u28 28),Z682⟩,⟨(R u65 Z1701 65),Z5432,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2504,Z6074,Z2504,Z2504⟩,⟨Z3618,Z6905,Z3618,Z3618⟩⟩,⟨⟨(R u82 Z910 82),Z4960,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1845,(R Z5536 u93 93),Z1845,Z1845⟩,⟨Z2842,(R Z6342 u116 116),Z2842,Z2842⟩,⟨Z3840,(R Z7130 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4463,Z7378,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1277 121),Z5235,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z5685,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6630,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z463 u12 12),(R (R Z4790 u12 12) u76 76),Z7609,(R Z463 u12 12)⟩,⟨Z1560,(R Z5348 u117 117),Z1560,Z1560⟩,⟨(R u126 Z2384 126),Z5838,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,Z6830,Z3451,Z3451⟩⟩,⟨⟨Z703,(R (R Z4867 u12 12) u76 76),Z7776,Z703⟩,⟨Z1746,Z5458,Z1746,Z1746⟩,⟨(R u82 Z2596 82),Z6172,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3665,Z6939,Z3665,Z3665⟩⟩,⟨⟨(R u84 Z1001 84),Z4984,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1894,(R Z5565 u93 93),Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z6452,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3885,(R Z7165 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z269,(R Z4635 u117 117),Z7426,Z269⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨Z2202,(R Z5728 u117 117),Z2202,Z2202⟩,⟨(R u126 Z3303 126),(R Z6684 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z4809 u12 12) u76 76) u117 117),Z7660,(R (R Z514 u12 12) u15 15)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5376,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2423 u15 15),Z5980,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3517,Z6856,Z3517,Z3517⟩⟩,⟨⟨Z778,(R (R Z4887 u12 12) u76 76),Z7809,Z778⟩,⟨Z1764,(R Z5484 u117 117),Z1764,Z1764⟩,⟨Z2659,Z6230,Z2659,Z2659⟩,⟨Z3733,(R Z6996 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z1049,Z5019,Z1049,Z1049⟩,⟨Z1937,Z5597,Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6504,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),Z7231,(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4251,Z7272,(R u1 Z18 1)⟩,⟨(R u7 Z1139 7),Z5196,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5626,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R Z6550 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4743 u12 12) u76 76),Z7469,(R u7 Z338 7)⟩,⟨(R u84 Z1422 84),(R Z5303 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2276 108),Z5773,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3357,Z6764,Z3357,Z3357⟩⟩,⟨⟨Z652,(R (R Z4832 u12 12) u76 76),Z7718,Z652⟩,⟨Z1659,(R Z5419 u93 93),Z1659,Z1659⟩,⟨(R (R Z2479 u44 44) u64 64),Z6028,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3589,Z6890,Z3589,Z3589⟩⟩,⟨⟨(R u84 (R u82 Z891 82) 84),Z4939,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1818,(R Z5515 u93 93),Z1818,Z1818⟩,⟨Z2735,(R Z6312 u28 28),Z2735,Z2735⟩,⟨Z3800,(R Z7072 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4391 u93 93),Z7320,(R u65 Z63 65)⟩,⟨(R u120 Z1223 120),Z5216,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2083,Z5657,Z2083,Z2083⟩,⟨(R Z3119 u116 116),(R Z6594 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4777 u12 12) u76 76),Z7587,(R u65 Z424 65)⟩,⟨(R u126 Z1539 126),(R Z5333 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5810,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z6792,Z3422,Z3422⟩⟩,⟨⟨Z687,(R (R Z4853 u12 12) u76 76),(R Z7753 u28 28),Z687⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R u57 Z2516 57),Z6092,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,Z6912,Z3633,Z3633⟩⟩,⟨⟨(R Z938 u20 20),Z4965,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1851,(R Z5541 u93 93),Z1851,Z1851⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6408,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3860,Z7140,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4531,Z7411,(R Z164 u20 20)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5239,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5689 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6642,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4794 u12 12) u76 76),Z7618,Z483⟩,⟨Z1568,Z5358,Z1568,Z1568⟩,⟨(R u126 Z2391 126),(R Z5849 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3456,(R Z6837 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z4871 u12 12) u76 76),Z7781,(R u79 (R u71 Z739 71) 79)⟩,⟨Z1752,Z5466,Z1752,Z1752⟩,⟨Z2620,Z6188,Z2620,Z2620⟩,⟨Z3690,Z6965,Z3690,Z3690⟩⟩,⟨⟨(R u84 (R u82 Z1008 82) 84),Z4992,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5573 u93 93) u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2949 121),Z6466,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z3985 u12 12) u76 76),Z7189,(R (R Z3985 u12 12) u76 76),(R (R Z3985 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z292,Z4667,Z7441,Z292⟩,⟨(R Z1364 u28 28),Z5269,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2213 u44 44),(R Z5734 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3317,Z6708,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z531 79),(R (R (R Z4814 u12 12) u76 76) u93 93),(R Z7671 u116 116),(R u79 Z531 79)⟩,⟨Z1633,Z5384,Z1633,Z1633⟩,⟨Z2428,(R Z5990 u28 28),Z2428,Z2428⟩,⟨Z3524,(R Z6861 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4892 u12 12) u76 76),Z7820,(R u79 Z787 79)⟩,⟨Z1771,(R Z5490 u117 117),Z1771,Z1771⟩,⟨(R Z2663 u116 116),Z6248,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3741,Z7006,Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5030,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1952,Z5603,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6512,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4059,Z7237,Z4059,Z4059⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4089,Z7245,(R u1 Z4 1)⟩,⟨(R u82 Z1103 82),(R Z5038 u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1965,Z5610,Z1965,Z1965⟩,⟨(R u57 Z3019 57),(R Z6526 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4715 u117 117),(R Z7446 u28 28),(R (R Z297 u69 69) u72 72)⟩,⟨Z1375,Z5280,Z1375,Z1375⟩,⟨(R u108 Z2220 108),Z5742,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3325,Z6725,Z3325,Z3325⟩⟩,⟨⟨Z599,(R (R (R Z4819 u12 12) u76 76) u93 93),(R (R Z7695 u28 28) u116 116),Z599⟩,⟨Z1640,Z5397,Z1640,Z1640⟩,⟨(R u79 Z2437 79),Z6000,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3550,Z6869,Z3550,Z3550⟩⟩,⟨⟨Z811,(R (R (R Z4899 u12 12) u76 76) u117 117),Z7826,Z811⟩,⟨Z1790,(R Z5499 u117 117),Z1790,Z1790⟩,⟨Z2674,Z6264,Z2674,Z2674⟩,⟨Z3757,Z7024,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4283,Z7278,(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),Z5201,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z5634 u117 117),Z2030,Z2030⟩,⟨(R u121 Z3058 121),(R Z6568 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4749 u12 12) u76 76),(R Z7481 u116 116),(R u7 Z343 7)⟩,⟨(R u84 Z1431 84),Z5315,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2289 108),Z5790,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3376,(R Z6777 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4838 u12 12) u76 76),(R Z7736 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R Z5424 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u108 Z2487 108),Z6040,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3596,Z6895,Z3596,Z3596⟩⟩,⟨⟨(R u84 (R u82 Z901 82) 84),Z4946,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1825,(R Z5523 u93 93),Z1825,Z1825⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6324,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3823,(R Z7097 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4419 u93 93),Z7344,(R u65 Z68 65)⟩,⟨(R u57 Z1248 57),(R Z5223 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z5666,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),Z6606,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,(R (R Z4783 u12 12) u76 76),(R Z7592 u28 28),Z436⟩,⟨(R u126 Z1546 126),Z5340,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2344,Z5822,Z2344,Z2344⟩,⟨Z3430,Z6811,Z3430,Z3430⟩⟩,⟨⟨Z693,(R (R Z4859 u12 12) u76 76),(R (R Z7761 u28 28) u116 116),Z693⟩,⟨Z1734,Z5442,Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z6112,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z6923,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z945 84),(R Z4973 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1862 108),(R Z5552 u93 93),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6420,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3866,(R Z7150 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4583,Z7416,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1328 82),Z5250,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2171,Z5710,Z2171,Z2171⟩,⟨Z3260,Z6654,Z3260,Z3260⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4800 u12 12) u76 76),Z7637,(R Z488 u76 76)⟩,⟨(R u79 Z1585 79),Z5367,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2402,(R Z5871 u117 117),Z2402,Z2402⟩,⟨Z3472,(R (R Z6846 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z4878 u12 12) u76 76),(R Z7796 u116 116),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1757,Z5473,Z1757,Z1757⟩,⟨Z2635,Z6204,Z2635,Z2635⟩,⟨Z3710,(R Z6980 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z1027,Z5010,Z1027,Z1027⟩,⟨Z1924,(R (R Z5582 u93 93) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R Z6488 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7200 u116 116),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4107 u117 117),(R Z7252 u28 28),(R u1 Z10 1)⟩,⟨(R u82 Z1108 82),Z5045,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1975 u118 118),Z5616,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),(R Z6536 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4736 u12 12) u76 76),Z7453,(R u7 Z309 7)⟩,⟨Z1388,Z5290,Z1388,Z1388⟩,⟨(R u108 Z2225 108),Z5752,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3337,Z6741,Z3337,Z3337⟩⟩,⟨⟨(R Z623 u15 15),(R (R (R Z4824 u12 12) u76 76) u93 93),Z7707,(R Z623 u15 15)⟩,⟨Z1651,Z5403,Z1651,Z1651⟩,⟨(R u79 Z2446 79),Z6008,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3568,(R Z6876 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4922,(R Z7835 u116 116),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1799,Z5508,Z1799,Z1799⟩,⟨(R (R Z2692 u20 20) u56 56),Z6284,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3762,(R Z7043 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4315 u93 93),(R Z7285 u116 116),(R u1 Z36 1)⟩,⟨(R Z1203 u20 20),Z5207,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2053 u56 56),(R Z5639 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,Z6576,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4770 u12 12) u76 76) u93 93),Z7570,(R u1 Z392 1)⟩,⟨(R Z1443 u76 76),(R Z5323 u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5796,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3384,Z6784,Z3384,Z3384⟩⟩,⟨⟨Z679,(R (R Z4843 u12 12) u76 76),(R Z7742 u28 28),Z679⟩,⟨(R u65 Z1695 65),(R Z5429 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2497 108),Z6060,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3614,Z6900,Z3614,Z3614⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),Z4953,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1834,(R Z5531 u93 93),Z1834,Z1834⟩,⟨Z2836,Z6332,Z2836,Z2836⟩,⟨Z3835,Z7123,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4443,Z7372,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5229 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R Z5676 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z6620,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z459,(R (R Z4787 u12 12) u76 76),Z7598,Z459⟩,⟨Z1555,Z5344,Z1555,Z1555⟩,⟨(R u126 Z2377 126),Z5831,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z6822,Z3446,Z3446⟩⟩,⟨⟨Z700,(R (R Z4863 u12 12) u76 76),Z7771,Z700⟩,⟨Z1741,Z5453,Z1741,Z1741⟩,⟨Z2560,Z6152,Z2560,Z2560⟩,⟨Z3656,(R Z6936 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u84 (R u82 Z997 82) 84),Z4980,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1885,(R Z5561 u93 93),Z1885,Z1885⟩,⟨(R u57 Z2939 57),Z6440,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,Z7157,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z247,Z4619,(R Z7421 u116 116),Z247⟩,⟨Z1352,Z5260,Z1352,Z1352⟩,⟨Z2187,Z5715,Z2187,Z2187⟩,⟨(R u126 Z3294 126),Z6670,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4806 u12 12) u76 76),(R (R Z7650 u28 28) u116 116),(R Z492 u76 76)⟩,⟨(R (R Z1601 u87 87) u93 93),Z5373,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2409,Z5968,Z2409,Z2409⟩,⟨Z3503,Z6851,Z3503,Z3503⟩⟩,⟨⟨Z758,(R (R Z4883 u12 12) u76 76),(R Z7801 u116 116),Z758⟩,⟨Z1761,Z5480,Z1761,Z1761⟩,⟨Z2656,Z6216,Z2656,Z2656⟩,⟨Z3716,(R Z6993 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z1044,Z5015,Z1044,Z1044⟩,⟨Z1931,Z5590,Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6498,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4025 u12 12) u76 76),Z7222,(R (R Z4025 u12 12) u76 76),(R (R Z4025 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4199 u93 93),(R Z7263 u116 116),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z5193,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z5621 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z6544 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4740 u12 12) u76 76),Z7463,(R u7 Z335 7)⟩,⟨Z1392,(R Z5299 u117 117),Z1392,Z1392⟩,⟨(R u108 Z2271 108),(R Z5764 u117 117),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3352,Z6753,Z3352,Z3352⟩⟩,⟨⟨Z632,(R (R Z4829 u12 12) u76 76),Z7715,Z632⟩,⟨Z1656,(R Z5414 u117 117),Z1656,Z1656⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6020,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3574,Z6886,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),(R Z4933 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u67 67),(R Z5512 u93 93),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u54 Z2726 54),Z6304,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3789,Z7059,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4379 u93 93),Z7298,(R u1 Z42 1)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5211,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u120 Z2070 120),(R Z5648 u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6584,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4774 u12 12) u76 76),Z7581,(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5329 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,(R Z5803 u117 117),Z2310,Z2310⟩,⟨Z3390,Z6788,Z3390,Z3390⟩⟩,⟨⟨Z683,(R (R Z4849 u12 12) u76 76),(R Z7749 u28 28),Z683⟩,⟨(R u65 Z1703 65),Z5433,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6076,Z2507,Z2507⟩,⟨Z3619,Z6909,Z3619,Z3619⟩⟩,⟨⟨(R u82 Z915 82),Z4961,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u108 Z1846 108),(R Z5537 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2843,(R Z6344 u116 116),Z2843,Z2843⟩,⟨Z3854,(R Z7132 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4467,(R Z7381 u116 116),Z141⟩,⟨(R Z1282 u93 93),Z5236,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2131,Z5686,Z2131,Z2131⟩,⟨Z3211,Z6632,Z3211,Z3211⟩⟩,⟨⟨Z472,(R (R Z4791 u12 12) u76 76),Z7612,Z472⟩,⟨Z1562,Z5350,Z1562,Z1562⟩,⟨(R u126 Z2386 126),(R Z5839 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3452,Z6832,Z3452,Z3452⟩⟩,⟨⟨Z704,(R (R Z4868 u12 12) u76 76),Z7777,Z704⟩,⟨Z1749,(R Z5460 u117 117),Z1749,Z1749⟩,⟨(R (R Z2607 u116 116) u118 118),Z6174,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3668,Z6940,Z3668,Z3668⟩⟩,⟨⟨(R u84 Z1002 84),Z4985,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1895,(R Z5566 u93 93),Z1895,Z1895⟩,⟨(R u57 Z2946 57),(R Z6456 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3886,Z7166,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z270,Z4647,Z7427,Z270⟩,⟨Z1360,(R Z5264 u117 117),Z1360,Z1360⟩,⟨Z2204,Z5731,Z2204,Z2204⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6688,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4811 u12 12) u76 76),(R Z7665 u116 116),(R (R Z515 u12 12) u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5378 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2425 u15 15),Z5984,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3519,Z6857,Z3519,Z3519⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z4888 u12 12) u76 76),(R Z7810 u116 116),(R (R Z779 u12 12) u15 15)⟩,⟨Z1765,Z5486,Z1765,Z1765⟩,⟨(R Z2660 u116 116),Z6232,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3735,(R (R Z6999 u28 28) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5021,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u54 Z1940 54),Z5600,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2962 121),Z6506,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4041 u12 12) u76 76),Z7232,(R (R Z4041 u12 12) u76 76),(R (R Z4041 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4255,Z7273,(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),Z5197,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5628 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z6552 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4744 u12 12) u76 76),(R Z7472 u116 116),(R u7 Z339 7)⟩,⟨Z1424,(R Z5308 u117 117),Z1424,Z1424⟩,⟨(R u108 Z2279 108),Z5774,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3359,Z6768,Z3359,Z3359⟩⟩,⟨⟨Z653,(R (R Z4833 u12 12) u76 76),Z7720,Z653⟩,⟨(R u1 Z1663 1),(R Z5420 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6030,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3591,(R Z6891 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u84 (R u82 Z892 82) 84),Z4940,(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1819,(R Z5516 u93 93),Z1819,Z1819⟩,⟨(R Z2745 u61 61),Z6316,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3803,Z7073,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4399 u93 93),Z7321,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5217,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2086 57),Z5658,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6596 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4778 u12 12) u76 76),(R Z7588 u28 28),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),(R Z5334 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5817,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z6806,Z3424,Z3424⟩⟩,⟨⟨Z689,(R (R Z4854 u12 12) u76 76),(R Z7754 u28 28),Z689⟩,⟨Z1723,Z5437,Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z6096 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z6915 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z940 u20 20),(R Z4966 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1853 108),(R Z5543 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2912 120),(R Z6410 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z3861,(R Z7143 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4551,Z7412,(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),Z5241,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5694 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6644,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z484,(R (R (R Z4795 u12 12) u76 76) u117 117),(R Z7625 u116 116),Z484⟩,⟨(R Z1574 u15 15),(R Z5359 u117 117),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u126 Z2393 126),(R Z5853 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,(R Z6839 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R (R Z4872 u12 12) u76 76) u117 117),Z7782,(R u79 (R u71 Z740 71) 79)⟩,⟨Z1753,Z5467,Z1753,Z1753⟩,⟨Z2623,Z6192,Z2623,Z2623⟩,⟨Z3691,Z6973,Z3691,Z3691⟩⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),Z4996,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5575 u93 93),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2950 121),Z6468,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R (R Z3993 u12 12) u76 76) u93 93),Z7190,(R (R (R Z3993 u12 12) u76 76) u93 93),(R (R (R Z3993 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z293,Z4671,(R Z7442 u116 116),Z293⟩,⟨Z1369,Z5271,Z1369,Z1369⟩,⟨(R Z2214 u44 44),Z5736,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3318,(R Z6712 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4815 u12 12) u76 76) u93 93),Z7672,(R u79 Z532 79)⟩,⟨Z1634,Z5389,Z1634,Z1634⟩,⟨Z2430,(R Z5992 u28 28),Z2430,Z2430⟩,⟨Z3545,Z6863,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4893 u12 12) u76 76),(R Z7821 u116 116),(R u79 Z788 79)⟩,⟨Z1773,Z5493,Z1773,Z1773⟩,⟨(R Z2664 u116 116),Z6252,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3750,Z7016,Z3750,Z3750⟩⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5032 u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z1954,(R Z5604 u117 117),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6514,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4067 u93 93),Z7240,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4091,(R Z7246 u116 116),(R u1 Z5 1)⟩,⟨Z1104,Z5041,Z1104,Z1104⟩,⟨(R Z1971 u118 118),Z5611,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3020 57),(R Z6528 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4719 u117 117),(R Z7447 u28 28),(R Z298 u69 69)⟩,⟨Z1377,Z5285,Z1377,Z1377⟩,⟨(R u108 Z2222 108),(R Z5743 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3326,Z6732,Z3326,Z3326⟩⟩,⟨⟨Z609,(R (R (R Z4820 u12 12) u76 76) u93 93),Z7698,Z609⟩,⟨Z1641,(R Z5399 u117 117),Z1641,Z1641⟩,⟨Z2439,Z6002,Z2439,Z2439⟩,⟨Z3563,Z6871,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4900 u12 12) u76 76) u117 117),(R Z7830 u116 116),(R u1 Z823 1)⟩,⟨Z1791,Z5502,Z1791,Z1791⟩,⟨Z2680,Z6268,Z2680,Z2680⟩,⟨Z3758,(R Z7025 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4291,Z7280,(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),Z5202,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,Z5636,Z2035,Z2035⟩,⟨(R u121 Z3059 121),Z6570,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4750 u12 12) u76 76),Z7567,(R u7 Z344 7)⟩,⟨Z1433,Z5316,Z1433,Z1433⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5791,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3378,Z6780,Z3378,Z3378⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4839 u12 12) u76 76),(R Z7738 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5425 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2491 108),Z6044,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3609,Z6896,Z3609,Z3609⟩⟩,⟨⟨(R u84 (R u82 Z902 82) 84),Z4950,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1828,(R Z5526 u93 93),Z1828,Z1828⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6326,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3824,Z7102,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4431,Z7350,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u57 Z1253 57),(R Z5224 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),Z5667,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),Z6608,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R (R Z4784 u12 12) u76 76),(R Z7594 u28 28),Z440⟩,⟨(R Z1547 u93 93),Z5341,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2345,(R Z5824 u117 117),Z2345,Z2345⟩,⟨Z3441,Z6812,Z3441,Z3441⟩⟩,⟨⟨Z695,(R (R Z4860 u12 12) u76 76),(R Z7762 u28 28),Z695⟩,⟨Z1735,Z5446,Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z6120,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z6924,Z3647,Z3647⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z4975 u93 93) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1867 u116 116),(R Z5558 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6424,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨Z3868,Z7152,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4587,Z7417,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1331 82),Z5252,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u108 Z2173 108),Z5711,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3291 126),Z6656,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4803 u12 12) u76 76),Z7640,(R Z489 u76 76)⟩,⟨Z1586,(R Z5369 u117 117),Z1586,Z1586⟩,⟨Z2403,Z5956,Z2403,Z2403⟩,⟨Z3498,(R Z6847 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R (R Z4879 u12 12) u76 76) u117 117),Z7797,(R u79 (R u71 Z749 71) 79)⟩,⟨Z1758,Z5474,Z1758,Z1758⟩,⟨Z2651,Z6208,Z2651,Z2651⟩,⟨Z3712,Z6983,Z3712,Z3712⟩⟩,⟨⟨Z1032,Z5011,Z1032,Z1032⟩,⟨Z1925,(R (R Z5583 u93 93) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z6492,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4015 u12 12) u76 76),Z7215,(R (R Z4015 u12 12) u76 76),(R (R Z4015 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4115,(R Z7254 u28 28),(R u1 Z12 1)⟩,⟨(R u82 Z1114 82),Z5046,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1976 u118 118),Z5617,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3030 57),(R Z6538 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4737 u12 12) u76 76) u93 93),Z7458,(R u7 Z310 7)⟩,⟨Z1389,Z5291,Z1389,Z1389⟩,⟨Z2241,Z5753,Z2241,Z2241⟩,⟨Z3339,Z6743,Z3339,Z3339⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z4825 u12 12) u76 76) u93 93),Z7709,(R Z625 u15 15)⟩,⟨Z1653,(R Z5404 u117 117),Z1653,Z1653⟩,⟨(R Z2448 u103 103),Z6010,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3569,(R Z6881 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4925,Z7836,(R u82 (R u65 Z847 65) 82)⟩,⟨Z1805,(R Z5509 u93 93),Z1805,Z1805⟩,⟨(R u54 Z2722 54),(R Z6288 u116 116),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3763,Z7048,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4319,Z7286,(R u1 Z37 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5208 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2054 u56 56),Z5641,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6578,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4771 u12 12) u76 76),Z7575,(R u1 Z398 1)⟩,⟨Z1458,Z5326,Z1458,Z1458⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5798 u117 117),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3385,Z6785,Z3385,Z3385⟩⟩,⟨⟨Z680,(R (R (R Z4845 u12 12) u76 76) u117 117),(R Z7743 u28 28),Z680⟩,⟨(R u65 Z1698 65),(R Z5430 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2498 108),(R Z6064 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3615,Z6902,Z3615,Z3615⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),Z4955,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1837,(R Z5532 u93 93),Z1837,Z1837⟩,⟨Z2837,Z6338,Z2837,Z2837⟩,⟨Z3837,(R Z7128 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4447,(R Z7375 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1271 121),(R (R Z5231 u93 93) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5680,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),(R Z6622 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4788 u12 12) u76 76),(R Z7603 u116 116),(R Z461 u12 12)⟩,⟨Z1557,Z5345,Z1557,Z1557⟩,⟨(R u126 Z2380 126),(R Z5833 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z6823,Z3447,Z3447⟩⟩,⟨⟨Z701,(R (R (R Z4864 u12 12) u76 76) u117 117),Z7773,Z701⟩,⟨Z1743,Z5456,Z1743,Z1743⟩,⟨(R u54 Z2572 54),Z6160,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3661,Z6937,Z3661,Z3661⟩⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z4981,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1888,(R (R Z5562 u93 93) u117 117),Z1888,Z1888⟩,⟨(R u57 Z2940 57),(R Z6444 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3882,Z7158,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z267,Z4623,Z7423,Z267⟩,⟨Z1353,Z5261,Z1353,Z1353⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6672,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z493,(R (R Z4807 u12 12) u76 76),Z7653,Z493⟩,⟨Z1606,Z5374,Z1606,Z1606⟩,⟨Z2413,Z5970,Z2413,Z2413⟩,⟨Z3505,Z6853,Z3505,Z3505⟩⟩,⟨⟨Z772,(R (R Z4884 u12 12) u76 76),Z7803,Z772⟩,⟨Z1762,Z5481,Z1762,Z1762⟩,⟨Z2657,Z6224,Z2657,Z2657⟩,⟨Z3719,(R Z6994 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z1046,Z5016,Z1046,Z1046⟩,⟨(R u54 Z1934 54),Z5591,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2959 121),Z6500,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4027 u12 12) u76 76),Z7227,(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4221,Z7266,(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),(R Z5194 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z5624,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),(R Z6546 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4741 u12 12) u76 76),(R Z7466 u116 116),(R u7 Z336 7)⟩,⟨Z1393,Z5301,Z1393,Z1393⟩,⟨(R u108 Z2273 108),Z5767,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3353,Z6757,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4830 u12 12) u76 76),(R Z7716 u116 116),(R u79 Z638 79)⟩,⟨Z1657,Z5417,Z1657,Z1657⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6022 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3575,Z6888,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),Z4937,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5513 u93 93),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u54 Z2729 54),Z6306,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3795,Z7060,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4383 u93 93),Z7299,(R u1 Z44 1)⟩,⟨(R u84 Z1219 84),Z5212,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 Z2073 120),(R Z5649 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u108 Z3107 108),Z6590,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4775 u12 12) u76 76),Z7582,(R u65 Z421 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5330 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5806,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,Z6790,Z3413,Z3413⟩⟩,⟨⟨Z684,(R (R Z4850 u12 12) u76 76),(R Z7751 u28 28),Z684⟩,⟨(R u65 Z1704 65),Z5434,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z6080,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z6910,Z3620,Z3620⟩⟩,⟨⟨Z917,(R Z4962 u117 117),Z917,Z917⟩,⟨Z1848,(R (R Z5538 u93 93) u117 117),Z1848,Z1848⟩,⟨(R Z2848 u56 56),Z6348,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,(R Z7134 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4515,Z7382,(R (R Z162 u12 12) u20 20)⟩,⟨Z1288,Z5237,Z1288,Z1288⟩,⟨Z2136,Z5687,Z2136,Z2136⟩,⟨Z3231,Z6634,Z3231,Z3231⟩⟩,⟨⟨Z473,(R (R Z4792 u12 12) u76 76),Z7613,Z473⟩,⟨Z1564,Z5351,Z1564,Z1564⟩,⟨(R u126 Z2388 126),Z5842,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3454,Z6833,Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z4869 u12 12) u76 76),Z7779,(R u79 (R u71 Z733 71) 79)⟩,⟨Z1750,Z5462,Z1750,Z1750⟩,⟨Z2613,Z6176,Z2613,Z2613⟩,⟨Z3670,(R Z6944 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z1004 84),Z4989,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,(R (R Z5568 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2947 57),Z6460,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7170 u116 116),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z290,Z4651,Z7435,Z290⟩,⟨Z1361,Z5266,Z1361,Z1361⟩,⟨Z2207,Z5732,Z2207,Z2207⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6702 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z4812 u12 12) u76 76),Z7667,(R (R Z518 u12 12) u15 15)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5380,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u15 15),Z5986,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3521,Z6858,Z3521,Z3521⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R Z4889 u12 12) u76 76),(R Z7815 u116 116),(R (R Z780 u12 12) u15 15)⟩,⟨Z1767,Z5487,Z1767,Z1767⟩,⟨(R Z2661 u116 116),Z6236,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3737,Z7002,Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5022,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u54 Z1943 54),Z5601,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2963 121),Z6508,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4043 u12 12) u76 76),Z7233,(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4259 u93 93),Z7275,(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),Z5198,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z5630,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),(R Z6560 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4745 u12 12) u76 76),Z7473,(R u7 Z340 7)⟩,⟨(R u84 Z1425 84),(R Z5309 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2280 108),(R Z5775 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3372,Z6771,Z3372,Z3372⟩⟩,⟨⟨Z654,(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z7733 u28 28),Z654⟩,⟨(R u1 Z1666 1),(R Z5421 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2481 108),Z6032,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3593,Z6892,Z3593,Z3593⟩⟩,⟨⟨(R u84 (R u82 Z894 82) 84),Z4941,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1821,(R (R Z5517 u93 93) u117 117),Z1821,Z1821⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6318,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3805,Z7074,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4405 u93 93) u117 117),(R Z7322 u28 28),(R u65 Z65 65)⟩,⟨Z1235,(R Z5218 u117 117),Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z5659 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6600,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4779 u12 12) u76 76),(R Z7589 u28 28),(R u65 Z428 65)⟩,⟨(R u126 Z1542 126),(R (R Z5336 u93 93) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2321 u61 61),Z5818,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,Z6807,Z3425,Z3425⟩⟩,⟨⟨Z690,(R (R (R Z4855 u12 12) u76 76) u117 117),(R (R Z7757 u28 28) u116 116),Z690⟩,⟨Z1724,Z5438,Z1724,Z1724⟩,⟨(R u57 Z2522 57),Z6100,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3641,Z6916,Z3641,Z3641⟩⟩,⟨⟨(R Z941 u20 20),(R Z4967 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1855 108),(R Z5544 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2914 120),(R Z6412 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3862,Z7145,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4555,(R Z7413 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨Z1317,(R Z5243 u117 117),Z1317,Z1317⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5696,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3257,(R Z6646 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z485,(R (R Z4797 u12 12) u76 76),(R Z7630 u116 116),Z485⟩,⟨(R Z1577 u15 15),Z5362,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u126 Z2394 126),(R Z5858 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,(R Z6840 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z4875 u12 12) u76 76),Z7788,(R u79 (R u71 Z742 71) 79)⟩,⟨Z1754,Z5468,Z1754,Z1754⟩,⟨Z2626,(R Z6194 u28 28),Z2626,Z2626⟩,⟨Z3696,Z6975,Z3696,Z3696⟩⟩,⟨⟨(R u84 Z1013 84),Z4997,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5576 u93 93),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2951 121),Z6472,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R (R Z3995 u12 12) u76 76) u93 93),Z7191,(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4679 u117 117),Z7443,(R (R Z294 u69 69) u72 72)⟩,⟨Z1370,(R Z5273 u117 117),Z1370,Z1370⟩,⟨(R u108 Z2216 108),Z5738,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3319,Z6713,Z3319,Z3319⟩⟩,⟨⟨Z535,(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z7676 u116 116),Z535⟩,⟨Z1637,Z5391,Z1637,Z1637⟩,⟨(R u79 Z2431 79),Z5994,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3546,Z6864,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4894 u12 12) u76 76) u117 117),Z7822,(R u79 Z794 79)⟩,⟨Z1782,Z5494,Z1782,Z1782⟩,⟨Z2665,(R Z6256 u28 28),Z2665,Z2665⟩,⟨Z3753,Z7019,Z3753,Z3753⟩⟩,⟨⟨Z1076,Z5034,Z1076,Z1076⟩,⟨Z1957,Z5606,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6516,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4071,Z7241,Z4071,Z4071⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4095,Z7247,(R u1 Z6 1)⟩,⟨Z1105,Z5042,Z1105,Z1105⟩,⟨(R Z1973 u118 118),(R Z5613 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3021 57),Z6532,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4734 u12 12) u76 76),(R Z7448 u28 28),(R u7 Z305 7)⟩,⟨Z1381,Z5286,Z1381,Z1381⟩,⟨(R u108 Z2223 108),(R Z5748 u117 117),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3328,Z6733,Z3328,Z3328⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4821 u12 12) u76 76) u93 93),Z7699,(R Z620 u15 15)⟩,⟨Z1644,Z5401,Z1644,Z1644⟩,⟨(R u79 Z2440 79),Z6004,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3564,(R Z6872 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4903 u12 12) u76 76),Z7831,(R u82 (R u65 Z840 65) 82)⟩,⟨Z1793,(R Z5504 u117 117),Z1793,Z1793⟩,⟨(R (R Z2689 u20 20) u56 56),Z6272,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3759,Z7041,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4307,(R Z7281 u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1182,Z5203,Z1182,Z1182⟩,⟨Z2041,Z5637,Z2041,Z2041⟩,⟨(R u121 Z3060 121),Z6572,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z387,(R (R Z4768 u12 12) u76 76),(R Z7568 u28 28),Z387⟩,⟨(R u84 Z1435 84),Z5320,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5792 u117 117),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3380,Z6781,Z3380,Z3380⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4841 u12 12) u76 76),(R (R Z7739 u28 28) u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5426 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2493 108),Z6052,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3610,Z6898,Z3610,Z3610⟩⟩,⟨⟨(R u84 (R u82 Z903 82) 84),Z4951,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1830,(R (R Z5528 u93 93) u117 117),Z1830,Z1830⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6328,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3830,Z7113,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4435,(R Z7357 u28 28),(R u65 Z70 65)⟩,⟨(R u57 Z1254 57),(R Z5226 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),Z5670,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),Z6610,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z446,(R (R (R Z4785 u12 12) u76 76) u93 93),(R (R Z7595 u28 28) u116 116),Z446⟩,⟨Z1553,Z5342,Z1553,Z1553⟩,⟨Z2346,Z5826,Z2346,Z2346⟩,⟨Z3443,Z6815,Z3443,Z3443⟩⟩,⟨⟨Z696,(R (R Z4861 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),Z696⟩,⟨Z1739,Z5447,Z1739,Z1739⟩,⟨(R u121 Z2548 121),Z6124,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z6925,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z952 84),(R Z4977 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R Z5559 u93 93),Z1871,Z1871⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6428,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨Z3875,Z7153,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4595,Z7418,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1337,(R Z5254 u117 117),Z1337,Z1337⟩,⟨(R u108 Z2175 108),Z5712,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6664,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4804 u12 12) u76 76),(R Z7645 u28 28),(R Z490 u76 76)⟩,⟨(R u79 Z1589 79),Z5371,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2404,Z5960,Z2404,Z2404⟩,⟨Z3500,Z6848,Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z4881 u12 12) u76 76),Z7798,(R u79 (R u71 Z751 71) 79)⟩,⟨Z1759,Z5475,Z1759,Z1759⟩,⟨Z2652,Z6212,Z2652,Z2652⟩,⟨Z3713,Z6986,Z3713,Z3713⟩⟩,⟨⟨Z1034,Z5013,Z1034,Z1034⟩,⟨Z1928,(R Z5586 u93 93),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z6494 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4019 u12 12) u76 76),Z7216,(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4119,(R (R Z7255 u28 28) u116 116),(R u1 Z13 1)⟩,⟨(R u82 Z1119 82),Z5050,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u7 Z1981 7),Z5619,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z6540 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4738 u12 12) u76 76),(R Z7459 u116 116),(R u7 Z316 7)⟩,⟨Z1390,(R Z5294 u117 117),Z1390,Z1390⟩,⟨(R u108 Z2269 108),Z5761,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3341,(R Z6746 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z4826 u12 12) u76 76),Z7712,(R u79 Z626 79)⟩,⟨Z1654,Z5406,Z1654,Z1654⟩,⟨Z2454,Z6012,Z2454,Z2454⟩,⟨Z3570,Z6884,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),Z4929,(R Z7840 u116 116),(R u65 Z849 65)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5510 u93 93),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u54 Z2723 54),Z6292,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3764,(R Z7051 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4347,Z7294,(R u1 Z39 1)⟩,⟨(R Z1206 u56 56),Z5209,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2055 u56 56),Z5642,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6580,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4772 u12 12) u76 76),(R Z7578 u28 28),(R u1 Z402 1)⟩,⟨Z1461,(R Z5327 u93 93),Z1461,Z1461⟩,⟨Z2295,Z5801,Z2295,Z2295⟩,⟨Z3386,Z6786,Z3386,Z3386⟩⟩,⟨⟨Z681,(R (R Z4847 u12 12) u76 76),(R (R Z7746 u28 28) u116 116),Z681⟩,⟨(R u65 Z1700 65),Z5431,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2499 108),Z6068,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3616,Z6904,Z3616,Z3616⟩⟩,⟨⟨(R u82 Z908 82),Z4959,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1839 u44 44),(R Z5534 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2839,Z6340,Z2839,Z2839⟩,⟨Z3839,(R Z7129 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4455 u117 117),Z7377,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5234 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R Z5683 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z6628,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4789 u12 12) u76 76),Z7604,(R Z462 u12 12)⟩,⟨Z1558,Z5346,Z1558,Z1558⟩,⟨(R u126 Z2382 126),(R Z5834 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3449,(R Z6827 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z702,(R (R Z4866 u12 12) u76 76),(R Z7774 u116 116),Z702⟩,⟨Z1744,Z5457,Z1744,Z1744⟩,⟨(R (R Z2584 u18 18) u58 58),Z6168,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3663,Z6938,Z3663,Z3663⟩⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z4983,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1893,(R Z5564 u93 93),Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z6448,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3883,Z7164,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z268,Z4627,Z7425,Z268⟩,⟨Z1355,Z5262,Z1355,Z1355⟩,⟨Z2200,Z5726,Z2200,Z2200⟩,⟨(R u126 Z3302 126),Z6680,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z509,(R (R Z4808 u12 12) u76 76),Z7657,Z509⟩,⟨Z1614,Z5375,Z1614,Z1614⟩,⟨Z2415,Z5972,Z2415,Z2415⟩,⟨Z3506,(R Z6854 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z774,(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z7806 u116 116),Z774⟩,⟨Z1763,Z5483,Z1763,Z1763⟩,⟨Z2658,(R Z6228 u116 116),Z2658,Z2658⟩,⟨Z3722,(R Z6995 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z1047,(R Z5017 u117 117),Z1047,Z1047⟩,⟨(R u54 Z1936 54),Z5592,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2960 121),Z6502,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4031 u12 12) u76 76),Z7230,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4247,Z7267,(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z5195,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z5625,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z6548 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4742 u12 12) u76 76),Z7468,(R u7 Z337 7)⟩,⟨Z1421,Z5302,Z1421,Z1421⟩,⟨(R u108 Z2274 108),Z5768,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3355,(R Z6762 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4831 u12 12) u76 76),Z7717,(R (R Z650 u69 69) u93 93)⟩,⟨Z1658,(R Z5418 u93 93),Z1658,Z1658⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6024 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3579,Z6889,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),(R Z4938 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5514 u93 93),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2732,Z6308,Z2732,Z2732⟩,⟨Z3799,Z7061,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4387 u93 93),Z7300,(R u65 Z62 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5214,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5652,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u108 Z3116 108),Z6592,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4776 u12 12) u76 76),Z7585,(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5332 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5807 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,(R Z6791 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z686,(R (R Z4852 u12 12) u76 76),(R (R Z7752 u28 28) u116 116),Z686⟩,⟨Z1706,Z5435,Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z6084,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z6911,Z3632,Z3632⟩⟩,⟨⟨Z935,Z4964,Z935,Z935⟩,⟨(R u108 Z1849 108),(R Z5540 u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2856 120),Z6404,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3859,(R (R Z7135 u28 28) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4523,(R Z7390 u116 116),(R Z163 u12 12)⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z5238,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5688,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6636,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4793 u12 12) u76 76),Z7615,Z476⟩,⟨Z1566,Z5357,Z1566,Z1566⟩,⟨(R u126 Z2390 126),Z5846,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3455,Z6836,Z3455,Z3455⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z4870 u12 12) u76 76),(R Z7780 u116 116),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1751,Z5463,Z1751,Z1751⟩,⟨Z2619,Z6184,Z2619,Z2619⟩,⟨Z3689,(R Z6961 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u84 (R u82 Z1007 82) 84),Z4990,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1902,(R Z5571 u93 93),Z1902,Z1902⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6464,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z3983 u12 12) u76 76),Z7173,(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z291,(R Z4659 u117 117),Z7437,Z291⟩,⟨(R Z1363 u28 28),Z5267,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2210 u44 44),Z5733,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3306 126),(R Z6704 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R Z4813 u12 12) u76 76) u93 93),Z7668,(R Z519 u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5381,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u15 15),Z5988,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3522,Z6860,Z3522,Z3522⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R (R Z4890 u12 12) u76 76) u117 117),Z7818,(R (R Z783 u12 12) u15 15)⟩,⟨Z1770,Z5488,Z1770,Z1770⟩,⟨(R Z2662 u116 116),Z6244,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3739,Z7003,Z3739,Z3739⟩⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5029,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z1951,Z5602,Z1951,Z1951⟩,⟨(R u121 Z2964 121),Z6510,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4047 u12 12) u76 76),(R Z7236 u116 116),(R (R Z4047 u12 12) u76 76),(R (R Z4047 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4263,(R Z7276 u116 116),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),Z5199,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z5631,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3056 121),(R (R Z6562 u28 28) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4746 u12 12) u76 76),Z7474,(R u7 Z341 7)⟩,⟨Z1427,(R Z5313 u93 93),Z1427,Z1427⟩,⟨(R u108 Z2282 108),Z5777,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3373,Z6772,Z3373,Z3373⟩⟩,⟨⟨Z657,(R (R Z4836 u12 12) u76 76),(R Z7734 u28 28),Z657⟩,⟨(R u1 Z1672 1),(R Z5422 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2485 108),Z6034,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3594,Z6893,Z3594,Z3594⟩⟩,⟨⟨(R u82 Z897 82),Z4942,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1822,(R Z5519 u93 93),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6320,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3806,Z7075,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4407 u93 93) u117 117),Z7327,(R u65 Z66 65)⟩,⟨(R u57 Z1239 57),Z5221,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z5661,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3195 126),Z6602,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7590 u28 28),(R u65 Z430 65)⟩,⟨(R u126 Z1544 126),(R Z5338 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2336,(R Z5819 u117 117),Z2336,Z2336⟩,⟨Z3427,(R Z6808 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z691,(R (R Z4857 u12 12) u76 76),(R Z7758 u28 28),Z691⟩,⟨Z1726,(R Z5439 u117 117),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6104,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,Z6920,Z3642,Z3642⟩⟩,⟨⟨(R Z942 u20 20),(R Z4968 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1857,(R Z5550 u93 93),Z1857,Z1857⟩,⟨(R u120 Z2924 120),Z6414,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z3863,Z7146,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4567,Z7414,(R u84 Z183 84)⟩,⟨(R u82 Z1319 82),Z5246,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u108 Z2164 108),(R Z5703 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3258,(R Z6648 u116 116),Z3258,Z3258⟩⟩,⟨⟨Z486,(R (R Z4798 u12 12) u76 76),Z7634,Z486⟩,⟨(R Z1578 u15 15),Z5363,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2396,(R Z5859 u117 117),Z2396,Z2396⟩,⟨Z3470,(R Z6841 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z4876 u12 12) u76 76),(R Z7789 u116 116),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1755,(R Z5469 u117 117),Z1755,Z1755⟩,⟨Z2632,(R Z6196 u28 28),Z2632,Z2632⟩,⟨Z3707,Z6976,Z3707,Z3707⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5002,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5577 u93 93) u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2952 121),Z6476,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z3999 u12 12) u76 76),Z7194,(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4687,(R Z7444 u28 28),(R (R Z295 u69 69) u72 72)⟩,⟨Z1372,Z5278,Z1372,Z1372⟩,⟨(R u108 Z2217 108),(R Z5739 u117 117),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3320,Z6715,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4817 u12 12) u76 76) u93 93),(R Z7690 u28 28),(R u79 Z538 79)⟩,⟨Z1638,Z5395,Z1638,Z1638⟩,⟨Z2433,Z5996,Z2433,Z2433⟩,⟨Z3547,Z6866,Z3547,Z3547⟩⟩,⟨⟨Z800,(R (R Z4896 u12 12) u76 76),Z7824,Z800⟩,⟨Z1787,(R Z5495 u117 117),Z1787,Z1787⟩,⟨Z2668,Z6260,Z2668,Z2668⟩,⟨Z3754,Z7021,Z3754,Z3754⟩⟩,⟨⟨Z1079,Z5035,Z1079,Z1079⟩,⟨Z1961,Z5607,Z1961,Z1961⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6522,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4083,Z7242,Z4083,Z4083⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36631 ok36631)
