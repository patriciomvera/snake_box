import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s34121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 891813891624452122) (lf 57349)) (node (lf 12013887651) (lf 116554944118795) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 9150593965840568942644) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 134703328591940) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3424627) (lf 101166479114282) (lf 106507)) (node (lf 26941055082509) (lf 1144040758250029158) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399305) (lf 981890277923455040) (lf 14027399305) (lf 14027399305)) (node (lf 16040943791) (lf 7453250292487068925960) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570224147) (lf 819749699509993516) (lf 8191291228506517274698) (lf 5570224147)) (node (lf 1482931) (lf 8486457122796149047324) (lf 1482931) (lf 1482931)) (node (lf 5839151171) (lf 6711590988) (lf 5839151171) (lf 5839151171)) (node (lf 16712130745) (lf 828755799320117260) (lf 16712130745) (lf 16712130745))) (node (node (lf 8043492070650799079562) (lf 1116992772475125814) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819194011) (lf 954857685714108460) (lf 12819194011) (lf 12819194011)) (node (lf 14832853149) (lf 9371981937213971415130) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 8781532965983954173972) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597573) (lf 3342667) (lf 828759099465662500) (lf 1597573)) (node (lf 12148056197) (lf 126452897726550) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115941660810297348) (lf 900819987743703094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941351) (lf 7231790284410349322248) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293049477) (lf 3408255) (lf 891809490222497840) (lf 95118293049477)) (node (lf 1433647) (lf 6715425576528734748700) (lf 1433647) (lf 1433647)) (node (lf 8634058124478159274122) (lf 8634058116775067467840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181819056) (lf 855758702970912776) (lf 17181819056) (lf 17181819056))) (node (node (lf 5704425477) (lf 94567328940076) (lf 5704425477) (lf 5704425477)) (node (lf 101716973625493) (lf 9371954881531346681884) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916741) (lf 128649974808652) (lf 14295916741) (lf 14295916741)) (node (lf 141304358887615) (lf 882782499758440460) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8117414155484147122316) (lf 105562176782400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 1116987273641754668) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451359) (lf 1144050653250650212) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211553) (lf 7453178242589612261398) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 8191264186018032074788) (lf 2483134469)) (node (lf 11208532105) (lf 1117012562409111563) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 9371900852629469298742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 7674521149379438624776) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 819740897712504843) (lf 909835988728627270) (lf 1695889)) (node (lf 12819226795) (lf 8264961085922410414108) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 1008916274136842312) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 936823496263729160) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519248516) (lf 981883683873701940) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091751) (lf 7084369473998944649260) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 9150566961834990714964) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249018049) (lf 7453160227091591118868) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095703) (lf 109960491728968) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117023) (lf 8486367063997741006900) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 1103464381473275916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309867) (lf 891813891356016662) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 855775195645329446) (lf 7231862348606289805445)) (node (lf 10994736874783114616842) (lf 1144037459110920203) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 57729259986953) (lf 1035927976699265078) (lf 57729259986953) (lf 57729259986953)) (node (lf 876589) (lf 7453223270889304653832) (lf 876589) (lf 876589))) (node (node (lf 139273) (lf 981870486713761803) (lf 7453376426261984362564) (lf 139273)) (node (lf 12953460911) (lf 8043681221830785957916) (lf 12953460911) (lf 12953460911)) (node (lf 101553310987325458780586000) (lf 1008916274405441608) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 8781316788803793485836) (lf 8523800631) (lf 8523800631))) (node (node (lf 188425) (lf 900819985864507403) (lf 188425) (lf 188425)) (node (lf 106115288719541) (lf 8043681230626878980140) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224209946) (lf 1117015860944044118) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 7453250299084138692628) (lf 3547567) (lf 3547567))) (node (node (lf 794689) (lf 123151745384459) (lf 794689) (lf 794689)) (node (lf 9445602264933595545776) (lf 8043735278220454035508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181492323) (lf 1103490770423824406) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 7674737329858134196246) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548869) (lf 3211591) (lf 8191210137324945391642) (lf 548869)) (node (lf 55528894275619) (lf 1117009264881107028) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 1116991671688265780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 6051162634893771505672) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 3375481) (lf 7674755355251759988778) (lf 1155211)) (node (lf 97318390292621) (lf 1144050653854679160) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 1053947873035124800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718415) (lf 855785093397463048) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 94563100622855) (lf 1071978764487688286) (lf 14161191059)) (node (lf 12282388643) (lf 981870486714236956) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 139646433149004) (lf 14295916739) (lf 14295916739)) (node (lf 2105565) (lf 8191120057635816423436) (lf 2105565) (lf 2105565))) (node (node (lf 15944730714125) (lf 900825487919087680) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222497946) (lf 1008900880974135340) (lf 104466222497946) (lf 104466222497946)) (node (lf 1008927827197329564) (lf 1053965465221365856) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277079) (lf 891794097059708948) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3260753) (lf 909828290805055524) (lf 1204363)) (node (lf 56628540137507) (lf 136348770959446) (lf 56628540137507) (lf 56628540137507)) (node (lf 954873085387358340) (lf 100061330112566) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108016365720846502) (lf 8191020976244990836744) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 774704907479523466) (lf 3539327) (lf 8781560002974881234992) (lf 774704907479523466)) (node (lf 7449485359) (lf 810733700605444124) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 8634085138372831739968) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 8191237149027105013768) (lf 974947) (lf 974947))) (node (node (lf 99516339626131) (lf 819754091852234763) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 1144000075715608604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 1117019159478976588) (lf 14295802005) (lf 14295802005)) (node (lf 140204310257855) (lf 7674755338759085572108) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 253975) (lf 1116998270033264704) (lf 253975) (lf 253975)) (node (lf 69823216672815) (lf 9371999926323713490988) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658228184424664121374) (lf 1103466580228128776) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195173) (lf 7453223278585886048278) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3244383) (lf 828759099599880230) (lf 4630814725)) (node (lf 12416589989) (lf 123152013983751) (lf 12416589989) (lf 12416589989)) (node (lf 127007486189767) (lf 1035927976699150390) (lf 127007486189767) (lf 127007486189767)) (node (lf 13355938164155175485482) (lf 6051225685288554807304) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302663) (lf 900805696441352220) (lf 1071965575314260038) (lf 1302663)) (node (lf 16040583343) (lf 864776895462899740) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 1117002666804346952) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 6051198665889813790732) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 98965107015732) (lf 5838725143) (lf 5838725143)) (node (lf 105015642841255) (lf 8264961094718503436332) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950537) (lf 1117009263874310228) (lf 16711950537) (lf 16711950537)) (node (lf 3162371) (lf 6125012668180596998164) (lf 3162371) (lf 3162371))) (node (node (lf 4362330141) (lf 1053952273296474184) (lf 4362330141) (lf 4362330141)) (node (lf 17114325167) (lf 900818887292551220) (lf 17114325167) (lf 17114325167)) (node (lf 6510338129) (lf 1103473178103300116) (lf 6510338129) (lf 6510338129)) (node (lf 3244337) (lf 101165136936982) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3441003) (lf 8191246172719034187814) (lf 319495)) (node (lf 129204227498147) (lf 128649974808583) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874249) (lf 9371981917422762115126) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 6494001586253917896712) (lf 1957999) (lf 1957999))) (node (node (lf 663569) (lf 85771235917852) (lf 7674755369545411149892) (lf 663569)) (node (lf 106114751766673) (lf 9371846795140289593372) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 1144024264971419720) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114800375) (lf 675616916899020812) (lf 17114800375) (lf 17114800375))) (node (node (lf 10404098780955983101962) (lf 954863185621057590) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136902151184567) (lf 954857684640301100) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350171) (lf 136347495727190) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 882806691967041556) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 128649974611979) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620096901296) (lf 9150539922645040398388) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007331) (lf 1103475377529241626) (lf 15504007331) (lf 15504007331)) (node (lf 3162431) (lf 7674755344256643710998) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 7674755346455666966554) (lf 548875)) (node (lf 10773132750418740527108) (lf 119855827861590) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530505183301) (lf 8043645207327418089526) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 7305541231908302716936) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3473785) (lf 936849889374634032) (lf 1155085)) (node (lf 97318390243469) (lf 7379472334386467536924) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416439491) (lf 981890277923536960) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203773485231) (lf 936849886690279432) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013756563) (lf 954857684640038923) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 1144000075715493916) (lf 1482805) (lf 1482805)) (node (lf 981901281160872082) (lf 1117012562409111628) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1810621) (lf 7453277316283856453644) (lf 1810621) (lf 1810621))) (node (node (lf 121506572230805) (lf 105562445021248) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548469) (lf 981879283478380588) (lf 1548469) (lf 1548469)) (node (lf 69825498701915) (lf 9150639026026098540640) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 8781559987581718446100) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3424597) (lf 7305793448880598712356) (lf 1597587)) (node (lf 10847144912193109417990) (lf 1008926169741606919) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 116561655931012) (lf 1035927976699068470) (lf 116561655931012) (lf 116561655931012)) (node (lf 9076870067985174806694) (lf 6124994647185017716744) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 116557292929035) (lf 909831590682116158) (lf 647185)) (node (lf 4228243495) (lf 8486313007608072929308) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 1116998268758032448) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 8191246156226359771144) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 900818890580885556) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 7084360466799689891884) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1144050653250650188) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708849987774) (lf 8781650055176219508748) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4228112411) (lf 954873081225707592) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 819754093999734836) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195679) (lf 1103486371437723656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 7453232285785140805654) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 891813892429758502) (lf 11074084997)) (node (lf 101166882275492) (lf 1035951068658057312) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035941177416278150) (lf 981884781036519478) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 129207851638955) (lf 7010456377123196321800) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 85771235721244) (lf 999913478834339920) (lf 1695903)) (node (lf 35737416605713) (lf 8265006121918684200988) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972619) (lf 8486457146985404858440) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 828743704692031500) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279781031942) (lf 1116991672695062580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 864785691555921964) (lf 135802505322647) (lf 135802505322647)) (node (lf 16644735176) (lf 9371999948313946046548) (lf 16644735176) (lf 16644735176)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619))) (node (node (lf 237585) (lf 116553870311435) (lf 237585) (lf 237585)) (node (lf 9371810785588483047582) (lf 954862082686812212) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17248821471) (lf 1103490770289606676) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 8191210135125922136086) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3244399) (lf 8191291208715307974694) (lf 1368199)) (node (lf 15771984035) (lf 136347495727115) (lf 15771984035) (lf 15771984035)) (node (lf 13490512069) (lf 900825483691229248) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 7305658325498614562824) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026940557) (lf 1116978478555529244) (lf 999906876395864132) (lf 14026940557)) (node (lf 1450129) (lf 1008892084881031196) (lf 1450129) (lf 1450129)) (node (lf 123709085524113) (lf 1008922871206674508) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783927) (lf 7305604284502109274124) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671595675) (lf 981884780365135883) (lf 10671595675) (lf 10671595675)) (node (lf 16711622837) (lf 94564711497772) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 1008926170010091610) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 101165002719252) (lf 3195149) (lf 3195149))) (node (node (lf 6644097059) (lf 139647305891916) (lf 6644097059) (lf 6644097059)) (node (lf 5033746499) (lf 98962758090804) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264549) (lf 1103492970520854566) (lf 57731139264549) (lf 57731139264549)) (node (lf 3309887) (lf 936831192845123606) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 7453232293481722200100) (lf 1106053)) (node (lf 12148056227) (lf 123154362794070) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021381) (lf 8633941017687197483062) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526599) (lf 5682263782215928414216) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 7674728336952530599984) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 8043555121041219354652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 981897982089117834) (lf 1053947873035206720) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248936113) (lf 7305766411889671651336) (lf 17248936113) (lf 17248936113))) (node (node (lf 3556941843) (lf 1008900880973791243) (lf 3556941843) (lf 3556941843)) (node (lf 169328347742228) (lf 8634058096983858167836) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531270608053633044) (lf 1053965465221333068) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 936849886958714892) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 846763051944411276) (lf 105562445103168) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 8634085127377715462188) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 1117019159478976612) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326235) (lf 6125012669280108625942) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3408215) (lf 7453376408669798318116) (lf 872488965)) (node (lf 15503646887) (lf 119853479051275) (lf 15503646887) (lf 15503646887)) (node (lf 56630151012419) (lf 8043735279319965663286) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500738633) (lf 7010438362724686807048) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187979) (lf 810733703893778460) (lf 909834889216999492) (lf 1187979)) (node (lf 11879702695) (lf 7084369465202851627036) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 9371999937318829768768) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 8191264170624869285896) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 954862086377865268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 810742496698466348) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856248672326) (lf 1117009263874195540) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249067233) (lf 6272568606372032331796) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375858207) (lf 981894679258415176) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 8486322028001467220020) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612319) (lf 1103496267042521096) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162411) (lf 7453250300183650320406) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 101166210678822) (lf 13221601413)) (node (lf 101166882259080) (lf 1117015861950873696) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259987013) (lf 8486511180285328752694) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207784521898) (lf 7674539163777948139528) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1140957193) (lf 85770967367708) (lf 130854232637544) (lf 1140957193)) (node (lf 1369129474381430800) (lf 9371810766343270563868) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040845519) (lf 109957874368584) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 7453151215494289850380) (lf 8121147479) (lf 8121147479))) (node (node (lf 100066162565254) (lf 1144013269854748683) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076653869361651925142) (lf 864785693166534700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1117012562409111638) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 738671709728833556) (lf 3350935) (lf 3350935))) (node (node (lf 6509797393) (lf 9328836684) (lf 6509797393) (lf 6509797393)) (node (lf 106115691421881) (lf 98962758008884) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 1103466581167652886) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7674728322658879438870) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490004101) (lf 3342703) (lf 792726999885283370) (lf 13490004101)) (node (lf 26941055131661) (lf 139647305891940) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 8633977051981774651456) (lf 13490512009) (lf 13490512009)) (node (lf 110621361574202983892762670) (lf 747672311913824264) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 936845489248239752) (lf 1144000075715018763) (lf 8781587036667273412678) (lf 936845489248239752)) (node (lf 3557187619) (lf 1116978477548535836) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 1117009263874179148) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 738667311682322444) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698127515) (lf 100064887078966) (lf 14698127515) (lf 14698127515)) (node (lf 12685041819) (lf 1144008871808434220) (lf 12685041819) (lf 12685041819)) (node (lf 990912328639266970) (lf 9371954915616207143002) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 7453367392674450538516) (lf 3326221) (lf 3326221))) (node (node (lf 15235063971) (lf 981901273039798283) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 9150566944242804670516) (lf 13624713411) (lf 13624713411)) (node (lf 7047258149) (lf 134703329247300) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 828753601236353050) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 909828290133966874) (lf 90117)) (node (lf 15235113123) (lf 116557561495636) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 9371954894725486215220) (lf 15235342531) (lf 15235342531)) (node (lf 57731273482279) (lf 5460866824533992112136) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 221195) (lf 3506547) (lf 7453340383171314171946) (lf 221195)) (node (lf 3288703013) (lf 1144040758518464614) (lf 3288703013) (lf 3288703013)) (node (lf 936859236700815496) (lf 1008911876090331200) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718439) (lf 8191120055436793167880) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 864785690750451723) (lf 936859780147445834) (lf 10134659219)) (node (lf 12148170915) (lf 8634031075386093895708) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 126450683002956) (lf 5839151123) (lf 5839151123)) (node (lf 17249018041) (lf 7010528436916257636364) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 1144014369970962486) (lf 1286173) (lf 1286173)) (node (lf 12013887643) (lf 8486457131592242069548) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 9150639022727563657306) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 7453376399873705295892) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3178833) (lf 7453277329477995986980) (lf 1204359)) (node (lf 99517413499013) (lf 126453166162006) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853827) (lf 8633977046484216512566) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 7305577260705321746440) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 7674755358550294872112) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 7084360458003596869660) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 9150566950839874437184) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973613744) (lf 7305793433487435923464) (lf 15973613744) (lf 15973613744))) (node (node (lf 5704687637) (lf 1116987274916986924) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424759972) (lf 1035913683048103964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 136347495727180) (lf 14295916693) (lf 14295916693)) (node (lf 141304358756543) (lf 7674737324360576057356) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 990895282651824268) (lf 105559827677195) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564735) (lf 1144008871808630828) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 1103458883646619656) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277089) (lf 8191048005539336503318) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 936838889426518052) (lf 4630618117)) (node (lf 12416589991) (lf 1117012563684425818) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 981884780365398070) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449960523) (lf 8191029983444245594120) (lf 7449960523) (lf 7449960523))) (node (node (lf 1302667) (lf 819740903416971292) (lf 936857586492899398) (lf 1302667)) (node (lf 16040452267) (lf 819740900799725596) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 109957874286664) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 999873891047030792) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 981883680853491723) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 7379517379178834346028) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101239497) (lf 1008922871475208276) (lf 15101239497) (lf 15101239497)) (node (lf 2105569) (lf 7674521155976508391444) (lf 2105569) (lf 2105569))) (node (node (lf 14966579351) (lf 1035937874518523976) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 9371810779537410097204) (lf 12819292335) (lf 12819292335)) (node (lf 1144037465621381278) (lf 1103466580496564236) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326251) (lf 909828289865531414) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3228009) (lf 7305793449980110340134) (lf 1105927)) (node (lf 10994736874783047434250) (lf 126450683117575) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729796874309) (lf 1053942375477182518) (lf 57729796874309) (lf 57729796874309)) (node (lf 827469) (lf 8191093033839028895752) (lf 827469) (lf 827469))) (node (node (lf 3288473609) (lf 981870490002604060) (lf 7674737355146901635140) (lf 3288473609)) (node (lf 12953460909) (lf 900805694092541980) (lf 12953460909) (lf 12953460909)) (node (lf 12396576851988690042896) (lf 1035937872303915080) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 6051207673089068548108) (lf 7986798679) (lf 7986798679))) (node (node (lf 172041) (lf 100060658843655) (lf 172041) (lf 172041)) (node (lf 12416639157) (lf 900814490185564204) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 1144037459110920278) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3383707) (lf 7674611227969055965204) (lf 3383707) (lf 3383707))) (node (node (lf 6510092305) (lf 6711509003) (lf 6510092305) (lf 6510092305)) (node (lf 1153027620231151800) (lf 954862083760619572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181459523) (lf 1103492969447112726) (lf 7181459523) (lf 7181459523)) (node (lf 3473719) (lf 8191246163922941165590) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 7674728324857902694426) (lf 548871)) (node (lf 55528894341157) (lf 1117009263874179083) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1144013269855141940) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 6124949611188743929864) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1269899) (lf 3408249) (lf 8191264189316566958122) (lf 1269899)) (node (lf 103915460059301) (lf 1144050654123114616) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291179273090748661770) (lf 1116998268757835840) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718383) (lf 882806691161735176) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 94567060308012) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1008892084881113116) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1008926169741606988) (lf 14295916691) (lf 14295916691)) (node (lf 2105533) (lf 765688909446594572) (lf 2105533) (lf 2105533))) (node (node (lf 1946329101) (lf 105558217064455) (lf 1946329101) (lf 1946329101)) (node (lf 103366039781530) (lf 94564711579692) (lf 103366039781530) (lf 103366039781530)) (node (lf 1826911) (lf 1117015860944076896) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7674755343157132083220) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3342673) (lf 936849888569327652) (lf 1335435)) (node (lf 56628540203047) (lf 139647037456470) (lf 56628540203047) (lf 56628540203047)) (node (lf 109964384813188) (lf 981884780365316150) (lf 109964384813188) (lf 109964384813188)) (node (lf 1071983720075411622) (lf 666607518621007880) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 774704907278172292) (lf 85770966892555) (lf 936845486496284720) (lf 774704907278172292)) (node (lf 3154468903) (lf 8043591149838238384156) (lf 3154468903) (lf 3154468903)) (node (lf 5167996941) (lf 9371954901322555981888) (lf 5167996941) (lf 5167996941)) (node (lf 974931) (lf 882780300735184904) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 819754097556504628) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 8634112140179386712092) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1144040757645852748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773386943) (lf 8191264172823892541452) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 516127) (lf 1144019867529101376) (lf 516127) (lf 516127)) (node (lf 69823216672799) (lf 7379517383576880857140) (lf 69823216672799) (lf 69823216672799)) (node (lf 105785658223678075989245982) (lf 1103472077786349576) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227941) (lf 738672809240461334) (lf 3227941) (lf 3227941)))) (node (node (node (lf 78582687194285503361908741) (lf 3277151) (lf 7453277330577507614758) (lf 78582687194285503361908741)) (node (lf 11879620745) (lf 123154362826848) (lf 11879620745) (lf 11879620745)) (node (lf 927851487757353094) (lf 1116992771199778870) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407411962059) (lf 6125012661583527231496) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 85767007469575) (lf 936859785516154954) (lf 1433735)) (node (lf 8781505959783715651750) (lf 7822284264148849655836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966989007) (lf 1144024264971223112) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 6124985642184786214924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5838921751) (lf 98962757812235) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841239) (lf 819749696892747820) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354475966664) (lf 1144030862041186388) (lf 136354475966664) (lf 136354475966664)) (node (lf 3187075) (lf 6272586620770541846548) (lf 3187075) (lf 3187075))) (node (node (lf 532511) (lf 1117002667811340360) (lf 532511) (lf 532511)) (node (lf 17114325151) (lf 900818888232075316) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818512) (lf 1103478675661520916) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260721) (lf 1071957876451164182) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3457387) (lf 891803992664358950) (lf 581639)) (node (lf 15772000427) (lf 128651921014884) (lf 15772000427) (lf 15772000427)) (node (lf 12101424440460528091144) (lf 9150639002936354357302) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826438324327) (lf 828753600028393480) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 1035913685262712860) (lf 909834883848290372) (lf 5436219409)) (node (lf 12953460909) (lf 954848888547278876) (lf 12953460909) (lf 12953460909)) (node (lf 14027448521) (lf 9371981927318366765128) (lf 14027448521) (lf 14027448521)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 954863182198259723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 94563771973676) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 139646433263702) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 891813891221798932) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 136347495530507) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 9371900851529957670964) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1103492969715548186) (lf 15772442819) (lf 15772442819)) (node (lf 3211583) (lf 8191264178321450680342) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286739) (lf 3424585) (lf 8191264180520473935898) (lf 286739)) (node (lf 10773348923200854310916) (lf 119852807929867) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 8265006136212335362102) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 7453115184498247565320) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 24740957921293) (lf 3506553) (lf 101166881767472) (lf 24740957921293)) (node (lf 103915728511117) (lf 774704902915325980) (lf 103915728511117) (lf 103915728511117)) (node (lf 129206509461699) (lf 1008911876090413120) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773452495) (lf 999900281473581064) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 94563771711495) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 8265123215508996046876) (lf 169328347856932) (lf 169328347856932)) (node (lf 1744981) (lf 1144034160575987788) (lf 1744981) (lf 1744981)) (node (lf 140753864720572) (lf 792710507210866700) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 121506572230797) (lf 954868683179196480) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548461) (lf 8634058105779951190060) (lf 1548461) (lf 1548461)) (node (lf 53332690001999) (lf 9371999954911015813216) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 936830093333495828) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3490133) (lf 7674728330355460833316) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1008926169741606923) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1053942375476985910) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 6272568599774962565128) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253963) (lf 9060401163) (lf 936853188446388286) (lf 253963)) (node (lf 7449468967) (lf 8633886960198017777692) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 1144019866924908608) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 891787499989942280) (lf 679987) (lf 679987))) (node (node (lf 117110136348821) (lf 98961147199499) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437260579116744491030) (lf 7379508371979579588652) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65427317907527) (lf 981901273039814740) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153061708313116862) (lf 5682272796012252938260) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6375596059) (lf 954873081494143048) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719070564040734) (lf 8043600170231632674868) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862863) (lf 1103489669972656136) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 7674593214670058078230) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 909828290939273254) (lf 13221568645)) (node (lf 96768164659336) (lf 1035951068926492768) (lf 96768164659336) (lf 96768164659336)) (node (lf 1035941177349128326) (lf 8486484158687564480566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857656139978) (lf 7231817306008113594376) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695919) (lf 954848891969896476) (lf 114361558171728) (lf 1695919)) (node (lf 11215908654132681342992) (lf 864776897073512476) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 8634031099575349706824) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 1116991671687872523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 7822284272944942678060) (lf 135801968320663) (lf 135801968320663)) (node (lf 16644833480) (lf 1008926169741606998) (lf 16644833480) (lf 16644833480)) (node (lf 3293443) (lf 7453178241490100633620) (lf 3293443) (lf 3293443))) (node (node (lf 532509) (lf 116557561364556) (lf 532509) (lf 532509)) (node (lf 1581121) (lf 98961818484788) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 1103503964429336596) (lf 15101305041) (lf 15101305041)) (node (lf 3391797) (lf 855766399552307222) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3260783) (lf 936839988938145830) (lf 1630343)) (node (lf 8633859947400709554314) (lf 136348770959460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 900825484362317888) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538450182190) (lf 7453232278088559411208) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11879456905) (lf 1116978477548142603) (lf 7674755370644922777670) (lf 11879456905)) (node (lf 12953460881) (lf 85768618475548) (lf 12953460881) (lf 12953460881)) (node (lf 14027399313) (lf 116554944118860) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194837147) (lf 1008906381149601846) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 1035922479140929580) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 8486511200076538052698) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 7231979442191768993812) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 116557292945492) (lf 11208532131) (lf 11208532131)) (node (lf 5570617411) (lf 1144013269855027252) (lf 5570617411) (lf 5570617411)) (node (lf 6778806309) (lf 134701315325990) (lf 6778806309) (lf 6778806309)) (node (lf 3350935) (lf 999881587628425238) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 828755800930730020) (lf 1138821)) (node (lf 99517413499043) (lf 123151745466379) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115943860034904130) (lf 9371810780636921724982) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 131407143526567) (lf 6124985639985762959368) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 882802290967740464) (lf 81000834017453136398098442)) (node (lf 846773498580123788) (lf 8264916049926136627228) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1053955576127045770) (lf 8265123235300205346880) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040730801) (lf 7453340364479616499720) (lf 16040730801) (lf 16040730801))) (node (node (lf 5704425491) (lf 1008900883859898412) (lf 5704425491) (lf 5704425491)) (node (lf 99517816152213) (lf 9150566931048665137180) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 1117015860944044108) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640382) (lf 7453340366678639755276) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990878240020267148) (lf 981890280943468608) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 9371954890327439704108) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701855) (lf 1144040757645852772) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391773) (lf 828747003898052630) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 7674737337554715590692) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 119856096378970) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687883331) (lf 954863183272247350) (lf 56630687883331) (lf 56630687883331)) (node (lf 1621361843598311524) (lf 7231799291609604079624) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1187975) (lf 810733698323546123) (lf 936856486981271620) (lf 1187975)) (node (lf 12819243183) (lf 819740899189112860) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 954873077803089992) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 909801898499457032) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519248530) (lf 98965106901044) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11437512784544503480342) (lf 810742497637990444) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672278) (lf 1144030862041071700) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249067201) (lf 6493929535256949604372) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671579287) (lf 1008916276754251848) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 864790089602433076) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621479630) (lf 1103503963624030216) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195179) (lf 7305703369191469744150) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 1071957877524906022) (lf 11074183301)) (node (lf 1400875) (lf 1117015860944044043) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 8634085132875273601078) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 8191047997842755108872) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 139277) (lf 85767678558219) (lf 891817186803892286) (lf 139277)) (node (lf 11879702701) (lf 900805692481929244) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 1035937872303800392) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 7674512144379207122956) (lf 8121147447) (lf 8121147447))) (node (node (lf 819742003734659206) (lf 864791193073483830) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 8486367059599694495788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 123152013983830) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 828753600833699860) (lf 3449251) (lf 3449251))) (node (node (lf 6510092317) (lf 119852807847943) (lf 6510092317) (lf 6510092317)) (node (lf 106115691389105) (lf 1035926877187440692) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 1103472078725873686) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 8191237156723686408214) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490069641) (lf 3482023) (lf 909828291207708714) (lf 13490069641)) (node (lf 3288703019) (lf 1053968765970890854) (lf 3288703019) (lf 3288703019)) (node (lf 14027399365) (lf 9371846814931498893376) (lf 14027399365) (lf 14027399365)) (node (lf 16040943847) (lf 8781397851398063046664) (lf 16040943847) (lf 16040943847))) (node (node (lf 1204243) (lf 1144000076588236828) (lf 999907975907491910) (lf 1204243)) (node (lf 3557187603) (lf 1144000075715411996) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 1144030862041055308) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161192) (lf 828753600296828940) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10671579283) (lf 1035927978913873974) (lf 10671579283) (lf 10671579283)) (node (lf 12684976283) (lf 954857684774584364) (lf 12684976283) (lf 12684976283)) (node (lf 999919527894007962) (lf 1053962166686482522) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 7674728321559367811092) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 1008922873824018516) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 9371927873127721943092) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 134703463465030) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 7453232287984164061210) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 936849887898239002) (lf 155653)) (node (lf 8338730055520019054755) (lf 1035944471588290644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1035926877187637300) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 5534653800828964536328) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 352267) (lf 3539315) (lf 7453367404769078444074) (lf 352267)) (node (lf 3288702989) (lf 1117021359509012586) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 105559827775552) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7305703361494888349704) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 864785695783780396) (lf 8781587038866296668234) (lf 10403094675)) (node (lf 12148170899) (lf 9150539909450900865052) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 128649974693964) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284664) (lf 7453250294686092181516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946378261) (lf 900825487650652224) (lf 1946378261) (lf 1946378261)) (node (lf 104466222563498) (lf 9150539918246993887276) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101304989) (lf 9372063002007264231514) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 7674737328758622568468) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3211601) (lf 792723701350400036) (lf 1335431)) (node (lf 810742502000967812) (lf 136348502523990) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 9371846809433940754486) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805189808295) (lf 7453151213295266594824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 702640716170477700) (lf 3473791) (lf 8191264192615101841456) (lf 702640716170477700)) (node (lf 3288719399) (lf 7379508363183486566428) (lf 3288719399) (lf 3288719399)) (node (lf 5436448843) (lf 1008911876358930496) (lf 5436448843) (lf 5436448843)) (node (lf 140753461969072) (lf 7453367386077380771848) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 46732801187861) (lf 1144008871808172043) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 1053928081826021404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832804037) (lf 139646433263692) (lf 14832804037) (lf 14832804037)) (node (lf 140204310388959) (lf 8191246158425383026700) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1302559) (lf 1035933476472012864) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 8634112148975479734316) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418591) (lf 1103463281693196296) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326241) (lf 6125057705276382412822) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 828755801064947750) (lf 2483200005)) (node (lf 11879637129) (lf 1144034161180262490) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 1008906378532274230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 675614717875765256) (lf 7181262891) (lf 7181262891))) (node (node (lf 1433739) (lf 864776899422322716) (lf 999907981276201030) (lf 1433739)) (node (lf 12819226791) (lf 8633895967397272535068) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 1035937872303718472) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 5838659603) (lf 1008905281637974068) (lf 5838659603) (lf 5838659603)) (node (lf 101717107859607) (lf 819749695282135084) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950549) (lf 1035944469373681748) (lf 16711950549) (lf 16711950549)) (node (lf 2105537) (lf 8191029990041315360788) (lf 2105537) (lf 2105537))) (node (node (lf 14966841503) (lf 1035937874786959432) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 900818886621462580) (lf 12819292319) (lf 12819292319)) (node (lf 1144036915530023070) (lf 1103464382010146836) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178801) (lf 936849887629803542) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3309929) (lf 882796793409601574) (lf 73735)) (node (lf 11745468587) (lf 126450683117579) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 1116992771199893558) (lf 44535120437257) (lf 44535120437257)) (node (lf 827437) (lf 738665112659066888) (lf 827437) (lf 827437))) (node (node (lf 5435957257) (lf 1008892084880637963) (lf 891820485338775620) (lf 5435957257)) (node (lf 11879686289) (lf 8486403079600620503068) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 1053952271081832520) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 153933104447496) (lf 100060658843659) (lf 153933104447496) (lf 153933104447496)) (node (lf 136901614297269) (lf 8486403088396713525292) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765570287405265141786) (lf 126450683117654) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 765693307493105684) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207314882576) (lf 9328951372) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1153027620231151792) (lf 8486457135990288580660) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15772475619) (lf 1103496267982045206) (lf 15772475619) (lf 15772475619)) (node (lf 3506487) (lf 891795196571336726) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 882790196339834906) (lf 155659)) (node (lf 55528357404677) (lf 1117009265149542484) (lf 55528357404677) (lf 55528357404677)) (node (lf 55531042021443) (lf 864791189114060854) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808365607) (lf 6272523563778688778248) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1400971) (lf 3424633) (lf 909820590197129258) (lf 1400971)) (node (lf 95119232770189) (lf 6641602571436743295004) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385855918090) (lf 1144019866924712000) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485287) (lf 891813890416492552) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013723795) (lf 94563100622859) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 85768618557468) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 119853479051340) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 8781415867995595816972) (lf 2007261) (lf 2007261))) (node (node (lf 1279038238836817932) (lf 105562176585792) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104465551409306) (lf 1144008871808516140) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690034775) (lf 1144037459110953056) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408153) (lf 8191264177221939052564) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597579) (lf 3375445) (lf 101166076461092) (lf 1597579)) (node (lf 10846928735012479320070) (lf 139646433148939) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 954873085387358340) (lf 1008906378532192310) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108012517094375590) (lf 5682272789415183171592) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 139275) (lf 100064618266635) (lf 882809992917844030) (lf 139275)) (node (lf 4228243499) (lf 8264952078723155656732) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 1035933474257403968) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 7453376393276635529224) (lf 974899) (lf 974899))) (node (node (lf 117110136283283) (lf 864790093561856052) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 9150638988642703196188) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 1117021358502264908) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061708850118878) (lf 8781559983183671934988) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 778271) (lf 109960223096904) (lf 778271) (lf 778271)) (node (lf 11732417495893667069982) (lf 819754093328646196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195727) (lf 1103473177297993736) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 828753600967917590) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 855785095410728998) (lf 9463472261)) (node (lf 12416491657) (lf 123152013983755) (lf 12416491657) (lf 12416491657)) (node (lf 8486430125394151096454) (lf 1144014369366655030) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962027) (lf 6272586614173472079880) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 85770967285788) (lf 999910180299456586) (lf 1695879)) (node (lf 1450033) (lf 864776896133988380) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 8043735289215570313288) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 6272559594774731063308) (lf 2040053) (lf 2040053))) (node (node (lf 47832446984211) (lf 98965375451188) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 8633895976193365557292) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034122440) (lf 9371981933915436531796) (lf 15034122440) (lf 15034122440)) (node (lf 3195139) (lf 828747003763834900) (lf 3195139) (lf 3195139))) (node (node (lf 794655) (lf 1117002668079775816) (lf 794655) (lf 794655)) (node (lf 140200551833775) (lf 8486403092794760036404) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321437) (lf 134702523645972) (lf 15101321437) (lf 15101321437)) (node (lf 3309873) (lf 7305766419586253045782) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3506539) (lf 7674755353052736733222) (lf 1122439)) (node (lf 11745452195) (lf 128649974808587) (lf 11745452195) (lf 11745452195)) (node (lf 12101532530700077023240) (lf 9371999931821271629878) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 69826438324303) (lf 7010510420318724866056) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 1035913685531148316) (lf 8191291225207982391364) (lf 9731940489)) (node (lf 11879686289) (lf 85767678951452) (lf 11879686289) (lf 11879686289)) (node (lf 15101206735) (lf 9371999941716876279880) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 828747003226963980) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368998033204142090) (lf 100064618528822) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12953526453) (lf 981879282807177260) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066955) (lf 1144040757645852758) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 909828289731313684) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 136348770959436) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 981883680853770292) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 134702523777060) (lf 15772442787) (lf 15772442787)) (node (lf 3244351) (lf 909809595080851478) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 936833391868379162) (lf 548899)) (node (lf 10773348927598900822020) (lf 119856096297046) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042086981) (lf 864791190724673590) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 8190984947447971807240) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 7453340386469849055280) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 7822194192156302082076) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314800843) (lf 105559827857472) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372022478413690945710) (lf 101164197412872) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7748434236364146507923) (lf 94567060389932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 981870487385358364) (lf 169328347856916) (lf 169328347856916)) (node (lf 186922681647172) (lf 123152013983820) (lf 186922681647172) (lf 186922681647172)) (node (lf 2089087) (lf 882806691430170636) (lf 2089087) (lf 2089087))) (node (node (lf 103914386137229) (lf 954868683447631936) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548445) (lf 9371927868729675431980) (lf 1548445) (lf 1548445)) (node (lf 69825498701911) (lf 9372063005305799114848) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 999880488116797460) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 8191237164420267802660) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 1008926172627337306) (lf 15503515811) (lf 15503515811)) (node (lf 47833655337027) (lf 1116992771199696950) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498697) (lf 6493929528659879837704) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647215) (lf 136348502523915) (lf 104465953521726) (lf 647215)) (node (lf 7449600047) (lf 9150395794262824747036) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 9371981922920320254016) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 8781541966586139164680) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283269) (lf 954862086109429812) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578662) (lf 810742496027377708) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 1008922871206690900) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067257) (lf 6051207677487115059220) (lf 17249067257) (lf 17249067257))) (node (node (lf 4228112407) (lf 109960223178824) (lf 4228112407) (lf 4228112407)) (node (lf 12953575607) (lf 8264961099116549947444) (lf 12953575607) (lf 12953575607)) (node (lf 140202833862815) (lf 1103490769484300296) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 8191102048734865047574) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 936849888703545382) (lf 10000375941)) (node (lf 101166211170440) (lf 1053965465221333003) (lf 101166211170440) (lf 101166211170440)) (node (lf 1646665) (lf 9150566945342316298294) (lf 1646665) (lf 1646665)) (node (lf 130857656139946) (lf 7305604282303086018568) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7600842271574581133446) (lf 954848888546885643) (lf 1071971072872398928) (lf 7600842271574581133446)) (node (lf 1369121227842879504) (lf 8486367050803601473564) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966972615) (lf 9150539933640156676168) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 7231790286609372577804) (lf 8523817079) (lf 8523817079))) (node (node (lf 86871553228934) (lf 1116991672963498036) (lf 86871553228934) (lf 86871553228934)) (node (lf 7010591510958326464662) (lf 8043645201829859950636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354475966664) (lf 119853479051350) (lf 136354475966664) (lf 136354475966664)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 794653) (lf 9060401228) (lf 794653) (lf 794653)) (node (lf 4362592305) (lf 981883680853688372) (lf 4362592305) (lf 4362592305)) (node (lf 17248821457) (lf 134700107366420) (lf 17248821457) (lf 17248821457)) (node (lf 3424565) (lf 7305793441184017317910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3285391) (lf 828759099868315690) (lf 1122313)) (node (lf 1417261) (lf 139647037456484) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 8043681241621995257920) (lf 14027399367) (lf 14027399367)) (node (lf 13503516619794991923246) (lf 7674593206973476683784) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 8191291226307494019142) (lf 14026940553)) (node (lf 1466419) (lf 1035913683047907356) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 1035944469373550668) (lf 15101206673) (lf 15101206673)) (node (lf 1144050661371723958) (lf 828752500785184780) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10537361555) (lf 1008906378532012043) (lf 10537361555) (lf 10537361555)) (node (lf 1116998273120780468) (lf 1053936877918847020) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 999920078253867162) (lf 8634085152666482901082) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 7453340371076686266388) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 116554004594699) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 8265123228703135580212) (lf 6644359235) (lf 6644359235)) (node (lf 55531981545509) (lf 1103492970789290026) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375425) (lf 1071939182069088278) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 7453250307880231714852) (lf 1204357)) (node (lf 12148121765) (lf 123154631229526) (lf 12148121765) (lf 12148121765)) (node (lf 97926090784102505085681668) (lf 900819986133090358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 828743704423596040) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95117487743109) (lf 3359103) (lf 7453376415266868084784) (lf 95117487743109)) (node (lf 846771849111306380) (lf 774704904525938716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1053962173398212746) (lf 981890278594658368) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17248690353) (lf 7674701293364533772296) (lf 17248690353) (lf 17248690353))) (node (node (lf 3557007381) (lf 94564711235591) (lf 3557007381) (lf 3557007381)) (node (lf 103916265447589) (lf 1008892085149630492) (lf 103916265447589) (lf 103916265447589)) (node (lf 186922681532436) (lf 1144037459110920268) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563509310) (lf 7305793435686459179020) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990895282651873428) (lf 981890277923356683) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 1035922479141126188) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 1117021358502264932) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440925) (lf 7010456384819777716246) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 8191246171619522560036) (lf 4630585349)) (node (lf 11879637157) (lf 1035947770123173978) (lf 11879637157) (lf 11879637157)) (node (lf 56630687948871) (lf 8486457137089800208438) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621353597059760200) (lf 7305586267904576503816) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1302673) (lf 810733704162213916) (lf 999906881764573252) (lf 1302673)) (node (lf 16040468655) (lf 7822239228152575868956) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 109956934762568) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 8781559980984648679432) (lf 2007219) (lf 2007219))) (node (node (lf 954862087049461892) (lf 98961818288139) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091763) (lf 8633886968994110799916) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104419007622332438) (lf 8265123246295321624660) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105593) (lf 828744804740546580) (lf 2105593) (lf 2105593))) (node (node (lf 12819095707) (lf 109960223293512) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117047) (lf 8043645206227906461748) (lf 140200686117047) (lf 140200686117047)) (node (lf 1008928926708908190) (lf 134699302060040) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 7453277321781414592534) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3539303) (lf 7305766428382346068006) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 1117015862219309152) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874311) (lf 9150593966940080570422) (lf 57729796874311) (lf 57729796874311)) (node (lf 876645) (lf 693629116385280008) (lf 876645) (lf 876645))) (node (node (lf 3288473613) (lf 85771235803164) (lf 7674755366246876266558) (lf 3288473613)) (node (lf 11879702701) (lf 7822320292945868685340) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 1144024264971305032) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 8191020978444014092300) (lf 8523800679) (lf 8523800679))) (node (node (lf 188437) (lf 864791193341919286) (lf 188437) (lf 188437)) (node (lf 9076653869361651826838) (lf 900814488574951468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 1035951066443415638) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457285) (lf 7453232284685629177876) (lf 3457285) (lf 3457285))) (node (node (lf 532497) (lf 119852807847947) (lf 532497) (lf 532497)) (node (lf 141300197744825) (lf 1053941275965358132) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 134702523662358) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 882787997316579350) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900799099506311300) (lf 3359091) (lf 936849888971980842) (lf 900799099506311300)) (node (lf 24741897609229) (lf 1117019160485757030) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 954868679756578880) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718443) (lf 828755799051681800) (lf 17114718443) (lf 17114718443))) (node (node (lf 1812111379) (lf 810742494416699403) (lf 8781650087062056714310) (lf 1812111379)) (node (lf 3691405347) (lf 8043735265026314502172) (lf 3691405347) (lf 3691405347)) (node (lf 6107603027) (lf 119852807929932) (lf 6107603027) (lf 6107603027)) (node (lf 25233924214) (lf 7453232280287582666764) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698143899) (lf 1035927979182309430) (lf 14698143899) (lf 14698143899)) (node (lf 12819259563) (lf 8043735273822407524396) (lf 12819259563) (lf 12819259563)) (node (lf 15101305051) (lf 1117012562409193562) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 8191237155624174780436) (lf 3211535) (lf 3211535))) (node (node (lf 12013854883) (lf 116554944118791) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 1008905279289163828) (lf 15235326147) (lf 15235326147)) (node (lf 6778560549) (lf 16443179112) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 7453340374375221149722) (lf 286725)) (node (lf 1351717) (lf 1053958870366240852) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1053941275965554740) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 5682227753418909384712) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 614411) (lf 3252619) (lf 7453376411968333201450) (lf 614411)) (node (lf 97318390292645) (lf 1117021359777448042) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 1035933474257207360) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 7453277314084833198088) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 900814492534374444) (lf 999913473465630800) (lf 12013707411)) (node (lf 1499315) (lf 9371900838335818137628) (lf 1499315) (lf 1499315)) (node (lf 14698586323) (lf 136347495612492) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 7674611223571009454092) (lf 2105589) (lf 2105589))) (node (node (lf 1946378253) (lf 900825483422728203) (lf 1946378253) (lf 1946378253)) (node (lf 104466222563482) (lf 981879282807259180) (lf 104466222563482) (lf 104466222563482)) (node (lf 14832803997) (lf 1035951066443448416) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 8191246162823429537812) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3244369) (lf 891813892295540772) (lf 1597575)) (node (lf 1368103) (lf 136347495612427) (lf 1368103) (lf 1368103)) (node (lf 116561655931074) (lf 954863182198439990) (lf 116561655931074) (lf 116561655931074)) (node (lf 1108016365720846534) (lf 7674512142180183867400) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 774698310208405636) (lf 3506559) (lf 909823888732012592) (lf 774698310208405636)) (node (lf 4228259887) (lf 810733699934355484) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 8486511185782886891584) (lf 44535388921869) (lf 44535388921869)) (node (lf 17181573296) (lf 7674728314962298044424) (lf 17181573296) (lf 17181573296))) (node (node (lf 46732801122309) (lf 819754097288069172) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857884217955877012) (lf 1116978477548732444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 1053968763756265548) (lf 14832803989) (lf 14832803989)) (node (lf 140204310388927) (lf 891789699013197836) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 253979) (lf 1116998269764829248) (lf 253979) (lf 253979)) (node (lf 69823350956063) (lf 9150638997438796218412) (lf 69823350956063) (lf 69823350956063)) (node (lf 105784551419033653416149022) (lf 1103464381204840456) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178789) (lf 7305649325995941199894) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 7453250308979743342630) (lf 4630683653)) (node (lf 12416508041) (lf 1144034160575987723) (lf 12416508041) (lf 12416508041)) (node (lf 127007083520195) (lf 100062269718582) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 8781325793804024987656) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 864776899690758172) (lf 108864000032838) (lf 1695883)) (node (lf 16040452263) (lf 7379562406379015110684) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 1053952271081635912) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 3691241495) (lf 98962757812231) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669463) (lf 8043600165833586163756) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711852233) (lf 1053958868151599188) (lf 16711852233) (lf 16711852233)) (node (lf 17248821441) (lf 675621314945531924) (lf 17248821441) (lf 17248821441))) (node (node (lf 999903581552459926) (lf 1053952273028038728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325175) (lf 7822320306140008218676) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 1103472078591655956) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 999900282413105174) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3342697) (lf 7453376409769309945894) (lf 188423)) (node (lf 11611234467) (lf 126453166162020) (lf 11611234467) (lf 11611234467)) (node (lf 57729259970569) (lf 1144014369366769718) (lf 57729259970569) (lf 57729259970569)) (node (lf 630829) (lf 6272640657369000624136) (lf 630829) (lf 630829))) (node (node (lf 401425) (lf 85768618082315) (lf 8781541999571487998020) (lf 401425)) (node (lf 1450157) (lf 8633977032190565351452) (lf 1450157) (lf 1450157)) (node (lf 12396644407632502259728) (lf 1117002666804543560) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986667575) (lf 7453160222693544607756) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 100064886882358) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 8633977040986658373676) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350219) (lf 128649974808662) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 7453277320681902964756) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 126450682920971) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 8634031088580233429044) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007363) (lf 134700241584150) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 8781541974282720559126) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 7453376403172240179226) (lf 286731)) (node (lf 55528894275589) (lf 1144030862645379156) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412161093) (lf 864791189785149494) (lf 46734412161093) (lf 46734412161093)) (node (lf 56631493189671) (lf 7010393326728413020168) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1663115) (lf 3449251) (lf 909828291610361904) (lf 1663115)) (node (lf 103915728511141) (lf 7084324429206577840156) (lf 103915728511141) (lf 103915728511141)) (node (lf 99740291233317385788735498) (lf 954868680830386240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485263) (lf 909828288926007304) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161207443) (lf 94567328743468) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 1053928081825906716) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 1053962166686400588) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 828759097855049740) (lf 2007229) (lf 2007229))) (node (node (lf 86322065875085) (lf 105558217064459) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581245) (lf 8265123224305089069100) (lf 1581245) (lf 1581245)) (node (lf 53332690034767) (lf 9371981940512506298464) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 909808495569223700) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3391829) (lf 7453340379872779288612) (lf 1335443)) (node (lf 10847144907794593103878) (lf 139647305891926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 116561454579844) (lf 100062269636662) (lf 116561454579844) (lf 116561454579844)) (node (lf 1108016365720617126) (lf 6051207670890045292552) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 253969) (lf 109960223064075) (lf 891817192172601406) (lf 253969)) (node (lf 7449468971) (lf 810733701544968220) (lf 7449468971) (lf 7449468971)) (node (lf 5436448781) (lf 1053947873035321408) (lf 5436448781) (lf 5436448781)) (node (lf 811091) (lf 7674737322161552801800) (lf 811091) (lf 811091))) (node (node (lf 99516339626117) (lf 864790093830291508) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 9371999917527620468764) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470487) (lf 1144042956669141068) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153061708850118846) (lf 936825695286984716) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2080595991) (lf 109960491532360) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719620923834398) (lf 7822239241346715402292) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202833862875) (lf 134702523547656) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3342687) (lf 882806693175001126) (lf 10000343173)) (node (lf 12416589961) (lf 123154631262304) (lf 12416589961) (lf 12416589961)) (node (lf 1035937878814244998) (lf 8265123229802647207990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407411765419) (lf 6493947543058389352456) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 85767007469579) (lf 111063023288394) (lf 1433759)) (node (lf 35737416622125) (lf 8043645193033766928412) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893198023) (lf 954873078876897352) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 6493920523659648335884) (lf 2007253) (lf 2007253))) (node (node (lf 47832447049751) (lf 1035926879402246196) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 9371765739143089799212) (lf 105015642742935) (lf 105015642742935)) (node (lf 16644833492) (lf 9150639019429028773972) (lf 16644833492) (lf 16644833492)) (node (lf 3227907) (lf 7231817312605183361044) (lf 3227907) (lf 3227907))) (node (node (lf 6510092319) (lf 1144024265575612488) (lf 6510092319) (lf 6510092319)) (node (lf 140200551833759) (lf 9371846808334429126708) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321425) (lf 1103486372243030036) (lf 15101321425) (lf 15101321425)) (node (lf 3326257) (lf 7453340372176197894166) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1237127) (lf 3162479) (lf 8191264187117543702566) (lf 1237127)) (node (lf 15772016811) (lf 136348502524004) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 9372062982216054931510) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291535) (lf 7231871349203642138632) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456909) (lf 1053928084040663068) (lf 936856481612562500) (lf 11879456909)) (node (lf 1581233) (lf 981870486714155036) (lf 1581233) (lf 1581233)) (node (lf 15101206729) (lf 9372062992111659581512) (lf 15101206729) (lf 15101206729)) (node (lf 17114783975) (lf 7231817308207136849932) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404368998033136959498) (lf 981884783385329718) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136902151184565) (lf 1008900880974053420) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066907) (lf 1144050653250650198) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 936849887495585812) (lf 3178765) (lf 3178765))) (node (node (lf 3422871587) (lf 139646433067019) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 1008905279020646452) (lf 5033730115) (lf 5033730115)) (node (lf 1053968771877191842) (lf 134702523793446) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3277119) (lf 8781559988681230073878) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 828753601907441700) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 123151745466375) (lf 11611185315) (lf 11611185315)) (node (lf 46734412128261) (lf 8486367065097252634678) (lf 46734412128261) (lf 46734412128261)) (node (lf 108203214755541699262988326) (lf 5534689829625983565832) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 7305793455477668479024) (lf 81000833945388945089052676)) (node (lf 846773498580123812) (lf 774704903586414620) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 129207314768067) (lf 1035933474257289280) (lf 129207314768067) (lf 129207314768067)) (node (lf 17248936145) (lf 1071957875511640072) (lf 17248936145) (lf 17248936145))) (node (node (lf 1220629) (lf 94567328825388) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 8486484144393913319452) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681647124) (lf 1035951066443415628) (lf 186922681647124) (lf 186922681647124)) (node (lf 69826438225983) (lf 909828289194442764) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572181645) (lf 105562176667712) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 1008900881242652716) (lf 12953559221) (lf 12953559221)) (node (lf 53332690001951) (lf 1053968763756265572) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293467) (lf 1071938082557460500) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3359063) (lf 882795693897973796) (lf 1089541)) (node (lf 15503581351) (lf 119855827943514) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 1144014369366573110) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 828744803935240200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723245044590002182) (lf 774704907143184412) (lf 891820490707484740) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 9371756723147742019612) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 9150639008433912496192) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 7674755336560062316552) (lf 2023669) (lf 2023669))) (node (node (lf 810733704834072708) (lf 954862082686615563) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512784544503578646) (lf 7822230229749414133804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426780905495) (lf 116554944135252) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105599) (lf 6124994653782087483412) (lf 2105599) (lf 2105599))) (node (node (lf 6375596055) (lf 981894678989979720) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 819754094939258932) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612367) (lf 1103492968507588616) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326247) (lf 828755799991205910) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 999900283486847014) (lf 11074117765)) (node (lf 101166882275464) (lf 1053965467436007520) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120453701) (lf 1008906378800791606) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857655943338) (lf 7453178234893030866952) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1187857) (lf 954848892238331932) (lf 122058139566174) (lf 1187857)) (node (lf 11215908654132681342992) (lf 8633941003393546321948) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 9371900862525073948744) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495))) (node (node (lf 100065692762246) (lf 1144013270459334708) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1035947767908483158) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 7674584206371291693076) (lf 3326211) (lf 3326211))) (node (node (lf 4362313745) (lf 5771984907) (lf 4362313745) (lf 4362313745)) (node (lf 175926223028272) (lf 1008905279020564532) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564942032) (lf 1103512760522489876) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473717) (lf 7453367393773962166294) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 7453277332776530870314) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 139646433263627) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 900825485301841984) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538181550126) (lf 8191102041038283653128) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14027202705) (lf 1144000076319801372) (lf 936857581124190278) (lf 14027202705)) (node (lf 3691421747) (lf 1053928081825824796) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 1053958868151468108) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 7453223273088327909388) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 100062269456395) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819341483) (lf 1116987273641558060) (lf 12819341483) (lf 12819341483)) (node (lf 999920078253801626) (lf 9150593986731289870426) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 7305793440084505690132) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 981901276059746388) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 981883681524891700) (lf 13356277955) (lf 13356277955)) (node (lf 7047258181) (lf 134701986414640) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 7453223280784909303834) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 765702103586127908) (lf 1335429)) (node (lf 11611185285) (lf 9060515926) (lf 11611185285) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 7822320307239519846454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 7010429355525432049672) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 3383707) (lf 7674737344151785357360) (lf 95118293082253)) (node (lf 846773498580074636) (lf 8633850931400998748188) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1053962173196812426) (lf 8486484164185122619456) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17181819088) (lf 8191210127429340741640) (lf 17181819088) (lf 17181819088))) (node (node (lf 5704491029) (lf 94564711235595) (lf 5704491029) (lf 5704491029)) (node (lf 103916265447573) (lf 8486511165991677591580) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832804051) (lf 126450683117644) (lf 14832804051) (lf 14832804051)) (node (lf 141304358953199) (lf 7674728317161321299980) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 990895282651873420) (lf 1008911876090232843) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 1053936877919043628) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451415) (lf 1144042956669141092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 7305604289999667413014) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 891802893152731172) (lf 1409392645)) (node (lf 12416508069) (lf 1117012563415990362) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 9150539923744552026166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361843598311496) (lf 7453160220494521352200) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1433745) (lf 819740903148535836) (lf 107764488405060) (lf 1433745)) (node (lf 11745452199) (lf 8043600157037493141532) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 981894675969966152) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 8191291192222633558024) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 98965375336500) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 9150395803058917769260) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248573974) (lf 981901273710936148) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018081) (lf 7305586274501646270484) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579355) (lf 109957874253835) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117039) (lf 864790091213045812) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479582) (lf 1103463281961631756) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260715) (lf 882806692101259286) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 7453340380972290916390) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1144037459715145824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 9371954895824997842998) (lf 44535120453641) (lf 44535120453641)) (node (lf 876621) (lf 7305649318299359805448) (lf 876621) (lf 876621))) (node (node (lf 5435957261) (lf 981870489734168604) (lf 8191264200311683235902) (lf 5435957261)) (node (lf 1450159) (lf 900805693153017884) (lf 1450159) (lf 1450159)) (node (lf 53331750363153) (lf 981894676641169480) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800663) (lf 666609717644263436) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675913) (lf 900819990092513334) (lf 1543675913) (lf 1543675913)) (node (lf 9076653868811560468630) (lf 7822320301741961707564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 1053965465221333078) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3514795) (lf 747678908983590932) (lf 3514795) (lf 3514795))) (node (node (lf 794641) (lf 123154362794060) (lf 794641) (lf 794641)) (node (lf 869299194305118384) (lf 1144013269854945332) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778806307) (lf 1103489670912180246) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 7453376400973216923670) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138699) (lf 3391859) (lf 999900283755282474) (lf 1138699)) (node (lf 3020251149) (lf 1117019160754192486) (lf 3020251149) (lf 3020251149)) (node (lf 13490495625) (lf 105558888251456) (lf 13490495625) (lf 13490495625)) (node (lf 16040943823) (lf 7305676339897124077576) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812127763) (lf 819749693805658123) (lf 1071965570348154950) (lf 1812127763)) (node (lf 12282405043) (lf 954848889621086236) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 123151745466444) (lf 6107619411) (lf 6107619411)) (node (lf 25233924200) (lf 8191102043237306908684) (lf 25233924200) (lf 25233924200))) (node (node (lf 14698111123) (lf 1116992772206690358) (lf 14698111123) (lf 14698111123)) (node (lf 12819259547) (lf 8265096202707324796972) (lf 12819259547) (lf 12819259547)) (node (lf 14832853205) (lf 1144034160576069722) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 882786897804951572) (lf 3244303) (lf 3244303))) (node (node (lf 15235080355) (lf 116557293060180) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 8634085131775761973300) (lf 13624729795) (lf 13624729795)) (node (lf 13134550210374361710628) (lf 134706147819630) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178821) (lf 7453277323980437848090) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p34121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a061c98388a4ff19f490ec7370e651fc690e879487cf21343f843df87ce1c2c1ef527da0a60cc47e151b38b2a2e1a410c7f310411e3e44b878e8f6b46cc1194753802e1d4c3da527b806210ba93cc08b037e499a897c06d225d49de304923ca3bb11748ee51f7a3ee098a23ec05308f949d61618694a4e713543185271850203748d7526f80d208ba936c4cb0d491e063c080b6a4d703dc934c4c901a9499e07b926589960352931c1e90459498619891b0a32b201c3b2477b816e46543bd525f85be035292ec7911011491e1f89246a38f471c05b525b855646c292cc0f724a9495e40488199132206292ac08d056e035224ec08f0939202e07780d48eff019405b877b112e1d9403b800724790bb617680d4801302dc3bd877f112e221c3b2880b001210fa250c08f0941494e03882b901a9494623284e0a49f06c4041924e8013002403b4ac787aa2b1a927c0ff066247223c1c0b70f06213443b8676a49712cc03283f124954936032924b88be1102921c0e30982182492147858f0a02da924c0b70ef6225c3b28076a48f191c24752458b92489a921c4610ea301943a8524184ee0b4a91fc77b016d48f68d9822e90ff226c43f86b4a47714a4214513180b644c291cc0e3246f0f5416c52358b92139a8e3d1c704611fbe43a87eea37b005c05b91bd0e9948ce42687c0a463040c916522f857a1a52916c06f03860552915c1b1010648aa401c887100547e608191f890231fcc408522b875a05a43f8884d0f2d48a63be80b6a37f02dc8df8168a25302dc89484e0a44f02dc2739129a2521dea912c2bd0d3d488e27f858d0abd48862c68d8c84bb021412e521f816e163c0f2521d90ea1efa90dc82b0fe61de290cc7c1109a1dda5f3c08901de0a448f34ab3a4322f9c08f8ab2a43304740918b028ea721343a9521789fa469a3afc75f1065485636a86faa4272284420c89b10812236447888ca4231e0c05b520f907a215c453482f913620ba8a1c15d06291ee63dc914305a548368cd8312a4171b7c2ca871ca4130bbc1f25207912a4452902c2ef07c1480e3ed87fd112a1bf244ec89f113a4672900c4cd01a947fe26c85c0a3fb13048e851fb81da1d628d6c0bd018646b28fcc06f03820d0c0a951f7816e46f43dd51f583da184411951f3910e1ec23b4c8870ed1472603380b7239205428f8c31323d7466c37d4771a3d61dc28f7c25f23db1eec8f5d1cd05a947a644c8770a3cf015c05151e5855247428f1c08500d207b48ea825f0f5e478644c87baa38f471c3d851c580d247523d6c1a7030e02dc04b877b112e1dba3acc089009a028a3aac811016e1d643c2474b8f5a1ed43a587550eca203c8e251df8efe02da3a8c0b70ef61dfc3a587510eca202c8e2d1c500ed477605b84410efe476e443880aa3b31ed4426880ea3af1f3416a51d583da08ba8e9c3f10a6a11128e8c0b70ef61d2c3e282d4a39f02541698771239b22643e351cb811e131c06a4787910e1e1a8e4c787238f221c3bf47cd8eaa1f328e2c0090881470e43a8794a37346e43d651c1912e1eb23c8c8990f21201e44b8806a37f1e448dec8990ef946ee08181528f131e2443a87b2a373225c3b251b785de0fa289ac08f226946d63aa87b4a3671ed405b87550f0546c60f6822ca35f0b4c05b87c5112e1dea8d6c055014546ae294813ca243447437c47e78daa44823b0c7370d061cba0ffc7610fcd07f60fe81ff0d9546a61138334a34f145c8d2c8330dfa1d7e3af8892a3471b548ce87638ec622728d0c2ef0e8a1a9a8cfc6d70c6e1be28cec6d50e39466e44587d391361f4a8ccc88b0df94636368918c8eb722343ad87f907ad1d8e3b188890df9465e16683d6a32b1d2c41184e2a32713ec28b5191873e1c4a8c7c6e3086e14e28c6c2ff0649462e08b8314a3131b3439e8704a30f1acc18a51858daa1bf28c1c1f7006946064188516a2ff13f42af517d8dc21c723eec89f0fb945ee27f855ea2f3227444f87d0a2ef0bdc18a517582960cda440c8810d6945ce3ce8831911e20c28b8c6e90e5d45be08981110d9520fe44f883ea2db1d6c3f08336a2d720b441bc89f106d45a61c38389061a09ca8b3c5ef0d9545963ce87d5911e1f528b1c2f305c203522f7c02f006217ba8b0c203058609ca8afc6e722bb052c29d515b87361c4a8acc2bf04e5455e00b87ff112e1d22429c5cb111a223c42951558e6a1c128a9c6e1074a0cd28a8c4fb0a29453e00e8031085145361c3838b011a07d41608272a2970eec1c3431b8636041c09b512587fe44928a4c08f099e0ffc2505147800e0004152822f228b0b543d69143912e1f123f4c39307150b5e15382d7075e1f1444b87e8a2830e64389444b80e6112a89fc80d227b21d43c4513b87220c041915139818e033401a41f783ee07e4365513780e6133c225513589a21282899c6e90b7544c61908136a25f120403e512d8d3e1a9c15e912b89b20352423c897108d44a644b8822a24b023c26784988b7f023c1fc91248b7716fc06885baa24f01b42648477089911f603680f508fa01f2892c4c70931448e2648477089521661d0871289e3226c42c44e989d213c406a51218df6447e38d911d9112446e44f889ca2331b6437e51178226060288ac6db0df9444e284850b006944463568312a21f07ec15f823aa21b1634885c4ff0ab9) (ReplayFast.packedGroup 6 0x21c92348818562493a43ec06b23e921ee25e91d290f301cc9354877896a493243ac2ab23c501de032807682d3020c0b4422d80d208b204cc0810131097e042825e82d7020c0b5416f810605ba220c06b0881025604080948917021c245443f80d610fa222c06b0889110e035844282db020c0b6423380d208ca118c0690461054603381508913021c244448d810e123204bc081012d026e040809a84c70214131448f810e123a130c08504c121be44788809077223c41d4813911e204a3f0c88f0fc11e6e44d879a8e9f221c3a74863910e218a3d5c8870f55215e44b923e8e93225c3a44817912e21ba3fec897102d1fee3fe87fa8fb71ff43ed485590ae2152422c857108920f642b883c9067215c419404b90f6012a435c87b10d5216e43d885a902b21ec40a4757913e1d5a3f9c7f310f1219e3f98866909f1fcc427482b8fe620aa402c7f310092136426887690cb2134432484b90ea212a3d1c8750f451d3644c874c9003226440047a991321ea235ac8850d691d7644186b48eaf21f435a404b8eba012a00bc757002d1d3e3a780168e9b1d3400b47498e92005a891c1b1055a0eb288bc06924b5054e0d38152a21f02348b0502f811a45623e0c6cd22a90c6e02d831a8f7701cc8914499811e1262055c0890155029e04480a6864f1b44193449b811e126a24fc08f093d08ee038823a84e70234139444d80e611320adc06f02b501f6036807c8147022405140a9811202a20aac06f02a914ae367852a864b1b4419243298da20ca2191c6d106451c1636687048f63022c88b418181160602227c073089d114603984508f2f1b4489d479587fe44da3bec071221d1d6639c8712806f1e5401b905f205e3a6c0b1819b1ee9163e03791ba806f1e5401b8fff209641dc04181b1056207b413187c1109a1e5c0a9819b1ecd054e04180fd030a05a201bc0370f2a054c740816303363d82117c5eb0069066e081815780de055a0acc06f02b1054e01b879500de066c1178e5702c6054c7a9422f80de163c0a9822e8b1f0a9c0f680fd030a47ba117c2a7010a07b413187bb11321f1c91c8e24833701bc73981631eba054e0818156816f1d0c35340a58112029201bc795006e3ffc8259077056207b405b8f1101b6061c3d0827d2046093484740b7a0ee0ac404181ed04c61eec44c877d0f7a221c3d881b1009a03b4034806f00fa47548538609213a11dc85180e9016e12dc85281c302b100de3ca82a7239a163c7fe80830362039c1ea822f1e0a061c01b815320f506660cd8711033100de01b8051203a0a048e741539e0a3ff4041806900de4a1c0818153017a070c03e824d211640743ac9270a50f3c147b0803f1ffa061c0738083239e0a04820c24d203908be1ea8ffd03620a9c83d804d01da039c7fe808300d201bc03e824d203a42340f4822f0206054c0e1908b0eb248f43048479210d1d6625b84c1211211dc843422f809a01bc126901d03d24234076807d0112039c7fe80831ec203f4022928d045d10e624086a6845f01a416991af0f92221c3a787ab0f62005c109822f087217ec84384732109163e153808503da163c8208ef304f21d62820c1ed054e410478b80dd04f2061c3d0528381f6040c8f7927d830e061476c504183da410413c8277243f093477b5041854e02143ac47a1810a098c3e0884d0eee47bc00280948b1f163c80181ed010a0a9c1268ff704ee1d6693e825e8b1f07b40428069054e06c413187bb0f822264426877d0f421e5c3ac91ef02da03ec82082a700de039c1ea81e502a602dc0e1858f219941063dd88990f421df40428069054e01bc93e815304ee09340e1904101ce0f5490f475981da060c3ac827524fb1eec44c87c724ef039c931c2a705a94986086838ca48309e413b8ef6a3df02140d8928302d1473682387b987aa039c1539053010a093480c81eb04ee1ee413150b1a39a1eea3cad2870f2a417c817d095210642c48038083205e039c8f7502f84ee093481751ef83da0a948f747958f2a3ffc82590771f7a46c604181b101fe0ac40f6833104c61eec3e08899109a1fac3cb83ad03a605a23cac2a70f2a46c49208fb91e0a0cc4930901d049a41ea930c0dd00d207a4140914504594906153808503da490477382630f7622643e3827901ba0b52920c33103da021403482a7251146c615390471ff63ec477e8085036203fc13c82610f8221343cb818702d11e56153806d01da01343ca806923623ff404181b100fa039c83d824d090211e4846901d2112421c0f484b524ed479e034824d24c640728d8c1ed010a01a415382630f7a1eec44388990f621f1c8d880eb24c207b4034804d01da0a9c0368fe900fa3fb423b822f0c123f7a8d8c069054e46c493e8331049a3ea41ea92408f2b3fec0738fb101fe06c48238085054e479c0c181690f2a21d43df826303d640641269052a3cf03b4153875923ce09d48f65287a50e3a6c7e7c1611f9d4a46044928d84ea029a272c82309c94a160419284a50f4a1c94651e7810a0224131826103d609d48f39018a50f0ac494383311f423ef471f8fb90106038c0f682630f7622643e39236a50f4a1c72b81611f414a3e35f8658a51b39cc945c1611f61114e0398452a50f0ac40348083250e07b4944c2630f7a221c3d891b0a50f3ee40b08e80a50b05bc941c7f104c5)) (q (ReplayFast.packedGroup 6 0xaac0f6808500d247da8f7ce570f43093c801427f84fe1e828f6d11723cf0cac0ab51d58d363af28e9c04d014945160c28e248d3b1a74389513d81a613da897c55702dd0a4614880a6a25703fc0b4510587a2433e183838aa1830e8414e427b84f6414a852c3b901a9423e15d81c524cd41de0e287f0a097179432c50238cfe035213dc24f006f00dc13d908e9ecf0554018844a84f700dc13d907a8fe30b24895477189aa114214ac4d5089509860f6808508f2120486790c124b6432a01bc037052a098483b8f671e22412c1558fff030e036c1d8824d20450ec613e91d484c30a5401b83b10ee2039c7fe81ed054a3bcc13c82608ee31dc494490a48ee3039c3f88f051d02061c1268771008240727d4c4ad012d1dc6152824d203a0a043b847f183da0a943f891051f52384c71f803f23f238927d4c0e7225e47e47738279030e47541268fa8a25f039c89747f183da0a9489e80ff034e384c0c387f0a27b07b4073824d247d44be93e912f227a00fc90f513d81ce490c76c512f84ee47540228ed8a20b07b407382a5220a384c91c921ea20b039c0c3827923a5429e42b8765214601da1d8c3b1208d0a5601b8295214e3d9e7b38e86a20313242254fbd86261f4c3fb83d69ecf058c0b08f6723f23ef2854c4c909ed429e14a803704f63a04852c1631ec247e40b08fb8a14711a4846472381e2065c052427b876209ec391509d806610aa7fbc16302c23d0214ac295009a03b48974875854a181c8a2926e852b00dc14a904b2146022403680ed1ffe020c83b804d214e069c0749291055607b4034825f10ea47847fb9229038a12dc85250858a6a05427fbc6070c1242a4920909c852b0a54823908901d60134076807d049a423480e92911fed40e63c881689fef07a415282d50f921eac8f9926f0c12421c2399085009217ec1094295852a3fec80881ed01d6093491a8ff6852b01d414a47b3805e0892391c0e723d90f76948926a852b0ec401b91e7052a02fc05e80c101da03c475b805501ce069c0f68069054602148fb91f91c7e03fc0d381ed054612dc25c8eb91d7a1cac1ee832b222e1ebc3c891e104be17142e182770aae15f42bc8e6102d604242918321030604fa1eec3d1071e0e2c3f88301061e060c09b4295806e0ec48f3903901ce069c0f68069054602148fb91011d6e47e471f80ff1b6e48e47308321052a060c0ca81970e2617541ee832b222e1ebc3d98791227a05ac0a885570b3a3ae439185baa20302240f68069054602148fb90f3896212dc25a84b91d723ab475e81c500e647ba81cc055034e01f412684810112039c0f68069054602148799039252d43ce15187af23c2441281cd0f300da039c15191c5220212d491c8479207143ce25b84c108f243ca94bd21124664416948825ea20344140e29100a52b173c23a85bd089610042bc529381fa1fc28f3c1ed0546479c13d825ea51b19642f68224a3cf1efc8e191e702a638928f3c1ed0f7e470c073824d23ce09dc0a98f54a5170fdc229528981c609ec8f643dd87ba1c0c1ba51d78e5617123f8c1690fe2098a14ad1d706360a541c552878ed201da938c7570fa149ae43a90cfa19e18248605105a206182430390f324824412272c85709c9496e25a889ea4a31824927c3ed088149360e0858ea48f13bc353524384f2479a920c2c909ae035291fd24123cd48f602a80a4a47307b491ac2a304ee098290cc72b05920f428fac02f021a0c9411251ef859203528f6c1ed23cf0a8c13051e3907a1d721d8c037076239cc82981631eba47e494551d981e2029a8ebc05501551dae8eb876aa3ab01040f591d3812a486412f51cf830647ea1d8c0e720a60a8c12683b1203144ee1a1815887f70ff41fd86caa12b06cc42b50418972138a390c2c90e420f423dcc7dd0fa10ec613b81eb04c347b412f4037806e09841d89077212a07b415687b887630ec413080372276420c820907aa26f21542e550419e0a0f547fe8187239e407406e8df5054a4104740803902c2058c89b8fb91ec209d41a3810300b60c8409e852303ef07dc11250419e0a0f547fe81872082473e15291cd81ba01041409136a37713f420785148ee31dc404a516188aa154a44cc10322610ec61308037065646ec8b08261006e44ec7fe90831d02020c0d881631ec20cac0b08fb90206015484180e31bea0a94044806920f648b484583b1045a07a480e91cd210e226484643b187aa1ecc8da91c10f461fbc90887c5076212dc93b8599211209d40f280f10306028a8e6c10300de0d1c19f8321027a148c36581f7080600d23dcc32b0f71471e07e8896a2c3098401b832b22c246ee84a907706bb0ab43f5435586aa1b0c1ae5161809a03b4130803706560a9489d807d22c241ec8f391c10f8a4a4416a516188aa0a9405880eb211211f423b9085211a421c1f6860922b308c48aad1d9088144ee13082a5006e3bf619587eb83da1ee688b87af23c2098a130d05f208e412c15687b91dfa09e406e91ed04c11ee67fd905f0362411c156904b006e0cac3dc8e7307aa0eb40b187eb1eba478402a826304c2004c13a922b030602aa3dcd05f208e1ee482547a1855a1e8289bc081239d227e034923c913701a48e347ad81b61eb244cc2a524851d2e035874a912f0ab48f7488f81ca4942443c4b72469221615392369107) (ReplayFast.packedGroup 6 0x3e740db9008876706d40d881b91f450d760d981b11fa10d1e220919500ed0a4e033853510f644fc0a84291807a038c233807684ff1794329427b854e0f5490883e7075909862b787b0838f181433a40af87ee0a5201bc037015e411c92d8e8102c6058483d8f611f72040c916908b23f2420c15880e11ffa069c04180691bea071c782803904c2422419f90870982215c3b2827b00ed0986081922d211612dc85341c7820648b484591f921060ac40708ffd034e020c0348df504c2422419f90870982215c3b2827b00ee00ec0e3427b88c24232130c05501de040c916908b01c212dc42b8765214601dc01d82912039071e124901c815f071c070803723de071c13d803704c209fc0578e8f038e4a8c0e380d7009e01f423b83dd04f502be05780d7055607b412780db03ba07440ef8e13052638fc8fc81031d36098c3df87ef22460ebc195815b03863ae438b91d485270154391824f1b6e46c474d83db255e2b4405185d5052509fe15581ed0f42093c24080d700fa01349514261838e00dc94f824f01d23ada0e3c27b055607b4034808504c2071c6f5816302c2400c7a98fa1020647e49169007202606ac13f9011067e403c26091f6867f11d40ab833f220109fe80181631ea605847d091f9200e06ac081922d068e404a0e3c26104f600dc1d9827f038e0d7495387bc8fd707040aa47bd855607b404281a702c23fac7f68f5d113e181c75e435da462132c0e281a702c2173c90f835d0e563fbc2618fdf252a11d4293854c838f00dc13d8261113209fc1d987eb038e040c15581ed04c61ef48f991ec9be300ec03b47eb9be2040c0ad832b0fd537c60d381ed00d23f3c95981611f05226601b827b04c209fc1d9889902c2070c0f682ab04c61ef48f984cb1fda4714300860925523f7a117c5ed045d226691888988fd70aac3f548998996069c15581ed1f9e098c3df91c30fde173c1ae8715075e074c0b683b18aae16f21aec5cf067b132c2e1427f855601a4042827f067a06940e081c502c23fa41d88feb10ae208c7f68469110d0cf61d9833d254a069c0b083b1243d0cf61d9923104fe0ecc0d3921f057612c40b08fc31fd2378c6f883db096a1cac1e890cf1fbe0cf41c585c511321c4418f85790a0e04ea13fc3b3055607b40348085034e09fc773810303860d7486e90df096e47da1aed1e706b93b9e1d9827f01a2069c15581ed00d23f3c95982630f7a1da48f981611fd212d47ef91c51dce180401e845307ee3f5a773c2ab238a01dc300845508a1226601881070212114c405c6190c3e1b2a13fd2a5034e07b40348fcf256609fc0b083b084ff07b41558fcf04c61efc8e181a700d24acc258880b02c2074c7f48df102da12d415e85571fbe1714392889901de09fc773489980e60354016876108a5202e15581ed00d24acc13184b10f7e470c3f79123075e0cc438a85c50b86155c2e6816f02da15e407d8183030e141c09c80551dcd0ece7fb8f6d076644ec7fb82ab03da01a440581c302c607b41558f7504c61ef48f981a700d24acc2588899238a11d430084509017058c0d38f75256612c47fb880b113211d47b3480b8b9e48b42de80fb0aae4a121d9c06903da0aac7b68ff722763fdc0d38f752566202c0e181630765202e0b184b11fee01bc7c583b309723e4491682bd0052202c9414f6d82c63db21d9c3b31f153dd60b18f749f073fac7aec4c51d7b1a6c7f74e258da21c4a6f8cfe909723fba44ccf751f1a3e0c0d884c125650ece25b8f8c87633fa425b8fea84c309ec15581ed006e098472b87a11d1e395c44c82ab0762069c1d98e9b24723aec15581ed010a1c8c6f8929b113d37c6258869b1d7a13142618eb91d5a071494a429385261c4a1d9c8990556069c0f68069256646c41318e3f0f7a1efc8f987ef076648e25f3c5870e250ece0f682ab02060ecc03784b101ee022406a81c31d7213148ea43b3819e0af40ad8ebd065608cc33783b291333a3c75b88991d360aac5f380ef24712f9e15583b1034e48e46db82ab03da01a4042808921e648a490891e1236a097c13a80a3032e065434c926f1d76181c75e43b180aa016c70983b11cc122660d381ed00d24acc25b8eb9236248c471f47a1834e38948a2815d247e471a130c037049e400c01b827b01e61e84127804f00fa0aac13043b1830e0ec23d0c7a1049603cc155824f17ce49f444c4be78556013403e8261834e098244ccf17076240a21a3c4b7243d09ee01b8df11ff609ec739806501c2058c0b090531eba3ec408191f9245a417c8378899096212dc260906d20ce11d40ab844b067f0cfc1a38403880610043654899834e4acc00981eb237e40640c18be7113146fe04282ad237d4ad61cf8322a567021415691f6a37346e493752b1a2aa49ba957c1950d394ab6264844ca55704f42c3819ea55311d422852a783824a960818154a547036c78b52a190de210c2ae529f81d2432a94ec5b30e724a6294dc60723a9471e74d91c71c494a66344872ca52f13f42ae5293812a199c04b513b838244ea944c2ff064549ae23c807ca4b7093c83d524389aa114a920c4b710ad3bde1fb9100913349f444c81871dcd22660c18ef71132061c78b4ef7830e3bda34cc6990e2548fe71f8e8f23f24a4c71252399c26061c1d882491cc148d633e8656a19f0f441ca90cea43f))) (q (q (ReplayFast.packedGroup 6 0x5840b1934d1e894b66037806d1c860cc474f50718192251406685c3221201cc038806d266e4cf496c907121ea1a6c12b52d9819203342e1806f12f64b64510534d86e204f2884c07100de43f60368e7702c23ed287ad0f521f6181c87e50f58c121844884507180e601c488390f50c1241c299ec6eb23114ce603990c4a26f44dc453533780e201bc3768e1f860e0d6a50cc3a522fa26ee1eb87fb115126962c0898582f206724a2d33d26560dac37492e706e201cc038806d004600644b9898503c225144d289bb027a264c9ac8e1f02464d34714872b0c5d26ee374807300de01b42a38a191376052c71e8437268229424d2c07100de01b4718814b14312616374932b25ce0dac4b9933d06e201c40368023003224b49aa89a5130a04f44c99359266d2616039806f00da151c4cb898502964ce29acc07300da008c00c813d1326048c9abce230c1238aa9aac6e92681387e037806d0046006409e89930246385c1988e1e92e725cc9a9c1e112b54d463e98314a67b008c00c932b06e24cf409e86e925ce4d449a0934ca6a301cc038806f02c2058c79b934f9e7e18247a34f4382c2058c7a1534d94a24d2e0f089a4a67b02ec37492e7019a151c27b933ca69328649a3c1e1132d4d0603980710d0618ba99ed341267a4d164dd934383c226129a0c06f267f05847f8533d80e601bc230933b82c23f8299cc4371c794cde0918e1aa66b0e3c1f253338b021c4a998c07100de0f1c4fdc30706bd264e4fd81e1132545ae29d916b0a294cbe039806f00da3f040b08e8ca65b01c403782ff06b54cae37487c0a65301c403783bd06a94c9e27d932522d6457a992c12323254c8e152889e8e971d2c93753218d8a1b24102531f84e64c76183931b87260e1a98cc1bb02a94c5e159926ea62b0134076807ca62744e4226531189ae1132987c5e50cb54a6639b9298a61b030405f872b0d294c2e1fc8498a61303f40c4816aa60f1bc43975305891619d4426881ea60715640b75301835e03fc0a852ff80ce06dc90852fd880e1b2a97dc57122494be61558232a5ef043c0ad52c5a58a19d297ac4d30c96101c24d52f382aa0d7a843c38f210d4bc6978811d02462bfa978caaf023e2f8a45cd2f11172048c46952f1823e047449a52ef871e1c4a976c6830dde1cb2975c6d70df145063a39140a55f1aac35692aea5d316142eb52e786e64b5a972c305025a0c9a971c5910ab949ee00e927aa097023c046904aa5c339ac827845b20a14b7e10e8298a37346e403b52dd905a20dc29d528f811e023494752db823e464a3b0c6ef0ec128be3328a72943b0a047804a15942a28742c88a2ea5b3052c7e352d78e821c1296ac75d10661452965c58707364b2a95fc667257d4b4e334871aa5a319ec3504f4d9e9a061c76852c38afa4b0a967d2c9121d4b360919202a5971b3c7dc5203a4060c52964c66312414b1e17b811d06294b061cd808901164b023c1c4bf0f054b164269210a587023c04585af0aed3d2e7a581871e96022404681851d994b062c2819ea57f19944f252bd890e157295dc4fd0a2d4ae6047808b0afe4a5249cd2b9023e047449c52b9917a048c46b4f339e66061c76251758dce45d295bc6e70296047c29d916b0a2d4abe28b92ab862a4a8e3ed8834a53f0224014801b01164aac0cc529b8112023414d52958a0e15e2942c089011a0a7291cc39d247148fe1cc923e9e970224046808b1dd6062c7a5528385ce0a6a91fc089011a48fa92dc08f011a48d291fc2e3053548e610e829ca43f1b6c90f516da2da228a90fc3370dfa07fc44a506f8b22157a101c39920dd080610082030d9547e604282a3242147de8ec83a1014947be04384bd10ad47b615881b923bd08460f48210a3cf03bc14480a6a3ab1b7438d51c789ae11428dbc05100f9227644e8888a363437c06a808b0715465625384a31da946063ac83d09f171614366873f1f1545ce909855e86773f947f386071f5d0cce19986ad067545162ac84888f871fcc3e1512b80b604f2891c73f0e251dd68e18775012d43ce0d7912aa1bf023416080d4a1bb391c3238e3ea16307ac13e825ca14f1ce439650a38bce1bcc36542d385460b4c858825ca11b130c3028440a11706ec085815a8863133c218508985fe0e7c1925087876a0c1c1c2508389f6482c28b8831114541be17183e8a0db087419150678e821c4a0a0c5830e2504ee0a0801d0275417e27d818d22e6145a823c3a3241540a616083d0a03b1b3480e443187fe1132213c427004210c280ec73d0e254066180838a8acb167c2b250138a0e14aa808c74505de1a82807c2f7074a0cda804c26b0fd13fee1ca8ff78e861c4a7f7c3a3070d3fb641785951fd721442e54fe985ea0c527efc70b0d3d15862c885609faf020c04387a109fa3f3e8c088429f3b16047ce4fc38e8a46da7dcc7450e253ec610e83269f47141c2b942ed85ba0bb27d0c3930e253e760bc85749f231a2c34480d509ea175a7c6c68b01a93e2e1ca87129f0704cc1934f75911a4452532c1250319279e532866313cd3db633e8f6184d619527aec26b07093b9e0fa827287c30b8c1f04ebd8e520e1a6fad22315a3210c44cc88d0df91ef626584f501a91e8627e856288ef01a440791db236a477c007926e87bb0fdc238844a87670164052435d876606bc1ae43b38766) (ReplayFast.packedGroup 6 0xbf618e81630f8201bc03693931b4e17549c1837b1c0a01bc03693930f82173c72181ad0b8e0c7406d818b1c8a01b49c9806f00e238c47bb860909820bf471781e926da227c71a82b30d36391a17ec06d272601bc0388e311eee1824260934900c6092471a8915054a4c8c299852d0f02226c17e81f10d6a1e8c0ff81e507aa0cda3b9c7730f56084a9ccc4fd0a294e4e0ae831c8ec71d8c38c538f8eb61bfa1d8c5cf07614e3633d862a9c1b15c40c0437b81060204042806d2706381c1bd8e0ca70702ec00c91f6a703116c8775349863a045c9ac51cd850207a415291cd26920f4c3b987ab23e60844116831106560dd29a4c28101294d169c9846508ce43da7cac07127013dde7ca8f768bab174c2ea51c58316036c04b4f77863a01b4039806f14b3057471e431d88aa033405d831d09ee1f0248ac609054a039c23b84450022005499147c1a71a3e54039806d0f823a8c75784631d651f067328eab08ae3b0218ecf95271a01cc036831d14b23a3218ecf95271a1f04039806d063e245418e8e232692162c9ca85d58baa1c4a18ed38d1f2a0c7448ac0230032174c2c1858502722452732c45d27050c769c68f95063e1f0418e8ff6922b01b47bb8e26863f01b401180190da21b3c09e8da4863b01bc036831f063a4d2470b431f80da11649c7431d80da0c7c18e93451c550c7e29a806d1c56399418f91c5122a24ec1058a1ea71f4d247104f959f2a119c9c7807300de4d9a9cbc28101314e563a185d6a727438c23490e49f2b01cc9c6938f00de3e529c8c32b11354e3e230845b271a01bc0b08fdc9e8f05847a3538d88aa009c00c842aa71720bc28c53859c2e11847a3475f8ebe1bfa9b0c39503014cee41a87db063147160118019073a0e8409b516183da227a7c3c2ab21613a9e15591c4913b227490a4dbb8db647ac8bb47c1a2c21f040368f871d4e173c2e985d51d2601b46dd938a9d4f3e1c3e0806d26763a9c76187c122c23e1c99d84550b9a17449b0845700da009c00c938524763a2a9c5d3490e254d868b085d10b9a1f047c3806d004600646dc93611d214e260bc8307070d3a9e22a806d004e006422e845924763a9a99dcf870f821154039806d004e0064757933b08c648ec75153318de24cc299dcf8700da01cc7594f87a2c201cc0378f8708ca116c99d807300de173c0b08fe29f0f1f047c39160a70b008c00c93850d9e4d829c2c02300324d34712813c9f0f11540138019247601cc0378f8708be3e560b08fd49f0f3e1c0b08fd89f0f173c0b08fda94b33a5422c8e8a94a3222c3e991768f831f040398a511f0a01cc0368e2308d23e22528d3850f8201cc7c380cd01923e242e7834714b218dc52893410b851f0622a80cd01761f0422f84611f263e542e784f68f8301b4714806d271201b438187c0a713173c3e0c7c11c4d4e1e0f881ef0ead1c0e22a8702a70b171c8b05349804600649a4538388b23a9a9c0c06d04a54d16011801926891eb604187aca6ff20643d7462f8fa60c62315c62f0d7e18aa9bec1611f7d4dee22d90baa6f3004422253778e6e3e82778c18b030a3bc29bac6ff26e71d7c8a853718e6e1c4a9b7c6d50e314db60f49322a2c30d1c8b053418dde4d0292bd25709114d863899349863e4d161ca8136a65b0fc4244516b8fa60c4a884c6cf25dd264e4c98e199c06061c70c49938316061470349738e8a4bba4a2d35f1d191f06039806d1c561174711436f86d64cda1a3c7c102c21f049b0910906de136c039806d12e64d140b185470906264c20593490dce13ec96e8518800f005400383468f834d84064910906de136c066807300de01b49968e43128a170c9a293490f82151c2418993081613ec9b6806f00da39140398e3d00e238c430480c9019a390c2e1832b0dce45ac29d862d0c5e20f42ec872b0eba0cb471c532da21225cc0a5934892e74d84884802300324d144b98547265a04f49b4c36b26b14d86064910906de03349b089450b861f049b4934926d6052c9b6c36b12e54dae039806f00da391422e8e3ca6d301cc037846908be4d9e0b08fe4934b0e544d25365883e20043b34f7780e64d9422f84651eed4d96039806d1c46115c710535980de01b49ac536387362f9a9afc45f08ca42da884c74106de136c039806d06d24d7c2a3848308160dcc38286d30dd6251499c910922d6182486b516b92f6281451084fb029645aa1b4c6ed06d24b5a9afc74126be0dcc9b1536180e601b49b090fb08d23ac29b1c36f00da1c144a2933926c3117c22e8ec2a6bf257c9ae806f25ce0dcc4a28fc6a6bb052c4da532d8dda0d949964fbd85ee3ef29adc3a306bd251606680c90dd2170a1b7c0cd019225142e1836ea6b33cf470e806f00da4d560ae8e36a69b008c00c8139073e04f279ec16102c63cf20a8c2330f12054296cce4120e305747134703819a02ec27b436f86de4d349aa93590e061b3496c90710a4e1c4a9acc07300da008c00c92d91d623b0c8388529063e3aa409b845907364d1296cc16106e64b629aac36f019a02ec27b90d0a69b0dbc2a652d980e601bc7f98fe308c24d12838c06f00da4d321b7c9450a8e41c406480cd0b86008c00c8f45027a0dbc1b292d89e8b01bc0368f45269b390c0ae8e289e8b01bc0b081631e894b6606480cd0b864424065806f004600641e8897325b2)) (q (ReplayFast.packedGroup 6 0x518ea2f94619b12198c68c545f8cbe197468a5459a8823672a1fd43f1649513e0ed944f195d515e32f865d1a45514e14b829b0d4e087ca25c0f101494ffe32f865d19094f7e1338265060e4c7c1e293f2a783131c269869ea35f049495793f0a0cf081c1894dd784b2374e8e9829e9b972a9c0ed8bba94d71d0c2be8fa094d3131c26986a490d7143c0bf85748c9321aca29864890d70e4ca2593df05d61d1443593a728b121ae32483932272512c17593df2872197433187451a5e2bdc69681250daa21ac4528c328c930e4ca2593df28720bac3a29435227219245358d471b3e2c945368a69024a372c63191770fb220cc8c98d668c93515c1c9944b27be0bac3a2826704ca12146e990670ad64ffc9d3865f1a4a30bc68f86e10c91374e1c9944b27be50e417591390cbe517a6e5c3d304ce099413a808f076a4c7c2b58fa102764bc46e98dd11b9e372c6eb84c103720a9c8d784d301ae4f02a2fc7451a462bcc69286d5024a21ac61788a585ee480a435c3b507c9192612d866b0c9221ac452871b07460f929efc74507764f7c398856b28bb1b0c8a5545b898e126aa2cc6a70d42131c93a54578cbe33caa2ac3c70de21cc2603cbd90cbe301a8c3d1870a35512ea25945128a719743318cf6a8a333cc32f8d46a89744e41c99431203a15f4a23d4470cba50fca25944f8cc63222a25c65d0cc6512aa26c2e70d4d512e0ed8d18a88f511c65794499b12076c5925447a88650cc32f81db1a2950c6a1c91392862145e32e943f024a145ca20c6631a59145e95786fd11161f4c8c38516a87f198c57b5431a87244e4a23943f024a50c2a1fd441287d511e6ce94459ace4f5c59254438cbe3212a20d2af0dfa197c4458d0109f6145aa1fc65f1a4550f620a9150a8770c1c8515439a76a50de603866317b950d61ff84cf0935145e41785170a2a0494a198b25082a2bdaa19c65d2863197c57953b58cbe19745ec5139872616040bc8575276a143c2028267093644e4050819ea20b0604882542f860e0f141c2542d8daa1b746cc53e989a64fa2906c2f7241950ae23b8440a0bf049482f54299116210488653d987324f629f8d3f10df9466e8cd86fea77b023c01a8137277936460ea8ad2996f03441e84b2d965a32dc0ed8d90a84f1aac38e54258b2a355244cc6d51131508e1b38354a8430e64833541f8e6a4f12a0ec2fd1395271e17e89c69fd721047f5541b85ee0c5aa06c0272819448e3669122a833048c90b54178cba35f2a0ac2e7053d504e37083a50e35504611c862aa81f00c4010813ca81b0334250540b8e861a7a9fec845114e1c629eac2ed0d4918c63778630a4e31b54568cad127dd21b617b927122ed21a636e866b0c9221a443583a327a921a627e85e10dba1924434886d10de211417a93fd0f41502637e9407911650163e9882f277d500e9518516a803483437f53ff876a4c7a9fec16726354fee0928318a7f3197460553f78b1a4c9a9fac6eb0c4d4fce36686cb26361bb41e84d338b22165469953f18c5e222a9f7c4fd25c54fb62cf8a18a7d71ba494c53e985ce1a8a9f3c591233935762cf8d5ca7cb0e8c44e53e38b2222729ebc4fb27ad4f8632e8ca4a7bf1cdc39886b70e25469e27d91a6a7bb0ba414f50678d9a419a324c5e10cd619229edc12523254f66171829ea7af04948d3c6d9234d29465289114a7ab229438d4dd79ba6373c38b8dd6a7a70bac81753d18c124482498c2fd12614f3e16186a2a79b04949e453cb85fa23229e4d33b0a3926c617e89b0a78f11d431553c58dd21cc29e1c105027d2ffe5fe865d17fd4f06132817d01a94efe8c38516a60b12fc98251bf836246fa959c1b1256547d608191f4922b134c48a51ed80d247b2149c1b70525071e26181c6a7471b1c9d153838db24e0a9b5c4db26d51fc604487f0a72f01049cb4e6588c23992981c1b326053ea606f8fa8a56f13ec95b456589fe1592923c743248d0976156825c910f03a4443488581ce2212441c4bb110521f6157887c90f701ac43d53ad8afe4eb27bbc4b31eed1eae0df87aaa38b00fc8e242038e8a080a98cc10b26314ee61d2917ca433071490c51f781e247da8a5c38f22950ef639d83bca74b0c049d252c98cce4b22976c73725d909860df82608e470154391510f8c9a443a8b8c73522e14ece9d993b9014d4ef61fc852aa777093c35153b9803e008413980d309354ede0bc93b58aea1b241c553b3817e0304139803309354ec626c82c301a94ebe26a83dca2cb459418a53ad82f24c5a9d5c30706ad4ea61b9932aa74f1bac97343bd877a4c1a9d2c39107094e8e1c3838d0726443a9d0c6c70c594e7e0718006a73b0c041c88386a4ef03c4054474b84ee49da003c0070e954e6e26c81c50e56170297cc1ed25f14e4e39c8730a70713ec29e536b88be4d12143c38b050e45323f8c06d01da1fc29a4c1e9056208b28e9c0ed23a54c5e283857487f71b2c1fd92278bd200d2890c6d522421c62817c7450d493dde1f784a3091138be1e8838f07152456327849a83f707ec81747c18092118c2fd841e8f5713442b885c08e0716141d08ff683e707cc11d46b584d60a5a299c2a701d6489a1bdc611262d0c760d5889c85fb0bf4037806d27263ddc22a80cd01760c741bd84f71c8105a60d3816886f74e4c9b5431d80de117c23087031fe1) (q (ReplayFast.packedGroup 6 0x22845d354ff89a21272a7ec3710e093fb67f69150974f1b7c2ca8ba6834301640d054fb89fe16348af54f98b024072814c38b20520e1a66dc6dd19b5524e0919492a9ef048c18c54c78776531aa7ac4d1093553ce2079150a9e308d431654ef8b161cc2a76c2f7066d2d36a7686670cbe2d32a76cc330cc22d12a75c40f234a4e62429c8530df953a600f80330851539e0298252a0df13f483754e585ee1b6c19a54e3a99a0e12a70c595264d537e36a86db0dae31a2a6ec49d29b713442698a6aa9b313fc8af54d789a2170aa50c58729412feea6b8bfb0b1a2fcaa6bc5950b222fb2a6ac3950339534e1c38389011a5332a68c08b011a0e22a67c0c10b795336186830f0069532e04580890341532637e8c0f8db61b6460754c787120e1c04686c3298d5176a2e94c49fd7121c7f554c78e760eec8b4838905861cbaa62c73b07761cc2a61c3f9093551ee36a92029fd716347f5910ca86351eca18518b89f21acc8c554c18b2a32424ddc9bb0e354bce1da830725e552fe2cf936ea97b18b431494bb89ae112aa5cc117240552de2ca9120a317462c295548b840e47c2a39c307078e0e1aa32c307078e0e12a30c28328f94fa618987d310714aae421883b22bd466e1fc849e973f20ec4214a6b8e6a522a12dd19b0631009e12d802727d1096e5358b9e804f096c2bf92ab0a0e21ac9d6802698c7222c3e9946518c61994a27d2c71699318e9638c62a557096c2bf86cf12e629ac12d93ad1efb50fca27946094d729ac7be92aaa84b1644a1253b5874a482a955d2ab28ad35862cf85911ac14aae95593b4a78307ec1c24869860e21a4082838aa77b0e2c1c382c104e54aae535849d25561cdc9e052ab94d6127412d94730cba29ac9de825b255650caa06c4dd0b954aae24f83f9080a161c2958117090a197ca2f92ab0daa3492955c65f0dfa222c3e98841062a4aac68686b325c54ef6535940d04b612749de849ea8e7160ca3953bd80621014010803309a6131c9de87090d3d4ef60c193bca947167c6ad54898d8e0e12535c25b0d9e15fc4b98a6aa2cb0bdc08e9165031929ae5359282804f51cc24d8033004e00849de5473898e4e52a22c1170a554ffe18383c3070929ae9ff825b0d9e29aca2f93ad03b650caa14c65f1a014fbe2bf850700be467602d852a9fdf164442188a30ac219268ce81671fdd096e12d864928e54f7e36683070dda1b2a938c75b0df53ef61e883849f03214c90a4bdd860e0e325d4c20b14d30e947de4649a8de096e534864904b61cdc7c08b9e97331cdc34f4b2d89f63562534c64904b61cdc24e8a6905ce4a0a568d4290df1096e3248f7d15a22e7c9ef8ad104b61924a518485165a2ea45cc943117ba1b549f78591108a21044538851174f1c64a4485ca97332e4c3328d7a965b511459694b7173219949388ba6a96f19945c954a38c924fa624e84c727d151663318d0ea88b1c246bd8d9f294649c46c453f388261452568cad10c923df2568cad125054fb6263849c95a32b449efc64927bd4fae1739246a7bf1d0c7c0c49d05ce29a27b9c2f710fe4662690c2391a412b4632492ab090a515ca2f86d515a22cf632e865f1a19145e091940884b7096c3248517167a3dcc7bed3eb09393dcea3594309753367c596c6651751145e32481830726127c018849d01a6034426384d327a6441412d8021027e06041fc8407080a52dca1b81250a2e2cb43a18a69059a51649f993df06fa51149f684151f023df438b8f72a7db30cc6448d0f27da3412a22cd7b195e359c9f68c62965b162480e8b2c8a2f096c0c194370dee145ca2254b79b3e198c69754b584e60e12434c307071650bc0c0425ba506192424f84070062127426984c701a2034c9da8183229212141c993d3220a096c32e946b28ae4fd4955865f1a1a21a468f52ab8cba197c6925105830244141c44865a5561472407c865101d52ce2ca8718a95f10dc31b94aea96305f41e585750d821cc2a57c6fd1122216c30954998cba5262a56c2f70dca1d5aa55c2f10d4d52a61d19196a44b4894353522fa45e1a9aa53d47d05060f5aa52c307293b1bcc1ad540389f6500c8bb5497a92e1974a4e5497a92e2c92a51cd9d164a52861ca901ca93f483488a549d8cca2a7aa4dc2f101a952663308b58a92f198454e5471872a05e4a3854958e7a5232a49d2ab26495246177902ea91f1b241c6525f85e2497aa46c6ed06d61c12a45c6e90e592e16a3f8b84a913136ca43c6690d3d521626d86690d49520e02b80aaa903198432f8a92a8ff082ca3ec2f706254ede2c08395276d4bf620292fca8f7197c3308b76a8f31cf434f54778cc2197c59a54758e0a090c35054718aea1aec38946498c9251a69418b9ea8cf0e3c18383b5070d348637993aa973f2e7c332866316e92e7e5cf86671a41519654f866715ed50c65d386671a594fae39e93c0a507197c32e866116e12f766c48b998cca2e6259ecb3d0cce2f7289cc057014919261c9808f22721924a3494310e7a40742b5838907160c1c941946727d6126c01382ed01aa519414d5467a8d2519c1e85283817a034424d8021014a4a0a833c2f720cd50c6a18947128e733dc3318d46a8e350c4a37c65f0cba33caa36c63325d551ae0929409a55e5022a34c0bf01a60b7424d829b00420292a33c74505d6514aa32c0f10d4d) (ReplayFast.packedGroup 6 0x1bbc4a7806f0c22183c304832c86771bc40a58926865f43f437889272bfe24ec039807100de0cbc19d814b1f5d0ceeaff90fd065e1bc4493893b0da61bf444487dd06761acc298833886771b4caff893b21fa1bc449386fd111220dc8af432f8de2249c377894f12761b4c037833b0c22183c30486f9111622241968531065e1d5a19dc6f1124e1bbc4a7807300e201bc99c872502960cea99cc07300de052c7f150fd93be24ec06680c900e601bc2e189570b2a43f47f1814b26720d9c49350fd93be24ec4ab85952bfe582c4ef893b12ae1654038806f019a03242e190fcac1701cc03893d1129e18ac3348762a7a318449e8560980de0cc47e355ffabfe581e2a7802300321c0409e935894bf277c52f85950b222842b02c2fd2c0557fe4ef82fd2bfe0d1c37485472c0726d42ca89ceac0310ec21e91bcabff1adc3a295fda6c6277c0ea88f0abf715fc97755f99512165451255f792da16544c155f58e8a0bac35354238b2255127fac07100da0bbc12b4a4b876a508a196cff50e4e1c947e98ff3065a14b443f49df93be292aaf9c57f0e2557c6039806d0a6a058471155ef8e6e4c1aaf6c74505d61a82af5c0a5053d277e33189deabd301cc038806f0de6579eae286c706bd3d761c98f5cabcb01cc038862aabc73d841359488aba70b0c100931eaab31cdcaac5573872e55caac0c5812b011fc60e287f08d6b0e4c35a539781ba4e5a9e2c735278905de2c08176ab630e44ad851cd81b247323c1c0870f0509ee0d5827aa2ab18448aa837aa30701448c154c78e7215f4ae9514f80ba453c09c42e987760f9417494c6abc318ac31495df8bce112a9e2c6e90e5a0b249e255dd809e01f2836c39d20d9576ea988760abb30e7438955d78b6a175aaeac11d24053e363448f8c877f0f041df80d4aba716bc2eb522fa45e1a7aae8c59122f94f7604f93dcab9f022c0478578ab9b022c0448198ab971b043618114a97b1bcc11c94bcab9303b405355c78c421b2aae2c6f30c5953de3e994f6ab43161cad080349ac3017409e4d599ac235646bb55c3806a05d4a6955c18d0219529aacf3d26aa3872adfc3952b2956f633d8654a0eb022c046838a943b41d450e901aab5f023cad755bb8b821eacadcc1c5070d56de38586a0ab131e54315417782ee5622adac11704b556ce15b82bd0ca9541e05e95069f53010c7d455b186020c92ad7c3f9006956b620284988fd70d6c3f58356aafb1b24363957cab571b142bc555f817a557aad4d4d70af1569e1648694ab4b1b848075557a9ea15e2596d557165a35023dcd47d0f72403a0b9c1730ae9568e2c381790a0e170c2ba55a1825605d4a6a559b8d4e566c350559f8de60c24365559d821e1b2aac9c12900690c16181830500690c261849592972b02fc0608694971b2e6c5ca858d1719566e26684f6ab270c2c01a511f8daa447a3b1c6d50ec535662ca8d589a6734ccac95599a5ca0c9c181803494bf297c522858d1455565e27f859f231d56562c28ff6ab2734d42cf8d3cab231bd4365558f8fc2228a084c10702121b2aac6c30b06ad562e0f692b2ab13143c2ba5535874a54d2ac3c4ff0ac542961db90a4ab0b16148a055838742027c174829a973f1b9c27f84870b3e559c5cf855c920f0bf4483558182f215e2abfc0bf017a0f423acc585072a1d62abec409299955ee1fb844eaaf313b427a91b0aaef095c8db8250a6b71b7c9ad55758b0a1b3c7fd55678b3e559aab9c36d1f8555c615d83d0aadf1d0c1ca85851c4955b697687612ada0f243de556da5da1a0c3b085b30d460f24a4d556baa7a0c8aab4c3a507ad559e27f915caab71054aad556597a210445e355638dbe483c38c556190322092a8cc4ff2a3145ce36f859f09fe45cc38c555f81821712aaec395079605c41c3555b88263322aacc3c90d161cba7c8c7390b0a3e4439651238b0a448a59fc665167d555e27e84ff1a7155563318b6caaa7198c5ea55518cc62de2aa7c3a3243d53c628494bca44f179c91345e98bd253c29adc837223613fc2cf853b0e3a050c9ad554d82f20e1aaa5c4fd2a93167c32455478dbe052c9dc920fa41e14eaaa2c4fd0c93222c4448841223619242af4df58db237d48a5554381d21dea6fac1671be955060b39508aa7f161c4b9520586ce1d149024899a4162264451553d8432088401a553b8de608e42f384470c5954e6224862caa6f0f4416482c50c5521be17b86e110dd54d62c8906f242645f2a99d21b09c154c639b868325da1a84847869eaa5f1ff43b751e581d647927b9c6db1ee52e4e332865d172554b617884f30d4554ae41b8888aa331b9ca8c451ba546146aa8cc14b2a311d7637382f70eb954a63dc8314aa3354642af45a78f02212c2d353c1860e4f049d545658b3e159490993b8aa4f33fc2cf8d1caa4b167c67f4d79989e0e946bc551b8e6a4f14a8d85bcaa470bdc0918314aa430c3c9de51b38b2246caa8fd3b922f251f25d8c6df0dc22ec2a60c591298154761619170aa371cd48b884d9278954665cf853aaa2f13442de55158066144294ac58702f24a52a89c37126554aae27f858d2556488aa88c6a70496120aa87c19d033e015409e550d8246219296ec4fb25b9542e06085c2a23f447c37e55098db237d2a83c0d109ed541639d85bd0e65540e0878156aa032e7c8864ba790a2))))) (q (q (q (ReplayFast.packedGroup 6 0xcb4a6281f113be0784998895a865f1cdc39841f1865a277c038806f03e20fd488c888922360cbc4ab920b07460e9c4fd8926874f0cbc4ef80cd0192170c0f883f512ae4464444911b0f6a25b2197c1f107ea0cb41d383f3115a277c37b80cd0192170c19785950c161d8c1ba866920210cbe4c18367065d22b64ef88ad06ce237c197497b874657a246fc5950ec619a4af2934a915b57dc4c1897b0ec619a4af2460ba232222488d86d900e601c4037859524161d8c1d1866906be0bd487a860a87e70cb40f883f5074e1ed41f9460b80e601c403790691f6a182c29887568f6b07c44ef83f50b2a1d8c334832b0dee40441ba43f383e20fd44ef9119111220dc36c86f7019a03242e1814b0a9e1ed41f98a5f29b229123dac4f90a0e297c29d43a793be4464444911b0dee033406485c300de0e9c4b6854f02963f1c52f850707e50e9e1d389df019a03242e1807100461ed497989828f6b4464444911b00e601c4037859524161d8c8629057074619a49e883550c5625ea1d3c9df2232222436c80cd0192170c039807100de018c4ea88df2bee22b44c1895b0ec6468c7e390c520ae078c15a84c3074e14c49e893870f69237e36c88de92db01c42ca896d24152756038806f1c3d26ae2f28f609337008c00c8547027907c60f88a25065a277c9a392d713be07c45128373268d07c64ef81f112a2255c2ca834683e307c419689df00e601c4037899b0dce0bdc0a582fd13560d1c2ca96030a8e283c27d8123264a3cfc79b882d0eae1764307862d150126ae0f880cd0192170c4d589de933707c406680c90b86277c4cd89ababf23d124cdc9df068e4da4afb41f193be008c00c813d03e257e42a3960483e3008c00c813d0a5204dc06680c90b860cb44ef83471512154c22a81f112fe0324038802325e607844d341f18dbe2544039807100de0bdc0a58fb51fc63f6c1f693ad147e13fcab395631072130c8aa81f110fd265e36f916d241525b6b049056925b1b0c36081791f3a0e5475e48918972078c3bd432d865a224446689df134e0d1c37489ab0b2a265a448c32d119a265c19688cd125a22444ef86f70da616544d586f112b60dd446fc2f729724d62466c1e113bd22464ef832d11224d1a462c997074a25b2448c32d119a1c5406486f7019a01bc03685c311220dd42964891919a0cec195832d0da6277c0ea91a30ec60ad406687150192078446288912b46266a466c32d13be2334378832e919b237c19689df065e0cb4466494f822e2692466c6f706ea1b0c011801926b204dc4668729129305e449dc395070d24d60f0892c91bf0cb406489df0dee03342de832f0de20dd4466c06f00da14b67e381611d250cbe0f089aa865b277caff832f065a14b44668a2b148a13fc88c95091112059c41b915f28ce260a466d6070a5a0cb419789df2bfe1bdc1e986d300c6233445986fd23461d8c4498669056a21542e581cd03be12e43c087ef11be0cac1d648df80e601c431586f4919b01cc03887630cd218ac0ea91a30ec60ad437b83d30da61adc37a832b112254fc46f4891a2320754444883709fe542429d8145245520368868613890a194a296d6070afe1adc4b9433b8dee153a196c32f2bfe277c19687250da61bf444988550b96136ca48432d8e760cbc19695ff0da61adc36189df0192008ca2e81670676060429692ef0b0e27dc6fa89f28ad73e84a34452d8dfa222c417884122fe4c94508433ba8ba1bc4197832d13be57fc36986c10c263e742bf856b0dfa222c44987d3105e21542e5833b0a5a25b430a88d88a5b006405d80a52326454409288cd095a128c795433b83aa234a197c32d13be57fc197852d0675185609291768c271cec35b92ee8c0716048ad452d8de2162c36986fd111620bc30186130c2a052c296461592da164c46c46138d86032401181812295180e378873b0736180c309896d0b1a25ba309c73b0da60e6c30186b702962844a0c936313e5180e35b933287eb27543318a1e8677277c19d8a5f0b160cb4aff86d30d823e7446c83f52bee164e17b95d487eb01c40378a4a867757fc4ef9119111620bc2ca8a5f0b160cb435b86c11f3a23dc08e9193141e15fc4b9432f8b16277c360832f14be0cec2ca83f383aa3e7447b433b865e297c2c586c11f3a277c0ea88d8865f0cb4aff832f0de225b417b86ef14421cec38a858b07a61b4c039806f0dfa487c44888890746216c3ee8733067219a411583f3126a0cec3018fe487e706e417e86af067613041f9843f101a1fbc1d7433b8da6184c3198a1e865f1bc4377832d13be57fc369858d0b260cec4bd8a3d05ee446490f88890fba0ce41fa84fb065e28121fac2b1106e0bf429e93870eae0fd4958433b93be1634aff858b065a1b4c19d86fd11121f7441b853d0c2a0bdc19c89358c1e3dca30ac6d30de21bf4445882f12de14b639d86f10d6e1b041c78f9d117e1c4c2bf93db12d10cee4ef858d2bfe1bdc35786b30a5a0cec197854e86771bc436980cd019225bc88c921f11220e8c42d95050cd2184c3198a36865f1cec35b95fa865b277c35b893b21fa1cec197858d12820cb427d95fb12690cb649d832f21fa57fc2c5873b0da61bf444588911112216c3ee833b065a1bc449386ef129e1b4c19c83330d620e8c39986690c2a18cc4a4432d906e1b4c29e86f1124e) (ReplayFast.packedGroup 6 0x3f2419890b4a9df027c14f4be78d9e0e845f354d9879e0552100c20104e551163468626a13b007c84e4317a88a0c5aa6ac37504a152e626c84d104fd52460df95b8a8cf10bc2a1842aa8bb0be418a41e58b920792a1ac6cf2be550ae535908f22e1502e2c8936ea41f13ec36f920b0b2a483a9edc57d0b0a06029cfc04d2b910c6e02d831b026e05fc1c353738bca56f29b4c5870a554a261b19288a6cb19ec13f53638e1e1c340ce4eed83163bb2857d0af0c1241329a9c60921094d4601e83ef09524d9406c534b84fa12a402840d981b201da9a3c1ab01d21e129a1c4c908a14ce63f0883b26530cdc359853c9ddf06140c58eee9ea33d4476b4f499e923b2a8fccecf1d963b1c76b8ed900d2445c0d380e7097646d48fc4f4f830e3d3a7a8c1871ea13d260c38f489ddb0614776531794e6248c1058954924323a4490827d1e951dce02082810ee64e5a979c39b22454bbe75885591d594ba6268930aa5af155c0c052b187fa10aa237c46f1ded4a1e26394c2a4cb1b3c924c74725dd45b600e916ca2131d1c2c19108a457070c0ac517f810a020c77542d383d609dc169516d806210aa8afc15d1da1455e4028778963f2c7c0f08ad4a2ab013c09e50fd82b2055c05e801d00f943d626783ff08a5421623b84411d7b004471bc015113d2dd62ca8b7183c207545664a37946e32ac0ea8ad8946f07840e98b20921f198433a490b898a12e42e54909898a19e23b5c06700d20ce2305c39905c60a5a281c57d0b5e15d220fc1c102b10516091935080a3182c5bb805116ba18e45b840518c162ddc5b586d916ea2cd4486890908aa28dc0288b512232222c444882f106e140c3b58b6f0e8613bc0e98a9325d2162c2a18b6909f6048c29d85390a32480c0a283ed009217ec20f82f922ad1dae02890848be3038c3b580768a07182c5bb8b6b16ea2cd436c93f1022e048c08e8b691526161c29585430a0e2dbca6a954116d901465b882ef0c162ddc485890f0c662dcc2818b4506ce08e4379953b04ae09440288309076a0d5a281c60b16ee18cc5ba8b351c6e083c10485f116d6052c5ba8b3505ee182c5bb86d9121a242488c921f11121f7419c82b124de1ebc7b985010a061d3271bcb75166a182ca4f8b76946f182c5bb8ebd16ea2cd43058b77146e2d145b885f9293d28de51b8423084a242c48786f304720c2471b8b6d21fa2de497686830ec254b431581c5079a43d287ecb6b0c162ddc9ad8889223138de2118425121e242c18486f30d9e2dac3058b770a0e15fc36585431c6d28de2058a3716d143d622480d4946f2dac3058b771216243caed8a3716f1422625984e29e8b017c112460b96d63d145ba8b3521122da427d836b168a048c0a582f70dce43d418a8b790fa21ba439a87dd106e0cdc305853aa11342242a28b6ea1eb0bdc1b98b51029654a480750899e8a0dcc842c1e116a13d1639e87050dd62dcc7a28b690a8e42127a2c73d0e0a1bac5b98f4516de1524842cb5d0c6a2dc27a2c73d0e0a2dac5ba8b350dda2d1499594e116f12dd65ba8b770e7a2dd45bb8b7106e24cac5bc8f45168a1c143758b7316d618d45ae85490a8e2dbc5b48595029613ecab195470cd240445a84b759d7a2dc431c8b5d2ae62d445b88b7503c22dbc834c4ef28152dd633d865d16e93f8e1c883269fb719eca344f459fb62ddc3768f449fb73f6c75ecebd16e53f6e1b182ff0da2242c48786f304720d6c5b8863916ba54ec3cb953d021e1b2c2f294689e8b0d948c44ebd8c662dc2749c133211138de2f285e716de1b1471b8ebd25da15cc5bc943525ea126c2ca84c71d253af65b8863916ba1afc0df8ebd1216243c34185b72a5a556406a4ebd8b162dc431c8b5d16f2170c342844909963a4e351862b059a0bbc5a8823914322d1271bc6c50aea15e420394f49c3f134424c43978bca18a21b0c39706c137d624b8572950319a49e94a5f86da08743cb43e985de0e3c1b9874107d10d861b0928894970e64175874507c928f602f95ae946f4dcc8c24a1f80de534c08580348f731b843dc49f78c22181c86349d5854a4e7a4d3c6e122da45f24cdc26f04ca51a24b6c0eb09c5256e0c7818092830194924493589461f02493c0f500da071493248df89760fc421f40af88de02ba456c0fd034e05aa3f6c1b721091ed633e86a087eb19f432a43f38afe4c5a1d3c73b03e30e6c0e6c6cf17cd03361fa83a703e203341a3858b039a0cb44ef94c5126907360a58735065a0d1c2c587310746277c2c686e705fa0bdc19b87df0fa620bc99281cd298a4d0a0e6c99b0a8e27dc8bb89a5117103362a783a703e21c541f981cd019a1b3c3da40cd93be0334064857f0a4e16f44a0858d1e891ed639d92ee8c170e8ca7741cd83e21c541d3854f07e61cec36795fd074e0bdc0f887150a9e0fcc39d814b0aa61b9c19689df019a032488c921f111622241d187d30fba20dc39883390b1616f4158915f0a7e15fc280918b08f60bf4037806d039a077c90181631c82391425a860928550fce0a5832b05fa277c038806f00da0dd49ac89351c6e3eb429482f703c207340ef8fbf134e00f490f82b1075e4a1c3f643a793be0e9c9a9933103e10e9e1d3858b068e032406685bd03e2277c39d83f3124e25fc88c888b105e4c940ea8969117e1b3c2bf915a87e70d9c99443a783e2)) (q (ReplayFast.packedGroup 6 0x1224739816d1cf6181491a8a7a8913030c014860912fa12240ad808f011a496c53d814b21ba38ca244c6091445037606e860914ce182492d835d8cba29ea06ec0c5005608ec061802901ba056c71840dd818a00ac11d808f1ce612ec0448e0b0116392c0468e670e2a01ac06380c300fe03fc0d7835d1cee1cac73682ad091216f42ab816f23861e0406e80df1cd21a6c73a44898b9e39d406f8187237d0d760458e4b035e023c73983f1097600b400d85350ab216ac42491db087e115422c842b1cdd0d26047808d0cb105b673386471cf5024e06280c3011a022c4ec809302da1b0c3798e2e82db206c244816d0126276448080c50186023404583490d8e38bca4a85e5011e290c5438a290a6a3ae424389ec8693206c244816d0126276448080c3003600ac316835d069254dc91f8e85274e4c5c1128a290a6a398a1aec08d0c5a024c4ec80c50186022c1ae481b8126276406280c3011e0234045881f103615ea40fc9d9012646ac06280c3011e0234045857d0af2206e36086c50d9218b41aec2391c5d05b64ec86011202031c061808f011200b400d816d06ba381471f84890aae4ae42e1881b1c76582c216481b87e212ec22c84a924ae1102244c9d91d610d7604989d9018e030c04780290116056c2e185c5069e15f4ad595c482db024c047808d011605b47268e811c663a0c2ac848882db0d740b64489818600a40ad808f01161bcc1a1834f2b8a1b142bd918914850d76061802902a905b63008901011e0224016801b011638b47028e431c7e156426081b307e205b415782a31c8e38d41ae8489103620748ed91c308824c2422a84591c2e48ec71d435d811e38fc0448e05094e1a6c720416d811e38fc1f8808b1c5a13042ac80891c0a01fc1ae848f091212a40b6960d1c750d760d984c100d6208406d878482db023c71f80891c0a00b400d84a91c7610ac2a3842e81272764300890100d6023c044807f005a006c046808b13022a2c7c38e0f142a0d7443d8e2d1c0a38cc7218e3f0ab20ab426083f11c0e39040498489095238ec23d842a81270ab42ac881f103a208491991c30f0a4c0c0b6809300260972703c06b01be477250aceb1018e030c2e1808f011a022c2be948f0af121ee545933d1f0e383c300808900520234045887b1c2a396c74182ad142a20248f08791216243cc7318183031244c47144a15811e3ae41f884bb005a006c220845508b210ac754487b836a1804047802d00360234260853510f63a041568e07088a110c1f684551d4a10b495c85451429381e047808d1d02022470984c100d601fc40491db23c2477c85880dd1cc20924743487b8c020224045887b10121e447288e4f1c0e03fc9814e51811a022c72680ff1cbd393e300887b23b613040da806b00fe022c1568e8f23be037406f8e4f1cb2090c34d862a9c1f1804047808b1d3639447078e391d1e3a7a7c3c0c30052056a707c08f1d360224707802d003646ac2a48545085a173c7c351ab818e030c2e14f879d3a399425389ae9d1f03fc7084a8b8dd60dac7c34981811a022c5ee89811d1e2a2c1ba504b85ce0a62545c08b273926064ec8a8b130240663798f869303260480c8e8f135140661d28e8887c30e641f04f87847218b436383569d5b023404592809d1f02340458e7d871e0e224ecc91713b24cac543808f011a39f474786830c8e3a5a742c08d01160e4480c4e5f811a022c7268e331d06384643d8a0da4ba4c0a4ecc91713b21a0c31549d98112023411f8243053251a24b3c65d150d245e37785e528892406047808d01163ab473f8e5512ce24045398e8d1c221c4482594d1150e191c48b8eb50e564bbc52192b913b22832708ce5f0dde1a0c7084e5f9cbe3a14ae78eb1818e030c2e24e85818a030c046808b0d821b143648e110c5a3ac43958e849d63022c046838c9d0b0d047174e5f8116395404796069c23023473f808f1d5a3ad431386470bca2a1a4ecc9ed2c1a582248bc08f1d5a29cc758960b13da58344e684111d45240637591890dd60dc448086010116023473f801b005639c43168ea70d8e1ebc8f089171cbe1fa41124917811a39fc0448f871c212406061802906d6056c71e808d1cfe0224121823f1d0a0a6472f82771202052c48b4967818600a4b0196132c0a259c1b8836b02b638f4014801b02ba46ac7114967811e02247088ead1d4612a4061802906d6056c4b389d9029638f2b09ca730c6a2734b058eb12c23496cb07ca870cba29cab06c02d003627b421784872572290ab05c02d003613bca3384829d632a2c53980c7018600b400d8a5d1d62170495c89ed085e2834b04c4151d453ac675885951451581e2bb92ef148558169959189018e0314015928f0dda1a5411d8eb50c0e39c2b01ca7f018600a4a4a897d02b638f40a58a22abff1c2ca2655fd87260a2415d838b037a0352afdc26b07261ad414e80ef014957e61ce821d052d57de14491faabe71b343678550a2d71c1c35346b189e245ac35885feabcb494c31441ef83d207bc18951eb8db647aca3e55db8cc632eaae0c6b92b8157260138572aacb1b3c368956517c5353e32e8d4e960b198c6644ab5960a048c55a55bd8cc630d2adcc68b0d41568e1d289a6aa831af43879074aa77198c6b4552989e61a9aa82c6f306bd51e633e873528f250ac35050b5a0b2) (q (ReplayFast.packedGroup 6 0x23d422f8e95103e1cf434f86a70cf61dc444b88c7116e23d422f81a901d212d41788243225a39e40df8e5d0562020c4408437113523d640f873d118e22dc76088f5225a070c99f48f58e7a52aa474d55f11d2170a463c73d0d3e19ec3b88897118e399447790ef08b63b02477c45f08ae3aaa463c73d0d4e1a7c33d8771112e093c46390d308ae42fa463c45908ba42ea44bc897103e1cf434f867f244a1a9c4638eb3268a22dc477949a916f006c01688b7085923be44b88c71d66070c9b348c7912e1cf4353824f218d225e39e86a7112e03cc03e824f00a642dc23190c2912f001c1a388c71d5e118c75188970b7623b62a28426912f1cf41a3869f244a19fc33d88e9112e39c445e85290b86388c0e18a5891d31cf4353881f0b6223a244bc73d068e1a9c34f867f103e234444b81bf11d30bc489648978c823954474864f1cfe07b421385290b86388c0e280fd030a225c74c48e98af214842a648d18a4a109a463c469268a109c29481631f0922f6a4694e90475207e17e89ad0cc626f21a3c73d24b619f4a3c8a6b0d3e162c2e783468c8b04cc1cf8587299512ae00d802b044a05b447a40078956207c0038e85117a074c480892e89570224046923911d9001e491801b00520c444638183026e23a406380b9011200b4045811d0c8a171c2a1844b00fa024c00384ab08c23862255c905090e26ba003c9230c8a150c003808d095618e44689373139112ae00d80b9124600a418888c7030604dc08e86450a8601f4061815526aa031c016844b003600a41888183026e23a47a580070dee023c044808d011623b491f837506560b9c14c823f13ca12ac8fc4645918e006c0148311030604dc32281d5000e023452b9373149e18cc5294645823a1912474c08f0112022c93e891b03163bca463c311118e207e40f88ec918f023447488c726e61974477492386220224045801b005204f40cc8939000e023c0468923246a4dcc49f86d528124fc42fc8a02927f001c541863314f1248e04583110112006c014813d033224e4003940928de281a322c91b0c8a3d2a48dc08f0112022c93e8f52920b4ae451a85431371240691f88ec91f7022404690c082db006c015816c91eb0e8494d48eda57e4b2402848d1800e18e431989c4918f001c476863311d1001e00388d111ea3a1446348d1800e24040ea8a5c82db0b9c1124007800e031c0168453018e00b4003816d0895122623484671ef505b69d3816d000e240423a88fb120a078448d416d9d0a001c06380890052006c015808b04ea11d42a383dd027a066449c8225091205b44c881d311a1240600380c7005a24042a4844a920327b4046892326e62402495c2e70d41248e003802d003600ac014931309de27b447d92c89203197c54348fb85ce57fc94d48e385de491a003ce85000d235e047808d261d00de36186c70c4d001e46b881b006e001c517892291af00dc0038955018600a400d815b118e23d409b811d0112022c0b08f32800f001c463c395253d230e2309344800f058c00d8029026e022404580070126030c04480290116230c0aa893f1e7a3ccc1b5814b1255230e4be846101860224014808b03a626242a381551332265479e8f330a6a4c9c1b5895c800f006c0148137117a25f4463800712025232003c0c300520234045815b1186259c17b83150fa21f643ee8833000e0e8c1d2838d071223ec3648711283e573c45b88e32576235a003c075011e2604070816106663d0479f9385055612ec00349818dca058419b497d818600a41b4837302b63cf24b3c08d02c23ce2490c5d50d4d2406385887a916f031c06192b90a8a16f243dc30720e9207e1d0929e9037023404583070fd1024e7788f50806f031405c801b0056024c01b881f00fa21ec11d88b70112006c046802b1d0a206c11288dd87260a6a40dce8512aa1154014801b29aa0e3c94f88f5026e047440d48b7903e21ec53f80c5005608ec12582e7049e3a1498b90270c12405a43dc81f14e602349b9896690931b0c9d0481f8e7a031c06280b9003601f440f83712a261c1436186eb251e120434a8fdf0d46092c191481f803602e403e873d018e207c99587050dd64a3c240922e903f006c05c807d0052207cae6854722a9207e046824f0112093414c8247003602e403e8455103e151c49c481f803600a409b80c302b6206c46188e9117a22dc46e820b02963cd240dc08901163d2c7a48f510c123a9c31f88670f6d1226044808b0332023c7aa8f790bf6248476c416d811246540b644399d9217ec76a416d811202340b6435d8b8615f42bc416d9eae3d8c76d934b1ef500dea4a809314e6023c046960f0c824dcc32c8a7f0d8e18d44e6816d06ba10e40478089011a022c92384ef13da092c12282e7049e00dc98b8ef5094e40aa21cc9a903c229721aec2ef0e8a10e20b6c36320da05b206ec08d01160f1c5ee409381ba024cb088735291905b6332892281bb024c06280c3011a022c5ee8e85210e0c1c86790750fd21c2c00d802b044a024c044808b291a23d498b8e49030e3822049c093120203740b6860914ce12241ae808f011a195a244c0c5018e030c046808b091105b606280c701860234045816d09131a541a486c71c5e0e320b6c0c5005608ec0478e73011a05b473d86050cae29ea06ec0c5005608ec047808d01ba) (ReplayFast.packedGroup 6 0x3619f8edb01d212d460f8ecb00d206940068ed3037a3b1c04184390f6e477c8ed8a3508851ede60f8ecb054a3b3c31dc1610c7510e660f8a291d95003619f8edb096a03a460f8ecb056228a4006433f88723b3c19f863b940e380a21cc33f1c06120419f8e0301ce307c76582a51dbe01a40d280bd0f9e3b2431d81e908fa01f421c8021137e1edc3e487c523e6215c9378e090c02449c76b47b781ce307c76582a5110a0b6476981d3037a0664571463b867e380c23e8edf0872307c7658ec903d20b34128833f1c06039c1528edf017a3b5402484591dae01f401091270c0249bc3d787b723e61ea443387c9042a18ec44282d906221bdc76983d3078a0dd2558d3491d910cfe76f80e119ba307c76581a5067e3b5c3048461210a2a561588ab0867f307c7658cdd034a36fc66d8ed9010e11d45808ee1152a3b4c7098ec5297600c419f8ed09c270ac4198889b0c02471a40bc2b3102d33767078edd0982337476b4e0f83862a32704c0b5183e3b2c30484c104623b740e181c51d8a0cc47694cdd897a3372703d0f51db1307e60f81a502c22c040708ec51dc23b440e081bb038608fc1218ed31d8e3b7476f8ec91d9e0a9c041803b1c0e382476d8e0f1dae118426089409c1f188c705c475268538260328469096e14ca703c1611d8a3b4411f8ec90076090c76781c11da6070c76e80e10b8e172476d88850f921da403b84552a0d333615482d896870f7476b434186823b4a580ce051dbe2c0476582b3034a038466688169603019403a81a517722c0454a8ec51da606ec763808301c2215c76887c51685381626184b9097e3b5c76d8cdd9db2336e23a8794999b1154230846708d23b5c76a8ef71db5309629a8442983f05447014bb982a22ed60b08e0297573b3c5bbc2431da12d0e1218b37a46e3b3a580ce03056a2ac67698a9583822a360b08ec481cb03944a0480f89ae114a31ec1c102b508ce76a83ed0c79071e12281c71d9d05461238ed08027203c31f400d836a019c198800d23be47248f9801304650036006800f02a12a2e04281ed26451e26119878926012a1e086959c95073b6487a8ed694ff12dc9224a7b88ea3b6a53cc1c50e56193c539c35d0b89299e3e78ec894bb01b407980d494af06ac153885694a7021415691de949f0a941558ecf24b23b32521c4cd0e56173c2e147bb87fe1eea51ac45d1dbd28be2208a298c123b7a493c4c1124e3b72511c2a71da528567678a07849e3b42501c0eb09cd1f0e304926e838f071c76f4345868a3b4231ec6051daa10e422c908d101e18f2157c2af04be1f0c33a434186823b42339c0690f0a227c4108015091d0a1e1be871506ee0a1c320868f0ce63b824fdc08522c1255600a837a924f12ec25a8ed91db6023c493490f8c0e079c04280831d9a21c61c08ec690c7190433a41e7854a01a444f921123a2079c0f6884d04ea3b3433a8377070219041be93bc902f181c16a89548f9f093476842d58006003c8dc41c7855203ac0e382d50c0a12d43e78871121d1f3e15480eb038e0b54302845d10c6199431e41c78c0a117415480eb096a1f243e287cf23b6205c415908d0886071c33b84e707d60fc42ca86411db253d476e49e589864bd477049d9834a05624e6c3a1013e068a4e4c73701aa3e349369298938b1bc439b83c707221cbc33e93c09373198c5ef49af8cca55424d4c9a9130126b617395f89353199497849999dda3d324cac1f304b1264688a8c6692370e4c48d49898cc62dda4c0c981152a048c5464981823a047c59b41738b0205ca4bed37d1d15259e1f6908c827f015409f495d894642224aac2b30efd24fe0b6829c925f524401349238dd60e5e33d839692371fa40de8384920b2c040918ab0920309ac14d48f58246047c55b48e9976a2d241058c56917b1b1c3268e2e916f081c35a455d89fa3f3c2ae489796ae1994652453781ea5772093c127068e173c29b481fab661a0435045378996541c2e14127824e1cf434f867b0cfe19a435392250b16207c29b85450b9a407445b8897118e523445e48c799b2198c65e48bd8b161c64451883b114222f44d98c1f2ace33342d8949a917b20bc27d956302963084992866517560e745a148b78e7a1a7c33d834719ae33ac66e86e3292a309427d814b256e14ec5748839073e20bc9928bce8a6f049c39e83470b7615342bf85372869225e36f8cda8a6f225c29b81d503c22b8c1cd8c768a6f225c440942103c214da44bccc10cc63382440c6650ea7198c5ae453798e2198c63b41278e7a1a9c463812701e607be029807c824f1cf434f867b0ee2225c46388f51102118422e81270a5241c2093c73d0d3e19ec3b88897068e23a445b81c511ea2204230845d1d3a489446381bf1cb222f473a86090662240421a85370a6203fc041840b00d619a42c5949518d230f4158871911424e743e9882f177207bc28c81270ea608ca480cc490dda27ea45bc73d0d3e1a9c46388b70cfe489440f949a91eb23a439e869f0cf61dc444b88f508c2117472048f591d21cf434f867b0ee2225c47a845f1c8923a639e869f118e22dc33f9225103e0d1c0e188e901a9220640f873d0d3e1a9c33d8771112e231c45b88f508be220475082f120ed220639e869f0cf61dc444b88f508be1a9c44083311cf2090c74a48818e7a1a7c33d8771112e)))) (q (q (ReplayFast.packedGroup 6 0x1b2c1ae884a84bb00a4011800d01aa13a48e180b103b2042c76381b1038e3b2c07d80310c3a207412e8ed9101244bc89a425d806202c440e880f1dae07640858ec7010602d40d881c71d9601a4086810f0052008c00680d50c3a1e14410921124660e8c01783f1091e0d1476681ed04ba1984959448f80d200346df8641091e155c42586cb0c9a1f2a425c7250b89207605881d902163b1c0e38ecb006200a4011800d01aa187427491c301f63b741a78ec70936202603486410c9e1f2eac58ecc8c3b187476e84c1101e3b5a30ec00d101e3b5c25a8edb0c3a12ec76c461d89ea53d433e85c289d302c40ec810b1d8e06c40e38ecb00d2020c087810d016a36fc3c084e9096a12cc76b8ed9101643d2274c031021a043c058810b1d8e06c404180b5038e3b2c03481d90f0200a4011800d09d23b743e58edb24ce2cda274cdbf096e130476b880b14f64c420ecc0230052003406b80e901aa133476d40b182163b1c0d883a3038e3b2c08680b501f6008c014802f001a3b8427480d701d2035476d84c90996131c76b8edd1db2184438b8559016221cc40e8909110619041a28ecc816303a476d84cb1dba131c76c85590162470c425816b03b216a2274cee109d2187233cce37088918760858ec7010602d40d881c71d9601a43129211109a19e476e861d0ea3181c76f461d8e2e02d448486410c3919e6312803124863b5c91581c71d9618440858ec7010602d40d893908c4b130c25f8a8289d33b840e38ecb00d2042c01880230052003430086250dde187433c84b1098a12e42618edd1db63b5c2e184e9220119e632086011dc23b1c0d88083016a48443c0884d238619e438b8edd297206c407d800d225e171230ec10b1d8e06c41d181c71d9601a408680b5005e1872312c6011dc2042c76381b10746071c7658069021e043405a802f1b7e1b2c2f2861d868a3b340f6861d04c6191c76c89fb006212c424d461d810602d407d87bf23c2470c914816f098612fc2ab8ed722923b621a2d31b04e5071e1a281c6891b181476f41c7821e04340178dbf0476071c76b83418c3a189436541c79b7e043c086802f0476281c770860102163b1c05a81c702a2380c1a084c301f603a476d84c709963b6476e8edf07e211845068440868305441a08e02838f36fc087810d005e08ec5038ee1004600a400680d5091a380c0e380f51db512360148023001a035406b810f021a00bc11d810b1d8e02d41a0cdbf140e3b84261860101063b7c23089d90ea102d615080b510123b84017848d068219ec11d49bf9db603d45da4341891a2ddc76782a706812026404848c91bf008c01480f524d102d624680b51dc220261548baa88633b741a7d3031db102d624682a101f600bc4df84cd09ae13642698edb1dae3b7476c80b504760cac51a834f1d8a14d43f6913f11bd0d3e017848d054202d411d8dbf0216043c1a9834f1da6574c21840b5937e135c76b84d31db20fc426c8edd099a3b6c24680b501f600c400e8023005236fc3008edf08ba11044048791299a4c0c50381131d8d26fe01482a10046003406a848d006200740178dbf299a26fc503823b0d2a0bc41e38a231d9d281e30d95c6937f00c40148023003a533424682a101f600bc006810f0a1e044c76284a11d8e3b644df86010c463b5c0fd8e1123ae3b720fdd31b03f60e324dfc23b0d2a0f1c98f8bdc891b0a840118029005e003476582a505563b3c76689bf091a0bb4139448d9d960aac76682b11da60e044df82b31dc2003424689359dba1e663958a790a1e1712246cecb05563b341598ee10c9e3b6432082b11da60e0476389bf004624d476d80b501f6156498187991042123c24683f1168646524dfcecb05663b842698ed909ae3b5c1f884d91dba008c49a8edb05563b341588ed3016a03ec1c08ec726061e4c8ed8a35145d24d61598ee1001a133452748878e5a1afc32948018c96126a3ffc1ad14fd1e2652e8bb4889b0acc29a86110f1110c61568ecc87d70a9407384d7035201a423c84390c021134218877107d60fdc76c8edd1daa47bc8ca87ff0f823b7a21cc2a501ce07a493787af236a200421c8edd096e4bfc04387c58f2a3b6221cc4d70f2a4ebc2258ed91daa0fac49a8ede867f0af4900400d8f8a003419f8edb08d23b7a006c33f1db610e425b8edd001a383c701400d867e3b6c21c84b31db2003476b886788f21e5221cc4390f8b380c0068ed701a202f423c8443089510e621c80831d8e06ec5464439867e3b6c0748439183e3b2c0d28a950efd1ede4158886887318040068ed70872380c23c800d1dae034405e844d0887008403e44398c02003476b81a501a21edc221844d08620fdc76c8ed5010e10e23dbcc1f152a3b2a221c601001a3b5c0d284711daa00f44a080871c0d10e601e8940801b0cfc76d800d1d8a03a40dd8ec70106069460f8ecb00d2070476982b103863b7421c8e0308be29fa21ccc1f1d9601a419f8edb001a3b1407484b503763b1c04181a503823b4c15891df23e6110c21c832b21f9110e19f8edb001a3b140dd8ec70106069460f8ecb00d203a40e08ed30562070c76e845514fd003619f8edb096a307c7658069034a03a400685351dba07140df8ed31d8e0ac4198808323be476c8f981611c0610e422a847f1dbe494476a4439983e3b2c05e91b71561) (ReplayFast.packedGroup 6 0x3ec0118029001a005406b80e901aa3b6c26584c71dba384476c401582163b5c261827b1d9618440578ec5035e020c03380b524221e148da881105260dec00a814b08890a4e0858ed7098602bc76281af016a020c13d8ecb0c22226a143c10b1dae02bc76280fb004600a400680d701d2035476d84cb098e3b741498ed884f702bc5dc8ec483a31cacaaf41c7815e3b14041806704f506ce25884b5137e0352085c0af1d8a019c1a18dbf038e06cc76581d11d8e06bc05a8083050e484442692290f22188c770860101f600c400e802300520034a6683410a1e05bc33b8675021619048a487150b8a10c2143c1c703663b2c11b80230052003406b80e901aa132476d41d18222044c1a041b3836602bc7628147006200a40578ec503660cc476980b5038e18041a183451c060d74195800d1da2074476783db10f23b6c07483d100ce27ec76683811d8e020c44f877f242207a422a884d1d920a1c22541e785aa1dfa0e8c1c703ce135c05a80e7068618041a28e0313f63b340578ec503660cc4769803107023b1c225808303a1079e05a80e70686071c30089fb1d9a02bc76281b306623b4c77081e7010621c21aec2bb05823b3c76680e713f50d160d980af1d8a0d140a8800d038e0d0c0578ec503520d7446f8edb01d218046df8ed1049e09347678ec91dbe4db448780831dc23b1c30f861922dd0d7630082bb046e0b047678ecb1d9a039c54543459da60cc40a8c1511d950d0e1a18e03038e18040578ec5003a11e48af807d049e091c12680f51c0a3b3c7658ec91db610e47704343815e2a3216cc0af1d8a008c014800d211e03dc769925306623b2a0e3c031038e114a148c3811d99097605a877d1d9a02144a041c783660cac0578ec5006200bc06984b109aa132426b823b1dba3b6c7708ecb036e03a4227845508f2071c70141b3815e3b1403380b5006206cc25884d5099e132476e8ed91db606dc04380e90f0a20ac12e844f08aa11c44ae8ed484bb06cc26a8edd015e3b1425881b709923b6c07480fb016a133c76c80872392019c3c2882b2422213426b8ee101820074300844900fa380c76f846909ce165433b41b38062112c0578ec508f22ed2085c4d5099e3b742ac8ed881631e4c8f981ed066208b2057c0b1015e3b8416182c902164982057c0b1015e3b3c08582bb056e4982057c1b31dae02bc76580b101a600c411b8452836702bc765825d1c0601940858ec701620b1476980e70366020c05a84c324221f341ea80e71999097605880af1d960b1415f8ecd1da60f5407382d304823b22057c0e70366042c7638083015e3b74262825d1c061d44073936d14cd071e40b8ede815f02d400681c70972130c25f86251db63b5c76c8601015e1eec76a8e031dbe0a443b291c105b208c20e3c06901ce06cc0858ec7010602d490887cd038e2214769425d8366042c7638083016a02c40698031001a097476b861111360b66195815884bb114c225860103a311543bf41c781ce243c76f41b38216069c76340b181623b5c12e8ee10052008c00681d101aa00c40d984b91db613cc88041b382163b1c0d381c71d9609747708751038e3b2c034810b1d8e020c05a8029004600340e880d501ae48444268781238606cc76c825d1dc203ec018816f0aae218c25040b184ba3b840148023001a074406a80d701623b4c0e38ecb02163b1c05a861109860d0a0d9c25d1dc200a4011800d03a2035406b80b11da6071c765810b1d8e02d425f81b31dae18441a141b383661c5412e8ee10052008c00681d101aa035c0e38ecb00d2042c76380b50062114c30081a70f0506ce12e8ee1097e12140148023001a074406a80d7038e3b2c0858ec7021e02d407d81b314e63b7212ec00d01623b4c0e38ecb0216043c08680b51b7e0d141ae864104ba1b2c32688bd1dfa3b3212ec34503a236fc006810b021a043c0588ed306ba110476c80290046035406b8ec7016a03ec1a8825d07a20f4c8b18ecf05b21f1c3c8930312691106325864f04ba1b2a1aec34503a202c4769810f021a00c46df95a70c02202c76b835d09363b621aec029004600340e880d501ae02c476981c71d96042c76380b509760d0e0d3808311360cac20f41b380d2020c0d98342868b00a4011800d03a2035406b80b11da6071c765806902163b1c041810f021a02d407d80311b7e1c9c39586cb1dba06cc4008ed9097a0d0e3c091c32605097639383511c5d074612e81c70216043c07481d91db6132c263857b1d8e03a476d84c71db2132c76e855909923b840cc862b1d9603a476d84c91dae18440e88b1684bb02c4769825d1da20d0c4ec425d8962071c765806902163b1c04180b5003a1e0490891df238646d48ed825d1dc20d7426784c71dae3b6c308895509620304220887706890d760858ec7010602d425881c71d9601a43c091c304ba3b848ef91db018203ec00e8ed926063b7426a84cb1dae3b6c30883f1249611041a2ce0308aa01f212ec0fb068902c60858ec701f602c427491c304ba0d1626c84d30861097627491c3016207640858ec703620e8c0e38ecb0106043c08680b5005e00346df825d0c02202c76b848f1d9a0d141ae86410c9e3b7476c84c10ab219ca247c1b1016a03ec01881ed13f63a9c0b784bb0f5e155c76c91e104c71284320826286bb0d14326864f0d1a)) (q (ReplayFast.packedGroup 6 0x5244a6b428784d6196213dc13527de02c2131c223026a0c9a0e6c3950399097609d9354846704144ad40b581ce02d2118c39b07c90766027926a838f071c83c827d2049071e1408279203d06be0de819882a303a492040b186023f8a008c3f708950036008800d02aa3b140588bb48227191c157410b88c6257205ac2a923bd02c650a87cf1dbe042c770800700da02c476d80f5001a02d426480d51d92054476f82a101ce181c0f4926f10ea47cc13b87c91d9a22141608ed282173b7c003806d01623b6c07a800d016a132406a80e705860b247668ed307aa1f3c1698ec8816b02c476d80f51dbe001c036800d1dae02d40858ee1099a035416382c305923b2c7668ed31d4e47cc3e4874b14cd042e76b80b11db63b7c3e7847d046502d607a8edf000e01b400686090c0a3b2c77082c7240102c60a88011001a02c40aa8ec481630a940738edf035202c476b84b508ba4d4a058c1a9054a01a476f80e7016211e405a92110f9a22147698ed1121e093477083eb1d9102d625987c48163021c4338ed8815f12d422b924e802b03dc19f40119b7e00c40858ed7002a3b1c0888113002212c426184c1097612d47708edd1db23b6c2b884a10c961b2c39285cf0f55004613d8ecb00223b740858ed7001a02bc07480e701623b6c76780d30b9e0b6415e82b70b7a3b84766861125f24dfc0e340af815e3b140d4827b1d9606bc769810b1dae28a413d8ecb002a3b1c05a89fb052106be0858ed7015e3b1413d8ecb0662076477081af145202d413d889b1d9507660ec827b1d96042c76b80b50c22226c0858ed704f63b2c308866900223b7400a8ec70062008c014800d010a021c4f38ecd1db213442b884a101aa557c328863083b309ec76580111dba0054763810b1dae00c400680d303b202140438ecd1db20b0c2b884a11dc2171432886110c62279a0ecc27b1d9602bc7628067016a477c8f981d91dc20b0c88b8ecc83b3042c76b80b50c2208c20e3c0151d8e042c76b85570ae2220c76c41b389a215c424c40b1804600a400680d701d203542658eda802302c4765801101ce2eaa008c0151d8e00440e3832b005e02c476582c504760e0476680850c0202bc76281b702163b5c03380b50f0a204461281b322bd071e0588ecb00220b140578ec5036e042c76b8535002a3b1c05a80fb038e47240428290838f042c76b81d904b900460588ecb02163b5c0118029001a071c00880d701d2039c76d8ecf067e0ae412ecee1091a0a1a008ced304ba042c76b80fb015e3b140e387ed0f1620443c380b11d9606dc29a80151d8e044403380b5005e472452980111d9a111415f8601035e08ec77083590de21c5c516425d838e042c76b80fb015e3b143f6878b102202c476581b70a6a02d412181b31d9e10fc07380112391071e0588ecb015e3b140db810b1dae14d405a832b16ee3b3c76880e7048e08fc0d98e031d9200ec03b876d04ba2504408860126f106ce1238edf08c2380a0d7c0151d8e00c40d740b181623b3c057863b1d8902c607380af1d8a06dc0858ed70a6a02d451480b0835f02140438ecd1db2134c327817f094102c623b8ebd088900560858ed7015e3b1403380b5010606bc13d8ecb05263b3c0e380e70c02005476e853509821e144088678802b0a4c0e3827b015e059cae5810b1dae005425d8ed913ca18b200ac0151dc206cc769872b00520a4c76780b100460034073826301aa02bc76281af0106019c05a80fb24521e440b785572abd06ce1498ecf04f63b2c0578ec5066206ca149c0151dc202bc7628029001a0af40ec878904c7005477080af1d8a06bc041810b1dae019c05a84b109a6136426687851db23b7476d881104c5071e00a8ee1015e3b140d7808302163b5c03380b51d9e039c16a87851022071c26984d9099a3b6476e8edb04c70fc429a8a35087d071e76780e7015e3b140d780b50106019c16a8785109e48a48f0827b1d96071c76883311da60cac05880151dc2059c018801d004600a400683411dba0d0c766829304f63b2c0f6810b1dae02bc7628535035e02d401887150b56155c2ac82631db10d0e0858ed7015e3b140068167002a3b8476780b1038e0cac13d8ecb06623b4c76883411dba14d4014802301aa039c0d780b50106019c16a8785109e48a43c880fb00620d0c38a85ab0aae156476c864f09410d0e5ca864f069d0d06014802301aa00c400e930d24320f64a66879907150b560578ec504f63b2c0e383311da60cac76780b1002a3b840b3810b1dae00c400e80230052003425884c10976035476e8ed90e564c343278293a99a38ba0e3cecf0162042c76b80af1d8a06cc76981c7124e2ed20e3cecf03663b4c07380151dc202bc76281af0106042c76b80b501f600348e485351dba13643958a430b86174435341b38162039c0e3810b1dae02bc7628023005200340d940b181ce0054770827b1d9602bc76281af02163b5c05a80fb0062003406982c905863b4c76683310162071c0b784c1097612d42ab8edd1db23b6c25086910b9e47fa00ac27b1d9602bc76281af02163b5c05a86110986005416a8ecf01ce0a4c198835d1da50b5600a80d302163b5c13d8ecb015e3b140d780fb001a0adc15d8ecd1da607b4198844d10fa0a4c76e87af01d21e4476d83b102dd00560858ed704f63b2c30880af1d8a) (q (ReplayFast.packedGroup 6 0x171439c872e897312e427348b7850e134c7b042ab859a22da12fc4f50d4907b60f682ab04bd31d60d381a91f3131362f682690ca930961c9890087b70f6c1c6411582fe143c08a410b81d6042a60fc08d2761300e04190948f8707a43e140e3854a038c8a385f097df300c2cf8bee97d7528c6c64be5a22a4474a094bdda1b227dc82c4bb9a99a40a232dc0c7092a15dc2bc90770d8a196a118c73b077608c23dac7370f692ed636485090a1654f41a24bab8d861b1c314498993122e866918667174126263328988972b19943318050971f1b742c8871c9713198c6884b7fa5464aea5bbcc150cc630323d3c66317891d7e5578663154d1d2631c875f27e5084e3a487a704252d8626984989687509c2af4b3781120a6247ac8f5160e04745f54b1798ea18e464e4b018cba50da574c217043e00d2565c45500ed2ad6574863916512ac655a811f023a2fa254ac115244d2a3688d91d4951719746974a8395f651ac67d4a7f97fa2abc0ed8bbe94f732cc32e8cb894f34f846544a7385620ab4822463d821a18f2533c4ff0b3e14e2529d4171b05293e36d86d51899290e6ac8d84946b35c42088d0a945f53448b446258b0e1892514c4c11849288e36f94b291df1174477496d897225b250bc39b27b92856322929e926b24d43b044bb89764cb2336c7450cd9123639b848c84c70e741314a0d83f23d1206cc03901b122b60c288ac8f131ce43c449fb8afe3e8a4f2c4810a6d2766040917e876703c41d949bf80da460a4cac4d12b75259e1ca95c292b712e48f249558db252ba4a2c6df2acd24d69a09530925700748fa49278b7252c2200c3f7080214aa487c99504ad0dee2b8837a911f12f425185c91eee558444741b580ce06d4908490980b20fe421549058586193c773484b8566212a46fc945218504ae098812b244d15ae2c0856a90cf15fc43348bd8d921b04a62856f22950ba639d838f05d12296179952891371604a3843bd8d060ef2442c3bb1495220e1cd8745241121f62db929890f3141c14948778742407243ac6f70aa121ce08f91a690e31b3c0a04867804e3e8a431c2c50efa0e12427cfcb02c23a5a425c4c30c22456218ec1ad06392076346827e902f1bc41ab94d906b520461ca94f89013153c277855090031c4438483710e0a1b0c19247878a521e1a3f6c14b06711f3e7d681611cd50b16162823a8f9706f41e847c9896a138a20ec043083a455c04b46a98bb21aa496986548f8f1b549f844e980d613a23e2c22f0cb11eee23f84268f33071439587990f7613640bc85c48f770e540cf47998b0216149cd4793823a048c565478b8e7a24aa3c4c6ef0b661a4c396478780ba503c2164783812209e450e477f8806112a3bac01f005e04e23aac32122551d46482811f023a2f923a5c4c709311c9625e91448cf3067c02a819c8cef49d4ad383848ce7198c32f8d9e8cdb0e64a1a4647820a060231dc05528950d961b2918c8c4b18942c1863b03aa364a31dc5830c4a197c0ea8d1c8c4b2bec32f8b2e8c3b199c3318b908c331964269930a8b6335646ca45ab997e199c5b045a18b6205ca274c96709861d52267c04301b6061c3ba816a896307143b044a184d6412a203c407093d05063a181408937198c32e8d0e891f087ca0a448d8cfa1cba23bc50929791136a3e917928251116340902288830e741828326887f35543328b8688730e840ce4431873a087494443eb87260a7a1edd36107090f660188021026d071e0e38f131df209dc78543b19aae16546b9437b837e545a1a7d2b10ca50cfe15589fa85a71b44aec4293860e0a420a7c6c10d860a4c1a7814f07b21bbc14886671a15053e1a786c10d861bbc14882930762053c1bd8b8e855f0d748c2414f85a60d3c14986d3230a222441b956705261b0436182af0dde0a441a79185112a1fec44487dd2236222c3e98395067e0b4c17b85870da61adc3008a331aea25cc64d941328fa403c8a9956901ce19b40a7936c87630ec41a782930d821b0c377829117ea0f662cf84ff072a19248c243b1869e1b0436186ef05220abc149834506f608745c7437ba30a1b0c1ca835d89fe55221a7c6c10d861bbc14882af05a60a4c3008d53069e2fbc1a2835d043a2e221aed185112a1fec444911b072a04cc1928a1b142e09d4a34864106da324c9dc94132ad213142d082a901ce4b121a7c6c3072a0b4c36986fd11161f4c1a783a3070a0d745c4947f1ab50d761358d5f0cbe33fa1a7c2d305ee0abc14986d3114a1bac08b85530da61b049b48471230a447c44486690fba46a43154345873e3e0a1a1c4970ca50abe37786c30d820a441a182af05261b0c8c2839506890a461ca8290868b350caa58d708687356c157c6d3055e46621a0c66319fd0abe377829305a619941a0882f0d861b041578345287a2dbc37786c30d820d0a1a2cb8906870e8414842af8da61b0c1578b891aa60e84a0c9217068a2fba157c293230a0b4c36183430b3e2e3c15783a117ea20bc8c98345822e3ec21a1c4fb111220dc369915c86831b4c69a8b7f07420d0469e91192a56559a1a0c6c30d820a4219fc9ab04d619a41c283a3223d0b66135937285a71bcc1698c5685ab11ec9b442d38de60afe3318c2c85233e741489580855f0bdc0a2888b22310a4e37782931b190a8632e8d9285271bbc3318d1c8523) (ReplayFast.packedGroup 6 0x1d5409e8fa70622084205dc0bb00324a42090c6d70dfa222441b921713e610f42ce853e80c7046c205807300de008c00c86330c123cfc09e83110eaa3e9c0f48214801f130421e93d11456284427794c6801301cc037822a800708344ef85430816046c4c686d70dfa22543fd86f7065a060c17e807300de000c004800f00c60484115cee50c123ba2090c081239a250415883d680c701cc0378fa70c123eaa007c40b05fa08342a1800900ee1d9c8f4832d0306263403780230eaa00341248081012a3cec16789408013102c0378023007600e400687551dc5000e19689df0b0a08342a1811b131a1b5c37e88950ff6222c41784f10242183c304800f000600ec01e85ff04560bf4031800913fe13ec28c400f841a277c2a1832d0b0a0484308811b131a1b5c37e8889106e0bf403b87652382211c21d8941001e22c44598fd7045a13ec5f285a90a7510ee08d898d0dae1bf444a87fb04570ac415283d682430cb420582fd00e601bc0118de11e7e4d343aa818f1f4e3e7c01d808312820a941598fbb0d323f9a08dc20d131a361420580e3041a22ac457898d087628240918121023625441b1897f116a01cc038806f00da018c0b1815d03ba072c71e8e31045208acb008a24915f08344ab840a9157255c53e443b841a102c4ab840b00e601c403680230032289421d8161029625fc1b1813d26ae386a21dc20d131a07844ef84ef141226340f089df144a13ec371832d0b0a10ec41688370a76212e2c593948877464c512432d841a102c425832d12ae23c2196c84b11b2038c475832d2232222421d884b11b24464445882f065a464c469443b931a072c0ee88d309f61b8c455840b00e601c4037806d00c6048408d88b902c605741b18e3d1c6222fc21e843b270e08ac8de484b83a62632318c3710a9d0cb64c68d85041b26346cf840b065a08321b7c6c90a550cb61b8839f0aa221c42a9420d81c6102c17e89c312620dbc1ba8631041a0474464884b065a1d0c5f389bd0cca241a425c2fd13961b5c37e8889136a0c1c47b4539814e0662106c98d119a102c17e80e313860dbc1ba89cb131a1b5c37e888b0fa624c499889cf062a0bec35981dd28ba4fc431886cf111220dc19588af00e201b40318583136a08344b789b70b3e299c3b1853b087a10ec4258671029246f401d8e76841b1b5c17e88af00c6162c2e887630a7614e43378671029210ec7d091df0e9e26f4106890692df263431893ad1b3d23de17e9331139e2634038806f06be4d6c1d189b72346074c2c593ad119118c607182fd13860dbc4e589310a2e26c21b7c93105fa008c00c836f1abe257c4d8813d05ee548c09187d10fba4d74372807300de4d3c19c40e385fa01cc03880e30c62507437589bd0c5a17944e3433785ee1b841d294131142228c3e987e122860cda318c07100e6102c071862b0cd221244c680cb019223dc4ab8a25150a18c42f28a892b8a0dd44bf83d12826228c41d8945147e0e44aa681d311e123de20588f712af0dc46b948f781c6197453748c5843a0d12071c0e3268201c4039862b0cd228ac88f83a32bd22312071c2fd01c625ec9a089ce81c74d0403880730c5619a44c691191112446c445882f0db2038c4ab83a32bd2381447b8a2317ca1c644ef858b0b3e150c4b789691f3a4b6c45f48f7931a23dc6c28a0e91ef260c0a59119111220dc445882f0db213ec96d853b11ee162c7ce8a45273217dc53a495780e201cc3158669131a446444a87fb111220dc3ee888b105e1b6437b860105fa032c064806f00da447c4ab83d11306052c8ba8e3906663f34359853b098227541eb495780e6102c03683631b7e255c4048a0f0246120c27d8d5681c701c4039862b0cd21b644c6860108160bf403680230032380c3f38e0706c636fc4ab813d14ea283c332812324e238ac0718f5e9c0f032c064806f07a2260c0a58fd29c07032c703840b0dee00941d195e906ea4e94139821d1c0525ee03880730c5619a417e898d17ca447c4bd895e9c1f0bdca494e09840e527a4e3c65d138d381e03980712719381636286c100e601c43164e0385ce3e524d0c1332b61102e4d0806f00da008c00c840b027a4d526dfc54301993656aca854e9343102c4d0854f0e86102c9ac8023003204e42c2934d1c49102e205898d1b0b150c466440b934226346c2840b1b2a15446c98d9f83a64f2a6cac931134250749ac811705fa01c4037806d0f9e4cbc4da86d924060bdc4af8355294a4cc41d189c3139e184488f4d9382660e7c9b486c9064936164d093591b0a14a42a84d8580de01b44be4d838afa4e526b9c5490199268699b89a09abf151406649a1931a26842a488cc9343032c064932b07a22634995807300e20bf44af89cf074a1cf44d087050dd642bc4e149a180e201bc85a498d9342198c4c6463180e601c42f2868d0c61355e20585189a7b1b2428782710715068602e81a09a6b09ac80483890d7a1b1c18381c50e261c847b04d1187061b2a477c8ef1d824e0487b48efa6d623bc7594d0fa456107ca0f4cdd8cd2113266dc3c709192fd67e481611d292fbe5fd8bef17e933363a286a084ef09dc77a4cb98102021c779456d8ada1344ad64ca987260e12527c6d9149d026625984a709c2486c04c4c93a22614aa2e2c5c50b79143e287850d00692a563628a948b8b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x446c41b936f0c0a299a664c12d0069331e39c8307078e51541af85b5263205541c6802f263d324e183835f26324c6a60fc6f309f21b1436495c506be10cc0a1853c97730c1c49d931906bd2ed61e381ca96cb0e8c44c4b0588fe4da20fbc6cf27de07da574ccb311323252495c3b506ce34821add1851965038e3cb822108620e443688307000e1bcc11c835b1256038c4c684032b892a56081835a951316543b14a878726578a542d14d2b6229f6082813894eb0bdca454a6f822e4da2522c669040e113251fc67b202126d632289b4947b052c4cb4a2b8b064502512c307038606fc3adc1fb06bd088e3ad8223068e51a23adc3930eb528868b689c2819b19f4246927f0d861afc06683868447088c1c7875a942319945b2475b8eb621c450888810eda102a508c75b10e2330c333865f16c61db467242238446154a3dec7370f79088e3ad85830e6e1b3c1118fa11101283e33e869e94130e4443842238446074c63b42238aa6088c571866315b5088eaba875a81970e7429580cb0a161424111821b006928165028a09094e128c78a4a09a17212b478b4a059e32432c25490ba93ff0a8c82249f3860223124efc2352641275612a8251139f03cc03e49cba116067223bc6c508ed27260de819c8eb71d6c9d485508eeb1dd419348f1a5da16d447849c781de02a23adc75b2bb6333a3adc75b0a99000e0018d3c9387000c64949bd8006307a287c0030a1d26de0018a94936b000c5da49b180062ba232dc0030cb526ae0018bb88257000c09549a58006497a3e2c0030f8911060018440931b000c9134445800611124c1c003239525fe0018a3c802b000c00a497b800627224b7c0032bf925a6001959e92cf000ca15495f8006538a1dfc003077d255e0018f8c92a3000c4b34941800655f2498c0032b41241e00195ae91ef000c85248f1800655b2475c0031f210c16001830491b3000cabc48d380065662184c00306112336001953c9193000ca6648bf8006534a1fdc00307f522e60019254916b000c86f48b3800646c2176c00305d922c60019076915f000c84748ab800649e2443c00324cd21ce001916281ab000c06a4035800600d2425c0032225211e5828ce68f7b19f413587bc8edb19f439b8f6104d61b1c35f92350fd20dec396475b908e1db43ad8f8b03a62b8a423c76d18ed1ef6039872c8edb1cdc20588810cfa08541358f6100e61afc396475b8eb61db43d4cb050a2e1e9a3adc75b0eda198c6648adb10e632f23b6cce70eda2b8c4398cd88edb339c3ad851717951d6e2c287370a051d5699d932486b34c641ac464b841a3d82307c40b06d9174633e873724fe1cb436086bf0aea0e041fa440b8cc6102a1b6c36d1985140e3689190842b19f42d7811b042a49fc36083f50702140a2d4d46b179516762fe85f7280114660018737253a1ef49ea443b81de067a039d23500e60fd2205c65d198d0cfe3da833f0d3d0dbe001867d0e6e1a7c3da925b110e194c84786bf09190db632f8ce4867f000c3789307211e1cb2196c02f2a290c7e87890eb0ab2403217ec3931a6908be1359489050d08b666a955b19cd08ae001850f1bea00d210ac57d0b5e1b1435f85730c96046a108c30f060204da106c003045d048634689aa823716bc85340e3800655aa066c37b0ca501ce2f58e1e80e3000c9db8f9d04ce143a036c003025e564a012ca8702a9000e001802506e60482012c00305de01b406680e309de0092036c00300e201b41b68256804b038c08d800300e601b401284831f2a57d47a241219fea000a08dc00306da3fd2071c0e3283a01c4036825300060bf41b3895f06da382449840e380e201b412b40cb86de0c9a064c16102ba369205dc13326d101be2be8ff6804715fc809401987462e3a001c11b065a0834071840b0196032400180bb0a861614090888b105e05740b0831f00de27cc95d8a1100320e7c1b183012302553200cc023003204f44d2406f800605840ae820d0176150c037811b01c6102c039806d004600640a58211140a25a41b1813d1c4657c499893d1141d084608d80e30242222c417800303cf05748c941cb872a4e22090c6fd22321b5c51040bb919a2632004c0ff001101be4c688cd041a13bc1968585109601b4038800302c208342a1815d1c364d3418f832d0b0a39dc2e8871280c7155c24c400f893200262ab816a80072634039807100de000c7d781e113be002426084b51f6a173c7d9400980e201bc03680031c62102c17e898d03ba008c10681e113be150c0b18f370eaa3e9401d80770eda20ac27784e71f65000e4c6811b041a038c001800903c2277c2a18a21140a446436c84fb111220dc9c184c10a7500260048003131a046c07182fd03ba072c0f382b1054a28843ad91188013000c4c6811b041a038c039806f00da38f40f089df0a86288450291190db213ec44488370a761304037806d1b4e01cc71e8003065a0bf44c681e103ba072c4ef9085067e161415882a5056638cc71c8e351c8e0ddc34c400380e601bc03680031c7a18247224003841a26340f089df0a86072c0ee840b023601cc037802302c6000c09080090076003c79f87551f4d002610689df0a86046c196818305fa01bc03b876723d21ea40319293001202ec10884c1087a4f445158a110b5e3fca108c40b00e601bc01180191e7e) (ReplayFast.packedGroup 6 0x1b6c6244ba58cbe2e9271cc6db0b2521ce43982969c6f23dc1f24e2f9c5e566a71ac8750d9e51a466f8e338b0638c63a18fa09c5b38b41f54e2f81e20a6a461c8c31cca3a8c2318eae9c5b0dd498a82589c5303c489c4e258daa1c6a70fc7d10fba454a70dc39312360a5c14d86bd0e0644e270cc0071269385e36d82f7259938568bb815d2b49384e32e86749ba729446334d9799261a9a6c4cdd304a5355e08481389a6b015c02d81a2879b0f3434595ee9a4f16143a3915a9a3f160c26c93948eb7040c082875a856f203c241427384e60adc9e74cf3901e1a7a671c31317a6199c59c4cdf8dee154a66cc1d3163d3346a7a802690e744e414d45a990e60f9219fd3f117dd072e2c68d8e81c7072c2d4833f01c6333e9f5946896b717bc08443cf8de20f3c2da873081c716a4111863901c618dc19f8d271b2d253e2c18ffa8b53253c0e585a90b061b3c3a180e30a863e845ad863716c5253e31c86330b52072c071854310f116a62d4894f19a2333a5d1cba30cce3492668c1cb27d62f340e585850e86140c668851719ab199c59d4cd18a2e2f62667c94f039616a49f58df51422330e0e98c9795e6199c54e4bcd9702199c6794a1196b2199c642494f839616a49f58b948b53072c3a18a11179a18dc6748ccf19b216a42c285030c6e2f2c88c888919aa337c4a79408979b038c5088ce31a8a359488c888b105e53cc68f45a994222f3431b85a908622d8e5b18667198516a631b8ccf0b522b8a5e6c0e314222c8c6a2946b180a10c45adcb5b17392b96656863718ed284631c80e30c6633ac36a8cd103961d0c50885851a6a140c5e64a118c72038c3198cd115ca51ac5e68431142121e63318cc4839721e40e58737039a325c0e5833f1aae351c28b9437086251a26abcc971aae145ca374d278cbe347a43cc1cb192e21e419f8d8890f3325c0e5833f1c26076c43c433f8e6e001c19f48799bea325c0e580e3195a18dc11188791a4d3626a2f8d889c2750cc5924d578cbe4a0c2188bd89a4f510c657433f8cfa0cfa64bc1cb0c72088c43c863301c62ba6331865d1a4d2b563318af490f31bc439b80070cfa12346ab869e83972b5464b833b039636345748d5b2232222466a88791ae12ba656a81cb1bea32940e98b1c86b7345c5cb41cb95aa37d40e581e11965072e0f08c9715aa37d46c88df5192a2ba41ad83a31112072c66a8c9c9a430b9c35a4d178cce345264fc6671a01325e56a80e31b0e37d40f08cac96b7199c68f4ad581c637d43198ad51b1e078465a4ad58c66038c56a86631a2d2b560f086331bea038c64b8b5b0daa0c1c3198df501c634848c2889915aa0e8c1ca81cb06ba327a708c6631a55143e287857a9783198c6814b5b8cca2f042188b5a9c130b349234e0784d60e8c6544e058afa1c4a701c2ed0d4d37d61c783b52409378631b8d9a97d72fac6b84dbf88f614aa6cfc20b1301361636285729b0702f4a854d738cf61a7a6abc3cf079a324a69ec6cf0a0e1b2a664c6c502560b5264cc6cf109625a2649c4eb09e603525e4cbc90d4531ee3398d2498e720bca1e4c1f95062f7a5ffc267052d2f3e1e183c501a92f268b58a06977322bc34f4b17826a33221accfc502c23a420fdc30727560d640fd4ae18c5618a426a95de95bf1d0c2e9869e956b1b542c8885294f31c24350431181aa0a8627a86a68403017ca7340e3979e24ac1888bff01c62f2488c8889106e2ee4150874304722b7c36a8bc90de60e5c3348687223e0e8c60f83071926541498c8a2f071a1c3c100431192562ffc1888a79179e31ec15082390de646144448ab515c219a45d58c7326b613b46c18b1695c346144448837223629e436a86f3223e52fc1d18b17183e15f42b985750f2a4c64af34ab58472162c3b186690c561354639431197fe2f3c49582a10e8608e464c8ab5062219a456fcd3d18e50c4618881d315be18e458643118ec6162c8c2888922360c443798397297e21d40e98d570c72219c5704d5790ce2c5255ac1d3156934f6276869e99332f3c49582a117fe1d0c3798239072e1bdc2a88be728d131ce11c86f32bc12ffe5e7892b05424fac11c86f3072e51a2224c4490c552f3e11c86f3000e1a0c9768761079e0f34314862b0bce1354225952d01a92f265e4863917e12ee65e7863918150a861508bb90de608e41cb80e317fd2ee61508bb90de608e41cb80e3286e19745f84bb997720a8463986f304720e5c0718b0098e7302c071c36301c529ee9fc943694f3325431c8c7285430a843798239072e29e464a865d193129e653d82a10de608e41cb8a79177308e45dc4a7b85421bcc11c839714f50a8637b82a10aa52ee68c28889106e446c36a8899144616541d18d3c85430a848c288950ff62ee41d1911f07ae19a4166941108ea1a8a5dccbb91aae2dc46afc1d31615355e8c28889106e1b543798239072e1bdc60f854f0d9e355c18395050d964c649d14d578daa446c41b8d5704721bcca088bab086654149ad8143263214fc29e858b0d660fccaea8b129aaf08e451185951a7b19a4a088bab086654140a1853e85431bcc11c83971a7a07841504d3d83c236325dcc6f304722ee263dcc7b0c7232ca0fbc50703ed34d609186fd27e2480c44585fb0d664e2a672d119111620bc6724d21823a17e49f84ce58bee454266ac59f0db2)) (q (ReplayFast.packedGroup 6 0x197452b866103c22e5a52fcf7d14af150c28049f393e6295c28049f38cba27ca52bc5430f9528960f08d5a93e714049f58f7c808b279c0228c048a0314044aac6cf0dee56fc2a9474d8e6e2f9a280ca25169a289452f8421189201c437c888b0fa614043a689551c721984598495583a614023a6d4370e9a199c4f9453f91161f4c444918b29590116a4f804514a114062108c4900e21be44448501144a5202280c6f715ce154c41b87dd15ae2cac587814b086e14fc29e85010b161abc1d183a512aa2cbc3348a5694bf282466f4a578e721cca512c6f70be2154a50fc5831f4127ce71c8af68f971f2c0e98d91194905ee014817a93bf0f14512425f8e86097a25cc0eb0971272e36f8a6683cb03a40f249ad8c8a364a117c393045d25be1118ce8879f1ce41e7495f810632e231ec34b0c79186630c8654925f02244b748d38dce4ce23c1c2cd0f0522fe0738a5682a306b40a841e5835a079243ad4d1143d188ea68895e8843188c13386f706ea10842a18875115e22ce32f865d185d22be60c81e118b521d6a34826728722944a4f8117040e0e8450a82e71c9a09640e28b04900b066c4e544218c461b3c37b85530e0651a2022c0450fba0bdc3b584208c47099c37b837500e2188c09d88051ee2153c55993eb0cc22602402c62310e91fa6978865d1565188e3118543288d1f2e56981e116391ebe0f08aac8c47188c3d78b4d14a20474a4b47af84ce188ca3b82670c4650dc0388c630dfd1d36a278a9e8c471bdc2a982750d9e099c37b837500e20b9c3a186a70d42424c2ea85cf09ea38b414590d7236e55dc84080e7035a3a543118085054601948fe90c68e43047456145f18d9e38ca2f1c3930e4116a620794f327323552133d4690dee099c2d4887504cf51a41739469043a1b4418080b1026a3a141ce92e5131a071436586ef0be204cc2f18267162e108c223829f23a618ec24145f1a8d20b9c2f8472192363ef22f8ce8528d208740588135038a04cc180839d053e4c5431d8bc904a5178e52f830108620e741c292df2afe0292217c05d085d16a69f5854e8a03052c99444f387960f2445944218232108225fc14b2a9d10863ee814b22ea0ce40f482b124de1ebc3a685e30a021d5a1f1c41f07c507160e2884a802f005c4028420877f1b6436d8c46838b099c4ef40719c6a001ca348e5500e20e740e2833f8b0e04cc06584250846087446941c581c651a40e28d8900e10c6e229951085ab22bc39640719c6a51a40e280070dee038c72a82e705aa57d4aff86a70d461cdc5d5821f042e0c6c1ba94df040e19a49f5893100e2108c2dd86fd004e314c5f790cd21a242f43b184a317bd0c6e4258709040a17bc367830f2b210b5671a9469038a13cc27582d50732001c2d483bf14950b56a3482e7038a395471a80e30dee001c18d83a11c9a2eac10b884b05aa0dd424082570efa0b1414d818f07110c6ea34839328d2038c71a81c505ce13cc439877d1c9e120412b42d787aa0b5a131c2a50be108d60de8720822712fc08941c5a8d20b9c0e286a30d0a1a9c3848e3527d6386472a82351c9a0c6c4f982628637001c10b87e91262212c4c684470846120c2048241093a2124148426381c638d472a9469038a57d411a8e19149e393417386a30cd21bdcaff86cf000e0a5ca6a82670c46186c310893110961b2c21182f526d2250408b80270b161d8c9018a7a846b38d4a3481c52bfe0b9c72a8007046a08744d6830104c64b9414f8267006a474c2238423090508d6a3482e7038a1a8c34286690d4e1c2471a95ff2bea4fac70c8e5501c61bdc0038dd7043e085c4258375040a0c3c5e4825700f605ec1d1911f146d081609b80350846270a0e2ce3509d613cca348007038a23dc52541c5a8d20e4c71a84f305ce39540e2821d0602098c14f88c501490716a3483931c6a13ac2798e55000e07147268cc9039a1f2c34b831b04ce085c11a830d04090c6e00389311096111c2118409006e24ba0e2c0e3000e38d472a946909e60b9c1c988bf1c8e087c27588730636099464981c507020fcc1d1884b1c324fac1738e5f14f20cfc08b8dbe9cbf1b3c3348697223e18947d0433f840e28dc527833f23450c6e10f884b072605ec4d8898d088e108c20493ed0636008a723c2e701c61bdc6ebc3751bad390eadf854e97d750945f547e9874205d418787e9051a067a038c3a100e205e426c921924ea0e22629c889223648340718e471c86502c629863318a1396e187950e9cab38d4a348e51a7d60cea5d5d4d50efa0a5a3e5c2e701c61bdc00380d50d0e08dc13287cb1756535422387e902ea26c2727c6f701c60dd2726c3a10142123a725c09d091d3626173839d135a1df410e8d888a1f05f42874d5d82fa15e245fc01f042e57aa0bdc393006200744af88bf04ca05ec06a45a9800e16a4af64c498dae31221d8c3b10b223572724c4fd2579390e0718e429c8f038c633863318d116a634a95a7019e16a2721cc590c66315a720c17f2a41045618781149c7f0bbc12c825703e60b1c66645a98e8a16a26c9c133073e364c192842508460c1271ec2430d4538ee71e8221043238ea71ec39f256a0ca409783049c770e7c036830506491f2e003862b0d4608dc649477586020e443cb87750f9645323bac30107221e5c773838486070c0c3ba4c498db2) (q (ReplayFast.packedGroup 6 0x4d454f820d0efa09c43298253162e0ffc24982f109ee2c3c18d4411911620bc208832284df083469e41c5816e0c041b886d1038a09bc38188c50a9d071605b837106020e4474286d10c3609bc10e82e727d602c414f80550c42153c0e28a070c77474c1294621aa5a48f230dc3011d0a1b4431d826f043a0b9c1f580b1262a01541298621140e186c0e28d568c770e44137821d05ce02c414f863b0d4509be05b83712ae609bc09c4447816e0dc42aa426f816e0dc49b993650cf60b641378861088e22044298988910302dc9b2867b26e609bc430844720d20c041b883450a9d111e18083911d0a092411f8a790d4618ac64984470e96524443588cc90a719ec43080b72ae641a49b2937304e20b6474280b111022c5c22384970c56090c35184db146e293c44b86fd1112446c42986650cce078468a4853949e26849dc8853169126865f58905a366198c5b74897920a214c44b490597d653043328b56910319ec43090690c6202da430c0b706e20e44368867b26ca56241218a791fee154a2f1cd7f242e352a16dc3012ae6087413586b505b6178a13dd57307220c044278e8504f602c401181150846233213dc50704f60c0474280b706e21b44096820d2b2118fe18083911d0a1b44096813518fa083431f827110bf212cac8484fa11640a40e083868f773b9c1c246f593f631f21c2c38507a218fe1c281bd071514b62118b1684ff1e5413f43b181a6140ca5a432795ce0c9c71542a1a38e4d0c34f40b7872202da0d2d1b704960a8205bc0b72ade02dc3688e85060226843cb95b11c7641b410c946918c617ac0d2850d0ca60ffc97e89950c7e218c37a873d0d42092c42783b10a5918fe1ff93f50a9d14360bc85810a1a125c2bc450381a632da0d2c0b71d0a38ec180906d28d217acad88c63022e1e5c11089a12ae619a442f8881034a1a0439e9189102240744308503014e1b04899819107460e2c4828a2914861eec31f852c9487102423c84750a5a28146848d1d0b1a344a514ca290f7614b45f58b9517e928a6204847908ea14b41d88d33140a28a495d919319f928a6546882c910302dc4d0854e90c301ec178890e90bf02dc4d0854c900f181c302905c8eeb33ac677863312dd0ec61d88a428c7f2e343328c52887f18dc31c8ae51b362f946304411a576464c21f4323979a198c3328b68863722045b141a58cf61a1c3ba416f82de06946a442b984b20ae412a4273a57e4b3a0d2c40f0826348a0b7c411082633e209cc045286102deab980b704e605bc3cb822114be0344180906d0f2e0884ad88a7d229a23bc09c874309de35cc93d831a82df0c8c110821d04e605bc1808a8482df32f465c80b70dee0c8c11082192ae609cc22a86d11d0a0c04ad88a5f18c6218c09c88ef14fa03440d2949101f60e2c229873d0e2616242ab850f0c9e1a7c2408bf50a5a213c31f886110be1e44403816f1f3628a48004cbda67a32e6139854e90031f9c4d7432384e60c8c36191890a9d09ce05b854304e50ca63628349109509ce05b87970442087410c95730da2151c74283012b62212c09683290902092c351842d0eea09cc1648384885b083433d9590865356c43cb830118c655cc10e8bf5172a1f2a05bc801085a0ca407980f5016d297e18095b114fa40a24fbcd0918520e9463f442d900232e439f8a5f060256c46318797044241b4ab986d10a8a04e4477842d020a113c8a69029071652448d6871315be15f42e9864f0a5a281446f89f69973154443888018a9a154c80e8527100131f60c0902898c7422c926838698a735ac60cd2211afd2ffead4857487630ec46c0858d1ad9290e1d88d8e8b6335642d88a430b1a35ba5e4c58d1a110ca68db807d009e0ca25d5cfdd08ae3f925a6cd43081e3452598c41108262da2595c411082633c2587cb0f1185140e49d81910a052c3e294914e960b156475d4ae782c63d1a56bc0931326116c559ceef1e9e0032556c4131fd90c9e0ae8e44864b1b242848b17064d0c161828324954b2a94303860921912a96828860520b527de6658cbf0b3e32f2427c84f13ee1f3a54fc6550cae023c106442d80ba10b2477c031004204e2461c8c311dd299e5338a9f08d2118c7454a9f9d2a119485f4a7b9ad235f42cf8da091bf237c53d937b1d210c9658b8324951f1dc48e38a6a94f74d7c22b8e8a94cf434c74884672175297e37594fc915f141c45783f90af127ce851898d12d10cbe378832e858f0b1c397493f811a022449f829a939323ec17694ef01a914fe4a8853f0069110627f94ac8437086c22049b58c760a7a4d5c03305ce26c41c98bfe9167198c63e48af8a0e555c1f945e18cbe30b229fc175139226aa169c73705a5108622d8e94808b011437b84210aa114c639b86a48a03047c0918aa485730ae411d44218dee0114667854e867f0564845819b017a14e2022c045067e1404a3493eb115d0cfe4598045a8d226d44f985870a02108462486f70742201450a833f06ea297c29f80710df2197444480450bc250e4a5684711f9214c4863453f94be161c03886f911121974a1c80450bc214fa52fc65d285126d652f9468817726d405d4a5f93e6161c28086f70742201450a8a5f067e0dd4038814b1f910cfe1d0833e94bf359c3318d0494af2d5c0ea8a8e8f5f074c3d749f393e6297ca4c8a5f13e6) (ReplayFast.packedGroup 6 0x537c37c888b0fa6404433482ef00da02a42238371224251a430e858b0a2e188419181c70c9e27ea223c06d0c7d0bce80882f30cd201b4a6f86f911161f4c31f83712242111c2cf822c8c7f198c1a78665166a38e454942f385de491c03694df0afa1be4445882f0fa6499417946318c6224142238591172d18c63328631088d0bce18d832313521474208832308260bca318c5911a2d0f0603689b886e32ca460592c718cd0bce31f863085c315fc367897284431cec1b787b50cfa0b84179869f13060f04397927f0d8622ac8a5413384d657ec1b88221003a008401186f50d8e04cc80446f5850e22dc24c469d83aa2c92349c6cf14551a465ea868fa816521455a4677874619a4543437d86fa2362326c2eb0d6919162778d728c7f485444587d30646199c5798bd90c2a30ba318cb8116762a7430a8b4a8c432a749638b4a8c3b2cec3338bd88c3703d4acd461396562d322f1c08b011e15da2eac9c724ee1a9a2dfc4470cca55522aac39528c914fe19289bc8a6f1bc466d453187460b349c7409981be0262296c6690c25143e68c8c8903b62bda224c17f115d0d56ac6922d06a910c60e183f2885f09c4498439fa55e501c37c439da86e2bdc9638c32872f09ac30c43918e220a7a1b8d5fb00b212821b1c1bf01a90d4e3a38e04869f198c3328b4486872d2c3338c2e865b19ec834422d845a2e2a194c09f033d07f619681fc864b02f4a6743218d261122133c7290e56146210dc26b04ce1ef2099c91b0301032e348868f01a900d6322813301961094211821b00690b1e37382c6858302fc16e82c110e50c1636389b6858f478ca7d422d8cca327a0b7cd8b164e076c65840b781ee13da036c06d07220c0405b83630de608e4a4e918d0177040c3f540b781763a1449a806c815720e429e406d815601b405b951300db01b4055816e832f02e403e40b7a92a02da0b7c30120da2622097c16f045902ae163812f06420e7c1b180bb01560b9c0cb412f825e02aa169cf4325b10b1e05583631b110b1611d82c5058d099e35f83f481570dc403689888153520c4e391fb015202ac12980bf003e08ea0cbc2d3032e0a7a10ec67d0a61086621280228163195432b85eb093101b6ab9806d0862011410e8219060202c4804818f094105ce2dc8172843301b4ab98431008a02ec1ce821d043219f439b82e7136a1a92110d5fb00aa128210cc06d025f0874058406d825e01b4133867b11ae24d405b812d8de608e41cb406da8d20c941108219069e01b409786f7060a0d4c74983291d0a0e44ad88b1710e204b41a188690aa6086458b85eb0da214b421782570bd611e424084090c9e1a8a217c24b0a4e1a7434c848321ea194a1a9c6f70aa204bc19295b10dee1b441a9842f1c8623ba1a9c54f10121d0cab790692a2223bc4074305864a088410c806d01c60bfc09786d10482143c1948e8507220c142f586cb06a62fd21a1c57f068608ac24b8d5d0cfe170a287c325047a1bdc2a892470a9d10fe2228654885b08f43504411935e2e8a1d8c035092e1f121a1ca9f011a08341a18034869f01b409789c4868b1994549406daae61b4405d80450cfa1cdc34f83910baa01b2192c12f0f2d0c0e0f0830284df4ae4137412f825e2824ab9836300da0112097d57306c6011405d806d1d0a085447881290162045c62484110df901b61c880bb0da21cdc389806d2b62149c05d8391019a0f2c74283c90cfa1cdc34f8c930a9901b605d812900da02c2094c2490f6901b605d83251d0a0e4406683cb0cfa04a4097820d153e194c138806d092626943da4325aae607143e5430383a62a6a16dc13902290ade331866516dd09ee6bc8c9a838b199433182f103a62a4a09ac6650cc62dca05dc0bb2ae60b6c02280b706e204d409cd457288104d60228115a8ae367205dd469022a0714ab980b707220c044278e8506e204d42c38345026602ec10c8221049a14fc1fe83f90846194c3348989063610fc1934135816e0dc436881150722365208ac1c52ae6045409a8301072219dc06980d10762134c26c87bb005e1bd41814135822a0c041c895730d020e14326813904f604d405b8371131109eeab9839106020e1413881c51d0a02dc1b886d104f602c4110885e826b02dcab98391038a04543348301109e0c6c09a843f06420934193413582720454ab9839106021a041c282711d0a02dc1b886d101624b941928135085904e615b80b1027202dc12492470c610ade09c8115038a02dc477834f248e13bc127842f056d111e30e8d0c869f02dc1b889892ae602dc1908139022a071418083911d0a537c08b8681070a193c138877d0cd20d3c166825300f201ec53e8445070e524428783a3223e26bc2f14139816e0dc42a84115aae602dc1b88139022a55cc05b83910602213c8348447064209343e58b95064d111e05b8115016209ec22389e5277509ee0e29573016e0dc413d863e888f55cc05b811520d20dc40e2830107220c0c4318253059a26241a7d4df0f961bf444a87fb135e198c33282f12ad22d12178c6630cca2d4208ac0b706e255cc09c80b705e20e44368811515be3fda178c24d277614dc0584115aae602dc1c88301109e3a141b882f106420864110824914f21a8c08a8555138616fc1a7411584423a1408a88cd041a0d0a178c1c507223a14058844725ca)))) (q (q (ReplayFast.packedGroup 6 0x23459b40618142087c03c8425026201822d6c737141d08c60ba838a845701b411841778b0205dc1154231846201c400380190c9a57b42d684450772292a326cb9504611916081950e800705e42c08f9d0cf2000a1cfc39f12a114c672d893a84630064177823100324b2c29845ad84d6560a298c0190a6257b4334888307461f9c4dc86630a2e33ea298c019202219a444183a3100114b686d861120c10ed61358384873f09c4311423da81614b4971401980da02a4103866300320ed411e949f0f2d00661da86630b5a0ed400c83618db629d40544019847a0ed433180a9185a2aec32e8c33147e081c61886d70cba30cca3591f128da309c1a782f5111219b488d8c2b04363d7400c8c36847b198c05485310c8a18e43198071073e08f41b046458a620ed433185ad815218cc0388207293e28fc61845318cc614c41da80a9040e47ac022834f0b5a0b6461845ad8152081ca36888b0fa60e4c18c88710c9914c629883b50cc602a4103865d23d630ca298ca3f076a198c054820723d602a41038c31069e51b4349888b0c9a18ba1dac5310cc60ed434e4531876a011433185310c6618e45ed832d178914c633183b5008a02a411e8bad0db61bec44584f10152081c5ed85db0c2a17fc9f58743178a104c5e89565143d0ed633183b50cc602a4103865d286e1a1c319946d0bb618543498bd1111613c42ff841311c62f1211ec74325a219149b2867b047a5622287c52b00b7016c3d9813685e742747a241c584d621ca099c48525c502a605481c5026632140e98af2826701b409986670cbe071405482f30a1e16b4a24830701c6217c35a85311eb916b66578b590eda32ca287c0a9038a038c183850f242a22543fd85ad10a651222d6c1c5192e076c5cb450f992a32bc5ac8ca51eba16549f242f38cbe0bcc0e28c071ace51a459293d7072621c46a342f38266197c333850f038a0bcc661450f838a02a465782f316b104ce03685ad0152071402286670a1e04cc59d8e391695143e05481c50a1e01122d6c667015216b469080448b5b071464b832316764f5c5c5450f8266325a0e2c1c50cc602a432e85ad0a1d07160e285830d9e16b471894688b5b071433180a90b5a04cc0e982f08b5b04cc1a241c580da198c0e285ad16021974a358cf6838b198c0e2880f183e0c1c1e38f5d10bd16b632e8af685e70c1c25095fb20123d7435a82f3003a06f40c093db116e16b424a8d8490bf14dc20845198e861bc41e7867d24b61462427c2231995203e33181c501c61b5490a866511161f4c4178307109e203a429cf5d29521ad2427c84f1a420c8c2fec125063217f48c3484f9a421852407c0a915922a4c7ae86b50fff0e8c16692708a330f3428c872c8fd71f7c3e985f928f91e5e6168c0d03b62aea34ecbbb0d232f5c0ed8aa68c9b2aec0928c2686c334ac1b08cc4873f18e431980450e8601b41cf832d26e64b446388c1d178a09ac1668ba900a10e7e0368c8717b630c466293eb20d20144334820b08990d8633e9068838b02a40228d21038902a61b080a9110a0e7a0e3c1c717f90e7e1c783bb019a51a2110c22100e10e765948e3918cd071e58e92c718ad02a605480e300e20e7451f81c6873b02a40718361073a01b43f581d5192d02a61ce80a91a4a1044326867281530e7c1ce83610d223454054866d1a1a16447c0912109b62a02054c79701511a46348865f05de0d841ce806d04060d9c3f586b50d391fae58e8bfd1c72315a348c361073a199c64b81d5172d0e761ce863300e2198c34380e300e228fc57a8e3918611a1e0368a3f17b50e76343839d0d22198c57d8e39186e1f161b382028d2310441ced21511161f4c332865d0cc61a44177806d04060d9c1ce469185de4854444911b073e0d8434882b6815337d405446918cc61d1436789730afe1a3c5b64687873e01b41b089b900da485444486630c2a446c3a282ef17ae19b434843e18cce2d2a1cfc3e1073e0d9c071806d04061a1a1f0c39f06ce038c3e2806d02760f823e2c06d06c2198c1dacbd703aa2a9a1cfc06d076a0e7c03890110cf6071c5ca92f114a2502461d439f876a0bbc03687c525e229441cf8c3a8f8b1a1c32e86631506485444587d3073b1ad41ce43b580da0d841da87bb97fa075455743b58cba1854326943686e3104c9ba4361a2120dc41b380e306c204ec1da83e1a5e23dc21dac37106c20ed41b380e307c204ec8168d9f1ee10f861b883b506c218521dac3670e8e0ed41f0468793520e7c19146158cca198c59a43718e8e0bbc3dd82ef06e2185491f83992bea57b427a84ed0d0e03541dc87c48c2b0dc47ed86148f8b1d1c1f2461585de1d1c35043718f8a182c44287eb0cd2537c1cc86f906e20f061d18a4a86e3222c3e9806d0fce0dc41e0865d10e209ac6368b2f0c2a35423f5c399247e0bbc9e9825f09da1d1c71b47c581520eec177874726691ef65f1917718751eee03887b5248e1a84334867b0f761dd637b87750c7237823ddd11f07464cd23cbcfdb20211d5609187548eb71ce4aeb4729805626aa32dc06d29a918fe2c2819c8c7702f470d44e988b213a2318c0e90ffd1886187875a8bc70f4c66c422b8bc608aa267c0c10cb5111e0d384ce85272ed414942f381de24ba0e3c60b0efa0bbc31d93d88153404433482f30152104431891208153) (ReplayFast.packedGroup 6 0x1a9a002ca1f20aa12d451580d7017a360caaf85c70aae13844128791103247a412b84bb238a00148298f5b0ae228a49188ff918ea05aa12bc0d7017a471404b84bb1485053600580ed01b103e61d183d5117e0f7c4c340d9941e39aa03dc07b04ae3bea03dc00b275e413c5158a1f20aa035c256807b209203cc73580d92082416c07c90f512ba414a07cd04f143e41542569059001628ac06b80bd1bde202c30f856d20a612cc27085c71b060c94995868d0e56155c2b7807106ae3fe468392f7186a111c0a68fac81b320948f483f7140d01ee0058a1f012237bc06082cd00f611e407c407b8ee21dfc30f86a28017002c50f90550b92415a005d0570016414412b8efb010201ac50f9055145618c41ee8a1f20aa12dc06c8e6b01e6412415382a3209a411403d8825103247a4273905307e2129c392847289cf287c82a80d7017e193c5019397202e3b9c13a838109ce026a501c4ad122a0fe482744b980ea12e21eed05b07ba412407987fd9cd612e605e83ff8f9e058c50443dd810201ac50f9055096e28ac06b82a90972208c42b8c03036e3fe498c8fac84af03bc07682568017415c00583dd20a60ffc5018efb01de1ff2501d05700160f7482983ff01b239ac07987fda0920aa4151905b122a411206cca1f20aa12dc515807b104e1da406c44e7830e3fe21fbc075017a139a1eeca1f20aa12dc05e83dd104e20943b4881923d20fdc82480ef01e63bec25391c51eb6139e95287ce87ef28ac50f9055054e0a8c826904509ce3bec3fe904f01b20fdc73547fd9eee1564239c3811ff10fde06083f708e6112a273c0ed1cd6058c3e792a71eb50f765158a1f20aa035c27084a71df603bc50190488017287c82a9057096e002c77d80ed00f639ac0328a1f20aa12dc06b882318061f3c04cd3191ff101ee5158a1f20aa035c273400b8102287c82a9057096e28ac05f83dd0ffa05440328001001639ac079904900f6414c2538099091609d414082790c82405c773904480f70194735807b0f290f765158a1f20aa035c060882309c212b41ee4a439eb628a48294a2b943e41540608a2b20b2118c1eec3dd209d28ae50f905520a2117482c4a298306061c7fc81051c19287e07a80f704ad283e3e7816324623d6a504d2a51eb5281e8e28f5a8b1f39ac3e781630b1e3d6a4fdcdd50e250bf60bc826b05f9271e0368be28c9b038c44e429f87420a7c14b80a10c99271637585508a03140456e811d178d171645a89bd0b8921b627e812510d90bf617e93b6938734a43318d9892030eec17583992bea57b426688f72b4e03c448043b182fe0ec2261c6e50dba31ba254c711011a006c047929b251906262ca91371445003e0c480fd010601ac26182a90f02470c00743ef87de12a4392952f012d26e6068870309ed26de2948d60854b0a94140808100d612d48e849b5936a26dc5d58ff0936f116422e8fd8936b3f947f084631fa90dd637b80e304560dd23f8c7f10f3126be2ab85ba826304c442549ab8ad216ea4d4c4ff0b3e4a824d0c6e1066a563c8be4969905e1f4c2fe43e5871e0eec39d83e492ab0eec39d82ef2669080e1b982028d3b3484522878a8d330e8c3d945e5871e3f0a13fc5e504fe4fd20cbc01b032d179e37d92150dae33aa2f1c8c9071914d60d1819f020a4552255cb1f0bc60754653414f829e01c416c8b94829f053c19686f3029e0cb436782390bce18a4255869d0a6a4da4098943b0d9e25a229ac5e7029e0cb428486990a6a326234cc14f065a11dc11c85e72b8a161c36789550d32268423c82529343085ca34469d8956148434e4955874251a234ec6cf029e0cb42f382392b8a14d41fb89688957053c03684aa8bcf01b40a785e7095712ac47d94688bcf1b142c3812b0a56179c0a7832d126a14d4215946708e25044334865d0cc634646828a891a5d14d67269468867f04ac9b4432d845601120a7c12d12aa01b42f28349126a19ec9b29373065a09c4135822b0dee17942c389a10c4e00dc360814f0d3a0a44217833f06ea16ec2118fc9218e435c4e18bfb0a6a045c5288663185126861ff9125043210ba477c8ef17d635aa497ccf309052206275888086b701b41ba42d5856e0d6a0fac1f500da0892066c67d0e6e496c1b787b50b5a03dc26380cd125e0fd435f82d5091924be45c85b9079649fa066c36f0b5a131c3da80f700da19f43a580b10066008445c8225079602a41ca80cc9237402436382868c170bac1cc829b0c1638a49e941e78b2a13ec5119563114220bc0f3490591162224420911b04791f2622b87c881d703ac8e88275273d23be5f58c1891af4bf424c444f817e44f215dc2bb22e1110e228844f0182110a466c69b12cd0c261ec813706122a52185c30b22cd231626c9272915f00bc00e8224898341442609056915752542a9489781c61f9a442c1e1177d220e1128f45233902ee37980ba9103111434f4869874253e2430c5cb16ea28da200c3d90801217e18382e7184a3d74804826b013e0f1421f880f8bd605d410689b101421282400d2fd093d06862c3813103424da234ec131084a4da210cc131043110c698c84310d391ece1838f5c8dc713ec37192d48d4b1d0c2768d1f0d491a762bf869c8f2f0c1c1e38f5c8d3b141c5ff41fb8de20f1c0fd40bb81765272343c1bf06791936134817680f3)) (q (ReplayFast.packedGroup 6 0x255a07cc3b9266903ce0178e4081d72a945ee40e58e1e1b2a06dc06d004d03660bc858126ee24b435e887d12920ca427940bba5ba4c92057c4631c41029e08f811d175d028e27e890481370f1c18383da812b00cc010822480f7350c3318cf080cb324c70140558b020bf2026cdf5045501261d289ba808f161405440418dae130a01fc0bf057a579201cc84d0ce9005e85480a523ee5652009c01d061e4024051400f89ee160c213400b810e12cc251912880130bdc70f9176800b040c4db40018002001473580091f5a05747ad81d90016013c4f29051209e41541f68457096a01b4074905900263fe407f80171df6061c25680991f52003c22380410b921de42ae90491056042a00bc0091f5a05747ad80051cd6013c000800b209e279482a81d920a20fb422b806d01d2004c7fc80ff010612d40d48067002e010401c803f239d01060048fad02ba3d6c0028e6b0002002c82789e520aa076482883ed08ae03a482c84b50496405c3e08803104e138a00bd0590002029c13a803f0496479c00b9017208a105420b81eb042500fe824825101d60a344ff40178496479c80b9045009217ec0f580168073138c81c88248027041409b813d0306063c2898efb001f12b420e4009a632001473580011ff200247ad818501fa002c827800f0052007403e8455090211e482a905920a203a41f6803920a201ac25a8001038648ac0718013116226f482691bf2089004e828905b154a004c84640398002003c00e807d08f24144035848120aa12d40748455021e00c4014802f0016413c7fc8f5b01fa06140d390570b92026477d8039209a107c1a880010016474c9b4939f08721c242c287050a9d00e604183a30a6646fc824904512a257da007c0010016413c7fc8f5b01fa06140d38083245a415c0078455090211e482a9051098203a42e4806b01323bec02681550382413429991bf2092479c822400fa45a415c7ad80010016413c0238ff9030a46dc98a8efb0332036c1f7905320b2405c82785fb0f2a414422c8ae2801711fc02989d5049655da004c103245a0014735806d0206455482b83f302060014735804f000201b48aa807d022e050c0ab85470a86416424080e302ca41542d8878d0b92205c3e98fe91801001603a81630f9e3d6c08180d920ae0014004815702aa4c6405d80d11ff24a2c87a8451209e414c23a8559111e4152004c00500ea036482b81631eb61f3c08180e120a200247fc800b001e0094289852907e6413c970803d07da01b409b83d900aa3bec0c383ef083a12b4829874b20a90096036813a801f070449d400b80ea0ffa004c07526321f3a002c07502c63d6c3e783070335000605c80bd000a1b0c0008efb01da39ac032818302c6163c7ad82ff00aa0c22000c00920ae287c82a85c9096e28ac06b8081001e13844128823105247a43d1800b03ca025c00080410072054480b8e6b04964124167809a801700fc7ad8025017a060c0c3800a807f287c82a800920ae172425b8a2b01ae00fc0c58099209e01eca99809680f7009450f90550182129c9859052804b01940128ff900f6061c77d407b8012001401283f31ff201940c181851eb6041c180813e804b001405e8307004a3bec076858e804b0014032818307064114042837f209a29cc0049057037201ec0128e6a80f7287c82a800920ae12dc515803901c901960328efb143e41540049057096e001451580d7017a172403d904d012a3eb404c80af209d026625695331f5101ee0049057143e415400280bd00f607941ea904901e61f3c086815480f7002482b8a1f20aa28ac3db87a480cb287c82a800920ae12dc00280d7017a03b40778e6b2092019403d8095209a0f5415381e50f3e300c04c4095821a0d2c0ad407b81da1f3a004c7fd012a00140768efb001200960c58f5b009e0842004c07b209e287c82a80ed1df612b40799049000a06ac5158fa90ede1de43c7882b12da416c012863d06fe07447d680091ff100960799049012a001436386c3017a37bc82683df07aa2b3401283551f5a052c55c409580f6413c5158a1f20aa060c04a8ff90ffa03cc07690491df6010c2568fa90ef220ac4b6905b0fe241341ef83d5054e262c63887ad096a11e482840958ffa060c03d904f1456287c82a80d701e603b48248efb095a3ea40b587770ef21f34415896d20b61fc4931904c80f700140d58a2b143e415406b84b91cd603cc076805320923bec04093af08fe414403584b50366053403d8f5b033200fc0b580950ede03e442b904d05521e6482d414d897239ac02980ed1df606cc23f80f3000a28ac12b863d029a3eb212bd049209a0f7c56341b3800a060c0c3818b1ff23d6c1808529278506ae0d581a9209a18f47d6416b800a1b1c36186c91bde09e46889044829b0014057c15d1eb601ee0368107136d003e50f84af20a9002e3238ff8800b002c50f905501ae01ec828806b096a053477d87fd000a413c2568043001e413482c87c9104e20948ed881923d202bc12b8aa50aae0742007c0f3209202045158a1f20aa035c15381ab0ef500163fe80f32092053477d8081143e415403d9051096a01ac00580d70182014c23f8005094e414c1fc92e9036610a42ab8ff90a52069c7ad88ad001e470c82d8781140627fa002c7fd01e6053477d807b20a2002c50f80050e6e) (q (ReplayFast.packedGroup 6 0x1f6ca9192f306d223020c6c1231fae1b343a391931426180c46d417382e61e743ea8831031a04949df418da5b624f20b9c0830102047c0c6413f85d205cc09f8a4100da254c18e8a0b03aa4b2c479413f80da0d5c1b6813f06e2151c1964371810e020c09f910d0ac2153451683a703aa236a09fc741108620ec0ea93a713ce0dec1b8808709fe163409f918f06d225821bdc0870a8e27d41b4813f12d50dc64fa81cd11b50db618e808706d224f409f892886af284c4a1835713f21d040ea81f111c10d5e99288350fb60da4a918970865b020c04387a1221a27d2174c17314b628cc50d808306d20ba44ba86e9298a162ca8c42e994c20da44ba82e914350c760918fd685d3020c2cf951882e705cc12b806d06d21d0436682e90c060c740ea88f91176236ca7088c0863b020c040818512ea459447242e9871e1d04174943500f50ba61c787410d9a50d40ea860311a90ab60bc8581073601fc0418087010202143a2897311361af46f48deb1b86134418e891501de03c4817425793d6198c5384173a7521cec036838f077622f4513825711e605e4ac0892d1f3a05cc1c4872f137a193c174425792a6020c040943520be282a11ac03519bd084e0f6890912fe12820f6c26b045e246c11a8656836300d40d8807b0cc6330412b8cfe8363198c10981ed006a0cb433282ad109e2d7416c81b0855b084c12b866516d6104c3a486af0c721bfc44584f10bfe081c690832c853f2cd402a8bd4842700d419686650cc632ec61386390426081c8f5836c842734845b441ed806a08ac33288b3065a0064115866316a231c43a484fd00aa320201ac22b006a07b41c386652992222c109829f16a20d5c5a9429f90820cb400c822b0cc601541338c80842707b41c380350456320c1ab807a83db08ac01a94c90cca198c6418b51003208ac1968213111621044448387006a099c0f68c1084cf542414f910c83db006437b822b072a0cb41ad89ad0b0e20141358213106e1f741c38035181e19043328371029653ec7db8bbd05ee099c19c83a3055a07b41178a870f7e0dec33487ef1f8e2a242cb83ae870f08ac01a82af8cc631fa01ac03503c20afa01ac1e1056e0e2c1c3908b003205d40f0822b065a0abc10986f704d600d41ad81850cc6342c27f814b1ee6527c2ec85f50c323efa1c5c1e106810e1e33181e100320e54196866516de33fc135900907120bd425f4371872a0e241c583a305ea45d2109c395142a084a157c32d0cca0abc319866300a20dc416c8d0286e319940288633065a339416c8cf486db01b45e843578db24694a1e42af8cc601b415786ff111620bc332836d168a2da459a835716d50db63b6832c855f1bfc445882f055e30dc67d8bdf1a120d5e17b859d22a10abe37f86651112446c1ab82af030a2eb49da8bd2855f0cb4115801900aa0e8437f88950ff6222c1b6940123d60bd461482af18550db6527832d0456081c2f986b510a60b3417a92712ad221fc4fb84fb184d0d5e5bc8b6f168a4ed45b5429f82ce121448d40a387420154640859101461b1caa241b1865a0064115918511162224420911b053e30c44b1896500aa30aca05906f156a2e3c33881b111210a7e1968be50cd231348c2888922364ee42cd858b1126215448583a52ba222543fd801903c655a416682a902ee27744ed91d082ef0e842c0829f1a6a05da12bc63906e1086690a889310aa1654a068889106e52dc44e82b51396095cacb84352609084e10c850d02f2084c464838a83430e54283850d02f20a440d088c886ab0edc99a434b83b622ea03ec07d01da067a134c0bf017a365a019c0330bda09a41a543518e8a2f9a1a5c65516c219621a4c2e710e50ca60a883259b9a1c4a18ec8f7070d029e0538abd02462a82184c66319f50c0e200844a837f1bc41c99473078e5194a2a81bf0a7e1cba163d2ab027e156c16342bb857a0aea180c30314ad098e01e826285ff1cd416ec2dd2b710bf639e944c859f038c37d42a781c61bfa151c65d03550a1e36c86f911262154a5b8595063a19c433795430b9509fe419875c84f32dfc8bb416b8cf605aa133c6db29d9095e36c8ad0806b161c01a4251869210fa10ac02f0e51084e046842e84231d0c49041e58b6a099a0d2c743034907663788cc683a30e844e441c5947a1accaa341b381c648520d5c31b138206ac63b836d05d61ad461281b30d7a1b1c1438f610d0257d40dcce2901e226e44c141b385b224047ae41ab836630844b783a50372339c0e281ab19c1071611183d3008a070c610896f1c62011c10381c50d8e0c047b08cdd179507160e187030726061c1608f5c838709ac35e95c1030d06e60d98c2112de01b45e5869d0c1d06cea4a830719ce183c70380e312de0e4c3f386690f8a31dc0d98ce10372565435c8f610c1d06e61c9896f0fce19a436a86fb112a1fec1eb82cd04be071430741b392de06ae44c88c683172404525418787260ed20c2cbd70cc62ff20b5c6eb0e7a51d4491415bab6a008a08dcf9308ca3dfa07ec39905d638bcafa40df8afa1ce4493811b298e4b0c07e409981be026208dc06d042a16bc2be811b0d8257220a8cab100324bc20a6c7931545032e065864a827f5404a7d4137a93e081c054410f8cf609fa086c8f7179e0112085c0f901a9041e17b86e281ff103c9e640fd89ea) (ReplayFast.packedGroup 6 0x95c1a38265971235f212bc10900ca088c52986e925ce1524110865d193a08ce0f08d70844335d40f08ca0835f1cdc16e406580ca4684032901100ca1a6c1f241a39a1a197c6bd417f80da554a032c0650b5604c402281738cfa41a406641318a6e51a2032c22302620e4ca32826501ba0c1c1e387372bde0cbc344949100c904c610d8044821304246bf410d82465012084c6631a25036650e878304fa4082056d50f0275021e55880e302a1021686b86092189020e2658362810309ac1d8900880ff1664337912080af015c03f888b054e02b403f888b222a015a03fc06d021a01fc084805701061e5c0d98081059d020e0848083040e043403f8057010a0f4c054805501b21bf2041c087010602b6056896481071f4c043805728fa020c00c894a81070434420808281b3210402b86ab0db604c2043c10d00fe1f4c08480570f2e06cc167911112b1020636c8a2c80ff01b4040807f01b1020603f80811082042404283d300ae01b42f881850696015449e82671285020e084808507a6020c0438055127a561c4a1407f80fe043608686650cc62432086c91f0cce278a03fc1090fa6020404280570726222488d83d300fe043402a94350152081c9f7831305ea40247ae817f074609bc325871f0cd238941b6410d810a015c04088950ff61f4c084810d040e214c05486c905ea1b1c18a839714dd043608487d30102015c1c9884106261acc086866313ae2774133887113c1043604180870ac628e2040c10d13a204340b98087010621043d0879b021202141e9808113ba01b44998a6500aa233a0b9c9e30cca2432086c663021a199c48f410d821a01b44a5410d9402021c04188410f421e6c084808507a602045328a3900aa239a084c10902e61974084c1af14d902160848057009a021402b810d230a29da086c057021a25dc36d80850212088437d410d80ae02140d980e30212043453b41318106021c2b18970821b0ef497589e6810b042444581a300da0b843cd81310e8a015c03f8083010e0204042894b14022994473858102f225cc6e1889b055a1af46f58de909a214344a493b3021a0a3450b41af8cbe278a0d1c88b00da068c10387d31bea015c115897728fa252a0d1c84100ae01343a280570106021c51c87a1140207c405441918ace009a098c04d00af04c40e9805682e7198c4f4413fa8e615a4a2a4131827e04264c78663134502b6331897680af015c05640ed80da0612056c8e70cc6233a02bc257027e3e2c0d1881100ae0784519405780da02b406c80570e6a02b40e6831d01d9015e02b806d1022068c0848191015a068c408806d00ae04240988173124a199c4f74109946625c44a18a4702120bdc51e8a1282e70e940b941918106021c53089750aca286a0b9c083010e158490995d0826323fc3338964821325c41d28a4681db244433389d081b323f4333893280af036436683070dda015c043808105fe03b41ca817281db020c043819101b21b3418386ed00af4bf4a508811015a51a402b86510a224f7a06cc0d900ae266c18386ed102202b4a3483950d9a01fc00e8031073e0f140ba807f0106021c08488d701aa3d4c4af80ed02c6395a084c175003a030429c40d9902203641b58083010e02048018f1702e208ca06cc0ad28d2015c13883070dda2044366807f25fa19449ef81090262144202bc0ad102201b41b58307072a155437686cd010e021483d92fd132a41fc02b901b0e96036452689190416061202bc08501023c0402b91d901b22984519859f1435068e05689030cce263a0c8c36b200505ce0c9901c81b3172483e40ad90d202b436682d702e61ba4a6d94dd11ae09ac06c837f13b105ce16b819110d202b43668081010a0cb40b981af03322764784837f0346127446b8c250dda55c20d1c0ad010200341d08085098e140c78381a306ca17242c382e980f6048c0c24199870206620b9c0ad10d20b5c19691250102064400686cd01b2101c8cd849f093a0ba420284d306da4f7c0cc83570706200437589e70efa05cc699812300da2fba1abc081010a3c3478487171e05036603f8c2504d62a1c4ec84d301b10cb60418081010a53fc3d5826b1dd50b5e0568081032221a41d08087010a3c144af838104d605c478d951b05ae068c1b6832d13563caa196c08701021c5c79684cd1e5217244f0865f14a90b5e0568081010e257c0428f0507023c6c0b8886900fe170479582ed06da3c441ea899d0b22267a0c8c0ad05ae06444af42ff86d63c5a16bc869015a0e8416b94db05fe101c24f840527be140c0c8819f273a161ca074191832221da17fc07f04d622dc40789d885af01fc24e8c2504d6276406cc17105d902b619680ad06ad02ce804826b061e0e241e580ca815b1ba438a809f074209d405680b300fe020c043808501b20bfc10d94dd1ffa0a247ff897b07960b5c8034357865a0e8404180870e7a2f9ca7c836d06ae278c4f0898f13ba15842c88845114e19749dc89e912ca0c1c80443578cbe198c5368a4d13464024183835686db27bc3318a76865b1cf41964357810625dc500953514710cb60c983a10d9a1c4a174d3690046142424f418d81be53720b9ceff1e621844792413f827e095cab98545010602040b9893725e623541b4916512d505ceab986cd02e6063469388ba831b55cc0b9818d106a))))) (q (q (q (ReplayFast.packedGroup 6 0x93c6de40e58e1a1c3c38386cd0d9e1b4409d8328807f1ae435b80d3007d028636686cf0da2379c0438dc4802f05846d7400f801e03940b5860e801f06ac43c831b001e080c072400f8356096c00b8131001e0c6c072878b035619a432e8c23014231e2098c223001e0a8c6764017a92a0392007c13101ca1cf418d822300da080c17e82e70f16525410f867f0d0203943668fa1072609ac6128385095203c400b81b9001e2502098cd21063502861d291d51142228c3e987e11c29027e04f80a10f660c1c5e79009116e05d410640e58356102c0d58223108e04c411580e503860c6a098c847035604c40b881b30356198c56d8cc103b631c20b8c847009a06aa098c84702620a9c444911b03560c6c331884f198201343d982d900aa0e8c6628b8f197d04d61d0893f10bd04c60d981aa825f0e4c3a1830705b209ac3d989c327fe50bc1d186dd11b2521c38d40e58356032e11a95bf003102ce0398d49068e5142045c26b072a039414e8c2505ca087c045891b011e02ca045c26b072a039414e821f184a0b9404580ca81cb0e54044809f014202cc065c17502e2032a04dc67d24b60ec2039c33b00e6019404d8131079a0f3c032929d0b0a01b41d081d1127e146447580d503ca34d44e686210279026e94e85850e72037c1ee867d091a1cb405885b50702171412f8395087501ce03980e501360064083c06d0c39026e0548073079e1ce406f80650135039605480730e72037c0328107079e026e1e3872f060e019403688af012a026c0c08511221e0394a394107820e02a4103949f0032311c9eb8ac2820f01cc19140bf86de01c2039c07301ba01cc1e68065253a0f3c39c82ed062101ce39c80df00ca0f74246929d24b619f439685b503ca01cc05f88b480cb0f6c13b81b100ca041c03686f10d6e1d6400c861c820f01b4374806518120edc032c3db04ee041c3788065025e527c1a1412f8de2041c032949f069d01961ed86bf0cfa194c1fa8107077606c437886ef0da61adc103804726e2121406f86fd111620bc420812f00ca4a5c2c5837724fd04be37e88890416198c1a785f3026a2dac2208b6c820f0f6c33e81b120d21ba40d880df0dde0f6c35f867d0ca643d437883f50efa0f5459689c30776088c0978427086e418c8a890e70c1a20b4a5695bd18ca041c6b443db8de20f6c1eec95500890f6e37482da87771ba41dd8d4907b609dc6a743db8dd21bbc1dd89c30362037c6a086f1187e34e40368be91a92176c22087d117090ef62c28858877706c439c806d0de21b4c35b86fd11161f4c1de8c3b17c60eeca3e43bd83621ce437880190b0a1adc42c83228777081c191804710b202a20d8c3bb12aa0ef436986fd11161f4c37883db036230eca3e82071a6e210403d80450d7e02a433e8653090a44344968d3e87b70eec1de86f10362271a1dec6f1077606c41de83db12aa01b40c28bf7177e24b40ed8aae87b70eec37881b1077a1b4ca3586fd11161f4c4178065125a0f6605490671585019668685a900c90ef63788955008a1b4c37e888b10820ef435f806d07b22fc433e880c87b31b4ca0c43bd8aae2554022821b05a90eee37482db07761afc361867d07ea194c24a83bd2a5a1ed445c85b90ba249fc38884f287ab1ba4a9d8d0687770eec37486ef13861bc43698b2d07aa34e462582f707b24b542ed8d6887b3341c20a8d6887ab1ba459686f107aa30fc62e8c55186a16341ec8515105a20fc8868e49090a0dbc63543d9882a31921eac6e907b22e2436986e90dde270c1dd8b2d07aa0f642ed82f70b1a4a8424286e906de0b6a1ecc6e91a921c541ec825708aa0ef21ecc3d527ee0eea1eac3bb0dd22cb437789c30da601ec68d83d50bb6362a1eac2f725aa10546c543bd8dd2152a1ddc6e900da30241dbc06d0dd22cfc374806d18122c0413bc6bf1ed907f60fe82c481b3287406c82771e1d0ed60f0807a87631cdc350872f17721cb21d7cbc11ac90e9e403852c873f0e541cf43179166323a143c6c905ea0c5a02bc057050d06d602b81b4872f015c274438b80ae22fa05ac05701690e1e02b85a68707015c9a3437b80ae46f21b8c05712b50db602b84e486cb015c97f436380ae47b21abc0570f090d2e02b8780865b015c908431d80ae1d3a17fc057113d098e02b91d0836706cc131840b04b6082c690875284b701b43d341b384b619940d986cf04c6011c3a18ff7065a222c88c88c684b706cc3a18665069506ce03687a701c601b4332825b0366222c17f862f024614044d9885f16bd096e1118cd70246096a131c31d040e1d0c13188710cca160c36780e30696088c2f3832d11150d2e2c186cf00da3e84599432d8c5e04741ca8fa11521098e18e82070446038c036832d04c6179c4458665166653dc5af426384ea1c0c17384271c0237dc6fe81a5047e36f41318df2865b0c7410380e300da140411186f70bce222c31787a9178d0c76103812d00da0bfc44582a685ff2c0432e86650c5e2d9c091839310e2334a170d0bf0842431a16ec5b30b8908461a3821117250b3e25892ec844307540e98c9a84230bf438a8211059e0882108c5cf0d9a29ac34d839304210b5e2a29506859f1c549d481088443042432e834704410ab6374918925da1a0c2e78e3d15c1005600a8966851b074c584426f8cca2d5212bc10900ca) (ReplayFast.packedGroup 6 0xe6c13280fb258228ec43d823481f703ec0c585be81f70994495822b147e068a077c413001d03b607d8169001e150c076813702e204a2076c0ed00da04c409b81690cca003c07d85170a864fac5be40ed82d204dc007806d01f603b45de8acf01de3274153888b12d2150c18b4137826e09920b4c16902e6074c0768c9c82e7000c07d816902e6160c076866503a638c45aa4173826e11542a841718a2e34fa0b4cb150cc62bba09bc0fb026e15140b481d315fa04a47079495157d05a607d81370a8a04a407683171c1e5254608413781da0a34648412980da03b40988bbc81f701b409480fb0263074c55540fb81f6525409480fb026208441194131825204240988b13157e0bdc1d28a3d161104c60768220825b039c131412981da326c0ea8ace81f703b407d8c9b194604a464e866516aa324407780ed015a1ecc5b28108825303b4650865f190103ee03680fb030a2c4c6bb812901da02fc0774129a8d601ea07dc0fb03b62c6a07dc0fb01da02b408480ef054e222488d81db162a199454c87b3208e2c2207dc0fb0cba076c58c40fb83b62c52077c0ed00ee006462840ed9bea03b40778955003204246288b150daa164a077c3e91afa0fa45c440ed80da0fa45fc801917ed03961b983e31f8d03261a28af2817f02b405f86bf054e222488d888d060e01b4072946928c60324077839301f503960548207054e222488d888b10821f4c072841105aa16fc11e86b309fe338a072c3930f6609ac37a83c5078600c488240bf80da02fc1c980ad054e222488d888d060e0394076946301de03ee1ae8fef28162ad432184a51a0903be3398a8b1a4903b605f8393015a038c3d9826b07460b9c43980c1016219a43f38a3681cb0e4c08480c90f6609ac1d188970cd202c417380c110e5032624d81a2817f000c05686f701520a9c4498855060e51a4208827305aa02fc36584f9120a16fa05fc003025a025445786c503f228344df88830e12154c43084db125d02b603680730e6e02b429b83c7065e57bc37889df0d1202a405f85bd000615fc7d081f6817f0f3429b81d9047e07ea056c0a900ee00640228073185e021c1f0407780ee0cac00c806d177e0bdc56986db2ba902660368bbe80ef002c039832b008a02a403b80878eda19f406f8871051e0a2c35280b080ef02a4005806d012a01dc300832b008a1cdc33e8173025210b434f92ad01d5002e195801900162ca488a888b0fa64b1c05040778656002c0228077010e0b640058099082102860368c0a813301dc19580450016021c40e832b122e01cc03680190f2a150c04c8137155d026603681db1c720612043c007065600645918d9b017e19f41d887b50b5a1afc07b84c707ea22e41e5921d0b6a076c6c3407786c20cac036801903a62aba005c32b0016011437b8087059a01dc0508227013219a4056844c81330cac00c86a30132074c5914099a6ca4f1cac440778656011400c800b00da021c1668aaf180a4b443a18076810f55a47ba87f880931fcc426835706ca01a4199400b8656021c36d800b009255a433487f9111a485431b9069001d002e03683a506560064704800f0c6e1f9c44e86710cde06b407380a9040e47ac5ec89470015021e1d286db00321bdc04c808700da2abc05082270c0e26ec22682cd015b081c32d40a1874a53940ff92068133006436d86fb11161f4c04c81db07b201b455740998db61bec44a87fb074a1f9c3378671163a0f5c0eb81c914921b6c37d888b0fa603b4a308262810f02a4103949f00ef076c076403f80da2eda00bc0e7035a098a001c0030d9a1b3c4044003800645aa005c66704c5000eaf9954108aa1c3438386cd0d9e1b4400b82430492093c01f80030276021c6e38dc91b4a00ec070816100ee02843b2913b0a9e47046e7934905620cac3e1922b1ba211d42eb4003802e093c22a870d0e0e1b3436786d10306000c00593191b4e0324082818f0a9e26dc6d185c709de36cc2418db90bae026497d84b31b6d002e00b824f0486000c6d68069049236ac01f84550e1a1ae435b86bd0e1e1c1c36686cf0da21aec9b18da9033e19e408b940f015a069c0778da70a9e171c07284ef1b72175c2c580fb0c5a18a44628471057a22c46d980d506be36c42fd85a106620ac461d8c510016157207dc6cd0da2490c6da860913860ebc071837502963182072cdad0d721adc0ee80e91b7211d423d91d91b6a18b46d982e30c1217ec65640038e1a1c3c0b081630006067498c8dc48007005c0b080e10306093c01f824908aa1c3c36686cf0da2503c0568ddb0a9e37c43b287670f1e47a40728105031e26dc6e08ddf0bf63ea49a88de51bc6173ca2d80030e9503960c1870d0e1e1b3c368950f1bb203ec0b440ad8e1a1c3c36786d12632191201fc70d0e1e1c1c36786d11b7a04c40b18de713f64c640564017807e03946d7870d0e1e1c1c36786d1002e058c0dd8325015b040c05640e59bfa1ae435b8245049600046f684791bf61824316870d0e1e1b344e183af01c60394402847f1bba37e40a585fb18c100fe3668dfd007e06ac122800102e2270c0ba89a482e337f40d586b90e0e01c4ad9817114b900fe0d5803f0d721adc122953914b906ae386870f0e0e36bc00b8163254a0c920bac6090c0e37ec26b8dfe82e303440608880802f005c6ee413182c2)) (q (ReplayFast.packedGroup 6 0x13342eb407980f207743748299023607dc9c983cb03c907de06f85b505b9046e08d80f505f907c684d845d212d046e2a285490235079606a88b52a3907762a48545262a046e06f86e90e7e0ab4a4a800304a502be08d8489015e389a08dc11b1c5507663318bf083af2bb43318b0c83a30abc64a4003800607f20e4c00316b5071e00188588387000c18541bb80065612037c00300dd06e60019332836b000c9bb41b3800627ca0d5c0031c61068e001856a833f000c3bf419d800649220c7c0032b7d062e001959482ff000ca1d417780063e820bac00307f505a6001840282a7000c389414180061b2a084c6e70fd900d62d8803511dd041e6c581d5164d03b67e881611d3d032e26483028133003c533910105c100fe00180cb007d011e00180190e0608d201fccdf008e026401f8c150006253c03b40998132011c01f8737039a02b204cc099082203b4023806d074a041c08482f714a2057490f4109910a0612083c00301da011cadf807681db0d0c04cc047007e026403b8c4700060e4c03b8c672232222488d80ed0282315a04cc003008e0464444911b0132319c62380ed0e06315a076c045241619dc5444099808e011404c805501da0b643ba40ed874a000c8d1870311dd0266527804700da011407686fb1112446c02a80bb020e302c04c8bf0820f47ac155927081db00fc023804517ce01b41d183a51eba302c364830d061e36ec1098a6e8133167c8be403f80e6011c07680a1008e03b401f804701da041c02380ed0132000c0238077001e03b40398119112a1fec444911b111620bc022956928264ee4166866903c2162c62681770176271c9cc87030c2503b60768073023222243ee888b0fa6042418b8e15187504260398119021a222a076c07302a5011e007957301da011c11589550212054e6338e171a9505460018fb882131b5411589550232222c3e9816911262154444911b1082054405d9419187627f4528810902a601ea0b4d2f128121ef20a8c00312aa08ac08c888b0dee043461d874514a2180c0a84047a212000c115804701da05a40ba953f0e4105d60079573045603b402380bb02d2255408c888b0fa605d496581c682eb0bdc36d89550456046444487dd0ed6224c42a911b111621040a992cb0739054e2c895d128162ad4a0683ab0752242c26f8383069620848e181530ac2157c3218505091505a64aa822b0232374c52880bb0456315ca3d8591071e1acc17a8648808f08ac0768955008e374c3e38207259602a2023d5730afe011c08b80ff0736261208cd185132104260018d2681ff141c2bf80a905e6143a023ccdf000656140018747073203b41158955001e1a4c3898353008e02ec10380ff0daa042457f94eb15e50426001874707321c4c02382070d2603b411591af293e30ea07fcb291a9603fc69240edaae608ac30e82ef0e8a55cc4aa822b1816003c08c8a3f180a467c4458889105e446c0768109030a1a3c05d866d17c62f640a4c40f25e2147208cd5730456301a084c00307321d1470280bb04561a4c5ec91bb17c503ee001839b0e8a0bac3479333017503b6001839b0e8a07c49998be3017646ec5ec40bb81f605a408c8c9d0176003c0768c8109ba326c094826e81f705a408c8c9d000604640b480fb0422042405d800f01da32440a48317155a56fc64d414981f61cf40a4416982d203ec97980ec82e7237c00741698176153407d87410293073407640e589f609fc99240bb81f61524036816908aa095c38a80fb0176151c0728bed17de2f845d88bb3029613ec29d883918e62f52072c0fb0292151c05d816908aa095c0728c4f188630e4091866521060f045a340e581f605242a380bb02d2115412b80e50cca080c5c340e58dc20bdc07285a50b4634cc0a59325024613ec0a2882d0f1a1f7c3ab816522ea0ce42ef85db01c20ea417f40e58e2a16ec07d874101da0e6c0a580e4829302ec22a8257023203ec6488c9b177a30442ca9327029102ee22a8257023202ec0ba81730b2a326a0bac11902ea03ea05dc11901f602ec0bac369192102ee22a8257023203ec0b98c9b177a02ec0a4c547062d02ee36f832b03ce4c9405d8123105e05248418851056a242c1d681df07ce06d20b9c36901f505a622a8257023203ec64e8d550a92151c6b88d3f00da2fdca70836918a104660b4811900da2fda0b8c26b19520e1428182c9016105a608c817e8253000c3814119823219940b8816902520bdc1d28a3d1aa904a60948c5082e305cc0b880fb0a8a35c20b9c1710252314469f812302e2500c6aa41718cca046209bc09f094104660f0817102d21c541e980fb1ae2354c5188129189e09ec17b8137029645d42a387b9134e1f7c3f181ff0fc2003c104820f0b4616943e9881511521fe48bb941307ae046405a8a3502c60dc418e843508d505c60b88b8702d205c40948b47074a0bdc07d91750a8a1f7c0a28b7c82e3000c07d873f077a03b20b4c00301f6042439a821101da05a45c883bd046505a613a85be826f07841d28a3100f6383ca9181230fa21f4c004911b0fee504c9dc83d7056606b4262813581ce0e1a07dc00301da04d4adf8d7101f604d40f08c9c826b000c094826501da08d438185be82532cf409485be82631a6444c412980da04a4a2c813501d904a607683a1127e217c6bd40fb81da) (q (ReplayFast.packedGroup 6 0x38da050cdf5007d027e0bc80ba80e704a402ac32300aa048c0054055a812002e03680190c3a0064036800b177e01546fa803f11c61eea005c06d0032015403983d300162edc5ec809f001e4fac53f409f854e222c417805500da00640a489c680ab063c039805500da17941b381850032028408c8bd91112446c07d8cd480ab01b4039801901424614444911b013e301c00c806d177e253402a885f017604545db409f80da006430e407f8cfa1bc41d8406f803208b202bc01918f5013644683a100320d747f78d01090e359a00cc6630031011e19f81408033011c064806f01460e4c02b80190cba21c40268c8d18fe32240988c8280af011c06480a300de063c0a78351046a320c0e8807f191a321c1838a89013e19ac641898b0176086402b40a3808e2554051406f808e0f4c03780a381921d34056406f80de01fc02380c9072621c40238d091a3a08d418386d90df6222c42080a30176027c0ed8afa814703241338a8a813f141c148406f808e03241c9887100de01fc04f804701920f4c02280a3242a222c42083a3263a059c32e8d051a32488c05d81db252a2bda051c0c90e2a027c1d1931d0f56036a04fc65d1a0a226468c406f80fe011c064806f0f660e8c32687e70cd231342f8809f01764f8ca92409f860e206c08e808127de02a203fc04701c601be01f85430469011e064804700da027c037865d0146198c03f8cf6814701cc184409f80e6198c04f851717bd027e32e806f0a2e50dc03fc74301920e4c18387b307460f141e1889711b2521a037c2a711161974026882f0fa601cc06481370cc601bc6468bbb190632242fe80a3159101be037820701c60a9c44581370cc601cc32e882f0fa6032403f89f117be34bc2fe831315f61ab404f87b30ffe309203fc04d026e05bc36a806f040e038c153888b026e198c32e80c9105e1f4c34885fd06261ac457b88cb15e20bec17c8419081a1ecc16c81e307462bd4938889700fe0aa40e7837a82df03241d082a70cc6197413a83070a2e0614a1b9423053d04de026865d01920c5c03d866301c601cc4e98cfb19ee1ecc1d181db27c62bac0a880ba80df032405488fb00de02ec0b78663026d05be0c780a880df05bc06480a9074201bc66f41378cba032405483a1054e01cc183813728c634bc2c8954519ed05be72880c88267222488d888b10821c648858bf281930134064412f8ae602ea090c3f3017504765da81a08193032415b81e105e103260c7806d00320a9c44587d30c2a02a410383190cc604740644115981606141d293e6820f103c00740e983320a6a028c1c922a900b64c4811500da30246b48051196200b46fa8c6505ee048453d80e903761a4c59392b71a9103a605d826b005a368436f8d8b015e19a432b84851ec217644d440af89fe288c8b988a102ce2104099891a80a301444c481b9035602bc2c18d48815f04540168da101d209ac0838b2702de02ec69180af05b22284a1686a9025e21b46324107831e06e2016c06d181200b40ce8106805b00b416d4121824205bc658838f13120b6c3a282eb04d6514a0b7c1e507a605bc090c989024232c409481b88243160409040798e8a01e20eec02f1441067659381dd0b0606740e98cb083bb07740f2c57d035626220eec0bb1a922c9c08e898905b634841038b7f0631063618381512012027c05d8167184a06348cb41b983c2362a0c6c7f70fea210488d8b4282a305e42c0826b00aa39f4ac184cf11ed04861cd815081d30e8c1d287b318c902be1c987d30cbe36746908871040e4fec6a44079872606e2028c06d181100b60458ba0802300440ee8121015e152400788c300a200b414a4051824200440ee80af0a92003c02888c2802304842d985b50a92065c00882bb14b900460088549032e0484028c8f10ee100462a4932b049a4c540ee80af001e1514008807901d2063459880512156410c79781e50ee6091c0f4907283cb1524007854503c901462a280110a92003c598805103cb103c059418d81d2152400780af03ba4c54995824d00f2004487790e300a206343518683171610dc5ce418d8c6a08743518683174903a62a280110a92003c05781dd262a4cac12680790e7e07940f880e900a2117478e84a721c208740c640e9a656093498a800f1e4240dc87280e9265652341238d0f20ca26d40d482a483cb118c59884571e4e40fc85084ad0ee607a4123906a80f3079403c846308ae3c9c81f8281214101e60f8807908ba3c84140903683cb07940fb8459213240cc1408f1e83ef42ac82182811e5d0796791909f050240ea0eec54911d9048605785490e7e4bb454781e50d4d02be057854500da063c09d40af8dd2173c9c9932b227602bc19380070b9e29ac26693c50dd24e4c27a81f6815f1ba42e7939314d613349e28549032e03d40fb4079a0620a0478e40159ca615647524011802a0044126932a802300442e981b4802315240ee8a8f0f120e4c2a2806d0896503c008800f024202bc2a2806d22461fa200ac07905ca01e400a85cd0dd24e4c94e8711250a0aec0fbc3cb01a900560fb873f018e03442d980150bad07de2a4800f0a8a07dc00d802d032e112c21488c30b9e1a6c53541f785760354466875a83cb0774127932a83bb15242a284270237230c00740798dd21cfc0ee82990722046c0fb8a6b00f2) (ReplayFast.packedGroup 6 0x2e61b98e3e816702c405c80b303c2305205dc1d3158502ce059847b005502e615f8c56816702c4a4a8c5907d2078460b40b189de1514057c0b100e100862a280b300e202e401080ae81731514003852908fa4d54059807108de14842c1842b03ba0ff40ab81b3069a5712059c545016300ac00540af8a5211f49aa846f28ce00740aa815703824062056c5510e7e15444e287048153115420d400f88da003a051c457001d028622e800e8137116c007409988be003a04ac465001d023e234800e811b1184007408988c6003a043c459001d020e233800e80ff10dc00740778aae1272039c575017501962bb80ba80b715e405d40578af602ea028c495017501160be80ba806b125c05d4029892202ea011c5b70175007e2c080ba803715fc05d400d8166352a001c00d0e6e000ca26400d800616b4a34400380221cdc00186f1079a037403f945513be324c45540038006007c00d94688007007c006839300061b0c378821510c5000e00181af00a20e4c00f800d01360ec4011869b0efa07cc14b4003836a007c00680110e6e16040e68065037e000a00fc00d00221cdc036801f018602f406883cb00521db40da817b006a0114aae95070d921b0c363872f0d361204954847b04a610244d840458052007c00880452a0e00443b6854700310116008801f079600a40da873700ca1cc42dc8588805300a43da94688053007c0618029119a0062014c01f07961a6c90e80c307621b0ca488711017a033c041914b071a00440d886c10e6e4c1c466802900da09c4441835b04a900a600f80110902541a00fc0110e6e01b400f80c501a61a2caac83c90d821afc0d8921d103e16f40e6857f089e06d46df82df2b6e0b2c01480f304da013c1024029aab200440d8857f036a1b0434583c900da0b2c136888304a5007e0088737008a324c02b9469036a016cacd80f101ea0e4400f8019001a1cdc3748705283e1dc4043807700e615a401440878e6e00440d1951a803f06d439b80112b3603c41c888dd07261a8407a800d0e4e0f1c01983810e0a2a3c0398077039a03a40e4801e80ef50cca1f4073801e060c039842715ae072489840738a4e149456b405b8e6e221c34d88cd00661cca02bc7b506de03dc4c1402983021ec40888028808b0114028c06d072624fa022d25b28d100d60c893ec805317bc0a0401f80da44ac028813d04a6007c162401b801a1df439b83f50d7e17b4162400d8e6e1a0c350800d008a4cf401a82cf134a090c190400d8d0600d402285470c0201b4046801b00520224047800702da04f4ae689391eb23e3c7cb8f65001a09f40f58112808b24d492d807300b500d649a80c7002202e427b868317310046008800b00de00d406f821a806b004403040338032021c3b68087074601e403b881b0016198c022803f0066015c2ca81db031a00d203bc077010e01e4abf839305ce348410f929b10e6002c04a81510cc6015c54f80bb007e00cc33480ae812b0c3c118408785ce021c0c783930e860b04a29837d0d4d021e17380770c7501e61cc8079037648fc17587452bea57b4a2984ed09ea0b0c08540818cc600ca03cc07700f21d1407e407980f201de03b826b00a901e6175874501f2020403b8055247e1114128860b27a6195c2f5807909d61262040d23f05d61d1413440778cba002a039c65f00ab0154016c6630017002c01640718016270a037c00b02710186005898880b7002c4f640578016341a02ac00b1a5901160058c8a807f002c68d403580162be2019c00b1a6100ae31a800e80471bc41e3832f13be1d8439b830707264c6c0da8261027e070c0c0401985b6002e01980a9006a006401182a71112446c071806d007e02543a180330056002c17980ff034a02ec04c8249015a1a84334806f297e104201ac0350031008e02a800a803300fc019802b003201dc1a1803f006601b402d80e300da00fc005802305e60114a3480cd086211fc19340238016008c022c02b006602fc005403f807e00ac0058033015201dc10f821700da00641c9804504d6015c030808705ce21cca298d830e120814187886b017e05c2030c81b12f1015e9f5803e808b00fc9f583930056011443d8071007e00cc054821f042e081c005806d0032301c05f815b0afe1124102403f80c20e4c005803f10f60c1c01980a9043e085c01581ab02ee02fc040805680c300ac0058033007e160c2bf80be80af00cc00c802b001600fc153889310aa003c0368743017e219ca31858b281a2bcc0ed8c84809b141c05d403380661bdc2a99575001500ce03993eb0056002c03983a1142a0064030858700da028405d804d04d6071c42f808b006607b40b883bf11de24c424284930232348421180b11116081c33487d3050e04ca026c0a10176002c039802b0b0e0114153830728c601340da8056814300ac0058073074228540a8850705260112039c02b0032284401a81e105a900d62a1800a805737d401f82ef0e8a0e3c0368355005624fc07c8d9680570bbc3a28355005600d43348ccc805701b40058df5007e4b2c054809505de1d141c781f5044a188c01583b91b2d00d60058df5007e4b2c03989550dee02a49f780350ec61042039c00b1bea01562a1803e8017002c28b833b00e6015400c831703a62bfa02ac05505c61d1405095f5114a13ac1cc8745247e)))) (q (q (ReplayFast.packedGroup 6 0x274026807f025e3f02053cbd317be2eb405980dc80c3315ca018d5a802302b405380950022036422184510262018474440d981b2063c05c806d04b9036605c806d031e047c3a8809501b200040a1815d0c123f220a1c15d1f81036698a806d0efa090412280d90532260208fc06d0172063c09d80950119029e03680b9031e04ec04a8011011a23d405383a50286047c07140ad81720254056415183c2038a097c7950ee204ba0a7c07922f5053606892d6829302bc06a40798b1a167c05f406f80f201ba0a1c0790299002e0b5800a827f01e4255413d80f20c0209cc0792ae1043e087800a826f01e44fb413380f2061a098c0790a0504ae03c8384824f01e47be411d80f21f2a08cc07916ed04563c5800a8227049c005411180f228da085c07916e1041603c9536820701e481440ffa656002a07ec701001503ee375800a81f301e465340f780f232ba079c07915b103a603c81d081c701e418b40df80f2322206ec0791775036e03c8c8681af01e464240d580f22a8a069c0791949033603c83d0819301e45df40c780f22f0a062c0791959027e03c8b40812f01e460a409180f22d6203ec07916ad01d603c8c1280c701e460d405980f232ca029c0791969013e03c8caa808f17e4031404381262bfa016c01f072a027c29840258e7a002a00cd33d00150016012806d00323a440b183591ede00140818173245a1e5498c92a500a60344090940f08950096005806d00323a440b1835900ea3dbc98c8547291a040c09d87090e16543a00cc00b00da031402c8f6f008615242a38479004a4554a0790c3020a00640168f19032a4072016c00b00da010c2a480c500b23dbc2a38025281e11e48619155020a006404883950a69006600590d326561c2400f8705135e1bac8688053003200b430290d48087002c03680c500b23dbc02780430a8a455409d81050b0a0e5403e4043801601b498a8f19018a01647b7854d0a5242ec02185230a4e013c4e790912bba035c06080bd032e3f14033932b21a6170c04390d12186114418187950dd6011c0c18033140a432c0298097097a0dfc3b7838b21650316005807900da03147b78143263240140d380c9018e152423f84792656434c17490bb218607840ef831703a2048c5e1920f03120ad41cb40c7818e002a064c00b0a8e031ea4a90fc818b002c08191550a8e4a9405e95dc80eb01d40b1835903363dba01fc0d10182034c265803e817f02fc00580791b1a1cf465586651736074c5f38b20817f002c6c6807b01de01b40c2949518be0bdc03d818505d2219205cc545001502be005854500f206146e5866303a62efa04ec547001502562a4800a812701e40e9831681170dac0054083a92a002a040cab30126026c4c9407181de219202fc59f0b222c2a020c02f115e0ae201fc98300650056020805f002a01c4041803f1cb101c687485592015005604780890029017e02f808f01123aa202fcebf010643b2020c05f063e0254020406f87260e5418040638bee4f22030d57b268642b404a90b280ab021c0418e8c806b0bf40054033809a031a005c00b00c100661d7859f0395002e005806f006600641c9826b006a02f41a44035950e19fc756844505da30941358ca9061e0e4c1c4822f017a027496b80351191010680a91070ab2440a01fceb70ab23afa016c4d300c50066005865d0032022c02a40198252002c0378019013e0e5401f4019872a00b400c803f84d600cc1c4402d82ce0204005802d007e01bc2c8803305b208bc54387b300e21214334804127fa158203bc4d300ed014e02990ca80f30fa403c408d9ee202bc7b4957b1ed602340508e1d1ede03d40f740af8112021c7b793431ed501e603c806080bf3b0c5828e5c80bb023c0508a5880b305747e24053a1a21564802402188de0164029805d0b0e02bc0038021131a04ac6df81dc8043008402c80af0dd602e4313405d815e00843758007109611bc2f4405980b2151c0104059804202bc2a2800302d61484292928700b2016c34380c680b3016402e916d25ad017616b802080b300842a29507004202bc3758545000611f40b5846f00da14a429083b300a6136c003805902b20c140a0862d061e089c02f405982fe10aa029c0210e7a52340108425015e151439e85210006541c02e833d021e4a1c063846f00da0164029801d09b602fc11381cd00bf4b5c064805f154e2aa455b8aa1173e50da02fc1d700be0312064c993011a024a062cac115763fac562405f85ee04243ef87e50fa620f496394fb128a2c82010c0af0016008426380c88043001c05780cd08de02fc11b80db09ea0354062805300be11ec06e8243004103763a1825901f20d6a06dc0cd08f613dc03083931c95033623d80af001645b484e890701934d9403740c7803604ba062c0af08f611dc06282390de6001c237884922da05d2062c23908de02fe315869b040102e634b81cc81631b14a7840818102002a057c47b015e11ec05840b38b2a0e940e240b18e7a000c059832b016201b423e80b9017e031400180c7177e302c0c28bf1074a4ed403f814b11a6228a063c0c7144a0742063c003018e32cc0e981cd1651031e0638ca503a6073458e40c782960bdc0ea8997074a073456940c5875e366c6c38c05195a165417b814b2b4502fe01581cd095502cea4a80b308fa) (ReplayFast.packedGroup 6 0x2e408e866500dd00ae027806d01720192014c0250a4e054a000c0b900520274000805f01ea13da014c09d00020094060802380ae566a000c09d0002009415040018002000c4d78025039a0274009813f023a01e403f802b21f5000604e80230066048400d8029007e00440128001016e054cadb837925ea050201fc023006643d40909319005e14a400f402980da008c019802900a23342011c04f0082135401f802309b202740098111027e01fc00790ff21f2023c75a40418022006c020805b0006360c04e90f509ee046c08994c28083011400185c280230094360851f013a01b405c804d0a42000c4d78063009e0044065805d023a004c015817700f204fc09e80b10082018410580658f5e0522008c04f00c6013436080b9000626bc28f809d0a161484364802f0f2a067c0a6801080c7009404e80570172186c02f4061a06a398c04d903c804314a400f8021064d01764d7801300f243ec878809b1d85007e02e801f05a50176169805d064d017e01280570d4d01560498b02802f041ca86400f801e19a400e8083022a0d0a007c06d002e003c025c0c90cc6037200bc00f00da1c54025801704ea0e9419586010cd2009434f86a10542015c02a83a7027206f4a83818f0172109c2ea813b01021994557404b801e01b419587150cd241a40c280b303b2029a00bc3a5001e19a403680250d420b341eb87f90fc2045459c814b06661844469400f802e017c3088607001e176c17b832b0dba180402587170662018443f88390a8203a2030c06509f203a403584ff003604bc7f2922b21f5012e00b804b05ee1f7c031404b802e012c007866900d207fc454806101c602e4074920b022a01f2030c2f70dba176c030887e80d3005c17b806280cb01840714063a2ea03a2030c4fb01d1005e02f80690096003c2ed82f70cde19c436e83a5002e569403980610fee21fc297806280bf012c00782f70cde19c403291530fd6017a032c00f00ca00ac2ed82f70dba03a403f861710ba07fc084406b81d213ec0354065801e176c17b86dd00ca01ae04e80e280cb03a427d887f0fbe0422025c665001f003c032866701ad003e032807500d6569400787d502ba45da007c6dd0ce219bc03280690c1a08a403595a50c22181c1d282f70ff2228c1eb93b9035a0b4405a88030cce0a0c14283130fae1f4440a87570a5e04040ae816103c20db41c3800f09fa1414054804b06f501ae1d2806a80eb0e9417b915300d71f7c3f087d30ff2529a032c66900ca045404840658cd201ac032406180c20f5a035c2f70cde19c436e866900d501ce0308a1880d70e9408a891d002e45d2032c1151715018e17b80e9074a19bc33886dd0cd219940318607066a005c08a891280c703a436e83a50cca176c17b866f0ce219a402f80690c22005cad2806307ae1fdc3fc87d310fe204c18a84f9004a045c07481d30246057c08a8b7b152e161c34f8dbf09b6003a031c66f01d21b741d286650ce2017c03480172b4a01860d4812c802f07fc3f088a90ff21c7400b83d680bf176c17b83a50dba0cd44d081ad0fc61f8442d87f90c2e0f5c035812c805b00b4a93400181fa000202bc24f000101561218000808308fc000402f8906046a016c5911791007e00f80a1011e388a00fce2b01323e2200ec0010116198c3328b450002022c32e866318660004045811900020454340803505ce009404586630e2a0e4c0bb86b5184a04cc00e821f0e4603c41bf80a50c7e0784616401d804a0e4c13581770d6a30941c481931c5100660578aa68003020c000401381d2042c6af4005a64a0542000c001003e00140ab8031003a056406880bd0186107c04a8019027e05ec1cf9468800300140ab802f00320564067823b01a200c4229801d0186107c00180eb0d2a0e7c001801f012a001484595032456107c0ac80c302ae00740188013005e0064067823b01a2114c0758001010a04442cf8057122a178a009c01f000a0564068801902ae00c4229802f019e08ec00e80bd0186107c0cd922b2a06422c04a8003075e03ac0008695010a21d41cf80130e222664039805f1621007e00c800500da43f40ac81570082033c173890e8023005403240058022001400f8715003201b402a806101d2038c0a5806329c216540ea920f1f8e03541d189af0059018e0c280f901a6176c072406180aa01b4008800503c2061403d82e91c1e0d0403040558022015404b805983c2315a02ac005003e004402a80e900ea038c0f386650cd2045404f4055802201b4029806d000a00440f0807b188a1d5432e820711d2348462d404f804a0732002c019013a013c221800513ca015423e80591f7e021c7e44059809e00144f28019013a0574046405580aa3f02002c019013a013c221800500c6431c044805880c7027405080a31f9242fc0ae8529011901667e090b70a5201560ae8f6a809f01b404e93550f0e25f4027800501122fd2027c06d013a4d543c3897d0032382c02a8bf4803f000c027801f0022078405f404f803e0044036804f00a707840c2404f803e004407f804f03c2358a027c01f013a03fc0278c6718821d54a49810d040e082c17a87f70cba2d3c4298c6c809f0274008801f1c1e0ed200fc0e9003e000c031401f80320044001806d0296014c02780c700b20bdc0ea85db01e60b1c00f80e501c6)) (q (ReplayFast.packedGroup 5 0x318409181e104f2001a00bc009003a002400a800d000a005ca8f8a69089a19743dc81ad098a0aa4073806700720cb200bc01505ee00141058023002e2dca011c2071a4200145744009802a00146cd800918d1000600082e88043000461e401f80022e0a00dc0011a8900660008d4c802700042a6400f8002004c21380150276003c049812501de011c7bf400f8026001456a8013001a002c041800f0006005409186631576004457d400f8002003a009c001002a010c0098af3002e0bdc0418ac28027074c0064007a806001a007c65d00a900360068013001e002c32e80de8027198c006400f800a198c06d400d800a031400580f70cbe035a002c00d00320054002800101c6000c0078308800b00340028019002a002609182f700e1001600c8015000a007c074800f01d2000c0f080951ac5001600080150032000c071800f1a76004c00080e3000600540c780090009003600080190006005400d8021003e0032010cd6b001e03a200fc1230dca0bdc27d814b028a1e343ef883902ca45d4084853b0a7a038421e83630ed22b2c01d803d0a36506a00dc0010032005400d800d81c6003c006401b802a0064001801b1ad6005400c800f01d2006e37282f709f6052c03f8145015500660418019012e02ec04b818f00b1006604180030cc6007461b400f801e0cda00ac015031e012c0e9875e802b014c02540138002024c5834011874a45dc3e887d322361f743fb9413277256941eb800f098a0aa40db80e70092384a004c00103c20ba2002c00122ee1f6441987d10fba052cad281d3160e00141ca818b00f5001e8bb87d30fee1f443ee911b2b4a00249dc9413074a051c26282b3026a0f5a000c001013a001c05c9507009e043c01a81270cc204f2003c007009e009400080fb01720274001810f0022006c46886a70d3e26bc03b80570d0a0054017819f061e4b5a008c0250002001c04e8011005214ac8b68155009e01b4353869f00ae1a14181801e800f013c0128001013a02e400180210e22113c009800724ee03c427b90a92b3613341448037010604aa009c0250172027407a8022800f000404e80fb017200842278003021e1894388833d00da009c019804f0022001c2199101099205a47b3803102fe02dc17a92d7019a28bc1f582070026198c08e4013809e01b405c802d01da04dc4e593e90031001e0128001013a02e4010844f0006043c31288d10e220cf403680270066013c02e8013023a00ac0938007010613fc2ee8105007e059c0a78843108221bc5d385e0807f000c0818a2f091e2502010c09d00da00a402780110a56032c23e916d02aa0082014c04f0052) (q (ReplayFast.packedGroup 2 0x600780050006003403680f91b0e00540008008801b01b40f0800c801f02540034003800a003c0018e10801f000c6cd400980220072002c06d0009001e0368007001651a400781290025001e0038003000a006400d800d002a020c01083370cd20454332801e800f000c0418015001a0014004801714c6) (ReplayFast.packedGroup 0 0xd000e0004005809528c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34121 : (runProg 6 (evenMask 217) (s34121,get4 s34121 0) p34121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h102 h107 h108 h114 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7355 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R Z4567 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5401,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6622 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z4706,Z1088,Z1088⟩,⟨(R u108 Z1862 108),(R Z5600 u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2855 120),Z6823,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4196,Z7834,(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5016,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u57 Z2097 57),(R (R (R Z5719 u102 102) u107 107) u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3107 108),(R Z6972 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z647,Z4364,Z647,Z647⟩,⟨(R u93 Z1487 93),(R Z5271 u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2384 126),Z5831,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,Z7151,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3670,(R Z7512 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R Z4602 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1736,(R Z5448 u114 114),Z1736,Z1736⟩,⟨Z2657,Z6740,Z2657,Z2657⟩⟩,⟨⟨Z290,Z3882,(R Z7716 u116 116),Z290⟩,⟨Z1129,Z4937,Z1129,Z1129⟩,⟨Z1923,Z5628,Z1923,Z1923⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6854 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4232 u114 114),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1328,Z5041,Z1328,Z1328⟩,⟨(R u108 Z2164 108),(R (R Z5739 u102 102) u114 114),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3246,(R Z7014 u116 116),Z3246,Z3246⟩⟩,⟨⟨Z703,(R Z4446 u114 114),Z703,Z703⟩,⟨(R u126 Z1546 126),(R Z5301 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2417,(R Z5862 u114 114),Z2417,Z2417⟩,⟨Z3470,Z7182,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7554,(R u1 Z41 1)⟩,⟨(R u84 Z999 84),Z4643,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,Z5472,Z1788,Z1788⟩,⟨Z2719,Z6759,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z4063,(R Z7748 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z4959,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z5656 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z6876 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4282,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1372,Z5209,Z1372,Z1372⟩,⟨Z2215,Z5766,Z2215,Z2215⟩,⟨(R u126 Z3303 126),Z7047,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4492 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1589,Z5347,Z1589,Z1589⟩,⟨Z2451,Z6034,Z2451,Z2451⟩,⟨Z3524,(R Z7250 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3794,(R Z7603 u116 116),Z87⟩,⟨(R Z1047 u29 29),Z4671,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1828,(R Z5494 u114 114),Z1828,Z1828⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6800,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4091,Z7797,(R u16 (R u7 Z339 7) 16)⟩,⟨(R u120 Z1217 120),Z4994,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2052,(R Z5687 u114 114),Z2052,Z2052⟩,⟨(R u57 Z3031 57),Z6900,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4323,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1421,Z5250,Z1421,Z1421⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5800 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3339,Z7112,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z4527 u102 102),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1654,Z5374,Z1654,Z1654⟩,⟨(R u57 Z2518 57),Z6206,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,Z7273,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7367,(R u1 Z7 1)⟩,⟨Z873,Z4582,Z873,Z873⟩,⟨Z1706,(R Z5406 u114 114),Z1706,Z1706⟩,⟨Z2623,Z6717,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3858,Z7673,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z4730,Z1105,Z1105⟩,⟨Z1893,(R Z5604 u102 102),Z1893,Z1893⟩,⟨(R u120 Z2859 120),(R Z6839 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4209 u102 102),(R Z7852 u116 116),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5021 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R (R Z5724 u102 102) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3202 126),Z6979,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z657,Z4424,Z657,Z657⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5278 u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2396 u102 102),(R Z5839 u114 114),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3427,(R Z7156 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7525 u28 28),(R u65 Z28 65)⟩,⟨Z932,(R Z4616 u107 107),Z932,Z932⟩,⟨(R Z1760 u102 102),(R (R Z5455 u102 102) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2661 u116 116),Z6745,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z297 u102 102),Z3886,Z7722,(R Z297 u102 102)⟩,⟨(R u7 Z1139 7),(R Z4943 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z5634,Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6860,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z472,Z4255,Z472,Z472⟩,⟨Z1340,(R Z5046 u114 114),Z1340,Z1340⟩,⟨(R u108 Z2177 108),(R Z5745 u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3256,Z7022,Z3256,Z3256⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4464,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1571,Z5309,Z1571,Z1571⟩,⟨Z2425,Z5966,Z2425,Z2425⟩,⟨Z3489,Z7209,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3753,(R Z7578 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),(R Z4649 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1797,(R Z5476 u107 107),Z1797,Z1797⟩,⟨(R Z2745 u61 61),Z6765,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4074,(R Z7753 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z4980 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),(R Z5661 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z6887,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4290 u114 114),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1378,Z5215,Z1378,Z1378⟩,⟨(R u108 Z2285 108),(R Z5777 u114 114),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3317,Z7055,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z761 16),Z4500,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u93 Z1594 93),(R Z5354 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2463 16),Z6118,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3547,(R (R Z7255 u28 28) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,Z7615,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R Z4677 u114 114),Z1056,Z1056⟩,⟨Z1837,Z5502,Z1837,Z1837⟩,⟨Z2825,Z6807,Z2825,Z2825⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4100 u114 114),Z7803,(R u16 (R u7 Z343 7) 16)⟩,⟨Z1222,Z5001,Z1222,Z1222⟩,⟨Z2061,(R Z5697 u114 114),Z2061,Z2061⟩,⟨(R u121 Z3045 121),(R Z6915 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4330,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1427,(R Z5258 u102 102),Z1427,Z1427⟩,⟨Z2325,(R (R Z5805 u107 107) u114 114),Z2325,Z2325⟩,⟨Z3353,(R Z7129 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z4539 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1658 u80 80),Z5380,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2548 121),Z6246,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3606,Z7278,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7383,(R u1 Z14 1)⟩,⟨(R Z885 u20 20),(R Z4590 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1724,Z5435,Z1724,Z1724⟩,⟨Z2632,Z6724,Z2632,Z2632⟩⟩,⟨⟨Z247,Z3862,(R Z7692 u28 28),Z247⟩,⟨Z1114,Z4925,Z1114,Z1114⟩,⟨Z1908,(R Z5617 u107 107),Z1908,Z1908⟩,⟨Z2866,(R Z6843 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z430 65),Z4215,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z5028 u107 107),Z1288,Z1288⟩,⟨(R Z2131 u107 107),(R Z5730 u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3209 126),Z6986,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z685,(R Z4428 u102 102),Z685,Z685⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5286 u114 114),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2404,Z5848,Z2404,Z2404⟩,⟨Z3443,Z7162,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7539,(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z4621,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5459 u102 102),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2665,Z6751,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z3935,(R Z7735 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z4947,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R Z5641 u114 114),Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z6866,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,Z4266,Z484,Z484⟩,⟨Z1358,Z5195,Z1358,Z1358⟩,⟨Z2204,(R Z5752 u102 102),Z2204,Z2204⟩,⟨(R Z3260 u125 125),Z7035,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4474,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,(R Z5318 u107 107),Z1578,Z1578⟩,⟨Z2431,Z5994,Z2431,Z2431⟩,⟨Z3501,Z7221,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R Z7590 u28 28),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4654,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1816 u107 107),(R Z5482 u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2764,Z6770,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),(R Z4080 u102 102),(R Z7760 u28 28),(R u71 Z331 71)⟩,⟨Z1196,Z4984,Z1196,Z1196⟩,⟨(R u71 Z2018 71),Z5667,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z519,Z4306,Z519,Z519⟩,⟨Z1386,(R Z5236 u102 102),Z1386,Z1386⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z5785,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3322,Z7061,Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z4515 u102 102),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1604,(R Z5363 u102 102),Z1604,Z1604⟩,⟨(R u108 Z2486 108),Z6142,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3563,Z7262,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3821,Z7624,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1067 93),(R Z4687 u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u108 Z1846 108),(R Z5587 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2843,Z6811,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z364 71),Z4114,(R Z7815 u116 116),(R u71 Z364 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5005 u102 102),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2074,(R Z5710 u102 102),Z2074,Z2074⟩,⟨(R u121 Z3057 121),Z6925,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4339,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1435 84),(R (R Z5262 u102 102) u114 114),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z5817 u114 114),Z2336,Z2336⟩,⟨Z3373,(R (R Z7135 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z827 1),(R Z4552 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1672 1),(R (R Z5384 u107 107) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2564,Z6426,Z2564,Z2564⟩,⟨Z3611,(R Z7285 u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,Z7495,(R u65 Z19 65)⟩,⟨(R u84 Z892 84),(R Z4594 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1732,Z5439,Z1732,Z1732⟩,⟨Z2651,Z6732,Z2651,Z2651⟩⟩,⟨⟨Z270,Z3868,Z7707,Z270⟩,⟨(R Z1125 u118 118),Z4929,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1919 u102 102),(R Z5621 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2913 120),Z6849,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u12 Z443 12),Z4227,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5032,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5734 u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6996 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4436 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1541 126),Z5294,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,(R Z5855 u114 114),Z2409,Z2409⟩,⟨Z3449,Z7175,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z7546,(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z4627 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1777,Z5465,Z1777,Z1777⟩,⟨Z2680,Z6755,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z318 71),Z4058,(R Z7742 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z4953,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z5649,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z6871,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4276,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1365 u28 28),(R Z5199 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2210 u44 44),(R Z5759 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3293 126),Z7041,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4484,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1582 93),Z5322,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2443,Z6010,Z2443,Z2443⟩,⟨Z3517,Z7232,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R (R Z7595 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4666,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1821,Z5489,Z1821,Z1821⟩,⟨(R (R Z2770 u118 118) u125 125),Z6774,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4086 u107 107),(R (R Z7768 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4990,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),(R (R Z5674 u107 107) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),Z6895,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4311,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1390,(R Z5241 u114 114),Z1390,Z1390⟩,⟨Z2310,(R Z5794 u107 107),Z2310,Z2310⟩,⟨Z3328,(R Z7093 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4520 u102 102) u107 107),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1633,(R (R Z5367 u102 102) u114 114),Z1633,Z1633⟩,⟨Z2507,Z6170,Z2507,Z2507⟩,⟨Z3569,Z7267,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3825,(R Z7641 u116 116),(R u84 Z183 84)⟩,⟨Z1079,(R Z4692 u114 114),Z1079,Z1079⟩,⟨(R u108 Z1853 108),Z5594,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2851,(R Z6816 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R Z386 u80 80),Z4119,Z7826,(R Z386 u80 80)⟩,⟨(R u57 Z1244 57),(R Z5010 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,(R Z5715 u102 102),Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6957 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4348 u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1479 93),(R Z5267 u102 102),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2346 u125 125),Z5822,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,Z7146,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z847 65),Z4559,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5395,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2573 54),(R Z6538 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3616,(R Z7322 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7356 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4568 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5402,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2617,Z6713,Z2617,Z2617⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,Z7654,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1089 54),Z4708,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1867 u116 116),(R Z5601 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2856 120),Z6826,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4203,(R Z7835 u116 116),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5017,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),(R (R Z5720 u102 102) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u108 Z3116 108),Z6973,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z652,Z4366,Z652,Z652⟩,⟨(R u93 Z1490 93),Z5272,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2386 126),Z5833,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,Z7152,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,Z7516,(R u65 Z25 65)⟩,⟨Z907,(R Z4604 u107 107),Z907,Z907⟩,⟨Z1740,Z5450,Z1740,Z1740⟩,⟨Z2658,Z6741,Z2658,Z2658⟩⟩,⟨⟨Z294,Z3883,Z7718,Z294⟩,⟨(R u7 Z1132 7),Z4939,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,Z5630,Z1925,Z1925⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6856,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u12 Z456 12),Z4248,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1336,(R Z5042 u114 114),Z1336,Z1336⟩,⟨(R u108 Z2166 108),(R (R Z5741 u102 102) u114 114),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3247,Z7017,Z3247,Z3247⟩⟩,⟨⟨(R Z704 u80 80),(R Z4447 u114 114),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1553,(R Z5302 u114 114),Z1553,Z1553⟩,⟨Z2418,Z5954,Z2418,Z2418⟩,⟨Z3472,Z7185,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z7559 u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),Z4644,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,(R Z5473 u107 107),Z1790,Z1790⟩,⟨(R u54 Z2722 54),Z6761,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z324 71),Z4064,(R Z7749 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z4960 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),(R (R Z5657 u102 102) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z6881 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4283,Z493,Z493⟩,⟨Z1373,Z5210,Z1373,Z1373⟩,⟨(R u108 Z2279 108),(R Z5768 u114 114),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7048,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4494,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1590 93),Z5351,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2452 u107 107),Z6038,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3525,(R Z7251 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z7605,Z88⟩,⟨(R Z1049 u29 29),(R Z4673 u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1830,(R Z5495 u114 114),Z1830,Z1830⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6803,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4092,Z7798,(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),(R Z4996 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2053 u56 56),(R Z5693 u114 114),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3032 57),Z6903,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z4325 u102 102),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R u84 Z1422 84),(R Z5252 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5801 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3341,Z7113,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4531 u102 102) u114 114),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1655 u80 80),(R Z5376 u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2524 57),Z6210,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3577,Z7275,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,Z7372,(R u1 Z11 1)⟩,⟨Z882,Z4583,Z882,Z882⟩,⟨Z1712,(R Z5407 u114 114),Z1712,Z1712⟩,⟨Z2625,Z6718,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3859,Z7675,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,Z4732,Z1107,Z1107⟩,⟨Z1894,(R Z5606 u102 102),Z1894,Z1894⟩,⟨(R u120 Z2860 120),(R Z6840 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4210 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5022 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R Z5725 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3203 126),(R Z6980 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 Z663 16),(R Z4425 u102 102),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5279 u107 107) u114 114),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2401,(R Z5841 u114 114),Z2401,Z2401⟩,⟨Z3430,Z7158,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7526 u28 28),(R u65 Z29 65)⟩,⟨Z935,(R Z4618 u107 107),Z935,Z935⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5456 u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R Z2662 u116 116),(R Z6746 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),Z3899,(R Z7725 u116 116),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),Z4944,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1934 54),Z5637,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z2940 57),(R Z6861 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,Z4256,Z473,Z473⟩,⟨Z1341,Z5047,Z1341,Z1341⟩,⟨Z2187,(R Z5746 u102 102),Z2187,Z2187⟩,⟨Z3257,Z7024,Z3257,Z3257⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4466,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1572,Z5315,Z1572,Z1572⟩,⟨Z2427,Z5974,Z2427,Z2427⟩,⟨Z3491,(R Z7213 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z61,Z3754,Z7582,Z61⟩,⟨(R u84 Z1008 84),(R Z4650 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1813 u107 107),(R Z5479 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2757,Z6766,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),(R Z4077 u102 102),(R Z7754 u28 28),(R u71 Z328 71)⟩,⟨Z1177,Z4981,Z1177,Z1177⟩,⟨(R u71 Z2012 71),(R Z5662 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6888,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4291 u114 114),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1379,(R Z5216 u114 114),Z1379,Z1379⟩,⟨(R u108 (R Z2289 u107 107) 108),(R Z5778 u114 114),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3318,Z7056,Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),Z4506,(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨(R u93 Z1595 93),(R Z5357 u114 114),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6126,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3548,(R Z7256 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R Z7616 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1058 93),(R Z4678 u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1840 u44 44),Z5504,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2836,(R Z6808 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),Z4102,(R Z7806 u116 116),(R u7 Z344 7)⟩,⟨(R u120 Z1223 120),(R Z5002 u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2062 120),Z5701,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,Z4331,Z621,Z621⟩,⟨(R u84 Z1429 84),(R (R Z5259 u102 102) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2330,(R (R Z5806 u107 107) u114 114),Z2330,Z2330⟩,⟨Z3357,(R Z7130 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),(R Z4547 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5381,Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6270,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3608,Z7280,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3654,Z7385,(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R Z4591 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1726,Z5436,Z1726,Z1726⟩,⟨Z2634,Z6725,Z2634,Z2634⟩⟩,⟨⟨Z261,Z3863,(R (R Z7695 u28 28) u116 116),Z261⟩,⟨Z1116,(R Z4926 u102 102),Z1116,Z1116⟩,⟨Z1909,(R Z5618 u107 107),Z1909,Z1909⟩,⟨Z2868,(R Z6845 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z431 65),(R Z4217 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5029,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2136,(R Z5731 u102 102),Z2136,Z2136⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6990 u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z687,Z4430,Z687,Z687⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5288,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2406,Z5849,Z2406,Z2406⟩,⟨Z3445,(R Z7165 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,Z7541,(R u65 Z33 65)⟩,⟨Z943,Z4623,Z943,Z943⟩,⟨Z1765,(R Z5460 u102 102),Z1765,Z1765⟩,⟨Z2668,Z6752,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z308 7),(R Z3939 u107 107),(R Z7736 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),Z4948,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),(R Z5642 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z6867 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z485,(R Z4271 u102 102),Z485,Z485⟩,⟨(R Z1362 u28 28),Z5196,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2206,(R Z5753 u107 107),Z2206,Z2206⟩,⟨(R Z3261 u125 125),Z7037,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),Z4476,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u29 29),Z5319,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2435,Z5998,Z2435,Z2435⟩,⟨Z3503,Z7222,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R Z7591 u28 28),(R u65 Z65 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4656,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1817 u107 107),Z5483,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6771,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4082,(R (R Z7761 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z4985 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),Z5668,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨(R Z540 u76 76),Z4307,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1387,Z5237,Z1387,Z1387⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5789 u107 107),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3325,Z7062,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4516 u102 102),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1606,(R (R Z5364 u102 102) u107 107),Z1606,Z1606⟩,⟨(R u108 Z2491 108),Z6158,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3564,(R Z7263 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3822,(R Z7625 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R Z4688 u114 114),Z1072,Z1072⟩,⟨Z1848,(R Z5589 u107 107),Z1848,Z1848⟩,⟨(R Z2847 u56 56),Z6812,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4115,Z7818,(R u71 Z366 71)⟩,⟨(R u120 Z1228 120),(R (R Z5006 u102 102) u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2075 120),(R (R Z5711 u102 102) u114 114),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z629,Z4342,Z629,Z629⟩,⟨(R u84 Z1438 84),(R Z5263 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2342 u125 125),Z5818,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7137,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R Z4554 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1674 1),(R Z5389 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2567 54),(R Z6442 u116 116),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3613,(R Z7290 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z7502 u28 28),(R u65 Z20 65)⟩,⟨Z895,(R Z4595 u107 107),Z895,Z895⟩,⟨Z1733,Z5442,Z1733,Z1733⟩,⟨Z2652,Z6735,Z2652,Z2652⟩⟩,⟨⟨Z271,Z3875,(R Z7710 u116 116),Z271⟩,⟨(R Z1126 u118 118),Z4930,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1920 u102 102),Z5625,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2914 120),Z6850,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u12 Z444 12),Z4228,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1322,Z5034,Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5736 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7003,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z700 u80 80),Z4438,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1542 126),Z5297,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2411,(R Z5856 u114 114),Z2411,Z2411⟩,⟨Z3452,(R Z7178 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,Z7547,(R u1 Z38 1)⟩,⟨Z969,(R Z4628 u114 114),Z969,Z969⟩,⟨Z1779,(R Z5467 u114 114),Z1779,Z1779⟩,⟨(R (R Z2688 u20 20) u56 56),Z6756,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4059,(R Z7743 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z4955 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R Z5653 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z6872 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4278 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1366 u28 28),(R Z5202 u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2212 u44 44),(R Z5760 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3294 126),Z7042,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4486,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1583 93),(R Z5341 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2448 u107 107),Z6018,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3519,Z7241,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R Z7596 u28 28),(R u65 Z69 65)⟩,⟨Z1023,Z4667,Z1023,Z1023⟩,⟨Z1822,Z5490,Z1822,Z1822⟩,⟨(R Z2771 u125 125),Z6776,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4087 u107 107),(R Z7780 u116 116),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u84 Z1209 84),(R Z4991 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,(R Z5675 u107 107),Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z6896,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4318,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨Z2313,(R (R Z5796 u107 107) u114 114),Z2313,Z2313⟩,⟨Z3333,(R Z7097 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z774 16),(R Z4521 u102 102),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1637,(R Z5368 u102 102),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z6178,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7269,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3830,(R Z7646 u28 28),(R u84 Z186 84)⟩,⟨(R u54 Z1080 54),Z4696,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u108 Z1855 108),Z5597,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2852 120),Z6817,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z387,Z4120,(R Z7830 u116 116),Z387⟩,⟨(R u57 Z1245 57),(R Z5011 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2086 57),(R Z5716 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6961 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z637 93),Z4350,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1481 93),(R Z5268 u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2347 u125 125),(R Z5824 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z7147,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),Z4562,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5396,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z6542 u28 28),Z2576,Z2576⟩,⟨Z3619,Z7326,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R Z7357 u28 28),(R u1 Z5 1)⟩,⟨Z859,Z4570,Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5403 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6714,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3841,Z7661,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1092 54),Z4714,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1871,(R (R Z5602 u102 102) u114 114),Z1871,Z1871⟩,⟨(R u120 Z2857 120),Z6832,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4204,Z7836,(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5019,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),(R (R Z5721 u102 102) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3119 u116 116),Z6976,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u16 Z653 16),Z4422,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5275,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u126 Z2390 126),Z5837,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,Z7153,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R Z7520 u116 116),(R u65 Z26 65)⟩,⟨(R Z915 u114 114),(R Z4614 u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1753,Z5453,Z1753,Z1753⟩,⟨Z2659,Z6742,Z2659,Z2659⟩⟩,⟨⟨(R Z295 u102 102),Z3884,Z7720,(R Z295 u102 102)⟩,⟨(R u7 Z1135 7),Z4940,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u54 Z1927 54),(R Z5632 u114 114),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6857,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z459,Z4251,Z459,Z459⟩,⟨Z1337,(R Z5043 u114 114),Z1337,Z1337⟩,⟨(R u108 Z2173 108),(R (R Z5742 u102 102) u114 114),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3254,Z7019,Z3254,Z3254⟩⟩,⟨⟨Z705,Z4450,Z705,Z705⟩,⟨Z1560,Z5303,Z1560,Z1560⟩,⟨Z2420,Z5958,Z2420,Z2420⟩,⟨Z3475,Z7202,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7568 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),Z4646,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,(R Z5474 u107 107),Z1791,Z1791⟩,⟨(R u54 Z2729 54),(R Z6762 u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z325 71),Z4070,(R Z7751 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z4962,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z5658 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z497 12),Z4286,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1375,(R Z5211 u102 102),Z1375,Z1375⟩,⟨(R u108 Z2280 108),(R Z5774 u114 114),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7050,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4496,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1591 93),(R Z5352 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2453 u107 107),Z6102,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3545,(R Z7252 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3799,(R Z7610 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1051 93),(R Z4675 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1831,(R Z5497 u114 114),Z1831,Z1831⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6804 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4095,(R Z7801 u116 116),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),Z4997,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2054 u56 56),(R Z5694 u114 114),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4327 u102 102),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1424,Z5253,Z1424,Z1424⟩,⟨(R Z2321 u61 61),(R (R Z5802 u107 107) u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,(R Z7116 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4532 u102 102) u114 114),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1656 u80 80),Z5377,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2544 121),Z6214,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3578,(R Z7276 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z7375 u116 116),(R u1 Z12 1)⟩,⟨Z883,Z4584,Z883,Z883⟩,⟨Z1720,(R Z5432 u102 102),Z1720,Z1720⟩,⟨Z2626,Z6719,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3860,(R Z7676 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z4921,Z1108,Z1108⟩,⟨Z1895,(R Z5607 u102 102),Z1895,Z1895⟩,⟨Z2862,(R Z6841 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z427 65),(R Z4211 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5023 u107 107) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2126 121),(R (R Z5726 u102 102) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z6981,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4426 u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5284 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2402,(R Z5842 u114 114),Z2402,Z2402⟩,⟨Z3433,Z7160,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R (R Z7529 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R Z4619 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1762 u114 114),(R Z5457 u102 102),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2663 u116 116),Z6748,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3915,(R Z7733 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),Z4945,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,(R Z5638 u114 114),Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z6863,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z476,Z4262,Z476,Z476⟩,⟨Z1352,Z5052,Z1352,Z1352⟩,⟨Z2200,(R Z5748 u102 102),Z2200,Z2200⟩,⟨(R Z3258 u125 125),Z7026,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4470 u102 102),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1574 u29 29),(R Z5316 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2429,Z5978,Z2429,Z2429⟩,⟨Z3498,(R Z7217 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7588 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1010 84),(R Z4651 u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1814,(R Z5480 u107 107),Z1814,Z1814⟩,⟨Z2758,Z6767,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),(R Z4078 u102 102),(R Z7756 u28 28),(R u71 Z329 71)⟩,⟨Z1182,(R Z4982 u107 107),Z1182,Z1182⟩,⟨(R u71 Z2013 71),Z5664,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6889,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z509,(R Z4292 u114 114),Z509,Z509⟩,⟨Z1381,Z5218,Z1381,Z1381⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z5782,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3319,(R Z7058 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),Z4508,(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨Z1597,Z5358,Z1597,Z1597⟩,⟨(R u108 Z2481 108),(R Z6130 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3550,Z7258,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3808,Z7618,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1060 93),(R Z4679 u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1843 u44 44),Z5505,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2839,Z6809,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),Z4104,Z7809,(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),(R (R Z5003 u102 102) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2064 120),Z5704,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3048 121),(R Z6922 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z623 u29 29),(R Z4334 u107 107),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u84 Z1431 84),(R Z5260 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2332,(R Z5810 u107 107),Z2332,Z2332⟩,⟨Z3359,(R Z7131 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),(R Z4548 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5382 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z6362 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3609,(R Z7281 u116 116),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R Z7390 u116 116),(R u1 Z17 1)⟩,⟨(R Z888 u20 20),(R Z4592 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1729,(R Z5437 u114 114),Z1729,Z1729⟩,⟨Z2635,Z6728,Z2635,Z2635⟩⟩,⟨⟨Z268,Z3864,Z7699,Z268⟩,⟨Z1119,Z4927,Z1119,Z1119⟩,⟨Z1911,(R (R Z5619 u107 107) u114 114),Z1911,Z1911⟩,⟨Z2877,(R (R Z6846 u28 28) u116 116),Z2877,Z2877⟩⟩,⟨⟨Z436,(R Z4218 u107 107),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5030 u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5732 u102 102) u114 114),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3211,(R Z6993 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z695,Z4432,Z695,Z695⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5291,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2407,Z5852,Z2407,Z2407⟩,⟨Z3446,(R Z7170 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z7543,(R u65 Z34 65)⟩,⟨(R u84 Z947 84),Z4624,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1767,(R Z5462 u102 102),Z1767,Z1767⟩,⟨Z2669,Z6753,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z316 7),Z3967,(R (R Z7739 u28 28) u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z4950,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),Z5646,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6868,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z486,Z4274,Z486,Z486⟩,⟨(R Z1363 u28 28),(R Z5197 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R Z5754 u107 107),Z2207,Z2207⟩,⟨(R u126 Z3291 126),Z7039,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4478 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1580 93),Z5320,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2437,Z6002,Z2437,Z2437⟩,⟨Z3505,Z7224,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7592 u28 28),(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4659,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1818,Z5486,Z1818,Z1818⟩,⟨(R (R Z2767 u118 118) u125 125),Z6772,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4083,(R Z7762 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4986,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2021 71),Z5670,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),Z6893,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4308,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1388,Z5239,Z1388,Z1388⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z5790 u107 107) u114 114),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z4518 u102 102) u107 107),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R u16 Z1614 16),(R Z5365 u102 102),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u108 Z2497 108),(R Z6162 u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3566,Z7265,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R Z7633 u28 28),Z141⟩,⟨Z1076,(R Z4690 u114 114),Z1076,Z1076⟩,⟨(R u108 Z1849 108),Z5590,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2848 u56 56),Z6813,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4116,Z7824,(R u71 Z367 71)⟩,⟨Z1235,(R Z5007 u102 102),Z1235,Z1235⟩,⟨(R u120 Z2076 120),(R Z5712 u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3069 u107 107),(R Z6949 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u93 Z631 93),Z4343,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1443 u76 76),(R Z5264 u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2344 u125 125),Z5819,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,Z7139,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),(R Z4555 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),Z5390,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2570,Z6470,Z2570,Z2570⟩,⟨Z3614,(R Z7292 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,Z7506,(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R Z4596 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1734,(R Z5443 u102 102),Z1734,Z1734⟩,⟨Z2655,(R Z6738 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z285,Z3880,Z7712,Z285⟩,⟨(R Z1127 u118 118),(R Z4931 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1921 u102 102),(R Z5626 u114 114),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2924 120),Z6851,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4229 u114 114),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1325,(R Z5036 u114 114),Z1325,Z1325⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5737 u102 102),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7009,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z701 u80 80),Z4439,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1544 126),(R Z5298 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,(R Z5858 u114 114),Z2412,Z2412⟩,⟨Z3454,Z7179,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7549,(R u1 Z39 1)⟩,⟨(R u84 Z997 84),Z4630,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1782,Z5468,Z1782,Z1782⟩,⟨(R (R Z2689 u20 20) u56 56),Z6757,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4060,(R Z7745 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z4956,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),(R (R Z5654 u102 102) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6873,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4279 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1368,Z5204,Z1368,Z1368⟩,⟨(R Z2213 u44 44),Z5761,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7043 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4490 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1586,Z5344,Z1586,Z1586⟩,⟨(R Z2449 u107 107),(R Z6022 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3521,Z7242,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3792,Z7598,(R u65 Z70 65)⟩,⟨(R Z1044 u29 29),Z4668,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1824,Z5492,Z1824,Z1824⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6777 u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4088 u107 107),Z7782,(R u7 Z337 7)⟩,⟨(R u120 Z1212 120),Z4992,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2041,(R Z5679 u107 107),Z2041,Z2041⟩,⟨(R u57 Z3029 57),Z6898,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4320,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1392,(R Z5247 u102 102),Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5797 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3334,Z7101,Z3334,Z3334⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z4523 u102 102),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1639,(R Z5369 u102 102),Z1639,Z1639⟩,⟨(R u57 Z2512 57),(R Z6194 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7270 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3833,(R Z7647 u28 28),(R Z189 u76 76)⟩,⟨Z1082,Z4702,Z1082,Z1082⟩,⟨Z1857,(R Z5598 u102 102),Z1857,Z1857⟩,⟨(R u120 Z2853 120),(R Z6819 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4191,Z7831,(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),Z5013,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2089 57),(R (R Z5717 u102 102) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6965,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4352,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1484 93),Z5269,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2377 126),(R Z5826 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,Z7149,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z851 65),(R Z4565 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R Z5397 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2579 54),(R (R Z6562 u28 28) u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3620,Z7337,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7364,(R u1 Z6 1)⟩,⟨Z864,Z4576,Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5404 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6715,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,Z7667,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z4716,Z1103,Z1103⟩,⟨Z1879,(R Z5603 u102 102),Z1879,Z1879⟩,⟨(R u120 Z2858 120),Z6833,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4206,(R Z7846 u116 116),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5020,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2115 121),(R (R Z5723 u102 102) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),Z6977,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 Z654 16),Z4423,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5277 u107 107),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2393 126),(R Z5838 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,Z7155,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R Z7524 u28 28),(R u65 Z27 65)⟩,⟨Z917,(R Z4615 u107 107),Z917,Z917⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5454 u102 102),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R Z2660 u116 116),Z6743,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z296 u102 102),Z3885,(R Z7721 u116 116),(R Z296 u102 102)⟩,⟨(R u7 Z1137 7),(R Z4941 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,Z5633,Z1928,Z1928⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6858,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z460,Z4254,Z460,Z460⟩,⟨Z1339,(R Z5045 u114 114),Z1339,Z1339⟩,⟨(R u108 Z2175 108),(R Z5743 u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3255,(R Z7020 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4462,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1563,Z5308,Z1563,Z1563⟩,⟨Z2423,Z5962,Z2423,Z2423⟩,⟨Z3488,Z7208,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,Z7572,(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),Z4647,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1794,(R (R Z5475 u107 107) u114 114),Z1794,Z1794⟩,⟨Z2735,Z6763,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),Z4072,(R (R Z7752 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z4979,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),(R Z5659 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4289 u114 114),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1377,Z5214,Z1377,Z1377⟩,⟨(R u108 Z2282 108),(R Z5775 u114 114),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3306 126),(R Z7051 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z754 u80 80),Z4498,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u93 Z1592 93),Z5353,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3546,(R Z7254 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3800,Z7612,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1054 93),(R Z4676 u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1834,(R Z5498 u114 114),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6806,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4099 u114 114),Z7802,(R u16 (R u7 Z342 7) 16)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z4998,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2055 u56 56),(R Z5696 u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3034 57),Z6911,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,(R Z4328 u102 102),Z599,Z599⟩,⟨(R u84 Z1425 84),Z5254,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2323,(R (R Z5803 u107 107) u114 114),Z2323,Z2323⟩,⟨Z3352,Z7122,Z3352,Z3352⟩⟩,⟨⟨Z811,(R Z4535 u102 102),Z811,Z811⟩,⟨(R Z1657 u80 80),Z5378,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2547 121),(R Z6226 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z7277,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7377,(R u1 Z13 1)⟩,⟨Z884,Z4586,Z884,Z884⟩,⟨Z1723,(R Z5434 u107 107),Z1723,Z1723⟩,⟨Z2629,Z6722,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3861,(R Z7691 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,Z4924,Z1113,Z1113⟩,⟨Z1897,(R Z5611 u114 114),Z1897,Z1897⟩,⟨Z2865,(R Z6842 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z428 65),(R Z4212 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5025 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2128 121),(R Z5728 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z6982 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z683,(R Z4427 u102 102),Z683,Z683⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5285,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2403,Z5846,Z2403,Z2403⟩,⟨Z3441,(R Z7161 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7533,(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R Z4620 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5458 u102 102) u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2664 u116 116),Z6750,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3927,(R Z7734 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z4946 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u54 Z1940 54),(R Z5639 u114 114),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2945 57),Z6864,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z483,Z4264,Z483,Z483⟩,⟨Z1355,Z5053,Z1355,Z1355⟩,⟨Z2202,(R Z5749 u102 102),Z2202,Z2202⟩,⟨(R Z3259 u125 125),(R Z7029 u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4472 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1577 u29 29),Z5317,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2430,(R Z5990 u28 28),Z2430,Z2430⟩,⟨Z3500,Z7220,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R Z7589 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1013 84),(R Z4652 u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1815 u107 107),Z5481,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2761,Z6768,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),(R Z4079 u102 102),(R (R Z7757 u28 28) u116 116),(R u71 Z330 71)⟩,⟨Z1184,Z4983,Z1184,Z1184⟩,⟨(R u71 Z2016 71),(R Z5666 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6890,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z512,Z4294,Z512,Z512⟩,⟨Z1384,Z5221,Z1384,Z1384⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5784,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3321,Z7060,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z768 16),Z4510,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1598,Z5362,Z1598,Z1598⟩,⟨(R u108 Z2485 108),Z6134,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3551,Z7259,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,Z7620,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1064 93),(R Z4686 u114 114),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1845,Z5508,Z1845,Z1845⟩,⟨Z2842,Z6810,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z363 71),Z4108,(R Z7810 u116 116),(R u71 Z363 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5004 u102 102),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u120 Z2073 120),Z5707,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3055 121),Z6924,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4338,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1433,(R Z5261 u102 102),Z1433,Z1433⟩,⟨Z2334,(R Z5816 u107 107),Z2334,Z2334⟩,⟨Z3372,(R Z7132 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z825 1),(R Z4551 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),(R Z5383 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u114 114),(R Z6410 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3610,Z7282,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R Z7491 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z4593 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1730,Z5438,Z1730,Z1730⟩,⟨Z2637,Z6731,Z2637,Z2637⟩⟩,⟨⟨Z269,Z3866,Z7705,Z269⟩,⟨(R Z1124 u118 118),(R Z4928 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1914,(R Z5620 u107 107),Z1914,Z1914⟩,⟨(R u120 Z2912 120),(R Z6847 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z440,(R Z4220 u107 107),Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),Z5031,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5733 u102 102),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3231,(R Z6995 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z696,(R Z4434 u107 107),Z696,Z696⟩,⟨(R u126 Z1539 126),(R Z5292 u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2408,(R Z5853 u114 114),Z2408,Z2408⟩,⟨Z3447,(R Z7172 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7544 u116 116),Z35⟩,⟨(R u84 Z950 84),(R Z4626 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1773,(R Z5463 u102 102),Z1773,Z1773⟩,⟨Z2674,(R Z6754 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z317 7),Z4056,(R Z7741 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z4951,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z5648,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z6869,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4275,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1364 u28 28),Z5198,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2209,(R (R Z5755 u107 107) u114 114),Z2209,Z2209⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7040,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4482,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1581 93),(R Z5321 u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2441,Z6006,Z2441,Z2441⟩,⟨Z3506,(R Z7228 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R Z7594 u28 28),(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4660,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1819,(R Z5488 u114 114),Z1819,Z1819⟩,⟨(R (R Z2769 u118 118) u125 125),Z6773,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z334,Z4084,(R (R Z7766 u28 28) u116 116),Z334⟩,⟨(R Z1206 u56 56),Z4987,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2022 71),Z5671,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4310,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1389,Z5240,Z1389,Z1389⟩,⟨Z2295,(R Z5791 u107 107),Z2295,Z2295⟩,⟨Z3327,Z7090,Z3327,Z3327⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4519 u102 102) u107 107),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5366 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u80 80),Z6166,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3568,Z7266,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3824,Z7637,(R Z164 u20 20)⟩,⟨Z1077,(R Z4691 u114 114),Z1077,Z1077⟩,⟨Z1851,(R Z5592 u114 114),Z1851,Z1851⟩,⟨(R Z2850 u56 56),Z6815,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4118,(R Z7825 u116 116),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R Z5008 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2078 u102 102),(R Z5713 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3071,Z6953,Z3071,Z3071⟩⟩,⟨⟨Z632,(R Z4347 u114 114),Z632,Z632⟩,⟨(R u93 Z1475 93),(R Z5266 u102 102),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2345 u125 125),Z5821,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,Z7145,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),Z4558,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5391 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u54 Z2572 54),(R Z6526 u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3615,Z7314,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z7510 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),(R (R Z4598 u107 107) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1735,Z5444,Z1735,Z1735⟩,⟨Z2656,Z6739,Z2656,Z2656⟩⟩,⟨⟨Z287,Z3881,Z7713,Z287⟩,⟨(R Z1128 u118 118),Z4933,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1922 u102 102),Z5627,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6853,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4231 u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1326,Z5037,Z1326,Z1326⟩,⟨(R u108 Z2163 108),(R (R Z5738 u102 102) u114 114),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3242,Z7011,Z3242,Z3242⟩⟩,⟨⟨(R Z702 u80 80),Z4443,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1545 126),(R Z5299 u114 114),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2413,(R Z5859 u114 114),Z2413,Z2413⟩,⟨Z3469,Z7181,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7550 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),Z4642,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1787,Z5471,Z1787,Z1787⟩,⟨(R (R Z2691 u20 20) u56 56),Z6758,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4062,(R (R Z7746 u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z4958,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),(R Z5655 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6875,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z491,(R Z4280 u107 107),Z491,Z491⟩,⟨Z1370,Z5206,Z1370,Z1370⟩,⟨(R Z2214 u44 44),(R Z5762 u114 114),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3302 126),Z7046,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4491 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1588,(R Z5346 u114 114),Z1588,Z1588⟩,⟨(R Z2450 u107 107),Z6030,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3522,(R Z7249 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,Z7599,(R u65 Z71 65)⟩,⟨Z1046,Z4670,Z1046,Z1046⟩,⟨Z1825,Z5493,Z1825,Z1825⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6799,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4090,Z7784,(R u7 Z338 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4993 u107 107),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2048,(R Z5681 u114 114),Z2048,Z2048⟩,⟨(R u57 Z3030 57),(R Z6899 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4322,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1393,Z5248,Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5798 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3337,(R Z7105 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z4526 u102 102),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨(R Z1653 u80 80),(R Z5372 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2516 57),Z6202,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3574,Z7272,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z194,Z3835,(R Z7649 u28 28),Z194⟩,⟨(R u54 Z1086 54),Z4704,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u108 Z1859 108),(R (R Z5599 u102 102) u107 107),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2854 120),Z6822,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4195,(R Z7832 u116 116),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z5015 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),(R (R Z5718 u102 102) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6968,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4362,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1485 93),Z5270,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2380 126),(R Z5827 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3385,(R Z7150 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z853 65),(R Z4566 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z5399,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2584 u58 58),(R Z6566 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3632,Z7347,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34121 ok34121)
