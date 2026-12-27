import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s22767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85766739279900) (lf 57349) (lf 57349)) (node (lf 125906229436579) (lf 119854821277786) (lf 125906229436579) (lf 125906229436579)) (lf 5436448837) (lf 3293463)) (node (node (lf 106507) (lf 1026915279751970860) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 5682263784414951669772) (lf 1433647) (lf 1433647)) (lf 794701) (lf 3391821)) (node (node (lf 14027071633) (lf 864791190456238134) (lf 14027071633) (lf 14027071633)) (node (lf 103915996881045) (lf 936849887629803542) (lf 103915996881045) (lf 103915996881045)) (lf 66528037642343) (lf 94566456066055)) (node (node (lf 103914654638221) (lf 1026926274868248640) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171361) (lf 909834889216999492) (lf 106115557171361) (lf 106115557171361)) (lf 1666396739890462770) (lf 94562832187416))) (node (node (node (lf 1597573) (lf 1080949679992668188) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 1080989262948466788) (lf 12282290339) (lf 12282290339)) (lf 14027448523) (lf 3326247)) (node (node (lf 702640716170477700) (lf 8043600170231632674868) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040583343) (lf 855768600991186956) (lf 16040583343) (lf 16040583343)) (lf 6510223393) (lf 3457381)) (node (node (lf 29139004497941) (lf 8855419040162426601526) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 936833391868379162) (lf 100617327796375) (lf 100617327796375)) (lf 130857723052202) (lf 100062001020935)) (node (node (lf 14966595743) (lf 1080969471739166784) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 114361960824912) (lf 13624713411) (lf 13624713411)) (lf 25233924214) (lf 8456192024))) (node (node (node (lf 1409392645) (lf 85770363469852) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275492) (lf 828750301493461000) (lf 101166882275492) (lf 101166882275492)) (lf 62128917192777) (lf 3522869)) (node (node (lf 1302673) (lf 1026919677798449204) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 7453376395475658784780) (lf 12953460909) (lf 12953460909)) (lf 57731139018789) (lf 3506553)) (node (node (lf 12282159251) (lf 119852807815226) (lf 12282159251) (lf 12282159251)) (node (lf 172627285393434) (lf 936836690403262496) (lf 172627285393434) (lf 172627285393434)) (lf 13503521126143398363182) (lf 119856096297036)) (node (node (lf 87046200935750735069642768) (lf 1035953265466703944) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1630279) (lf 3318163) (lf 126450682920984))) (node (node (node (lf 1105927) (lf 94562832302124) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 101164197412872) (lf 97318390292645) (lf 97318390292645)) (lf 1630359) (lf 3178821)) (node (node (lf 3288473613) (lf 1035926877187604532) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 891813891221798932) (lf 12148170899) (lf 12148170899)) (lf 131407143526599) (lf 9328918552)) (node (node (lf 981870491076804746) (lf 125351037239354) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565935485086) (lf 104464745562150) (lf 105565935485086) (lf 105565935485086)) (lf 132507192107217) (lf 8053850119)) (node (node (lf 12013838499) (lf 131948912312396) (lf 12013838499) (lf 12013838499)) (lf 44535120437257) (lf 3293453) (lf 8456699928)))) (node (node (node (node (lf 548869) (lf 1035913683047759900) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 1035953265466703968) (lf 12148056197) (lf 12148056197)) (lf 12248998395249496195084) (lf 3277083)) (node (node (lf 1155211) (lf 94566456328236) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 6272559594774731063308) (lf 3154468903) (lf 3154468903)) (lf 69825498701915) (lf 3260753)) (node (node (lf 1543675923) (lf 1026920777310076982) (lf 1543675923) (lf 1543675923)) (node (lf 846776247694688404) (lf 104463671820310) (lf 846776247694688404) (lf 846776247694688404)) (lf 62129454227529) (lf 864790088797028363)) (node (node (lf 846763051944411276) (lf 105561572606016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197695649) (lf 936857586492899398) (lf 141300197695649) (lf 141300197695649)) (lf 16510632114) (lf 94566456066072))) (node (node (node (lf 1204363) (lf 85768350040092) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 7305541231908302716936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13893198023) (lf 3260715)) (node (node (lf 139275) (lf 98961147248692) (lf 139275) (lf 139275)) (node (lf 62126769446959) (lf 828753600296828940) (lf 62126769446959) (lf 62126769446959)) (lf 6778806339) (lf 3285391)) (node (node (lf 10537312403) (lf 100063611977782) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 882806692772347936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1941733) (lf 105557411708939)) (node (node (lf 12819095703) (lf 126450682921032) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 936856481612562500) (lf 15235375299) (lf 15235375299)) (lf 1941693) (lf 1080969471201902616))) (node (node (node (lf 4630683653) (lf 8043591158634331406380) (lf 4630683653) (lf 4630683653)) (node (lf 101166882259080) (lf 720650714149552136) (lf 101166882259080) (lf 101166882259080)) (lf 101553901350691461298487312) (lf 3522871)) (node (node (lf 1433739) (lf 981883680853688372) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 1071933684510949388) (lf 132503030833297) (lf 132503030833297)) (lf 125909316706469) (lf 3416479)) (node (node (lf 13745439023113) (lf 131948912115770) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 104464611344420) (lf 12953559221) (lf 12953559221)) (lf 16175194287) (lf 131950455947340)) (node (node (lf 864779649745649808) (lf 1080990361923141704) (lf 864779649745649808) (lf 864779649745649808)) (lf 12027736546106338197510) (lf 3547567) (lf 119853210615832))) (node (node (node (lf 581639) (lf 1035922479140782124) (lf 581639) (lf 581639)) (node (lf 130303739125901) (lf 104462732296200) (lf 130303739125901) (lf 130303739125901)) (lf 135254830006422) (lf 3162439)) (node (node (lf 5435957257) (lf 1026919679543509044) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 936853186030469140) (lf 1482805) (lf 1482805)) (lf 135805726941351) (lf 810733698323546119)) (node (node (lf 18143888236557) (lf 8456503354) (lf 18143888236557) (lf 18143888236557)) (node (lf 21475369008) (lf 104465013997610) (lf 21475369008) (lf 21475369008)) (lf 132507191877809) (lf 125352782102539)) (node (node (lf 15235080355) (lf 1080989262411497548) (lf 15235080355) (lf 15235080355)) (lf 1663051) (lf 3244303) (lf 810733698726395932)))) (node (node (node (node (lf 286739) (lf 8412580074508629049372) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 126451891093600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6376005711) (lf 3244321)) (node (node (lf 42334217805837) (lf 1035922479141093420) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 7231790286609372577804) (lf 11879702695) (lf 11879702695)) (lf 105785658228184424664121374) (lf 3277151)) (node (node (lf 10403094675) (lf 100064014434358) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362289686) (lf 936831192845123606) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 16040960227) (lf 981883684142137396)) (node (node (lf 2214846487) (lf 1026926274868412480) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 999913478834339920) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8121147447) (lf 98964099989528))) (node (node (node (lf 1597587) (lf 85769960652828) (lf 1597587) (lf 1597587)) (node (lf 12416589991) (lf 7674512142180183867400) (lf 12416589991) (lf 12416589991)) (lf 16040714439) (lf 3178801)) (node (node (lf 253963) (lf 8043645206227906461748) (lf 253963) (lf 253963)) (node (lf 11215908654132681342992) (lf 8781397853597086302220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15369789603) (lf 3482023)) (node (node (lf 12147990677) (lf 1035927978309894198) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 999900283084193824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906676909) (lf 6442926087)) (node (node (lf 1318945) (lf 119853210615880) (lf 1318945) (lf 1318945)) (lf 55530505183301) (lf 210015244697694) (lf 119852807815192))) (node (node (node (lf 11074084997) (lf 819749694074175532) (lf 11074084997) (lf 11074084997)) (node (lf 11611234467) (lf 747672311913824264) (lf 11611234467) (lf 11611234467)) (lf 131955422773392) (lf 3473723)) (node (node (lf 1695879) (lf 1080962874132234292) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 828747003763834900) (lf 132504104607889) (lf 132504104607889)) (lf 1062975421309026468) (lf 3441023)) (node (node (lf 50031738724379) (lf 125351037075514) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 104465954029606) (lf 12685058205) (lf 12685058205)) (lf 1974385) (lf 1080983764853276679)) (node (node (lf 105563922088080) (lf 8456699976) (lf 105563922088080) (lf 105563922088080)) (lf 1035941177349128326) (lf 3227913) (lf 8053850136))) (node (node (node (lf 1630343) (lf 8043645201829859950636) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 7674737322161552801800) (lf 103915460010125) (lf 103915460010125)) (lf 122610245001371) (lf 3293511)) (node (node (lf 9731940489) (lf 1080962875072053300) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 7674755343157132083220) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1108016365720846502) (lf 85771235885084)) (node (node (lf 18143888187405) (lf 8456699962) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421857) (lf 936845486496284720) (lf 106115691421857) (lf 106115691421857)) (lf 1153054011731837104) (lf 85766739034136)) (node (node (lf 1351717) (lf 126451891093580) (lf 1351717) (lf 1351717)) (lf 13893198019) (lf 3178773) (lf 810733701276532764)))) (node (node (node (node (lf 1106053) (lf 85767007830044) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 8456700000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7449731147) (lf 3211559)) (node (node (lf 81000834017453136398098442) (lf 1026915281496997932) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 8191020978444014092300) (lf 12819226795) (lf 12819226795)) (lf 122610177917086) (lf 3514795)) (node (node (lf 12013756563) (lf 1080963973643862070) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 104465953931290) (lf 105015777091735) (lf 105015777091735)) (lf 16040681643) (lf 1026919677798285323)) (node (node (lf 6375596055) (lf 8486529200181396406336) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 936856487383924804) (lf 4765294659) (lf 4765294659)) (lf 16577781943) (lf 100063611633688))) (node (node (node (lf 872488965) (lf 1026906483659112476) (lf 872488965) (lf 872488965)) (node (lf 11879620745) (lf 7674521149379438624776) (lf 11879620745) (lf 11879620745)) (lf 62127843434569) (lf 3375413)) (node (node (lf 647215) (lf 864790092957876276) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 909828289194442764) (lf 132503030849709) (lf 132503030849709)) (lf 1859779) (lf 3408249)) (node (node (lf 84022336846697872777953286) (lf 105558217064506) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526455) (lf 104464342908960) (lf 12953526455) (lf 12953526455)) (lf 69826572574799) (lf 8456192011)) (node (node (lf 53330676293661) (lf 126450683084872) (lf 53330676293661) (lf 53330676293661)) (lf 11953940561512800755716) (lf 3162371) (lf 131948912115736))) (node (node (node (lf 13221601413) (lf 819749696624312364) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 104465953783816) (lf 26941055131661) (lf 26941055131661)) (lf 1827015) (lf 3408193)) (node (node (lf 7600842271574581133446) (lf 8412697181293080428596) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 7674566191972782178324) (lf 3959857203) (lf 3959857203)) (lf 61029942616103) (lf 9060171800)) (node (node (lf 120407194820755) (lf 8456339514) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372703) (lf 936849888703545382) (lf 106115691372703) (lf 106115691372703)) (lf 62129454063665) (lf 125351037239307)) (node (node (lf 2885984291) (lf 119854821228620) (lf 2885984291) (lf 2885984291)) (lf 57729796874311) (lf 3178765) (lf 125352379449368))) (node (node (node (lf 9740205138888510980100) (lf 1035922479140896812) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 8191291192222633558024) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14698496154) (lf 3162443)) (node (node (lf 10805715081) (lf 100062001053750) (lf 10805715081) (lf 10805715081)) (node (lf 103915996995733) (lf 720658410730946582) (lf 103915996995733) (lf 103915996995733)) (lf 9076870067985174806694) (lf 819749693805658119)) (node (node (lf 88521223397517) (lf 1080969471201968192) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 114361961480272) (lf 106115691323553) (lf 106115691323553)) (lf 974947) (lf 1035913683047514136)) (node (node (lf 10773348923200854310916) (lf 8456699980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 44535388921925) (lf 3162391) (lf 819740898920677404))))) (node (node (node (node (node (lf 90117) (lf 85767007715356) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 119855223930970) (lf 12148121765) (lf 12148121765)) (lf 44535388872717) (lf 3326231)) (node (node (lf 221195) (lf 1035922479140929580) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 5903624713299868942348) (lf 3288719403) (lf 3288719403)) (lf 794653) (lf 3178833)) (node (node (lf 14027202705) (lf 8412580088802280210486) (lf 14027202705) (lf 14027202705)) (node (lf 846777897163571364) (lf 101165136936982) (lf 846777897163571364) (lf 846777897163571364)) (lf 62129454243913) (lf 94566456066059)) (node (node (lf 720662262378037388) (lf 1035933474257207360) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557105825) (lf 936856486981271620) (lf 106115557105825) (lf 106115557105825)) (lf 2023651) (lf 94563100622872))) (node (node (node (lf 1138823) (lf 85769960620060) (lf 1138823) (lf 1138823)) (node (lf 15503515811) (lf 1080989263351119972) (lf 15503515811) (lf 15503515811)) (lf 14027448519) (lf 3162411)) (node (node (lf 774698310208405636) (lf 819754094670823476) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 828750301761896460) (lf 1450033) (lf 1450033)) (lf 1585320401457250336) (lf 3457383)) (node (node (lf 83417800140907063963435012) (lf 981884782378696758) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 855774099891585056) (lf 105015642742935) (lf 105015642742935)) (lf 129757540335786) (lf 100064887046198)) (node (node (lf 10671579287) (lf 119852807848008) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 130854635290728) (lf 15235326147) (lf 15235326147)) (lf 25233924200) (lf 105557948629016))) (node (node (node (lf 2483134469) (lf 85770363666460) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 855771899257683976) (lf 96768164659336) (lf 96768164659336)) (lf 53331750363153) (lf 3359031)) (node (node (lf 1433745) (lf 1080962874132201524) (lf 1433745) (lf 1433745)) (node (lf 16174686381) (lf 891789699013197836) (lf 16174686381) (lf 16174686381)) (lf 1603338648727339076) (lf 3539321)) (node (node (lf 12282224791) (lf 6443040826) (lf 12282224791) (lf 12282224791)) (node (lf 172627285327898) (lf 828753601907441700) (lf 172627285327898) (lf 172627285327898)) (lf 110621361578709332299202606) (lf 9328918604)) (node (node (lf 87046201075363972919820304) (lf 1080989262411497544) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12027628456416746422278) (lf 3350935) (lf 131948912148504))) (node (node (node (lf 73735) (lf 94563100737580) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 882809989696618504) (lf 97318390292621) (lf 97318390292621)) (lf 2023575) (lf 3195205)) (node (node (lf 5435957261) (lf 1080962874132398132) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 936849887495585812) (lf 12282388643) (lf 12282388643)) (lf 131407143526567) (lf 125353386082328)) (node (node (lf 981871590588432522) (lf 126450683084858) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144030826654) (lf 936839988938145830) (lf 864796144030826654) (lf 864796144030826654)) (lf 132507192107185) (lf 9060679776)) (node (node (lf 15235063971) (lf 8053850188) (lf 15235063971) (lf 15235063971)) (lf 57729259970569) (lf 3326221) (lf 774704902915325980)))) (node (node (node (node (lf 155659) (lf 85769960505372) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 1080989262411497568) (lf 15369412773) (lf 15369412773)) (lf 1695823) (lf 3293467)) (node (node (lf 1269899) (lf 981879283209945132) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 6493920523659648335884) (lf 7449468971) (lf 7449468971)) (lf 69825498701903) (lf 3342673)) (node (node (lf 1812111379) (lf 1035927976699035702) (lf 1812111379) (lf 1812111379)) (node (lf 846777897163456660) (lf 7305793441184017317910) (lf 846777897163456660) (lf 846777897163456660)) (lf 66527500738633) (lf 98965106786356)) (node (node (lf 846764701413179532) (lf 981890278326222912) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197630113) (lf 108864000032838) (lf 141300197630113) (lf 141300197630113)) (lf 2023543) (lf 98961147199512))) (node (node (node (lf 1335435) (lf 1026906483658948636) (lf 1335435) (lf 1335435)) (node (lf 11879637157) (lf 828743704423596040) (lf 11879637157) (lf 11879637157)) (lf 14966972619) (lf 3309867)) (node (node (lf 253969) (lf 981883680853540916) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 7305658327697637818380) (lf 62126769446957) (lf 62126769446957)) (lf 6778806307) (lf 3342703)) (node (node (lf 12147925139) (lf 100064014630966) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 891813892027105312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1941677) (lf 9060286522)) (node (node (lf 14966579351) (lf 131948912148552) (lf 14966579351) (lf 14966579351)) (node (lf 1017924579749298371) (lf 936857581124190278) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 17181802684) (lf 105561169854488))) (node (node (node (lf 4630814725) (lf 810742497369554988) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 828753600028393480) (lf 1400875) (lf 1400875)) (lf 101553901350691461298454544) (lf 3359035)) (node (node (lf 1695883) (lf 98962489573428) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 828744804740546580) (lf 12953460881) (lf 12953460881)) (lf 129757741859012) (lf 3359103)) (node (node (lf 18143619768329) (lf 8053653562) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559213) (lf 936838889426518052) (lf 12953559213) (lf 12953559213)) (lf 16040911055) (lf 8053686283)) (node (node (lf 88521290514576) (lf 126451891093576) (lf 88521290514576) (lf 88521290514576)) (lf 13893165251) (lf 3383707) (lf 125351037239320))) (node (node (node (lf 1122439) (lf 1080958476085575724) (lf 1122439) (lf 1122439)) (node (lf 103915728511141) (lf 7305793433487435923464) (lf 103915728511141) (lf 103915728511141)) (lf 1794139) (lf 3211591)) (node (node (lf 3288604689) (lf 1035926878395613236) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 104463537602580) (lf 29140480991253) (lf 29140480991253)) (lf 131407143297191) (lf 810733698323546123)) (node (node (lf 2214830107) (lf 125352379449402) (lf 2214830107) (lf 2214830107)) (node (lf 21475368992) (lf 936849889374634032) (lf 21475368992) (lf 21475368992)) (lf 132507057660081) (lf 1080990363466727526)) (node (node (lf 12013887651) (lf 125352379449420) (lf 12013887651) (lf 12013887651)) (lf 99739700883462732043010058) (lf 3260687) (lf 810733699665920028)))) (node (node (node (node (lf 548883) (lf 8486367050803601473564) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 126452293746784) (lf 1368103) (lf 1368103)) (lf 7449747535) (lf 3277089)) (node (node (lf 80999653353768227677749252) (lf 1080958476085887020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 7305577262904345001996) (lf 12819243183) (lf 12819243183)) (lf 12913288357932668928030) (lf 3318163)) (node (node (lf 12013707411) (lf 100062001201206) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 828750302701420570) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 16040960203) (lf 98962489376775)) (node (node (lf 6375612447) (lf 1035933474257371200) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933327044768) (lf 114361558171728) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8523800679) (lf 100060390408216))) (node (node (node (lf 1597603) (lf 85770363306012) (lf 1597603) (lf 1597603)) (node (lf 11879637129) (lf 666607518621007880) (lf 11879637129) (lf 11879637129)) (lf 16040845519) (lf 3211569)) (node (node (lf 385035) (lf 864790090944610356) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 7305676342096147333132) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1892579) (lf 3359091)) (node (node (lf 12147925125) (lf 1080963974583681078) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 101165808025632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1957999) (lf 6442926091)) (node (node (lf 35736342749209) (lf 1026940568519524424) (lf 35736342749209) (lf 35736342749209)) (lf 11953832472922519257092) (lf 210015244632158) (lf 6443040792))) (node (node (node (lf 13221568645) (lf 819749695013699628) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 8781397851398063046664) (lf 783720904639398026) (lf 783720904639398026)) (lf 16107839632) (lf 3522875)) (node (node (lf 1433759) (lf 98964100186164) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 855768601528057876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129757741613220) (lf 3539327)) (node (node (lf 85232590831888008332066826) (lf 126450682921018) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 882806693175001126) (lf 12684992669) (lf 12684992669)) (lf 62129856913489) (lf 119856096542810)) (node (node (lf 105563922071696) (lf 119853210615884) (lf 105563922071696) (lf 105563922071696)) (lf 44535120453701) (lf 3260681) (lf 8456503320))) (node (node (node (lf 1122313) (lf 864785692898099244) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 891787499989942280) (lf 130303739076749) (lf 130303739076749)) (lf 14899962058) (lf 3342663)) (node (node (lf 10805715085) (lf 100060390441014) (lf 10805715085) (lf 10805715085)) (node (lf 169328347742228) (lf 936830093333495828) (lf 169328347742228) (lf 169328347742228)) (lf 1071983720075411622) (lf 85771236081692)) (node (node (lf 2214830101) (lf 981890277923422272) (lf 2214830101) (lf 2214830101)) (node (lf 106115691389105) (lf 107764891713604) (lf 106115691389105) (lf 106115691389105)) (lf 1085498367919390896) (lf 85767007469592)) (node (node (lf 55528894275619) (lf 126452293746764) (lf 55528894275619) (lf 55528894275619)) (lf 14698537163) (lf 3195157) (lf 8486313007608072929308)))) (node (node (node (node (lf 1138821) (lf 981870486714122268) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 8855473108646722584676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 6375989319) (lf 3227943)) (node (node (lf 95118293082253) (lf 1080958477025542188) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 666609717644263436) (lf 16040452267) (lf 16040452267)) (lf 6510338129) (lf 3375461)) (node (node (lf 801725406134829203) (lf 100063611813942) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 101717107859607) (lf 936849887898239002) (lf 101717107859607) (lf 101717107859607)) (lf 15235375275) (lf 98964502642699)) (node (node (lf 10805829787) (lf 8855464081656258527296) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 107764891058244) (lf 5033730115) (lf 5033730115)) (lf 2023607) (lf 4832313368))) (node (node (node (lf 1409359877) (lf 1035913683048071196) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 675614717875765256) (lf 12416491657) (lf 12416491657)) (lf 53331750395977) (lf 3391797)) (node (node (lf 81605370723245044590002182) (lf 98961147363380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 936849886958714892) (lf 12953460911) (lf 12953460911)) (lf 1859747) (lf 3424633)) (node (node (lf 10256524826167014998022) (lf 105559559241786) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953526453) (lf 7305793446681575456800) (lf 12953526453) (lf 12953526453)) (lf 69826572574767) (lf 9060319304)) (node (node (lf 35736342700049) (lf 131948912312392) (lf 35736342700049) (lf 35736342700049)) (lf 15369543875) (lf 3187075) (lf 8053653528))) (node (node (node (lf 11074183301) (lf 8855256905078282829868) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 882806691161735176) (lf 26941055082509) (lf 26941055082509)) (lf 2023647) (lf 3440961)) (node (node (lf 1187857) (lf 8486484157588052852788) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 720657311219318804) (lf 3959873587) (lf 3959873587)) (lf 57731273252903) (lf 9060319256)) (node (node (lf 711654513434574986) (lf 119853210615866) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 999900283486847014) (lf 864796144030826654) (lf 864796144030826654)) (lf 1657386792662138960) (lf 126450683084807)) (node (node (lf 2886000675) (lf 119855223881804) (lf 2886000675) (lf 2886000675)) (lf 44535120453641) (lf 3195149) (lf 125352782102552))) (node (node (node (lf 9740205143286557491204) (lf 1080958476085690412) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486540) (lf 936823496263729160) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 794715) (lf 3195211)) (node (node (lf 11879456905) (lf 864791188845625398) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 828753600967917590) (lf 99517816152213) (lf 99517816152213)) (lf 62129454243941) (lf 819749693805658123)) (node (node (lf 86322065875085) (lf 105561572573248) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744817) (lf 122058542874718) (lf 141300197744817) (lf 141300197744817)) (lf 974899) (lf 1080949679992307736)) (node (node (lf 11611185315) (lf 1026940568519573594) (lf 11611185315) (lf 11611185315)) (lf 44535388921869) (lf 3211543) (lf 819740899189112860))))) (node (node (node (node (node (lf 155653) (lf 981870486714007580) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 8486529214475047567450) (lf 11611185285) (lf 11611185285)) (lf 5436448781) (lf 3195163)) (node (node (lf 352267) (lf 1080958476085723180) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 6051198665889813790732) (lf 3288719399) (lf 3288719399)) (lf 630813) (lf 3211601)) (node (node (lf 7674638256168252833928) (lf 100060658991158) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846777897163571348) (lf 891817189890899990) (lf 846777897163571348) (lf 846777897163571348)) (lf 66527500755017) (lf 819754091852234763)) (node (node (lf 846764701413228692) (lf 1080969471202000960) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115288670369) (lf 107764488405060) (lf 106115288670369) (lf 106115288670369)) (lf 2023603) (lf 981879282806915096))) (node (node (node (lf 1204359) (lf 85770363273244) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1080990362460094566) (lf 15503581351) (lf 15503581351)) (lf 14966989007) (lf 3195179)) (node (node (lf 774704907479523466) (lf 819754096281436212) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416622125) (lf 855771899526119436) (lf 35737416622125) (lf 35737416622125)) (lf 1859683) (lf 3309929)) (node (node (lf 10182728842672787832836) (lf 1026920777310273590) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802505322663) (lf 828753601639006240) (lf 135802505322663) (lf 135802505322663)) (lf 130857051963562) (lf 1026920777309929483)) (node (node (lf 12819095707) (lf 6443073608) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 7674737355146901635140) (lf 13624729795) (lf 13624729795)) (lf 2105581) (lf 1026926274868150296))) (node (node (node (lf 4630618117) (lf 810742495758942252) (lf 4630618117) (lf 4630618117)) (node (lf 101166211170440) (lf 7305631303900850290696) (lf 101166211170440) (lf 101166211170440)) (lf 101553310987325458780586000) (lf 3408183)) (node (node (lf 1695889) (lf 98964100153396) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 8781541968785162420236) (lf 106114751766673) (lf 106114751766673)) (lf 1603338648727339044) (lf 3187075)) (node (node (lf 819742003734659206) (lf 125351037042746) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414162721943142426) (lf 104465954013220) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16175194343) (lf 125351037075467)) (node (node (lf 87046201075363972919787536) (lf 125352379449416) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 98531217785703672605851654) (lf 3449251) (lf 8053686296))) (node (node (node (lf 188423) (lf 981879282807029804) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 891817188951375880) (lf 103915460059301) (lf 103915460059301)) (lf 16577716423) (lf 3227973)) (node (node (lf 2214731785) (lf 98964100350004) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 101165002719252) (lf 12282388627) (lf 12282388627)) (lf 127008828350631) (lf 126452897726488)) (node (node (lf 1286173) (lf 131948912312378) (lf 1286173) (lf 1286173)) (node (lf 105015575691422) (lf 936849888971980842) (lf 105015575691422) (lf 105015575691422)) (lf 141303419363537) (lf 8053850123)) (node (node (lf 11476983971) (lf 8456503372) (lf 11476983971) (lf 11476983971)) (lf 57729796874249) (lf 3162383) (lf 8043555121041219354652)))) (node (node (node (node (lf 286731) (lf 864776895462899740) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 125352379449440) (lf 15369281669) (lf 15369281669)) (lf 5436465227) (lf 3326235)) (node (node (lf 1400971) (lf 8412697176895033917484) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 828743704692031500) (lf 7449468967) (lf 7449468967)) (lf 69825498701855) (lf 3162463)) (node (node (lf 1812127763) (lf 1080963973643829302) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 7674737329858134196246) (lf 1499191) (lf 1499191)) (lf 66528037642313) (lf 98961147199499)) (node (node (lf 1302559) (lf 8412697187890150195264) (lf 1302559) (lf 1302559)) (node (lf 7121298999747529801888) (lf 1071965575314260038) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8523817079) (lf 98962489376792))) (node (node (node (lf 1597579) (lf 1035913683047907356) (lf 1597579) (lf 1597579)) (node (lf 12416508069) (lf 855765302187819016) (lf 12416508069) (lf 12416508069)) (lf 16040714443) (lf 3391789)) (node (node (lf 385041) (lf 98962489425972) (lf 385041) (lf 385041)) (node (lf 62125695672337) (lf 7453232280287582666764) (lf 62125695672337) (lf 62125695672337)) (lf 15504023779) (lf 3441009)) (node (node (lf 99516339626117) (lf 1026920778652483638) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 909828290536620064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175177957) (lf 5100748811)) (node (node (lf 14966841503) (lf 8053686344) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 936859780147445834) (lf 1613893) (lf 1613893)) (lf 1720444884563640414) (lf 105561572507672))) (node (node (node (lf 9463472261) (lf 8486313016404165951532) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 7305658325498614562824) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 16107839694) (lf 3391803)) (node (node (lf 1302663) (lf 1026919677798481972) (lf 1302663) (lf 1302663)) (node (lf 16174817457) (lf 7674521155976508391444) (lf 16174817457) (lf 16174817457)) (lf 129757741858980) (lf 3383707)) (node (node (lf 18143619751945) (lf 8456306746) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 828755801064947750) (lf 12953559197) (lf 12953559197)) (lf 16040911023) (lf 119856096346202)) (node (node (lf 105563922088092) (lf 131949449314376) (lf 105563922088092) (lf 105563922088092)) (lf 15503777987) (lf 3178761) (lf 126450683084824))) (node (node (node (lf 1237127) (lf 94566456180780) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 7674728314962298044424) (lf 97318390243469) (lf 97318390243469)) (lf 6376087579) (lf 3227975)) (node (node (lf 5436088337) (lf 1035926878798266420) (lf 5436088337) (lf 5436088337)) (node (lf 169328347856932) (lf 7674737328758622568468) (lf 169328347856932) (lf 169328347856932)) (lf 135805189808295) (lf 85771235721244)) (node (node (lf 15944730714125) (lf 125352782102586) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 101166881767472) (lf 106115691421881) (lf 106115691421881)) (lf 141303419117745) (lf 126452897874022)) (node (node (lf 15235113123) (lf 125352782102604) (lf 15235113123) (lf 15235113123)) (lf 12175202411205714526218) (lf 3293455) (lf 810733699934355484)))) (node (node (node (node (lf 548899) (lf 864776898415689756) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 131949449314400) (lf 56628540203047) (lf 56628540203047)) (lf 5302214727) (lf 3227941)) (node (node (lf 81000833945388945089052676) (lf 94566053838892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 7453151215494289850380) (lf 16040468655) (lf 16040468655)) (lf 14967070927) (lf 3342687)) (node (node (lf 10403111059) (lf 1026920777310109750) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 855771900465643546) (lf 101717107957911) (lf 101717107957911)) (lf 16040878283) (lf 98962489376779)) (node (node (lf 2080595991) (lf 105561170116672) (lf 2080595991) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 130854232637544) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8523800631) (lf 100060658843672))) (node (node (node (lf 7158066364012550996100) (lf 981870487116922908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 828744803935240200) (lf 12416508041) (lf 12416508041)) (lf 1712209) (lf 3244337)) (node (node (lf 385055) (lf 8412580087702768582708) (lf 385055) (lf 385055)) (node (lf 11216124835161333678096) (lf 765688909446594572) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15504007363) (lf 3252619)) (node (node (lf 810733704834072708) (lf 100064014827574) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 891817190561988640) (lf 106115288719541) (lf 106115288719541)) (lf 69826572574823) (lf 9328918586)) (node (node (lf 35736342732825) (lf 1080983764853276744) (lf 35736342732825) (lf 35736342732825)) (lf 97926681079912863791333380) (lf 17248952513) (lf 125351037042712))) (node (node (node (lf 10000375941) (lf 819749695282135084) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 7305676339897124077576) (lf 1417261) (lf 1417261)) (lf 1613973) (lf 3350935)) (node (node (lf 1695903) (lf 98964502839348) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 828750302298767380) (lf 1466419) (lf 1466419)) (lf 1892455) (lf 9060483083)) (node (node (lf 120407194837147) (lf 131948912148538) (lf 120407194837147) (lf 120407194837147)) (node (lf 864795044384964764) (lf 891813892429758502) (lf 864795044384964764) (lf 864795044384964764)) (lf 62129856913457) (lf 125351037239303)) (node (node (lf 1335331) (lf 1026940568519524428) (lf 1335331) (lf 1335331)) (lf 57729259987013) (lf 3293449) (lf 1035953265466703896))) (node (node (node (lf 9739988966106397196292) (lf 94563100852268) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6936768500368374268044) (lf 8781541966586139164680) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14899962010) (lf 3457353)) (node (node (lf 11879456909) (lf 100060658876470) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 828750302432985110) (lf 101716973740197) (lf 101716973740197)) (lf 1108012517094375590) (lf 810742494416699399)) (node (node (lf 2214830093) (lf 105559559307328) (lf 2214830093) (lf 2214830093)) (node (lf 106115691389089) (lf 108864403341382) (lf 106115691389089) (lf 106115691389089)) (lf 1153054011731607728) (lf 85768349646872)) (node (node (lf 55528894341157) (lf 131949449314380) (lf 55528894341157) (lf 55528894341157)) (lf 14698504387) (lf 3227925) (lf 810733702887145500)))) (node (node (node (node (lf 1204357) (lf 85768350007324) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 1035953266674679908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 7449731143) (lf 3260711)) (node (node (lf 95118293049477) (lf 819754093060210740) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 8781316788803793485836) (lf 12819226791) (lf 12819226791)) (lf 6510338081) (lf 3391845)) (node (node (lf 1220629) (lf 100064014467126) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 101165405372442) (lf 105015642841255) (lf 105015642841255)) (lf 130857723248842) (lf 864791188308672523)) (node (node (lf 10805829783) (lf 1026926276210622528) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 936857586895552582) (lf 5033746499) (lf 5033746499)) (lf 206716307161192) (lf 5100748824))) (node (node (node (lf 2483101701) (lf 1080949679992864796) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 7305604282303086018568) (lf 12416589961) (lf 12416589961)) (lf 62127843418185) (lf 3424565)) (node (node (lf 1187979) (lf 981883680853655604) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 101164465848332) (lf 16174686383) (lf 16174686383)) (lf 1876069) (lf 3449251)) (node (node (lf 10256632915856673923078) (lf 1026926274868150330) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105565532897460) (lf 7674737335355692335136) (lf 105565532897460) (lf 105565532897460)) (lf 69826438291535) (lf 9060483144)) (node (node (lf 53330676293657) (lf 8053850184) (lf 53330676293657) (lf 53330676293657)) (lf 15369543813) (lf 3252619) (lf 8456306712))) (node (node (node (lf 13221666949) (lf 819749698234925100) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 891813890416492552) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1826967) (lf 3522881)) (node (node (lf 1140957193) (lf 8855419039062914973748) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 828753600833699860) (lf 12282405043) (lf 12282405043)) (lf 61029808136231) (lf 119856096296984)) (node (node (lf 8043492070650799079562) (lf 1026940568519524410) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935550638) (lf 101166210678822) (lf 105565935550638) (lf 105565935550638)) (lf 1657386792662138928) (lf 126452897726560)) (node (node (lf 11208532131) (lf 125351037239372) (lf 11208532131) (lf 11208532131)) (lf 57729259986953) (lf 3244301) (lf 126452293746712))) (node (node (node (lf 9740205143287027277830) (lf 981879282807177260) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709974640019669132) (lf 1071931485487693832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 745549) (lf 3244363)) (node (node (lf 14026940553) (lf 864791189114060854) (lf 14026940553) (lf 14026940553)) (node (lf 103916265447589) (lf 104465953898518) (lf 103916265447589) (lf 103916265447589)) (lf 66527500755045) (lf 94561892663307)) (node (node (lf 88521223348365) (lf 981890277923455040) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 12752191592) (lf 141300197744801) (lf 141300197744801)) (lf 811059) (lf 85769960259608)) (node (node (lf 12148056227) (lf 1035947767908532314) (lf 12148056227) (lf 12148056227)) (lf 42336231399437) (lf 3227927) (lf 819740900531290140))))) (node (node (node (node (node (lf 286725) (lf 85768349892636) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 8855464095949909688410) (lf 15369347237) (lf 15369347237)) (lf 5167947789) (lf 3244315)) (node (node (lf 614411) (lf 94566053675052) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 6124985642184786214924) (lf 7449485359) (lf 7449485359)) (lf 1826911) (lf 3244369)) (node (node (lf 1204243) (lf 100062001168438) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 909831588400414742) (lf 828761849185206420) (lf 828761849185206420)) (lf 66528037642341) (lf 98959939239947)) (node (node (lf 846764701413228684) (lf 105561169952832) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197695665) (lf 1071964475802632260) (lf 141300197695665) (lf 141300197695665)) (lf 1859763) (lf 94566053412888))) (node (node (node (lf 1597575) (lf 981870486714155036) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 5460866824533992112136) (lf 15503646887) (lf 15503646887)) (lf 16040730831) (lf 3244331)) (node (node (lf 774704907278172292) (lf 98960878813236) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62125695688749) (lf 6272640659568023879692) (lf 62125695688749) (lf 62125695688749)) (lf 6913040483) (lf 3162479)) (node (node (lf 99516339626131) (lf 1080963973644025910) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 104465953980448) (lf 135802505322647) (lf 135802505322647)) (lf 1974509) (lf 100064014286859)) (node (node (lf 14966579355) (lf 125351037075528) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 891820485338775620) (lf 15235342531) (lf 15235342531)) (lf 2105533) (lf 1035933474257109016))) (node (node (node (lf 2483200005) (lf 810742496027377708) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275464) (lf 7674566185375712411656) (lf 101166882275464) (lf 101166882275464)) (lf 101553901283135817486237712) (lf 3424567)) (node (node (lf 1302667) (lf 98964502806580) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 909804097522712588) (lf 132504104607917) (lf 132504104607917)) (lf 1603338648727093284) (lf 3219847)) (node (node (lf 18143619768341) (lf 126450682888250) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 936849888569327652) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16175194319) (lf 126450682920971)) (node (node (lf 106113677893777) (lf 125352782102600) (lf 106113677893777) (lf 106113677893777)) (lf 12027736546106405347334) (lf 3482023) (lf 8456339480))) (node (node (node (lf 319495) (lf 94564442914860) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 936853185225162760) (lf 95119232770189) (lf 95119232770189)) (lf 14966907031) (lf 3342661)) (node (node (lf 3288473609) (lf 98964503003188) (lf 3288473609) (lf 3288473609)) (node (lf 819754100241744018) (lf 891817189756682260) (lf 819754100241744018) (lf 819754100241744018)) (lf 135805726941383) (lf 9060679704)) (node (node (lf 18143888236565) (lf 8053850170) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 101166479114282) (lf 1581121) (lf 1581121)) (lf 141303419363505) (lf 9329115232)) (node (node (lf 12013854883) (lf 1035953265466703948) (lf 12013854883) (lf 12013854883)) (lf 12101532530700077023300) (lf 3211535) (lf 774704904257503260)))) (node (node (node (node (lf 548875) (lf 864776896805077020) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 125352782102624) (lf 125906229436549) (lf 125906229436549)) (lf 5436465223) (lf 3211553)) (node (node (lf 1663115) (lf 8486484153190006341676) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 855765302456254476) (lf 11879702699) (lf 11879702699)) (lf 12913153249393756454942) (lf 3244383)) (node (node (lf 10134659219) (lf 100063611781174) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362289702) (lf 891795196571336726) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 13282160193960349040712) (lf 98965375254580)) (node (node (lf 2214846491) (lf 8855419045659984740416) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545776) (lf 936859785516154954) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8121147495) (lf 1026919677798285336))) (node (node (node (lf 1335443) (lf 1080949679992700956) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 7305577260705321746440) (lf 11208532105) (lf 11208532105)) (lf 14966972615) (lf 3457325)) (node (node (lf 647185) (lf 864790089602433076) (lf 647185) (lf 647185)) (node (lf 62126769446929) (lf 747674510937079820) (lf 62126769446929) (lf 62126769446929)) (lf 1876195) (lf 3457393)) (node (node (lf 10537312389) (lf 1026920779055136822) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 936849888300892192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16175177901) (lf 119856096297018)) (node (node (lf 8191210140627843104918) (lf 8456339528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530236715075) (lf 999913473465630800) (lf 55530236715075) (lf 55530236715075)) (lf 210015244697710) (lf 5100863512))) (node (node (node (lf 10000343173) (lf 810742499382820908) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 7674593206973476683784) (lf 11745468587) (lf 11745468587)) (lf 14027440272) (lf 3440955)) (node (node (lf 1433735) (lf 1035926877187440692) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 675621314945531924) (lf 16174686353) (lf 16174686353)) (lf 125909249589412) (lf 3408255)) (node (node (lf 1269787) (lf 6443073594) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 828759099599880230) (lf 12685058221) (lf 12685058221)) (lf 1080995317645164718) (lf 1026940568519524359)) (node (node (lf 864779649745649808) (lf 131949851967560) (lf 864779649745649808) (lf 864779649745649808)) (lf 15503843527) (lf 3211529) (lf 131948912312344))) (node (node (node (lf 1368199) (lf 864785691555921964) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 882780300735184904) (lf 130304007577741) (lf 130304007577741)) (lf 52232909840411) (lf 3260743)) (node (node (lf 5436219409) (lf 1080962874669400116) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856916) (lf 891794097059708948) (lf 169328347856916) (lf 169328347856916)) (lf 1108016365720846534) (lf 981870490002604060)) (node (node (lf 1946378261) (lf 131949449314362) (lf 1946378261) (lf 1946378261)) (node (lf 106115691421873) (lf 104465416650800) (lf 106115691421873) (lf 106115691421873)) (lf 1153054011731837136) (lf 810733698323546136)) (node (node (lf 8338730055520019054755) (lf 1080990361923141708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12175256455500754599946) (lf 3326223) (lf 8043591149838238384156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776898818342940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 131949851967584) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6375989323) (lf 3162407)) (node (node (lf 81000834017446539126980612) (lf 94566456492076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 7674512144379207122956) (lf 11745452199) (lf 11745452199)) (lf 14967070879) (lf 3490145)) (node (node (lf 12013723795) (lf 1035927976699068470) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 828753601236353050) (lf 105015777091751) (lf 105015777091751)) (lf 16040878251) (lf 98965375418420)) (node (node (lf 6375596059) (lf 105561572769856) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 891820491110137924) (lf 1597507) (lf 1597507)) (lf 2023655) (lf 1026920777309929496))) (node (node (node (lf 1089541) (lf 981870489130188828) (lf 1089541) (lf 1089541)) (node (lf 12416589989) (lf 7305586267904576503816) (lf 12416589989) (lf 12416589989)) (lf 53331750412361) (lf 3309873)) (node (node (lf 647199) (lf 8486367063997741006900) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 882806691430170636) (lf 106114751783085) (lf 106114751783085)) (lf 15504007331) (lf 3375481)) (node (node (lf 30238650343447) (lf 105557948629050) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 936853186835775520) (lf 12416639157) (lf 12416639157)) (lf 62129856897071) (lf 125351036928011)) (node (node (lf 53328528777241) (lf 125351037239368) (lf 53328528777241) (lf 53328528777241)) (lf 11953940559313576148996) (lf 17248944320) (lf 126450682888216))) (node (node (node (lf 11074117765) (lf 8043600165833586163756) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 7305703361494888349704) (lf 26941055131685) (lf 26941055131685)) (lf 1605780) (lf 3375425)) (node (node (lf 1695919) (lf 981883681256456244) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 855771900062990356) (lf 3691421747) (lf 3691421747)) (lf 61029942616135) (lf 100064618266648)) (node (node (lf 120407060603027) (lf 8053686330) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 909828290939273254) (lf 106115691372719) (lf 106115691372719)) (lf 62129856716849) (lf 125353386082400)) (node (node (lf 2617548835) (lf 1035947767908483148) (lf 2617548835) (lf 2617548835)) (lf 40136939708425) (lf 3326217) (lf 1080989262411497496))) (node (node (node (lf 79791760533807327459983364) (lf 94564443029548) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 7674755336560062316552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122060489179290) (lf 3490121)) (node (node (lf 14026940557) (lf 981884780365168694) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 7674566193072293806102) (lf 101716973740181) (lf 101716973740181)) (lf 1108016365720617126) (lf 810742494416699403)) (node (node (lf 88521223397525) (lf 1026926274868215872) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744825) (lf 111063426596938) (lf 141300197744825) (lf 141300197744825)) (lf 1153054011597390000) (lf 1026906483658555416)) (node (node (lf 55528894275589) (lf 131949851967564) (lf 55528894275589) (lf 55528894275589)) (lf 981897982089117834) (lf 3277077) (lf 810733703289798684)))) (node (node (node (node (lf 1335429) (lf 1026906483658915868) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1035953267077333092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7449862223) (lf 3309863)) (node (node (lf 6346382602072256233604) (lf 819754093328646196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 828747003226963980) (lf 16040452263) (lf 16040452263)) (lf 53332689952801) (lf 3424613)) (node (node (lf 29138736029715) (lf 8412697182392592056374) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015642841239) (lf 7674737332057157451802) (lf 105015642841239) (lf 105015642841239)) (lf 130857723248810) (lf 981884783653765174)) (node (node (lf 12819112095) (lf 1026926276613275712) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 108864402686022) (lf 13356277955) (lf 13356277955)) (lf 206716307161192) (lf 8053538840))) (node (node (node (lf 4630585349) (lf 85769960816668) (lf 4630585349) (lf 4630585349)) (node (lf 828759099600830600) (lf 7674539163777948139528) (lf 828759099600830600) (lf 828759099600830600)) (lf 62128917192781) (lf 3473717)) (node (node (lf 1187975) (lf 98962489540660) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 104463000731660) (lf 132504104607919) (lf 132504104607919)) (lf 57731139264549) (lf 3473785)) (node (node (lf 10256632915856606773254) (lf 5100863546) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 172627285393450) (lf 891800694129475616) (lf 172627285393450) (lf 172627285393450)) (lf 69826438291503) (lf 9060728904)) (node (node (lf 87045020344130017658339344) (lf 8456503368) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125357547602052) (lf 3293443) (lf 6443073560))) (node (node (node (lf 13221798021) (lf 819749698637578284) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 936849886690279432) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 2023623) (lf 3547567)) (node (node (lf 2214731789) (lf 1026919677798645812) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 104465953882132) (lf 12148170915) (lf 12148170915)) (lf 108203214782563847118798918) (lf 9060483096)) (node (node (lf 981871590655615114) (lf 1080983764853276730) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105565935550622) (lf 1071957877524906022) (lf 105565935550622) (lf 105565935550622)) (lf 1657386792259289136) (lf 126450683084811)) (node (node (lf 11476967587) (lf 126450683084876) (lf 11476967587) (lf 11476967587)) (lf 57729796874309) (lf 3260685) (lf 131949449314328))) (node (node (node (lf 79174032212100) (lf 94564443062316) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488437388) (lf 5534689831825006821388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 745501) (lf 3342667)) (node (node (lf 11879587985) (lf 8043645207327418089526) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 891813891356016662) (lf 103916265447573) (lf 103916265447573)) (lf 57731273498697) (lf 981879282806915079)) (node (node (lf 103914654638229) (lf 105559559340096) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171377) (lf 891820490707484740) (lf 106115557171377) (lf 106115557171377)) (lf 679987) (lf 85770362912792)) (node (node (lf 15369281699) (lf 1080983764853325914) (lf 15369281699) (lf 15369281699)) (lf 5167996941) (lf 3277079) (lf 819740902141902876))))))
set_option maxRecDepth 524288 in
private def p22767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc5e1422980de08a2129c08d04a52f260468bc887a301c41e8414580da051204fc089013d029604480a482bb022c0ae415b8116056a0b0c08b02c12f860298be0976701bc5d940a182fa02822f9c5cf0d8e17cc09241bf837e01d261cc06d1871339625c80348c5f1ac43174c6f81ce31ba671c34b04ed327e036819d028930ae02680f10d19182602680f1188d028604480f301410e4e64f8608871b0e4c2d3838c8cff195433f45e1850a038461582590bc1338604080e104b6010c0494cdf8116069c66b4cdd833a0362612c05317a102ee05d85571849086603382188bd717ac05d4cdb809a03c46264cd98206108c06c4cd78206335621280d88b87170c04b45f78d5217da669c557088d334633485cc994332840e2421d843a02ea667c28918553336081866c999719ac33dc6c70cf519b6046828f01b1179603180bb0bca1b142e68079000e30b2164c2c901b117a605d85e50bd21b1435a85cd0cda01dc00483c2998702ec2f285e90d8a1ad42e6866d19860f0a664c32306c9331e037829101b133161f084449987002403c4cc18072025a65fc0e7082a32ca65ec40d00c60e741ed83c499771a0c22345ef8bde02ea65cc0bb0bca1b142e68078996f018c0a5813a97b7127c5ed4cb58ba21a1a659c3dd0b7b018c2de4cb18bca02ea612cc25056930b661682188c3f04c422b45e18126178430f4cad80c632b231ac5d10c6932be072807d80c601f2656c03d00e9317e0a580e5050a30da627c49f089530de0318c4f0d26187c10b8011000e30da627c0630baa180462f421d989e0872303c5fd0c0d18ae349862a8ccb1ad43324cab83be09ea339c6550ce5170e2e180ba8bcf179c05d4bdb8176112c5ed85e499530a542b741bf98fa06fa653c5d10bb93296149836099471b3c326c6c90c9932862fe8610993f1aa43144c9d8d1619542f145e18d26178264dc6bb0cb517062e0868a99330dcc1ae4c058b1a167a325cc050c951aee35e86ba8bdb17b405d4c9785b20bba32bc3690cae192a64acc1305d9324e16c82ec992306941b24c8f8c82197c3618bb8991b190432f86c30b41322e27e8bc699130b6c1a046cb8d9a1b2c2d84c878be61b1c2e74c8585b20d0432586cd0d6e167a641c365033e0e52640c42701b131fe18c836498f303e40e44c4185b231e2312c24d0176310431246238d8a188a30dc6b50c3531f630885d18d6a1742637c06718dd31ee0a581be98ab019405d8c55027d31e61768bff068131de366864a98eb03541b24c739826167a319c6250c660aca638c04f17c131be01d8074982b30542cf45db8d8e176a613cc270565028e04480a298db2eec34d4c65810a019c0ed8c65049a31ae30c8c538d8e1892627cc530c35028e07b80a28c2f019c63245c38bca1b142ec45c18176170c2f745bb8c2e187c2dd85c10b9a19c46274c698bd202ea2dec0bb0bca17a42dd85bd0b9a19b4627cc4f00f1319e35a866c98cb076c10c4c63873a0f22630c10103a1317e03a80050271317604982b118b7176c319c6c70c6531660478c5788420362628cc51017517f635a85fc98ab17f4629c6b50bd131462f58be9027118de2e08636989f00241e24c4d8112028a2fcc6c50bf130f60328c3c9897019401e80e50296308e03a80bb18461732624c6a90c11311e04480a0986730cc30b4c45832a04e2621c6c50c2d181636386048cd31b143344c418d8e179a61fc19f05260de41b0415f8116057a61ec10d187702ec2f485bd0bfa04ea61cc10f028917fe2ff86a90c3930de09c8075186b17e4619c6c50b99183e0df81230c1e30c636385f280ff013403f4c2f8b82187a616c61f017617042f641638116058a615c1db042d058e08a816298530ac4613c0bb184b18c4611c6c50bc92f061d084ca8d5f030406183648b8f171c3574bbd977a1672324c08b02c50d7e2c68bc086bb0d7c069835c8b9317243244bff97fe192a610c1e703d2162260fc3c1094a13e260ecc070b97172c3654c1b8b1e14142ce45b18b1a16c25fdcbfb0c95306616c8c178b4230561778c138d7218ee364863a8b8b1aec2e28c118cb60da22e5c5cb0d6e1682607c2dd0609303608e82ee981716342d04c0997ce00d232bc5cb0cad301e2ca85b0980b172c32b836a9807195c321c6cd0c8518f631e836b0b8a196a600c6cb17ff1b3431c4bfd85ae0bba5fdc6cd0d6d2fe62e2864706210b4635e863c857f0b4415f80d888a70a64129444d889a03142294bf78b2a0c3a132c1df04ca094a5ebc3a517ad2fd619d89ef86920c0a4f3c9e713de13ec28389f093df27d427e89ee93cf27ac4f4850113cd2fce1598bf18c2e1b143184bef818a03540e54bed80e2165c1e84beb8cde2fa635485fe8197032c068803497cf07840f1858880ff01ac080807e97cb03e40ce81c897c710cc06c4be181f21a36035807e83a71b1434641cd83a603040e64bdf884a11425eec4450cd22f6e362868297b30a542a74bd7811e10a41fb4bcf811e0e845e74bd588462f4e038839f07a12f4603580fd00fd2f3e21083f68403083c1008034979b0d4c2d54bcb869a16aa5e4c1e504a52f1e2cf84c5178b1ae434ec6c90d392f0e2758bb29783167c5dfc5af177b1adc5ddc6cd0d952ee62c885a0976f0aac2af4bb585b60cfa5d9c1e5052e08a212ec2ab04b92ec621e844113c5) (q (ReplayFast.packedGroup 6 0x62408e813118321c5a38fc4830e3e373c647847b0ddd323e6e7808901160d340c4811d026211ec64787109bc714cc2d74de18a8a15c2568cad515a205a45464ddf890a11fc3a04ddd811202346424ddb898a18fe34a863e9bb30d2c044808d058e37326ebc0890116062238fcdcf08f61c7a647cc8f192d375635c863b1925374e2e3855a9b9b14bc13d4d53882a354a552c08901162a865528aa097f3031c014814495af16446e94aa59b9a2b5c0b68aa4962b2fe43684aa195422c526e8cdd10621374e18885a11ba3172436145b983b616e26e7c08f011611e2569c0890116061a550cad302e22a826e6c16702d22a3a6e5c1eb03da1622051c0a306a6311a665c415073a0f2466583ee9b9310641ce84dd0791371e04384170d3137160d2815a9b87164c2d74dc181fe36fe0cf80d89b7b11d41fb4dbb81fe068406c4261851e09846dcc1df04a536660cf8d989b6f0de41ad49c98a16141c4e44db58a02141427e89c29b6714d44e646cb8d961ada6d8c507098e2f165e2859e9b5f067c0e84dad87f60fe45484dab8aba36a62e386be9b4f35945dc4d459a8a0f0a6d2c10101e62a5a6d1c40f07b636866a783c69b3f00e41fd80949b3b11bc1f54d9b89d608a26ccc29306b532fe65f85dc9b2f023414c80d89b2b039c03a4d93821204345404d918232192261dc0651875363e02f803483b30a0c0ec82570499363620e84d70789316e62d82b29afb10a46be4d8b85ba0d441824d89834a0a641ad426f84de361e07a8c4c97b310cc5ec4d85894e13126c1c20306053606088815a9aff149c2d54d7d874a0f426bdc52d0aed35e635c8c0a9aef166c2344d758b360cb26b9c5b5059a15c26b8c34904160c2a6b7c2dd060d35b624384749ad712bc28e4d698b52169c2b74d6785320d823afc6b90b411d1e2da85aa85931d1c3af42b985720b226b2cc9b06d5358e09883089ac312bc266434585b20d123a3c4810e8d357e35d85a0868f0b6c1a34c91853232426aec0670ce2319c6178c69001a08626adc08901e603626acc0f71aaf01646234d558bb619aa6a9c39d07ba35461e28d4f99a201e26a6c1a1020233526a5c0650d622fac09f4d49896614726a3c0e107fa011404b4d4599a201da6a1c115193d125624a84729a83068c08a815a9a7f154c26b85409a7b04640ad4d3b81c6011420180969a2314a46884d3988e6057a319c25703b218ca69bc059189934d60ce837903a1343e687854e99cb12ec67244e789c2139c2c44d33809e1a321d3c3a70b1134c633983c29a5f0d441814d2d821604921c1c38b070616aa1bdc42307a10dbe1b7837b0b5533e61bc8cf89a57075c6568c33042d34a616e83029a4f104434c437f86fe16aa653c03907c2100c03b8ca7012906ae0d581449a4b0dcc1ad4d238032311a690c4af099533de14481db010a019c634861b19ed33760368cdc8adb034c0e4456b8ada15ac2d54d1f81ae113a68ec0f500ae09b46264be386a614bc13e4615835a2f8a0fcc1d9049a18540fc4d1b8a9e12cc2914d1987320f0a68bc6550c41345610c80150789344e14284d90aaa15025f1c2a117c5344625785229a1f12cc27a4d0d8a4e148a63ecc7d0381342e04a84810381342616c833e958f100c04a4ac19582136c5634d07895e1622682c2ed0c7619641b44d038846113a680c0c301820d821bbc3770b5533fe01983be99fb0a1426c855517e72fcc10c4cbb8d3232ea303c13b0c0e054a67dc36706b933e60cf836099ef085c67ac30d06b533ce23d815299e32f9c1084cef8ba201e25e9c43117a533b6028868c99d70e641e24ce9854209e621880d884eb09e42d4827499cf14ac13b4633850618cc126427180ae03cc1388181013d33660798c4c998b17e46224cc186ce0d6a65fc5d100e932c60c78167007606fa2f9c03b0be601d2642c52b04f5319632e836a98c70e8c2c44c5f832e1a62139c05704e6313262ec075186a3112627c2a106c5185630a86268d9b0384021825b0d99312e080844e8663052c62240a180aa0282195c59b06550ca61948585066130b60cb8c3c8d9b020462e45e1810217822e1c0810b851b260338c2c843b019c10e46c78b223212362c087197d16ee03485ba8d7b064462546b581d23312359c411189d1ac620b8c628d5701c466c46a9832232da353c19118bd1a960408cc08d470a24632407980c601e203ac06300e901ee031807a80ef018c03b421780ce085a04bc081012d0936042824c82a7020c0a943c580d20f12049c08101250fb604383ec878701a41e143c980d20f221e3c069078d086e033821a843f019c10f413f80ca04fa09dc065027504f6032813c8273019409c43eb810e0faa04ac08101290266040809887df021c1f746478d7a191a34fc6bd0d3d1a0636486808c5b1b2431646158d6a18522fac6b50be91a663628cb08b731b142dc46798d8a1a9a32fc6c50cf1197632f865c8ca7197c32946418cbe190234bc6990d2d19de34c86768d431ac435146758d6219d234ac6b10d41160636685808cab195435546938caa1a52345c6550d15199e32a86668d231a4c35246638d521a42309c6a90c2516fe36386628b031acc2c040178b7e005a2dcc5b9002d06fe0728063037d333e0338cce988b04340328c4488a702342294265811a09921fbc08f07ed029e04480a69787) (ReplayFast.packedGroup 6 0x1bc279802714aa0062013c0d1017e01ac5708a470aca114200cc14900d6009c00c85ab077e12b470284cd0b320bf4067833d0702290a2c5c06b1c75128e57f8a5709ee0424038806d0dbe162c35c86c10c9a1a5c2518487033210dc241847b08d217ec2cd86050dae054c64486d895ff2bfc27b81471c0d2bfe27b81470dbd172e2e585ac94af13dc7168a5500c228a41ed8a570b563874570c38915c1295e1ed8e0d1c39295601380190a520efa51ec47102b928de0c880eb187528a6514806b1c16388452f4a2980c20f741ed80d1017e113c5c9475d83221b6e084813a886f066409d406180c213dc0368071086e2bfc0a48e0b1c2e2e222f9c46d02a510de03084371c1617ca36ac37506b517ce2f9837515c117ce0388b9f00e20f945ce44398eba0f841f18baa886f01840388437167e01c406880bf07ca113c59e44378be61b6c03083e5087213dc072803b086e01c40368b0e837f06440df45f38872382c03084f700da01c45868109029a03942f944399c1613dc0668071004a05940b3843902b62c7a21cc4f702ca01841f2817100e22c2c5614437832231f2030c06b00e201b451b84f714ba38cc52281910212051c09d85fd0c22382c53880ed0db607040b28171145203b4035807100da28dc0c88109028e04ec300863717d201bc52680bf00c2006404f843714aa391413184410872295c36a82850bd510de076806b00e201b451b81910212051c09d85fd0c2201bc52680cd004a02141448c3b086e28f40e04e45817e006404f825500de01c40358a4d04c6295c14280eb0565390e0b880df012938ce570806b00e238ca720c3ad08ad28f60b38a3c9bff136c14280eb1aba0f2400780151bfd1b8e1ec86e298fb052c63e8074974b096c04b475d8eba2e92349c6bf0b45170624786930c050dfe1c3837e889317042244e3f82f2311a26fc53509bd38f629a8dc28cef19dc1f34e3981ce0a1471bc6991876173400280749c5f076c3644c1b83ea0bcc5d3c63f098d185e144861696ff1b2c6024a3d82b628f259dc52f0b551d8e2c88c7317f91d761f28ba68eaf2cbc1ed8b2a89ef13dc3ae8b3b16fe1d8c03584550eae29bc1e98e3a96ff0f6c5bf4b3b8eba306c59d83e516fd2cee60d8b3b00e22e9c1f08e38983713dc038806b0ec61d5c5394b3b88aa1d72517c6b90c762ff23aec4f7145e01c457787630eaf1414285875d1c6e1d5a517c0d1017e28bc1ed8b3a945f01ac7058a2f14611b962388df489ef034405f806b0db613dc372844f14611b9e3378c6717d231a4005813a8dcb13dc36d8e2f00d601c47058a708dc70f54536458b8dce168460d85a30b161b9428586e29c77382c53d4e35895a1332717c0d1017e13dc2278e2e8cef19dc3604e2f80d61b6c22a8a6d07aa29ea5bfcb7f08aa38d41eb8e2e9c73382c5d54b7f87c60f7471c44f789ee1b6c5bf8e3507c638e603884551c162e9271ac0d1017e01c42278baa96ff1b6c1eb83dd16fe38be7058ba89a472b84706874696ff115427bc6db01a202fc27b8b3b87ba113c57944f78db6034405f8071167513ce27b858309e52cee2278aec95c3033405f81d08e9315ac12346db80e201ac717874914ba2dfc5708e2f00d601c43a48a5d00da2bfc0a486da961702fc69147499c6a0f84717843b088201c403686db1c721d2422a8b0b02962cea3a4c0cd017e01c401380191c1a07441c483750e920efc5cb47498b5614b43a44e398db638d41f28e2f00e201b471c8149161d38e67178e3507ca01c45774e378b2e381271ac0711c5e01ac06680bf094229140e88e3386ea2992718c1d71bfd38be2208e2f08761d22717c3d907b601ac1e98a6f08aa28cc70f80cd017e38c42da81d11c5d38c603583d907b60f4c5378e2b1c3e115451985ab1c1a38be70e8e2d828e385a715c027003214b41df4e29873a0faa61ec1951879033e06780cd06da0d8a713c63b05d938960fa84c69c4718f464b4e2180e201ac52e83d914c128be038806b14660f645174d51802a001c6a84e1f80e201b40358a3b07b228da70ec07100d629241ec8a449c3714b42654e1986960b1c1ca4e178dbe1b6e21d86da95c311545704e15877e115a5bfc3db07c22dfa709c5cd0cd20f0a708cd550129341629885aa95970b5c6824a35828e28d22ffc5ff0296053456545ff95aa052457a421f843e17fc09f4e0f9472051c5184e0d819a02fc0e8834d0395382e06880bf089d38261b4865d0da5381e24086da959b052c0a68acc990f321c03a46e38dc63816038806f095a13d2701c5d30cde0f6c1e1800900ed380628c851b09dd37fe14286c88b7716ec10c4dfd851a0862677c44519de1a1a6fdc0cb07a137e621883d09bef152c25984ee99930a746644df587420fda6f9c28701c231a26f8c195021a04fa2bac065033217b22b9c5730b4a15d2303c195021a059c0a386069bdf06f46f6cd650b4537ae35c869d098537a62c7859c9bcf166c2c442f18afa0bc26f2c4731afa11a23b3c3b10a16130a3a9c19f1b2d1cd6170812b06111cbe151855c8d5b292c5a983d716a91a7e34f86ac8e47080c18546ef8dde1cd423d8dcf0e5d1bbe37787671b9e11ec3a9471f887a156a38bc08f011611da377c71f0e2e1bbc6e78dde8ddf373c376c6ef08fa1bb238bc7170e45323e29685aa8e2f16441a680890116))) (q (ReplayFast.packedGroup 6 0x395c1fb420186a20802774c42f07a13b9e257852d14ae148c0ef8edc8eaf1d5c520437b86f637e42b9415582aa11d276bc5771dae15c26e8c58d1ba2302a771c03d1a6908061008ed91dc53b962cc8ed50b113b8e09383049dc30e7c76c4a5d87b20f9452e4edf82ae336276ec5230a92094a76dc12700693b6616f82e100693b461a883bb1da13b561718ed49daf109c2274ed585ca00d2769c425089d2efe2c68bbe8b9716342e54e3980ce38e2768c1311da13b167628e8a9da31cd418482df00693b3e098830a9d9b166c17285888bd301a42f44ecb828635da764c6470da13b1e08985889d8b06840c24bff97fe324a761c2d905ae23e2760c4af1ae314ac6b84ebf9baa3012749c59f180a3a4a6edc1f51bb53af6283835e9d77165c2784ba7974e0bb2713c1f51c4d3ae607b8d369d6f030c060836291df23bc28488c49d6b091c6768240944b13fc5124e7d83ea39f26f9c1f50d2737cc2be86929d672fd41814eb1875a0182466c48111993abe23d8ea49d5b16d415f839489ef165c2c484b509ed088e25b82228d97163436546938d26131274cce1d0da12fd60fe820900692f1e5e381f117e9327664e84448d2b141c74c465f8cbe1762349c6950d253aae0778557050e309a331c5eb0cc6123a754c14f03093a9e09883049d4b120443e427980e209e2751c481134d2efe5df85a09d4303542274785837a1e1274fccd91c0b01640c4455d85561572267ce831b523812111c22309e912b625684ce9d3b14b471a44d38a5a134a66cc18519b2062274dc20d09a53a6615585c49d2f084c74ac2d70b220c3a749c58f11d924c62c685910b1e24c239dc0190e76120439e4e91887e110445d4e8f8902235246bc8d7090211ec4644ad3817a031c0e88ad29d1b12044c34e8b830a062407981d09d130aac1b449ff88fa27fa4fcc48113f13a1e24089f49d0b163460b4c0d8b32089c25684f08aff15fc6064e099c1216ba6e9c6bf087a14346e94dab9b563012741c5350a02156a606cc0d08ad3a06445847d10fd39fe0fa85071cfb163471342f398260bca713cc05178e1ae42be8e26940314cc2b849d5890211ec4ea463d824206d431e49db93b611f423d89e293b7280424089d89317166425b858891af232c23e88d68fdf1fbc3f8847f11ad1fbe23d84830fdd25fe24089da923b120448e497d92fa25fc23e898a92fb11ec240897c9cf7277423e89fa9cf30e8473bc05d077d39d64ca8e7389062052738c4b103fe1332737c481107539b60de877c9cd7165c2c4457b8af637ca6edcddb05e539a64728e6789061fd2732ce651062120441f4e65890a120c4f14da381d638c2507cbb91b4e1adc24e8da29057283c24084831055398e72f8e6192fe12144074e5f8902120c4064a0f93ba121441c483390662794242884090671204241883293db283c24089ec8fdb1fb472ec8cb090a1fc23f6c48109061fb272dc05f1cb3016c22b4e578a5a0ea22e2c5c50b3d1a4634886709cab07d4645c4a70b1e322a729c2cf0aed32a66548576992b32545dc4e5180ae029a727c1f51c9b0b5c1764e4b80ae311a724c41f184d391e15182769bd313f46f44e4581ee311a721cc650da538ee1038276992b0b5c64a47cb837206d43e54e3385821a341214d9b8696366a716c151103d304e60985a29c57141c28588c28f4b1e944084e2181aa0d8a70fc64f1c3b16346af473f80321cfa70cc13508ad385e161827e9c1b16542d74bff97fe3422703cc0517f634225e0cc97182630121d4c3a917811aee2808dc10d761b42702c5011bd1300660085ae9c0714342ce4dfd8a6a14041af4df3992a168a31ec63d17f937ae283855c9aa30b046a84dc18b2614d42d64db5828235da6d7c50b16fd368e5dd8c06997703bc65d4345868a2ffc64946cb8d9616826cdc2c104fd28be5178bb88d771aec6024d9583360362385c0190e15360610384d29047208c28388209ae3081c2664d6b85820e326a8c20704fd1e960db87a499df03a46774c1d8b2a30722f0c0670bc1018627e806089bf164c26f4d4b81d2380a69fc0811be534d60748da29a4706646a54cc9883a34fa36bc4350dad32c607f8d34974b010c5d246e387ba1b8a4e4c4fd13912b1e0718ac6994f0a4c6e04c7d81c6329a5e4c14d19611ace07686b28d6301a435843b5881a0ed2251c1a709452ef60208e42963f16d470c4b0f83523322586c4fb1b092c2e14f8d9a814703dc0514aff8a5a3582570c33b1ae11a9606e86a494af14a46b54a5585320992527c297179128e650e8736945313742dd4a1d810602141a249c588660a6c06c49c186861c1a386c71509021c322f4c5e90006003c6a2476d8b0e13d23b5c4af0a52133236fc3751b5d16ee6a885ba8db310cc0d684988a071424281850d14391b5e1ed84388d8313ec284850713951a5e4e28db51381162e0d38d8089ef12dc01a44f38b1a2ef42d643b587360fe41f5404b80960f7c26083b4894710ac238849881a300ec6ca40cf83ba08a2030c58f094e37ac2cf402789ba37f200cc06d00d6006403080d1017e009c067844f1471033e00c8e1e804f01b41ed83dd1c162c4200cc01909ee047422b401994ae28a403084f701a202fc0358aff094605242c58019004e113c523402780de01ac7058a4f09b61db4286876b1c56348a00cc14900e2) (q (ReplayFast.packedGroup 6 0x11e47a28472900b3dec4ad848310093dee23f847b100d20de41b848314053de64548957192a23d27bbc481090a201a7bac08d011e34427b9c34f040609da78fcf1f06d53dc607c8cec9edf075c10d4c738b2231cc7264f6d8afa0bb2668c07b108333447954407880e21027b5c6690cc138460718f2b07f638427b4c0ff04fd3c460748f109ecf0fec6774f658c9a32227b1c7470add02ee07780ba9ec314ac259851e9c8f2ed41b4824b1c8d3d6e04d827e8b1711e42c5847299ff007c67f474788661d1a776c33d0481070e24f81c28c6b18d46564da989663bb254fcf5b1b522a7a7afc11108e934a619b8d289ebb15146a44f5b82e22a7a40bc4db102d088e2cb822309ea00d2514c41d14513d6606e80788caf195c5da4f578762130a54fcaa302ce2a7a6d4c16d1625157e6d4855e9eab00e404947e588fa1f927a9c10d02750a3e2578529051e335a7a8c34d030d3d3e6e582528dcb10ac3724aef95e60f6c5774f4d885637d2567c14b159d3d2e1d183be9e93372c22946358c6a0ac27a3c03900ed3d0600e8f409e8b069c0ad4f4380be00d41dd8e2681770a1c05d4f4180620efa79fc3bf1e7b00cc01882e718c532860c88f3b194204e279dc147151930a6042828304ae30a2409c0530d191de641d8779037a204a79cc825103a122440d4f279d1606740c24e9d81f2074240bcd5d078a1eb600780150d911dfe3bf89970f5a06dc40b477f8efe21040da87d28eff06f40dc877e9c1714b46b94d618a523c9a189c06500ce0c4a671cc2b047d22062978ce28b5b17f436d448b8a72122c2d64783853e033a051cd61108e221c43a850d110a142c44080a30fc622242c687831c16218a713c05f042135864438d611c4e082c74e88850a1a21d26b0cd611105389e440850b10e913d625a83cd09e935862828874901f04c46c5469f8ab61a7c26146f181f2072a203c6f10a52203c37884071072149c41e883f0a0e358429587e69ac320fc60286b90c9a163471387f10e7a201c3fe8c8916fe053c23684871ac1101e40781f10a5220e441f858d0a4e20f46d885070a561f9c4148e270fe20cec10480a7080e2af279ac2270b32360e25984f09ac311d441a4c6d8496342233bc6770b391cf61a48f348de3201c37888391e721ae431d8d6103e2082c63646f1901e20fc2c68f390d6e2eec378873d0b5d2f1e1fa84728e7b20fc2c68f3d1e7e20f43f38e270fe21cf479c86b90c9a14cc29a883b0966147c403824b067d1cf62be82d5178d1bc64078f3f107a3cf441f858d1e721adc3218bbb0d72193431d86f10e7a0d2c1608f3b1b3609dc1258251100e0d7c71e8d090a6620ec3f884b31a920cec6c18d2906160b542c282e10ffa0154187803504260e9427c4f3b83e2080c79d4f3f859a16d441f858d1e721adc5dd8de30ae13cf641f8f3d107213f4283883b107a37862da82cd1bc13cf679c86b90c7635840f8820b1e77201c636cc930fe12c3671e8c6d16193ce6605883e9e6f0cd46074f35866a34a2799cc7706813cc602f8eee962b165458a8c0698af066c045810118ad3cbe0cd815a99a703bc6694cb980c632e2796c03b0216059c07281531da201da66ac0fd00d606b466a4f2b882a0e741e1437d8216063c0a941ed84a607b428e437186fa0dc42d54f29833204fa793c4af0a3d3c7e78f86589e4b039c03c4f23869a3c862da8d7e9e3f193478e4c1785ae305a78ec2d906813c6e0a78c889e330f5c5d4473d80321cf26d4cda90b3d16060a48147149115fe31d82d90afe160278bc2db061d3c5629785b5058e15c2789c52f0b4e159c13f4d51869635426a5c40f1a951d760a3875c9ddb149c7764d818a6236025d2c0e1174931460328c509b7b0e846de4c2d810630b2373c0650dcd3c461f0803f00ed187630e85d300ea001c10c4d458296352c1ed8be90d52004c0028d44987b020c61e4f0f8586080c1244d83869e360a786c34f0b553c2e0808c809e0b07c42634edf8a5a13326b2cd650b3d382e16c8c178242305a3a3c2951b751c2e2448c068b6714b40518351041613342c38d628a930504197432d865a08b419942bd857a15242b940a38a5a028c1038d6081473a6c385852d1ce216cc2d385710aee3b5c2578edd0146382c08084cb179e3bbc22a8157030516ce296874715a616ca74dc52d077a3a6a2d9c52d095e132c26683bb077a07c40ff8e570b6600d422a8ede8e7f08c4199472b8b0e160c196470b857a0b3c29684af099613341de8d3703e207fc72b8ee707e63c142d9c70b00321cfc2d9872a9e0b373c77780d908aa3be40ab81a103053b4630285ce980313a42c44747869a1d1a24ac47308f212540d380d8946b0ef476844d183361922107c4af09a108061078200824f0d440c58187024e3c12515cc01192517fe2ff8a41146a28aa784c25706d13c1e431848110cd3bb62a2851e8b672ffc6208c930496053c31c851f08ea2eec29984870b653bae24089569caf3b9c7758e5703be3bb2439c86f090221ca782c08b00693c0e5278eba9e03067c68081d09dff169c0c54eef811e3bba77ec5a70ae13bee76a8de69df3055c23a428f851e0a5428f4ef7895e14b471a85451deb098428f4ef3851e094a750c0c11d412b1e0228ac69de3068c08a81449ddf0e8401a4eed81ae094a775c4af0a5a147c29185471caf) (ReplayFast.packedGroup 6 0x304346805315220f7c54d4215819a3a8454b818d87ca2a6a066cea1152e03342088fca819b364c5138ea1152e3f245418a8f035a2a6424f8331042a3f440668a87031a0304676868d150a014c0eb8a910d920a3454e8fab15e13f460418a81034a2a3a6c9cea1152e364c198c0e901da3f4210ac4d5042a0cc45134fab819a2a1c144851915112bc67508a97152a2bc41cd8c35888a1a141f6c67b07d90cc67d58a9301aa03041e880210d19085626a8fab1526063406a821507a235f41cf8a951522021c7ea4215819a2a1c10a8a8f1fb230d41984fdf810a3f760438a890a322a527eac03f19713eae7d58fd49fb70f4c68c4fab9d422a5c7e48a8301da103c0668a8700ce063454781a51502020c7ed8fab18d2319c7db83c69f570334543828515163a8454b8fc91506103c0768d451f553f6e0668fb5150d3eae7d58a269b272a3c7ec8d93186b30d403e4fd9833e06a4541814b14fd3f5e1308a888ad315a42284fcd896614642784fcb9f9a2a62066cfcb1a2603340a58fd594fe06a45474fd381d6039c7e8ca831f12289a066ca8f019a17e46c9c18d0352069453f8d93027503362e680cd1a251d4e1438752819b2a6c6748fd101a6039c03e8cad07ba2a1454980cf09d62a7423080cd14fd3f467ce8a8519d23e7c513803d061a039c03a85cd0bf22a3c198c19f03520694541833114fd3f3e7d28a8e9f9b06b45474fcb95063f260cf8a8e819b2a3c0cf8a83019a052c689cf9f144d33a61188a8a819b3e7c0d68a99083e06945408a2701ca033461e433186622a02118c23115191d4e2aa82b4819b035406080cd144e02b4145828715122a3c5458753035206945418a7f1b26052c1158a85007a01d42e685f90d511796038871101b2365c140829d05262a245438a8b03b633a410c86210caa344a2a1c28d081610bc21184290a862a6454b8a9507ca03a42f2848d089511960748cb883cf0a2c54e8283151611940f34fc787ba02e40568281073a3f1c26a80cf150a00f470980789f8f02b46a9803d1f793ee6206839b07d9143e54883990a1d3e9e1198fa715153e7e11a8a8c9f132f8422b4d8d87c634ae1e8839f152133a638884db09b22a4c6748a9c8a8315042f7421f8016003410f4bf18aae03bc140829d05322a1c5448f9f150a185c5f88d8c9977155c65d4d17953a30ce20e841f15261af622c8a9888cb02142758a9300d22a6c06d80c50182030c05e8465144e03f407c8fbb152e2a0c545840f0ab20a0c12b8c2703263ee454c446589d62a4c54d80db007a0f7403c85cd0c4611940ec8a8a88cb040c54b8465081e104c54984eb153911960818a97007a13542328d351525119607f8a8301b6018c04284eb153a0a2c35e869914fe064c68b41e9986601e20f3c0fb144e00f407f8a8302062a5c06d80c30322052c6958a8703ce1194114830d00ea30d47c441e781b603ec51380ff150634ac543814b032200f406181e91526079c114830d00ea17342fc813c83d303fc54180fb144e040c54b80db1a89079e06d80fb144e03fc5418d2b150e079c0f48c2088cb103c2088a9308ca2a62695c14b051234ac1868fc5951a3f0e64c8a8e9983052c0a28a7e8c6b0a0c12b8cc10c69350e0cc8197032629fc5408d4315053f0614e802f02323f042c48de70b2e08a27e0c02f053a138c7d282289f7f19a47d28bc317662a4c26a83c707ba2a6a5edc41117b534966928a8c9f7b2a341168a848023004410c4fbb80d603ec06c4ccd850a0a245458ccd1511363e6318d8e86372a3418d8a7e9f73064422e8a7e9f6f0f6454d4fb589b62a6a7d9c0f91b4a289c7c08fb1807a3eba66ac41b19aa2a627d7c0e900f13eb65458fab847a2a327d4c0ef0ab2112a7d3c67915353e061ed83d3144e2f845484d8d84ae0aca348c31b1519143e26b8a911f020f546c686910a1d3e9618b8a8c9c5f02147174fa3951236245404f9f9f3e3e86077828d07b628a266ac415081e2a5454b808f19a933262aa84d9050a3e840068cc89f430a1403386c9184e07540ed825508a62a227cfca271f3308ec54645418caa150268bc46715311796043840d0bc933262a08d17043119e62ab828701de0f642078cc90cf21a0c7cc4f9b95160a1c07783db14522a1c7cd8f9d845a2a327cdca8b07b6155c20780ef150a00f403c85d70d163e66669848108953e5e0c68f9715062a3c1ba86df01860d6a7cbc18f1de22a027cac4dd073210741e44f9386a6114a7c8c3530136062a7b9c2cf0aee03f41244ad18a5e0b0c7b94a9f953e2b42610c45f0b1111962328c209f1f11d45eb4f8d819e09227c5cbb9125d31ee0728c7a95e33e2c57883fd152d3e2e20183f915293e260a5813c9f0f03ac3194d838a8a360a6efcc3b0dce004c1e14d5181fa34ca5fdc9bf090226ba537c8bf192e250a409c905090a1fe23a6c0fb10251d0e1ed83d314dd1c3e32e83688ddb2ee4093cbfb1769008e0118089005a006c0158dcf1bbe1c3c09386ec8e8314c46a847119b9e1c443a1847b0e811c4623e84810e991c3e388847d0e1d2f8e044808d17c5375e1a881311bad390e7218c069f0b16142c384ee9b9b02240468dcc9f072c9c0a58afc88730f7421c4a7589b629d23b6c5850ed93e0654284c115213dfe06480c706c13df60b481c09ef700b400d83be9e8b00cc01882e692b7)))) (q (q (ReplayFast.packedGroup 6 0x6640568107019a0a542728fdf18aa08cc1868a831b6e2a3a119c21d15160a54272806714fe066405681071876052c79d823d144d08760338a7f03320634549821d144e3e245418dff153508767e9806714fe06640c68a93015a04fc26e8a9d1fbe019c53f80ad03322a3408380cd187631540a5830d04662a0a09fcd5d0f5a0f2200ac13f002a2a740338a7f032a020c0c68a93015a041c0128029019a0a54272821d01b23eec07f8103144e2a0c54b814b081e2a34628830d1f85087600a8a9d00ce29fc0ca8083031a2a4c03280ad081610b421385ef152a2a5c339839d1f6e0f0a09fc13f151e0c3410e8c3c827f2a2c10e813f150e0634549806714fe009401480cd151e13ac205840f19aa03646d28a270d4e2a0a275ca8b1fa6019c53f8195010602b40838c54843b328400ac13f150e019c53f8195031a2a4c05684dd083a00545e88a8e802b033410e80151fa62a2c013cd25151d00560c68a93083a04fc54384dd00ce29fc0ca808300ca02b42f685ef185e19cc0138015079108760c68a93083a04fc54384dd00ce29fc0ca8083015a0c3410e821f831a2a4c0338a7f020e009401480cd01b60cc406c8a97084a108454c8d23152904fe0c68a9300ce29fc0838025005200bc066821f027e036c1988fd3152e2a2c1488cc70d92335c1148421153a2a641868a951536135c691413f829e087c275806714fe0654041818d152602b409f8a9d151a08d454d8a2709ae32ca09fc08300ce29fc0ca80ad00ca053c10f84eb0bd62fa4083802f053e08a4186813e89d706345498067005e107454e829f04520b9408d421f829e019c0c6821f199a2a5c0a78a8f053a13ac0338a7f032a06345498107004a00a406684271e162a6c06c8a8318fe03f42e68a270bf232da666c22704622a2c0a78a8f053a13ac0338a7f032a020c0c68a9300ca02b420785ed0c6e2a6c2ac8cfb056913ae0c6806709ca087e7c2811a831b2a3c10f84eb150e08940c644eb80ce29fc2758c4f83321af2275c0ad09d6087c26a8a8f17a206360c6830d187b03341b24bd185260a645458a891fa638ba275c4eb151d1b7e7cf8a8689d713ac513840b004a00a406686df01b20a8468b46df81fa116454b8411153113ae0c6830d00ce29fc06684eb029630cc54686df150508ce1198a8e89d702bc05b821f09aa019c53f80ad020e04ec5f4861d150e13ac68b421f8062087c1e846df951e2a74119c375189d087e0338a7f015a041c00e80c5081610bc214842315322a5454b8199010e0cc45478a8d18761a3436f8a2702962a0a0c6c06714fe02b4083818d081610bc214842315322a5454b8199010e0cc462a418d803a087c54b818d17a2289a0c6c18d1516087c54b803107a2019c53f810708b22a640cc813f17d208cc0a58a831b4a113a119cfd309aa019c53f80ad0c3a2a1c11984eb02322a74540841f1879063610f8a97004a00a4066818d02061b2468b421f8d7a0cc401883d109aa019c53f80ad020e06642088c550106087c5408a87042f046411940079e4a001c10b45e58bca2a720c6cc0100ce29fc0568107004a00a406680d90d563eec06d80ff152e289c541814b032204e46288be90006174c0c680768a2708c454340678a26019c650ca9d19030a8454740678a26019c5458c0185262a3a033c51300ce2a1c233c29d151d019e7e984671532107c60080671901119e650841d08ce2a4a650c0671fa63004640c513022a2a0404180ad0bda30bc54780d701860a6454481db004e2c2c5494c018a26035c06181151502009401480b7032e063c54c8a83151e18547c48ca7053a2a745138a8b150e2c2c5498fa117b73b4c54b4b0b819a17962f28a9a9453118454945bd9f0228a45134513819a2a3c0a0836489db117454c44e5804a00a406680db066203642138a96878b10747d38a2707b616f4162c4d7153508ce27284ed0b1102b60178281058a2f6c54e8c01045202b453f811709c502b60148281004a03345ed8a9d005e0b1460082290a96036454d854509aa2c2c54980b9016a041c0568233144e0f7409d814b078e2a345418673045a175c7d98a8484673e2411a823301fa2a0c5458a971e7615641ec87b8815b00a41408025019a2f6c54e802f058a3004114854b01b22a6c26a8b0b152602e40568031003a180c5f486730ba631fc1ec83c500120e741cc8079152a2a445138513077e08bc71a4c7f952e369407e8a83144e052c1ee807c98033f3c1624b0b858a300454a8b0b17b62a72585c02f161614547664bdb97b60b12600c2c51f9e0fa41628281005e08a458584b31a921494295825297b70a1c6744af1827e2fac79544e389c63002162ca87050a2a2c066802905022bc4547802501b20a24544802f08a60b146b34af1804a2a1c5788a9705122a241428a8b151e0a3454e80ad0502041c066843315320d9467c8361061a0b94541836706e6145c24f8589064e328453f4af1851a2a7406684271999195614080cd18fd0c667cb8319151d150e0c98bda8433136414682190c421a2c32a85428dcf00f4330c22b1509012e1428f89150603ac218819100ce1b9c26a83d11afa11641cb839f152a2a645488dc71b5a19840258a9a8dcf0a14075819103ae08646178459153210442ba8e2f1fb91b2614a8c80842b1b9c1e140cd842a289c0668ea1152e) (q (ReplayFast.packedGroup 6 0x2a240578a9300e203340138d97151d009e0258a2700c6009c7e9806f150e0a140578a9308522a542178a991b8e18c40eb8a9708622a742ab82b506ce02ec54480cd1ace2a3a05dc1d7152e06340578a93004e01bc54382850096289c7e98063019a02147178c6909aa174410c8a91073e37e41e88a9d01ae02ec1b38cf7151d086601f83e11f5d075e0eb80af152601c421180cd0e220f120f4c1911505075e54e8a8f015e2a4c2118b0b031b02bc5498071019a30cc54e818d1532104420b8a97152a320462c418d815e041e22c8a92816f28a4057c0af0096289c0138fd300de2a1c1428fb505322a6a057c41b15322f6c013806f150e0a140258a271fa60f6c2078fb50b7501be037829715120a7c54e80271fa62a6c2aa8f9d0c662a12037c06f019a02bc54b8c59152a041c05b8a92820f02bc54b806f019a108c08340b7815e2a5c03780cd016e2a6421281078e22036205bc0af152e01bc54d80270096289c066871101b2109c54e84d7050e1b14056c0ad151902be03780270546012c51380cd15361c441f280d9015e02dc5498679153a0634219842d04522a6454a830d020e0c6c5788f2b000a19cc2eb8078815f2a6c05783cf152502be01386790a962a72056c319033229fa013c027151501e61ed8fae804f009c54d406b99822a0a013c513004e1c4406684d909b62a74549829504f1009e7e280270096289c0388a9307ba01bc54380ad061a01ac5428237151901ae7b7803d03d1009e0138a9d0e22033403c8a8700d6300406c407980f21c440258a27019a331c1e78a9304562a1405680ae80f301e428940af8096289c1ee803d0816368203cc027153a012c51380cd051a01ac3368a89015e185c62185cd00f22a4c20e829880f3012c5138d8d0096289c03c803f1a5501ae14687110096289c06680d7081601ac14c8a930d562a5c2a9821903b62a2413081d715090a661ee85ba80d7012c05740278e22012c51380cd004e0a5454b80d9066210c42168a93152a32f43388c2f1aa600f4542822b150e185c7eb404b9f5a3e642338a9d0e2201ac0258a9701fa0334162842301b22a1436f8a9b1fa6075c67e825715120a6454744678e2201ac0258a9701fa0334162842307890b160258a9701fa1c4403580cd058a2a7421383c599020362162ca9300962a5c54d85551f323094287404b8dbe2a6c0258a7f058a28a4142840f07b2136c7d4868718ce186c68a404b850a3f4c54d8f89150606440258a93081e0f6440b404b9f122a0c0c88a9b1fa60e145478a8d199208ec54e804b15090e1620886bc858b3e24541849f09d90a4e20783d319d5087e0c98a82831b2a742168a9508662a6404380690662102c0ee81e5150a2a24141818d0bda087631581d8831b041c6a140b7951615647e980b703ba07945428633151102de2148a95085e2a642188a9d1fa6005411481071a260f9405b410783320c6a05bc063010e0a1c2058cbb197236b401b839f019502be51380ad81ca2a0c7e98a8b06622a5c0668a8d070a3182033c52b04fd00be0c98dc6804f040c36440259506289c0a580af016e02e4013806f004a2a1c5458a8d151e32641868c36804f1c440668027052a335a012cc81019a01bc0128a86804f2a2c5478a83144e009c54380cd19023e941b2402799020334012c6a7061a0d94547401580620634549801515020094205841b082a087c54c4025802a2a040338a7f015a041c0128029019a009c54c8293058a2a747ef843301b200bc54b8da519be03f45418a8b144e052c51b402f8526009c54c802f043a2a1c0c68a9300ce29fc05683c515060644215cfb5027d0f1614982c5153a3f7c0138a99005e0874543818d1526019c53f8065015a00940148f890e8e3e045138a8b19860f143388673185e175c003813700f90f160c68a931f020b1454e8027153210cc00a8a8100623cac10fc21f15290b1614980271532009400a8a81058a2a2c66f8a97031a2a4c10e8a8709ba00bc0338a7f015a04fc0c88a831f1216f2162c18d1526087454384dd004e2a64149802f00ce29fc0568025005204fc0c88a831f1235345138fa1152d0a4e10e8a87031a2a4c1628c81153a1374547829305322a2c5448bf10c2e2a5c31086731b923e5454a8bcf15210b1665080151502009c54c8471152a11ac10e8a87031a2a4c26e8cca843b119c00a8a81043a2a747e08a8e843b08741628a27031a2a4c1188f9a858b06347d38a92846710ac10fc47107ed08760138a99005e019c53f80250052033454b8d4d084a2a0c06c819101fa289c0a5802715320054540818d1526019c53f80ad020e30ec2f4808707ae2a545488471179d00be0128029019a036c19880d9084a2a5a013c027150e00bc7e98ce8805f00545408a8f043e0c340178027150e0a74114811909c632445448085153a13540338a7f033206345498065015a041c0128c3b0bde0f143398a97078e1ac410e8a951e76315c541421f804e2a1c547829d00ce29fc0cc818d152600545408119015a041c0178f290c0619cc10f8c55010a021c0078a89152a0f2426a82290a360c942c4421f831a2a4c2728a9d058a087a10ec23515360f745134027843a2a2c0c68a9304662a7426e8c01019a13ac10f830d004d13ae0c68a9304662a7426e806714fe0664056813e84670874545806714fe) (ReplayFast.packedGroup 6 0xe9a2bcc877090221d22b6cb2515f6052c5254567853a08a22b1c1a506c5154e601830e841f14a4107449d96fe12746f6454b881e111a178c1f505e1144e0fa869d0c763db4262450f894a15e46f1851e8a07302c36586c3093a319227dc4ef0d9513b658a86cf0da618ec326865d09da325a277c487093a11d40a78f1e89db0dac303834089d707d415fcdd51815009e15f85b5004d13a66728d0c89cb142428389d089c7103c6a24493832207020dfc14b037d119e2b385630b5510c60a68f2c88570b645d3441980e23b82205c0c30ad90fae0d4829d06b50f3e4a181bd126d0f1621083f68727105c6ce439180f2103c709438f80b6015c0c4438580c60a1461141cf817a031c0e7437586962cea0aec11102b90cc602a8e44863b04440cd815c80230044281831d0a16141450d431d8a06288425e8503144901f603e850b17890bc634e863b05e2131218dc52f040a385a18cc5b50a5e0b1c2bb42c586921cf402d8f36856b06d46f642a186a6061214cc58d14050a5e25a83cd09dd09e61a782031a5108de41a848513a508c601880210269087e2d285a9071d07a65808ae30292297a0f3c19b0de107963e884810f89075e0d38648831b0b1c1c7413d89f6129c34f41398a4e295c7a5851c820f0a2471740cd8a66358205fc3511ac502ee0758c2681732ed4644824d0726054a05bcc89029e02c66b686ca815f0d442c2813108ae0c241d68f04815b14ac7b082770a661cba03ec50b098d01ae07b809e809714c41038e34806f0a846df4027869a0e42004c41101c60fec23781530c1a312433f85df07d6002404a402581da349a00ac3491e6d004634b89c90d822732005c0591ddd001e2a7842d0a4500160128a870462001c1868025150e012c513800515160a1c141800b153a2a245498a9b17663f1c2748e011529001e0128a87000e29fc0258a2700222a0c0a58005004e036c00a806b15160a0c0058a89151e2a4c54d81e507ba01f401b85cd198a2a02035c025150e00140038a7f004e01ac54481e70cc101ae5478025150e001c53f804b144e0044541814b004e036c00a81e5006e2a043738c5c806f37147c88452804b2a340028a8f050a2a2c64c8005000e29fc0258a2700222a0c0a5802701b600945428cad0b9a17e405a830d027900960028285046e2a2a008c005004e03fc5458a8f05062a241438a9d050a2a1c05c804b144e00447df85cc8023009c07f8a8b00162a4c0028285150e3ecc7de400b800a2a3c1418a89050e2a741428a871f4a2f0a002c027001600dc5498005070a3692002c00b009602bc0138105004a2a5454180371526001c53f8a2701622a1c00285cd0bf2310c6be84d500221aa2012c00714fe012c20c84170049001654180b1150e001c53f804b144e052c0578027020a02b400580371526036c03a806b000a2a445ea84d50c3a2fa435440b19f7a001c53f804b144e052c0578a8b015a009c06d80c3019a32b40588a890c6a2a3a058c5d50c6e02bc54580ad001600dc549802701b62f0c54e8a9b0ea60d9c75b8a8e815f3f14056c00b061a3f3c54380ad08222a6401b8106815b001c53f80270096289c54b8da502062a0c3538a8a806f001c53f80270096103c20e841b152e3694012ca9d004a2a62005c0bb150e2a3c0038a7f004e030c0258a27019a002c0a58a8d15060c5c36a400b800e29fc01b81e9006e06342e686690c46001c53f819515022a3c05d8a87001602dc5458015015e0c7419280b1152602b454281d9151207946e284531f26019a056c0271b4a02fc05e804b144e00540568a9107c23462058c007189e29fa057c027006e001c53f819515022a3c05d8a87001602dc54580db0186012c5138015019a02bc54486351f7902be6e281c71b1100de54780bb150e002c05b8a8b000e29fc01380db0096289c0318c23006e001401f803d18a22a44542830d015d002e0038a7f004e036c061804b144e00540668085010602c4001800b15122a0403a81e51b8a173422985f90a5604e47c8837119e902ee547804b144e001c53f80bb151a052c541837503ad02ee547800714fe009c06d804b144e087c1b380bb0ba609e43098a83032231ec24181c48177009c06d804b144e01d40c68003017509e61ba8a8c843f2a3c0ebc027018603341b0418d804e001c53f8191150636940cc8a9901b6012c513807d1f02041a05dc0bb1516001c53f804b1c72289a05dca8f000e29fc01380db0096289c07f8a83032230dc546830d06e602dc04280831f4502de0038a7f004e03fc541819101b6012c51380631c6d02be0ee8027018602fc05e804b144e005411484d5006a3bbc1cf8a9515261b1454d406b8096289c01f802701b6012c5138015019a086403a8da500d502b60ee8d8e80df127c2494007800e144c013800701fe2a0c0818a9708c211745498a99081e064c0578a8d0caa2a3a003ca29000e173454580ad150e0a147da845d00de2a62003c015019a051454580ad150e0c3427682850096289c013841b015e064c5418da51f0201e400380091a621882057c02701b610aa056c015019a1a440a2406f883619a401380db0096289c03183c707920f6c0078da5043e1a62013c0af1526009c037842f015a2a62037c0af1526009c05b8a7f151e063406681951502022c0388199153218542f240278176))) (q (ReplayFast.packedGroup 6 0x3cbc0cd8119060a0d2405280d116ca096457180e10bba0ba404f809302da2c6c00c8f2f0232066c0af8031003a2c04032816717120e5c27387f503322e442388b8f1a8e2e0c264c4c9077d139e18283491d9a085a1cbc41b082a2e442388b8e842f0d745bc4167823200c400e8167171e34e46a38ee91706085c27383bf09923aea0b3cd7d09663082068c5d102ce034452f4167833631e2052cc7903d1024e12c80e115c601045808109012617742fa81231ee207a204fcae3160204241748b2f028e064404f81671575027e2dc8349069e01ec6b7809f018603041cb409f8b720d3c00c80a480f7006402b807b013d16e65718b01165e0064174830b0b722aec02b807b0406027a2dcc191028e04240b3c04102e2037c09185f50bba1844685407b803203cc5978ae301e2297c0a6803b01ea2dac06d82e900f62c046a08b1b0216059c0c781230c1e17dc1b385d316f231bc1f58b58872f0d6c5bc407b81e603c45978ae314be01d42e6806c80eb17e43ae406d807603940a6807480330d4418582030032336c405401986a20c14170830b02ca2b8c1748a5f00c600ec0368b0103d2042409185f10bee174c03a807b01a202a406e801916d62aec130822b01122d945ac839717e901b66c58ef106a20c141708d8b15c61ffc6c58bf900da2b8c58d810b010600ec0318351060a0b8418581e102ca0ba409185f1101a03740738abb16d6015c1158261006a2d645b28397872e16e2406cae305d200ec0b28b1b0216321c091480b86a20c141708abb15c60ba40b283511b160c2c182858510162c0464f818a901708e45b58807028e3dc459748078212038402081230bea1774049825916ca3d245bc47ff829a05140ce8b2e8feb02141418c688f9302140408ab28b870cdc6c544f18b0a161c278455383e2324a2a6c4ff094e3d5a0f7c4bb03dd13be2a9836a803f007c50d42998c96322200fc01f0a9a1f2427785c30906306423f82988b871f242a684ef192e190436187f506a61ffc2e185a28fff1f242a684ef192e1904361801f06a6302c23d88368feb007c1a987f50de7120c37947f5803e0d4c40e847f13611f2600f8353069e1fba2a6c01f069e0d4c2a687ee8edf3b5401a84bb1bcd170e28585051072012c41d407181c601c22a6c54d0b86007c1a986f388f61204413463d890220b22e1c4830a9b007c1a9854d0f9211fc3ba454d86a6007c090883508fa20a227dc80102421e6a277c01f06a62012276c42d07ed08161b58c9b180907ee55286f282e7092c7b0411b8282046a0b5c54d1a9102c60fd8205006901c61fd840d0b85007e1a58353069e007c2cd84ed130a01c428180b100e326141a5834f06a6007c2cd84ed02d601c4730416b930a0d2c1a78353003e166c27688ad14fe228a038c07109f6201a038cec300e205cc64b8e230c7205ac799417382e605bc78f44ed908613b4472883f132a24a431e87d089db399c739846b090613b4277880a89f729fc3fe401f930a007c50d44ed90161fd427687fe81630d2c1a98e5e803f007c05840719eee253a00fc14f003e121c038898506960d4c1a784fb090612143b7834f1d3228823b7c76f129d13ee27d87f1100e1dbe2d88ca31e3913ee240880d09f6262c3b744fb890213ec401407186a6053c1a5834f00e239d47348f1d1e3e193c1688c9702e639b441f4a839eee253c241880294370d4c73248439086120c50c401f803e26161a9883280e3259c241880a803f0d4c6a08de50096007c11386bd08e611a41d28071029e373c2598fcd18423b3477d8ebb1b520b5410285331cca0d4c1a7834b18161ae435f882b0fda18ec2e382ef023a115c0058275054637ac4c2883d8902121441e401f88e60d4c6a08469074a0d3c2d48a8302b237942598c2105ce007c50d8e18950b31044a54a8388e60d4c6a084691a7a2a0c2c448ef9c5623ba541c4b31af92a0656d858115f126164c287c294ff165436585a1090e1ae4511c4750c9a3c6a276c2db09da301a4cdc99b1316288a52bcadf164e051c57e4985930a27844688955105e06dc78f47a99e82115a3bdc7cf0f5206e43bd4a29976608a414f8d60944f059c1b54a25834a34f2510c5b111cd286e2c38071077e3bbc0f084cc9393016422b46778a1a19da33fc18f0cfd1836080860c931706f431a4431831e10c23a1c3d90e8522062098cd28be7065c2f94875882a38a240bc3e51f610fce08183f286eb16d41ba47ad881e3f6a1f5c32307d50a5e2cb82968ea70674630472f81ba3d1a163c2c711011bc601c8f5889eb165c27a437d82ce0df218ec17706391b9e2948d208dbf149c7ae46d58346058a364c5271db91b162098eaa8d83039c6a946bd85c6262a358c39f08ad1aa62118c4a8b83170436d46a79f1a091a34fc0f31aad1a5e0798e3e8d23016c604467f81be3df233cc1951ea519c612c8f548cdb077c229466180b20e841df465581c2316c049463586d6326c605463386ba2df2312c52f1799188e323830e8c3b175419f43e987d21022306c427006d181e78b86038d462ed22f7c29f048d17b6298834b058238ea0c6c34b0b6a06322f4c58f00c20eb46f486b90afe1ada2b4cf8314b10fce213856886570cac0a24155892a0fcc06c849702a91796291851d0536153a2efcf630aed175604286248b7b03fc0e845bb9e8a) (q (ReplayFast.packedGroup 6 0x302c35b8801183a05bc79c46c780f6251a1e7c07b102505460a7815108ea26c203dc3cf1e4601ea30bc3f50a390f3e30b86cf079e1b1c4ba8c0b183a1adc244816f12e51b1e16d8bb90c6a1b1c56b86b90362051c4c5863b0c9a29bc1a0835102623aa21e7c617126e1e6c1e78da68d9f25ec4df8da7037a1ef2363c2db177230745df863515ae1ae4361841f0c9a19745da834106d20a0c4824617922223ec483898b0f2501ee03d8afc89f73d94367416f977631dc60384870e7502e67218299016f121c0a7847480f7185c05b80b909ca286c03d88ef1046141c2c68c170f7101ee05b807a817302dc30b84fb0d8e1c2c16d87f916362dfc35c84870c9a32240a7847510422dfc2438b1b0d721934644814f08ea18ec16d80b908fe05bc17788bc8ff3164441288c7182a04843de470b89f6244444e87f9178204843c946c7938e242446086c716fe053c6b68b3a89f723cc453859105ae13ec60a40b78e1628842728a1b016e141c4dd8c0b183a11ec35c8487144626d239dcf1b08e902de4db8c0b0d7211ec32680b713651c2e0b286170e161cec4298bfb16fe02e424388c30d8e053c23a89b881730b6c2c88b1b06be2dfc35c86b70a76121c3268643176a3224188830f029e065c08681db08ea02e2429c90d113a244458d8e7f0bd20d7c35c885312162516299864d02e6342239dc9c7121223043638b7f029e121c23a873a8e1725144a488f3114e253473f870b10c124160758c2c81732dfc644846d117a39fc05c481b829e0a8230bc4b10c2e241440d84e51572208c2838bb91346307255cc61700f5206e48286170962206c4a349a38d72121c3268c89029e05445b5481b8b2216745bf86b9090e1934644814f08da11d44d1881a928f209424189be904320840a889b4920b204c30bc4b102ca24144a380110c2e13924a3c90509622ae44a34b6b88ea26d255cc59102620d442ce86b90c9a32240a78189030a059c55c4947920a12c409883510b22167435c864d1912053c0c281b11b4e25ec5bf848708ea11b44b949418582338c6cd470b980a1adc5dd8ebd16fe38f42998487128e12cc10b89430e1625047358b659df20b9a0b3c33b02cd143e125850e8e1f1a8c74a410785b616345df8bb91b4e1ae435b86c3183a064c32686430cba107c5da830f06d203ac083461985561c3a30bc59505b613542d08ad7183a1ae435b864d0c86322419f830f021a185c30c86050be52cee71689b29437286c48444e5938e13944e74b1b8b3e30142c88910951b00445be49a582022a322f4c4a70bd120763b884830f65206640c84850906269240cc81d0902206258ac801127f121449f4ab9838e028469b8456956f2c5455c83fb07f22ada55ccb8108062ae258acabb171e0ff45c14b0b85062d32268c4d1031126e64da847d135524164838481120912c6258894292df25bc4dc4afd935a12044de4af9917e120445d4af19d4626da0d4c1a908d12b6e1228ab304811d36122874d04812ace07d868c954b3bc47934a219442252a2e1c1310b851cee4db847b1365029639d80a4842b1cec10a476f8e761dba348c73b0d2102c639d80b082ab1cec0aa460d8e7618322efc73b0bbd13a639d84e889ef1cec27b40278e76009a54ec73b18b1002e39d800a95371cec79840378e7600da54cc73b1dc90a3e39d828e952f1cec7a142238e76088a3a3c73b0e8d125639d8494952b1cec7774a938e763bea100c73b04012a4639d8ed8946b1cec51a4a8f8e763b52546c73b1d592a2e39d8bf495131cec6dd4a878e76329a15cc73b057129fe39d8d5a94ab1cec6a646158e76185206cc73b01b100d639d803488ef34e423b4a21928a141c4a44a1b921a141c48749a3890a11fc4d149c58e762f1c01a4985907a16224b7c481135120f639d8ce4906f1cec75940cd84960332417c52b0b551346268818a903f1cec0968eda901b374c701480b87320eca403c5b51af51ffe23583f68e870fdc23581528e4714c45e646d784161daa338cf091769186e1a98276815702ac03b460f832607022fbc05d1c0917c62f88a7b1e322eaa14dc51d0a460a6c7a745f18dae1d0c53944b1890224fa0eec4b103ba13322f0c3fb0d4916e600f806689cf25bc284894a842b022c6ca400f9bbe003c10a4453883a0f1a1dbc66b0b7e0eda225c4130aae112a205c4af02d617921f5c481090a101a1cbc9cd139e230c703894884e3076c144824c80db0df4768806c842f14ac25d82510a3d059e1a78722824720f4417848313c103463d68d551a75029604689c48127020c62f407b934e121440f401995c60ba400c80931a822c6c08580a5069e0d24068830d1ade01ec55d804102da085c09185f118862de452a83eb02ce2d9210bcd41163605b40208217165e053452f823916d62de452a83eb16ca17845ac4217833a2f9420581c914be36e406d80ff16ca2dac3388b790bba0fac30d8167999e2d62068c0a50692085a052cc0f060a0b840498b79013f06a40a240938126027c185820300f5027e049809f069209c46b782168127027c049830b1ade0d240528b6b1b322de2052cae31576027c00c8093060e0b847978b1b02da16141858349069e2c041748807014a067c5bc40938406027c0498b6b187e2de2049c09303be114c5bc409395762b8c04f801905d22d94049816d1636) (ReplayFast.packedGroup 6 0xc2c57081fd02a2059c04f85f082cf2fbc4b9838c813f0d2418582090dde0c1454883cd05c2161c2c281fd02ce13e45278225052e10e454d8479013e087c68d409f8db2027c23444f986920c1417085870b0a0c2c22b8a9b08f213e410f829a89f32a44170809f09f1275e4eb833b05f609224ebc12b02661bbc19d8349060613dc0fe85f093a7245420c49c786923c823d8c7b10f7a12243d94009821600224dfcb4107b62cfa4deca81029a2b3a4c5c9bd13160f5c1f08b9c937b2e6453183db172d26ee6fa85e4937312cc73544f98b0a13e41e686d908d125ee7b8897a936f0a4412449b5939a26b421f89bc8b03160451d47b98f721ebc21f87b2931729941e98a66904f36e429185a51906087a3e7c915011e0e844bb45f1848e1a9c2b385f08f87113441347bf8f861f3c21e87be831b063458f47df9316292a3ecc7df0a121f624d9c87d02a117c62f8838c936312dc0a84977952225da3e1c43b08821f0a4d7c82702a126ae2958d9a88cb119465c80dd157526a603d87ba934f269c26c84db1719269e5aa84d716bd26965c98b8508062af24d1c9af135626a458689a692f325e452684d714a5262e5aa83db16b12626003851e9303147c290808f107925ee638830a831b37640c6497989b229d245dc8bb165d17c606180d3039510e621c85f0904f209c4bc83e507be296a4bcca6107c22e1241dcced0d1a04cc18544b7907629845c983db171512d62c384b5096e25de39d830492eb10ec4fa497381ae31d245dc3e1165121f641d8946904f2e4c52f83e31705138e45d89d708f6277a23fc82709c6120c23f89d28fcb21f424287e490fb1f8c23f887c927f3c745138c96920f07c412f48f7992623da41cc11d1c8120d6046808904f90ae65f182b91eb60362413c48508fa120441a481181d201da096c61f1bae0eec09645318096081c29887768f970e641c847a58f4a27a422089dc8f4b120421e8a0a8f1b2ecc11f4291852208a23c5ceb10c3d1dd63c684810f151dce3ba84810ee5069610581a48eef09dc13f8bb319c5138e483882688971ddc3e587a513210c862c2832081df03bc225406f882201ba0e1c0ed03850e1607284e2834b24fc30f415f834a057a073c0e707090e461ed8390851f164460b402583260092037c19300dd00260cb80088387064c0e142019eea0a3a096c20102590ebe1d784a909851dde4088777037a20e24a8c43d176d251e5c28b8b07a62e4a49fcdd7146913e62cb858709f22a4249bc77f167124be1a88ece89f30f3427c4925883213da48ac20900ba0c2a485c73b15160c2a484c9d51cf509b61368d86920f11ec4144905977e20ca036cb1916ee29645bd8b2715be11bc03648ef86a6027418d4497892e1ff2067c2cd0492091c067829f053a23ba444c8890902225a40fc12d041207f440f4821835a11a2096c3511a5e0c2c0968a90903f0d4440f8a910609009e06180c1018a071c1b280268ffb20843fd84810ff923ee2428e6e917711f424089fc897f12fc13b46e387760b7c39d4127824e168221cc4390dc629ac1ef8a709077297452f83dd171120862418820892f32543f6447988e611e42c484971a7920862428912900f240c3cbc925125e262c3cb45418a8225823fcc925090224523f5c58d0b5d1f565dc86c30cba2efc20f8da70f9b0da40c980ba8f6b08bc11d832e862f22cc24088ae8487092418b82428eb7120447141b38c7a06ca355c20b1a5118f62cd84af0a521dac373860d1ae239c454d829a86ef08340ff803486db0db41bb4635917612143f5460d895e3b322bbc5471be90e563bc81b503721f321acc359072912fe725827a86e716d41b98a01177d063678a83190c1a0632191c2cd100d06ce0d984bf0a0a26dc0d989ed0a060c8a2a0c48112a10c8e0d983230f6912fe0d987f9143e1fe419189991412262c3ea4395872a20ea0ddcdcb04ed06ce27e83230ff212fc2bb899314261f342c6875b0592154431a86cb177e16840d981bb083e1b0c32e8369050e15022bbc7f90aee13f42b045778a060c8c3fc84fd0902260a2b0c48113e50e5624289de86b3120c31e4357853e3ad2191c4bf059a16d419183258a4e15da191c4bf064616d42b08bcb10410c8e25f833911f60d641ab82cd0ae61aac38885b51ae616a41ca8a5502023ad4191832508d123ee19c84bf059a23be2da821f0ae107b60f685208d5716d438886ab084615c406c85a9134923362278c4b02060e32460c8d5117b120447348538b523bf2412c05504fd0c8619084689047007c13e48219056142c40c473b82661cea409c48113111fe625f874d8b32089c6c146c78f6a26422e1c99109062042272c8cd11bd12fe00887f90b36170c2858711044e0ce427a86c709ca2884477858d18160afc35c86b703e212fc3a6857e8ff3170c283850b137625e42e1850b09ca141c4c587b8866b0cd4407473b825600d2367c81108fe26322e1c6cf0b8612044f445c39056170c3fc873b067214341138a2109ca230416c8e85057e04740f8874d08ad200672d8cf08ff312044f3473b8a1a1cea3dac48113011cee272897713161ed2385c55506d11b1e16e80150d8e043e087832e8d9f26dc2868a0a8d8f2a2c39e43cf813a0efa0a8cafd00f701ec1e786c718161ae432686cf0e163074644848709060542385c93f0d9f))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc4dc85ab089a3d0416a82f50a563a7c0a7816708d6099414b81fb013e0d043268659025a06c41b5899d0a122682096c35109aa062c3308059124a04b41078147034909961ae81ec841726f42c08a3283f70a5c286850b1336282a0f6cba114d22bac58481490f7d059e1a8829f00b21342069c01501a504b65218b3716463b8c59a40d389aa399473188330ffa041c54140339afa04b40198166805b00b42d485a701a60a6c0f6826505a60d3c1058f7b19fe3d040fd8ef304122a6c274420b84163a6c13642d38ae217bc35341ed88ae11540f6426d9ce23dcc34681fa83db00b41a881330b4e034c2d483011ee604ac14d801515b61a345d9826d049207ec4c084e907e600cc2a38d7d08720fdc11281ec853700b41a7811301a509960298c251ca61a32065c4bb01950896778845d08e905ae3fd891b0f2a0ad447e40d3805a0d3c069820b041207f418085a902d6115c1df8f41152a12e4169416b841608240fe83010b5212cc22b8f41152a148c0b58264841f2b9c57483db1459032e41e80cb011a2602069c02d0b520d3c10783070b0e161414d82e105be00541a88305044a034c2268457152a051402982f903d90c1601685a91c6a00541a8834f089a083c18382df05c2161c2c2829b02a20be61ae8457152a073402982f90ad21efc00c42f99de206ac0a280d51b79083e17c8015041e0d7454642f9805a0be44dc420f88aa083a13cca4104f22ca214fc2e109a2336462680c10c9101b606b8e20805b01b400a802d0609087e508848113e100b601684b906161474295821f149e00cc12980c31de63ad214ec29f053a2e5c1ef8b9c853f2e7c14f8ba086170c2c036402d80da0054016830595a6207a016c06d005a0e7c30f42d38bca035c1124223818603142a740cb907a145c28880c90195059e25c822282c30a54169402d802a01b4569881f02ce00b40108031006601b430f83a302c100b6016806d002a04c41828aa50b0a11a42198bd90a9e030c1ab41a5960e332c582402d804200c4016806d089a069449784f702a208be3b6822f096d0c2e1d0861e860716542d786230da10bee1fa83aa859f29a45d083db173d0a460088ba2848b18243c641fb84920a4412241cf976226d20dbc1cf03f506d60db81b513290b2e0e6835f126d0b165b48b6f04b22afa15dc7d103721eaa136c35d04d90a7e1e98b9a853b0f641ea8b98852f1f64286850b0fad09e61eb8b2a80db005403680bd1efe20ec136cdcf17f207342b486e108f61b720f6c35d039a15a440e406d80da080c1368f0f03d909b641d8c2b01f6019a0f6c06d0a5600542db8f0c825b0f446fc8d7d01ae07b2089cda909661514781406d8226082410581fd002a25dc036812d107603f475b84b9044605441d28b7d16ea0f645bc424191762902096c06d022607f41048977097200c41058015014e054411187cf07e20e94096830504821614750829c825b082c0a882fb137204b406182cf0d4d088e29386c90a39058654a86c9027104b625c8c2108aa0eac43e83f1089d029e018822280db005408981fd0412082c4bb8031039a04b41828585014e01b413681610bfe20ec06180c1018a094c13c426d89720fd423c416186ba07340b08aa10ee501b64bb844d0062051477881ab018220ec230835d039a05441208a9500d909061ae898a825b25dc25c81f1039a0bec12089b90b120544008846304da04b441d80fd01860314129854f043e2f5c3e7894684db0d740e68b390efe1dec2258b0d072a1e9a089c3030616044c371820e82270c0c18582df0e7609042c3858504da149c14d83f10606161c2c2852705362f5c185811302a20a740608296853b051424c8468852f0c0c16f85870b0a149c14d87cf1076113c43e426d86060c2c08982df0e76090413680c301820314129814504f312642c3858508d20e941e6854f0a4909b6185883b06060b7c39d830b02660c0c16f826d079a09e2136c30b08aa09b40a84279936e2b6a136c44d10f909061fa858a844b094c4c4422387ea256a0d4c585035a06a2065c4b91302032c2a7421f897214920a5c38b1ea104b65308b3302962c0a00ac33b002a0d24096873d058a0b742cd822f065e1a340a080bd106e12e46f3412d825a005411c8051069225ec34686af071904b637789ef002a0d24185804f15220b7c2c28c71025a09041c68567053a2c3c1b283cd104104b600a83490616013c5594015825a0cd400a412d825a005419d8167840624ba096c015067604b400a834906763a9c16f858702ce005419d83490c3e24bc3e78247149e209c14f852482cf1bbc0b3801506760d24098861f060a24541df83a105760b2c170826d092a13420b3c33b125e005204fc4e712d5005604f821f05ba166c1d382c5002a1cf40fe8167025637ea10fc09f06921aac4e381670022027c00a83490d56271c13c844d044a1cf472881f10676268c22a89a482cf0b744dc409f8dde088c1a4833b013e07f41048977073e271c105844d135d027e0b3809f05760cec10f422588aa10e2111c33b013e0aec0b389c7043e082c22689b0843f27bc12282df0451059e377833b0692059c1e684b51cd60b8416f890a82cf1bbc04f833b069212d473582e105be242c01081670456088a0b3c3490676271c226830b08aa12b44d9409f938e113419d834913ae) (q (ReplayFast.packedGroup 6 0x24644aa8277980a1adc32186b90c9a0a12101c48100fb301435b86430d72193411a825504ee01f44898285129d01f6182823500fa080a142c5e90e1e342203ecc050d7e171c35c86810d3a16341b382f102ca12f4295807b07621d9c21e871f00fa12942af85330a761b341f4851c8407301435b89e1040627fa13bc305046a095447188a3180a1adc32186b90c9a163445682db05fd09b62448481119108d611a826d1d1e37cc444426d84ee239a11ac23511ae37cc1364235846a0a146f98c050d6e12041834285980a1adc142848105ed0c1e431816f10a908d660286b7046a37cc433816f10b108d660286b7046a0a12182cf2305e10c0655784dd15850bfe5da8dfd0d460c3a178c4bd0046048c0f887ed05be1a4a0b9ccff1c4d048e091876b1055048e011812302e60bc40d98833180a1ae436187ed1cc62a0c31d864d0cba24fc24e882885f718643614173804605cc17881b306023ddc2f4883311f6381c125835f0a663d8214cc50f1c0d05ce18082fb05e209540d982ff090a1fbc37586e90fee301410286b90d7e1b0c5bf835f0c9a171c32e8487083e064c299836908ea03ac14386c5029e309c741829902e60d0a180c2f10fda06cc6f98481090a1f9a17fc4850fd10bee0918e6285f33c5c2f4860285ef05bc45442f5980a1afc2e386a1094e018474183d309bd0bc63b582df02460a3e011833d0c65048e3b58123105509de6f9889683f7008c47882d311d9048e13b84fd0a0e07ec17881230366149c6f087c1105a0a3c48b42f18046234416988ce84ef20cc1748367180a1ae432683eb05e20d2c160852b150631b413b42f18d3a0bd424182f10fc50bd634e887f05e30bc441c8e2485d3008c3f642e1887a1d9c2cc82270a66307c1f342df8a1601ea169c5450a4e35ca159c52905650b2e0118eec8577008c67842b981da150a15ac71713890ace06b840a853f33fc173429d8a6a1c7a14dc63f1c490a663f98f1d10110a5e25785290a4615dc6b0401d803a04bc2684291806a0f34234428d86a60b042984285913e1204451426d9d5e3a0211ac23511cd09962408846847b23544a888c6846b05bc456420f81f609fa104c43d1d2222fa101c92712ca05bc50b41fd91aa37f446741fb86ce0faa0f6cb7516f20f6c52c41b9851207e20dbc1990b8106d66678c6b04e106966be8df90a4105ae1c78cd8826f14bc15c41339272120449d412b83720a62093c9eb09022832063c2fb006901e625c8e1480cf2b34707403d8f7e1ee2011c6d7004500b601e80788047031c0fe8209005a019c40782dd002a0ba46f384b9077e073422b80230e75031e01680671ade0b74697801505d204cc0958de7107a02f406381c9004502ee01a83f509d102e64c0808d107a185c01a4067866e00b2019c2db15ad00b636b802d00662b441258255002a154403380b91432259c4948761132a1f443b28595176a0b6c32b864f0ca6193432386d30cb23c5c1888c071c1a0dac1468137083e02ea05cc067005a00cc568824b017225a4376892a81730054016803315a2092c03380b904aa15443658bbf1816107c35c86c30c9a19741b5836901d60a1c1598631024e1bb41a187210125049e47c87310e661f5205cc997127624042c68126815f357c3274067815e00b40198ad104960b0c1018067049e0d3c6e680151d1a02e44b887e1126a06f43258bb48173399404d8eeb017206f41b586590c9a2ed423d8155124502e605c8798815f00cc0168ad104a2092c1a78015058637340578503123a369c37681bd0f4102be40986cb090e398c4be88ef1df22712019c033002a00b408980af1432259c49489e3141a28440a8854d13b605bc34d40af9d1a02bc77589f90173120423d87c513b206f405c40af8902246a019c015034a24c42d086b90d3a05ac016852702a200cc0da81b703da02bc4f2854d142502be00a81510a1624c42d086b90d3a0d446d78487026202bc552846883db142c2408def0a061f1a0dbc5a10d721a7400a81b7090215344c941b7802a1e2c4c141b592621684361865d100e27b43658bbf083e1b1c1b58369032603ac1438a0f0eaa1d644ee847d0cc50696089802c82d7005401681131cca24c40a881b50a16167c35c869d0d6e06941ac854d02d606dc0b78832836f200c49c82b50f3906d622588071b4e170a0d2c93102a20694285859f0d721b0c73188050ffa138c3f2864d0cba19c4645412d836a04b40de883e834b112c4038da70d9d059e5778a32825b1eac0da8814805b1b5c01640d3920a399204fcd7d17a61472033c34f00cd00b60168015013e034c615823d047608d409683510262187c5f0818a825b30ac00881cd06ba04b422b80530d1a2d245758b3916de2d8455f8223008e05c43bf828504b60a443bc85350ca904b60a8835d009e0bdc6a8812b08aa1a3405e883d18420a72069c02d013e004400a835d02a2034c22682cf08c207b2069c2f7026604ac22a844d0872117c61083a7097637ea05fc2bb0ef9027e016809f047608d406980bf0c3e375c3b680530831034e016809f046a034c17f84f508ae014c1df40d3802a00b404f823b046a05441ae873501a60c2416f84f109ea04b40db803500a6115a096c53306ba07ec16540d38e6a013c17b868d017a13da04fc02d002a034c30f835102622a946eb815106ba) (ReplayFast.packedGroup 6 0x2bec01c8b57022a0e9c201814516a60c9c5f38a9a82bf03d40788246805b292c0168b4280072d6c001815f16ae077c55480f50769077e5ad800302be2d5c0ef8a4b01f60ed65a7828705060fac5af41df82062d6420883b5169e03fc0ef43b5881a112434383978ba21bc20efc15f16ae02d40818b590822077c2e681d30879077e039840d03bd057e0818b590822103420e86870d0a174433d85db02be2d3c07a80ff01f62aa452581df89121cba0afc40d02062d64143828316a22d7c5a6849915520fec5d28b4303be057c5a9805f0de2292c07c83d1072e2c920afc3b5158e11ac237816502be2c5a1e8c0c5017a0e7c01a83d117da13847634499969a040c5ac80f114962d7440b8b4304ce19b220ec40d02062d6406d844507f62aa407a841d169d000e0818b5916b6104420c8aa901e203d40798b4f0892292c592810316b2103406d8003091311842b6400380c61a1c34185d1004a000c03b4449881a040c20e8b588833040c5ac8b5b0822103406d808108c22bec0328199083110f65eb846b091d10767d48b5c8837292c01c810316b210442068f6688331a64331868308d611141fd841a87b72b741ed8b56881b040c5ac80c5017a10345ae83e507be292c5a980fb01e203e4029839f08b22d3c5548b2507a211845ad8559093e064c57d8065083a0a1c5af84e11532106220ec10316b2104404080db0892198c1fd846b08372f5c5ab44198d5e2d42206c10308172d645aa83f387b22d721f5c51916990fa65aa83e787ba2d721edc16502d22c5c0888a3c8207040c07e8246878f11742b642c594961cbc2b68461058a2d521d3c09502ca37121d1c45515b90e5e5de8adc872b2c94525856d029a30e456e439382b232521c7c5a506a6026c7b48f9086ab0a8c1258354871b05b4085808300d2107414385eb18921d0a1c5c39b07fa0e4c32f809486ab14bc30d43299166238c155884a861f234c24088e4825704ac18783dd07b2291a187cb3d07ca2912162cd19078e2e1c26e8b52857b0044572428d857a3b7a122c04b0bda1d041608207051a091214cc9cd053206cc03d876b03e224342c885a10d7218ec72682c48533273c14c89cd06be14cc6b0802304960e5a14cc9cd00f6008c14c42fd8b2a0c3c7648c06858b008c46142999186270c4e781fb10f606cc2c6859f0d6e2eec16289490a560a644e742c58366167c35c869d0d6e130c1d6857f12910a5e6d989ca84d7395c57f422b89fa08147038df306be2dfc2e280eb03260a2c29a8e48840314d475e41fb836639f20acc1f10ed5034e4638c93129902ee29681fb075202ec1fb86e70ed610b414b82610ae502ee0fd80bb0ae616cc29980d281773bdc05d412b937e292205dc76b0456080425181fb011e14b416285a71ad210b428a8e1b17a608e405d8bcb06fe0e0c6a084550bfe12dc40e40bb847214b42d38ca904d6098472d814f03fe02ec11a8f5f02b204541aa80d905fa03fc19485ff096e04aa162c2c50ed50d962c185870e7e1caa100c52d095e133416285a7040211d2162c46705890cbe5498144858b14b42578ef484030b34238876b0a5a07ec647856f0a2a09ac0478e1b0742008c2ef8d1d06aa0ddc094818283f712bc373876b00be0e840478a930ed607fc25786e70ed610846fa820108ea04642d98597029e113c08180fd01ee312c1a481f10aa22a6c0888115004635c4353833d1b72382c29982c504160cbc5418c4103f6210c47588a509f6370a0fdcbbf0a0a07ea197c63518822c52162c81d065e0b141b2879118821e7a1b2c505177e1f7208cc58917ce046454d42018ed612bc75085b30a5a08042438d7106920d9442985331cca172c41943659afe15946dc851e86b301a4043841518d10b7e25e82df051f1d3403e828e85bf06cc16f42bd83be094c06180d7089e0af2159cd11056636e21abc1f500462292149c40317ba0a4a070c0e10fe90d4620683f90d690d3e1e9854a84fb093c13e434b87ca0f6453243498186347a1a1cad9148e052457b412b8f261ecc3d1879b02561dc2087c231026a2a3c087434186a620ba0cdc5a71dfe06240cd8e9c8677224c2408884866f37cc460432f8f0e2efc3c4431196aa106c5ad430b83660d7a144cd67194a09ea0edc1db05121752142c59b0509046e172811a86133a0c24d8dc0860f14b4738876b0c1a3b9c54d86e6860b22d40de878e85ff08447138e5885ef120c67942f58b3236a45278d82850b0b942a44277828606846bb4221825e17dc22b41ef85c608845f38dcb03dd031e7438a1480d7115c0978129107a031a02bc05700d505861118160839f073c50a8975139909b67b5880a80fb008c03e42359df20ad210bc34d0116052c6ee42038b6a189203ec07d03fb142c25e807a815b0f3401a407d860a01f411a82f1069a07f446a89f712b2168c35f85c70d72193431d85e9192627cc0f88c6d015907f6240823500fa0bc445e85a30d7218ec25e89690bd2324c64b8a1303e204742cb84571e7a0f3c4d5407d846a14ac0fe8255180a1ae435f85c700fa080c240863b097a01ec17a84410ab614cc136827712a635247bc821717f909b6295891711ea352415f8c97042f07c408e89ab0cc2115a0fec2f1046a01f41018481113e07f41af8c1d096614cc243826d1cd6085c5b24203860a08d412a820311a2))) (q (ReplayFast.packedGroup 6 0x19f434386a5110209645af8b4d0a323ee45ab404f955201bc028804f16862b745ae84c1080601140398665077101ce0128b250bba2b1c0b2816d03ce2c5a037c0010d1900de209841116be1d1c5ad402d806e2d42012c02515f6051c0168adc804b0094525802d15ba00040218ced16ba2d0c22e8b53098201242308b5506220e641ea83b71a31010e0298adb04723ad2016c025149600046994025836201cc2b6846100e606c41e3831116aa053456e80e508aa2d4c356803f1a9e3462007c38b16ad000e2eb86f0800302f406080030b0a00b45928001155203c4525802502ca003c0a6839515ba0b7402a810e801f000455480f11496018c07a8b4f001e2d6c0168b250326040c5ac849f016a1044001840d01b6030465785cd0ba6175c309868b1b2207143598b170552024a012c00101e62aa2000c00f16b600b4592810316b2127c208840d01b602040af84450d0a1a0c34485db0c2601bc0e180950002010c01c80251686292c11c8b4f054a0262037c06f15ba00b459280b5018205940b480e080df040c5ac800f16b600b4592849f0822103406d804102e205745a9806f193a0252037c0b502062d6406283fb00dd00b600180c50182030c53f80ff15522d3c08a802d0bba030406180c514fe2aa407c8a4b016a040c5ac8d3b0bc22d4c037cdf516ad00b607d8add0182030c0628a7f155203e4525800f16b6103463385d10e5e052457d846116aa01bc795802c81f702d40078b5b063a2c5c0cb800301f6078406080c3018a29fc554808101f2292c01c80ff169e040c5ac800f16b6104420686f108ca173c14382830bb62d7c5a682530a3209542f08b5681f7030406180c514fe2aa404080f9149600e407f8b4f02062d640078b5b082210345a186f108ca096c2e782870506176c5af8b4d0bc214645ab40b5801e11ac23a80b502ca000c0608d3c816b02d4007806e816b03ec59280f901e62aa40078b5b02ea02d420c841b16aa00b60168b5682eb040c5ac840d001e2d6c20880f3155203ec59280f91496123c1cb868e81f703cc554810316b2003c5ad84110006103406d80c1093e064c5a880fb15f605745a9848f0d1e17f43ae83a282bb100c64e8ac681e7000c06080f316a203ee08b831f028903ce0818b59001e2d6c0798b25093e03c406d8afb0ada124c30885d101f5045612a825b04b22d0c5a681e104a5003e0ba8115001e2d4c0788aa9008a040c5ac84030f5a19ac33d85db02b905d60078b5302062d64525845916aa00fc3e5400f82062d64007840f022b11645aa40fb94961034657400f8006040c5ac8b5108b211745aa8afb02ea003c52581151a962c945f48679162e28940e38f00801f05d45aa80030b0a103408180db018a030406180fb01f22d3c5928191001e0a1c1418b5f169a07ac1298d670632343a0bac1d501f205d459241d5949605241d14175828e0e8a08ac459022a2d520afc103080a2d620aec0f1155203e45928bbd15ba036c060809503aa05940b4846b01c3057458b400382062d6406d80e116aa057c554817501f62d3c0018b5308062d742ac834f0d0e319c3d6400382ea03e459280fb169e057c554808102062d640708b55081e01a400180db018a07641fd8b5707423d34119846b162e11540c78add06fa0e346248b5f0bd6146458541d982ea03ec5a7815f1552040c5ac80e116aa103c20680db03b22d0c5d285e30d160b1422341d982ea000c029845b18c613242c4417582be2aa40708b55149605d40818b59081e103406d86f10072173c2eb85db0d160254241844482eb057c5258aa9081a0e5c001815f1552040c5ac83fb16ae100c5a983a104662c5c05e80c5018603845aa8175164a2a245a7840f00d2116c22e858915f614540ca8d3f16bd05d65548a4b02062d64207840d01b606c40ef83c70c221a1c0ba8b5303b2111433f83fb05272c5c3728b5683b3040c2508b5883ab036c0608bbd012a21d41ed417582ea31f20afc10316b2000c0708b5501e2292c0798b25022b11741c28afa81c31164001c00300df040c5ac8b5b093e2c9407c80ff048d000e5ad800316aa057c5548293164a03e4016841b16ad00b607c8a4b007201bc0818b590822103467780ff169e03e4525808100d2040c5ac8411081a036c06080bd0806146428a8b53169a0e8414180e10c4e314c31585d10bce15d4016819715f6017c58b8115065d038612c828300d209340ec81d516862a6c1cb80e1032e066458b811515f50a4e040806902062d64208840d01b6064c14982b918d2077c52580fb169e0b162ac8b5c852701bc0818b59082210341498a4b01f62d3c1418b4d08921a1c63385191e562d5a149c10316b2104420680db03be1a1c202844483bf10340818b5918ce1744397814d15ba1eb40e9c45516a501be0818b590822103406d806f16ae0e741fd8c3480df2d7c0ef8b4f01f603fc5928069081a040c5ac82c505261acc3438683064e074c29f806e8527077c5a780ff164a064c0818b590822103406d80c50a6e14ec1498b53064e1a3c24883a788d637d2193c40d18ce114a162ca4b164a064c040810316b2104420680db004a31a42e68c670e5e053456e84550589077e040806902062d64208840d01b60304143855701de0ae434386850d062c942e885db0d32024c07c802d03322d4458b8a4b0836) (q (ReplayFast.packedGroup 6 0x2aa40168b250816004c5ab8b551e5619ac6188be1008500060168b25001e067400081ca801f003c0098b5716aa0e7420a802f07da17ea017c01316ae2d5457d800f005e0e7420a83c900722b740848003000210dc33c8b5b162e2d440458615009900be0098b57073a10541f6866a801f00e456e8afb00262d5c5aa8415000600bc5ac800f16a60ff4554804514961ab40248d190cde19cc5f485d701561b6a022c02d00fe2c92007cb55005a2c940318aa9008a004c5ab800307ce003a031cafb005e2d640168b251ab206045f08749089900be0098b57005a2c9400083fb07f22aa45a980590d3e34dc34b8165162e00bc074804597c2292a017c19500722b740848b55005a2c940098b57005e17ec2fe860506b2054c140846f16b6068453f843316be0a1c1458b4f04c62d32017c195086a00e456e810900262d5c5aa841500d200b45928087000610dc5ad81a117c2292c3ef803b00ee01cc04985cc805b01140c9802d16b2127c00180ed018a2aa40178b530002355c0b281c10c2217f402c8c4d090e06c4009803915ba11cc15086d50eba2bea017c02d018a2aa40228b59093e004c5ab84170326000c1fc8095149600dc07684450d12184c04c81c0805b00bc016404d934e2d72017c02f15f601340098b57000202d45548eb9089a113c161842700dd0136022802f15f600e456e810900262d5c20b8193010e000c61d8a3701be2d3c5548eb905861132017c02f184a292c5ae83dd08c22d52017c0db162e022c03a81a3009a004c5ab804500722b74001800100c600ec07280770b9a19a4017828101b2108c7958b5480eb00e456e800315f63094525803b01ca01dc03a85cc81b701140098b5700722b742378431009b3094525404596b611645aa8045009a0fcc5ac404d809a2d6a022c04516b5031601c8add02e20092026c0011da5011622c8b5500262d5c01c8add08ba3cac57d8beb0eb900a60148b5080870004026803915ba2d4c0248003188e1a5c0b28d2d162d004e009802d8072115a009c02d00262aa2016c0011a6e3b04330402596b2038c01c8add0082000c0168a4b004a2d5c65f8d9e804b004c012402d804a0004021402596b200e456e804100062d4c56385dd18ce17d4092803915ba042457d84610f5a2d52009c03915ba000c0008013018a11642308b5b15f6066436d8be90ba61cbc0164013802600945ac40138002004c016c0431495004e07180db16aa103c01c8add00820e8400180770b9a19a41e1801301ba2bec22e8b5b008a00b4592404580722b740b8849f008900b61d08b5501b6038c001803915ba010403b840f0b9a19a41e1801301ba2bec22e8b5b011e0004070842d005903865aa840f00d22d7c5a8800300722b7402080e300ee175c34585d119622d3c0778d3f091a1ef206ec0031a962fa433c8437162e08cc5ad40db886a000402187de818b11645ad8f8f085200045eb846b018a113c5ac40c580722b7400180010822118457d81b70886127c21d80c5164a2aa40bc8d56818b020401c8add00060004084819918761b6c14085fb042a176c5de8b24816b00e456e875d0bf6176c1ff8bbc8133059430440959e2232d41a8404581ba000c39780450ba62d6c309860e8127065400185f90d323114140830d06b62d42037cb5f050e2d3a028c43301b1011607680030e5e173c2e985db0c26367c33f8292807f1eb4022840304d900e601c8b5900a200e45ac845516a601bc00180010f6634cc525803f1e2217342e785f90b7e202c1d98b55002611643de846116b6123409d8afa80df00041f08d331495014622a840116a500e6001800108aa00946818ed316b611cc6a886ad0f6100960008421089d003e420872e80070094592800100062d640078ea10395003e0b28025164a000c5ac806f012605dc0bf8b1708aa2d4c3a48051155201bc525803901ba000c5ac800117be11445ad8421001d024e0128b2500062d640378a4b15ba052457d875318960d340128b2500de292c56e814915f60674028800316b21094210847302c60622037c00316b201b66128d5108ad01460128b2500a205f456e818100062d640008c2b149600ec3548b55089e113421084270ad62d5c5af8b5d169e135c3604051804a2c9400081cb0c12292c0128b25033a014457d40038006009459280010396067c5a84051829201b2001c05116aa103c0348003004a2c94000817d02f22b7458b806f1496052457d819d03a2024c0398b53073200ec1c84093832e11745ad407386ce292c074807306e22d42039c059000209cc5a18d3704de09a45a78c29169901be615800280a3000c6158003004a2c94028806d81422b72028ca4b0292013e2308afa80532a1c12340038002000c5a9802915f6010c0ea402980a2013c0128b2516a206740a2802906f201b45434051809e00945928cb11552000c5a9804f00a201bc0b28add00820a140128b25033a0cac171846116ba1c440008b5507b238445ab8a9500a6292c69a89a7052a10b466e406f804a2c940ce800103920de45a840518006074a027c00316a600945928be1048d000e001803787be2d72001caa9080601140278051000600dc0478b5707360eca01bca4b080601140128b25006e086467785cf0bb6120c5634003809e292c5548667000501460278a4b169e2aa41cb84030bba) (ReplayFast.packedGroup 6 0x161c011852b003e056c3248235017211c435884870a66148c13380a50316071c06f8e9d1e02017c0d980250071017e01280390b4613cc35c863b01a500be01780c91bce115c02f8078805f03246f384b9095e385401780c91bce26e422b801f0a5620d402c882f01ca09fc411851b0202007c1c78495003900be01189b91bce12bc06480fb005e050419c82c1135635d46158242805f046c0a781410b3607c43da8339031a004415e8b0314c20524017877481f7379c25c801f01f602c61608ddd016103ee064852b0b36007c41a8985139226aa064cde71372008c2cd80c901f60b0425c84bb003e03fc02d812f0203073409180bf095e0b0c008844d039e2d0207fc03515a604d207dc01f1bba261409781028193379c4dc801f01f603fc0648de7097226e42958db50212069207fc0231372379c07d812902820d9407f40fb82220504257852b003e0954790801101f604041b3830d06da0dc45b68b0316662c740758df10c0218dc1588283050e2d9c28b8b948213379c28d81290b1611fa080c36f06c903260d684b9097614ac1b08d670512340465280c900aa00d409484be81ff166c00f8103028220bc1188587065a339c28b80ff020236d2081c52b1bba08c43488825026904062c381010ae6166c22e83331aea08b419885b88203007c2db882e81ff0dec2db402f988200ba07dc3391ae902fe09680be81f306cc17988d680a3068402840f58536393a079cc9717fa2142077c481110503b6011801281d3008c03f40cd80460cf204cc2d102b23932017c02f009900b601680230eea0334011802d15e21dac0f88775192a1eea016c0990f0200b43d180150eea1ef43dd80ef1cf9026601687a3002a1dd43de80e905321eec0778c0501321e6a016c7bb01d203bc076802d0f7a3014361865d0f3608141b48f871c0d03be074829909fa0b7c3db40ed80461a4c3ba40e9805a1eec0748af10a0e1ef460286c30cba1ae4326863b1cfe1e0429589a90d2607c43cd8bc1023a03b43d182010672250411387b681db0dac49f8f1d0362206c3b840e982b21eec0768c1301d103b63dd81b3192a1e4a074cc930f3500fe1e9803e81cb14ac13e40e18112085a06fc1011da503762cb829080f312bc03c40cb86a604da05ec4b30195009e05e802681b718b46b0824b04b9035e0ac8aca819b2bc431e80ac818b06cc2d140b589020132056caf10ed607c4488890f0b1a1d7c31d8c9311e502ae0d98c0481333afc35c81f10c9a31b416340958616024e2998f3480ff239403980451d8201bc46f407782922c42039c7ed00e6011429585b7179901ce03988df0b661fb2039c8e500e60b7c470407380e6011447284fd1d82237a039c4d51166011412a871311ce164c4728e930d721adc361864d1776190c32e807311463834603853d009a0dac1b48bb51e2e064c07581da80e7011403984d511ca3a4c361865d0d6e2eec47388b304aa1c4c38a830b0b6214f429f87cd06d501ce26a88e51d261adc5dd8072808b011447240758b3e1ae435f862d0b8e01a612e80cd0ab9011603488e111ce01d447187ed0d760114194806f11be121c3b5820d03fe08d446b40758fda01d42da806f11be14b45e5406f80de01f203ac84b00d223842c780750366167c35c869d0b66237c45f854d119501d645988e10b66237c6f486b90d86193432e88a3191619c40264069909601d446f8069114601f42c888b30d2a0b7c4714069909601d446f874d11c601a445988e70b1a1a5203ac6e71cba232c473858d00ea358429988bf0b662034471407580ea12bc1d688e7051a238c465858d117e0824267867711c20f042cb8e0080eb232c257852911ce1634688851d051a14cc471880d117d01ce71e88e680df01a446585b50a4e12145e587f080d3239425e81b3061a01a447088e7180a1ae434e88cb0672089c000806f098612ac10d86210ce606cc60286b90d3a238c26184a911961afc2e3858d117e082438f86770a720f22035c4b30b32162417286bd08ae01ac09780ac80df0ec445f406991be239447180691196100426788e680d30184472406381ae0fda02ec05d09a5013e74b82ca809b259c024804d11f2008c1c988ac809b008c45689670092250c0d9804d181a1dac299894f03e2013c4b2857b1019013e02485b3150501360248963009a25943b58207060d01364b381b30b1e167435f85c71286253c14e89688093259c01189610092250c285894f076222b44b48c051cfa018435c886712c61a7429584c703e2048c5e682df044e16dc19c8940809322b44a184bd11f2142c4a7876307620474030896308ae165c25985891e820a7a022c5350a0236aa021c301159100e654288c4805300a442e4037824220fa017c4810f3900b601187748057164c704402986ae24b2012c2cf06962e741ee8a6680271d6c468400f80aa04440bd8134800700ac046801b011e08442958522800300040168b2500061aa45ac40038002013c001800f14962d741f2803915ba00ec07480770b9a17e43888001005a2c9436d819916b610bc014400f80da2d640168b250026000c5f08c2b16a62adc01b87ae800300e4000800f184a115a007ca4b07d200e456e803b00262d5c5aa800319a100065aa801316ae00e456e800316b2102c79586730bae0004525803b102100060008165004a)))) (q (q (ReplayFast.packedGroup 6 0x4245806b075a2be47488b7f0abe19dc24682a7055a04fa008c011004604cc00884eb062d0046008801b836607f2008c0231cfa140c03f400f85e207ec174400b859a16d4005863d031a0c94036859b049207bc17f400b85a60b342da832500da033a004c009000e0732004c003019a0024003800300a90026004800b000e003c40c8e7916522a8c12a80110842113c07e8a4107c62cca008c01b165d003e0058aa30012001c0018255165a004459783fb001e006e00f8b2b01a2006a00fcb2f003e2ca41ef8b32803f0e7c73b40118006004200dc4551651003e57882f113590026005800700060734066805515460024595800f0036256c003847e8037015406681cd1e822ca401f8b2f00233a841a48363164d003e001800700aa0734066800b00122cac551800f002200c47a083c5165200fc59740118006001c0078055039a0334005800908ae33fc54a8bcf00a61d5c0a8400f819a073411284570f5233fc54a8a9b00a6048c01c4009800e0734001801f04aa118422c8009011e35f43d489b908ae274c14f40098012340c75b8b2680132cb457a8b3103322b540328aa30082002459780e300e20fec14080970bba17f436d856314ad002654f8ad5165e2cc45518b1300122cb2005c0070c12000c00580a10662003c22a805504820542007c0030199002e00180cd000e000c30481cd001601540a8824104f203dc681400b839a18240448f4119fe356402c8d57006a030475b839f028a17fc0f6802c800f000c00f80070016115c0c480110b2e006c5528ec508d2016c1cf800e803700540088597000e007c00584570442000c0258f3e8023001c00f800b0442115c04680030a5601e404f8011019a016c7458ea113610046005801f000e14ac417818500060e0c1c487770016001c00f8189030a20bc1c4852b08ae088403c800304ce148c12286608017000c008800b06b90046008800b8406001c22a801f0442002c0988129000614ac41780bd01c2113426581510042006c21c846108be11642dd8de5005e00d2010c455000e080c295801f0442002c1bf87c28037000c00f85971cd60b9c0f081ba8023115400f80070442002c00180cd105e16dc2d9815116e629641f18b7c801731c434680f1030d001e005801102ee05ec094812f0116000c00f852b105e20f42db8007070e09ec13f87410162093c116823b02a2113408284f502aa192406a85e513760e9421c4007802204a4045812f107a007c417852b001605ec0018ef10b6e006c64285231046260415b84a3000e165c5f380dc8037007c417800b0b6e00440bb8003192235aa005c2c3002204a41ba852f026205ec0978003003e014413f800b019a006c54d808b006a0e941fa81510c9203047508d3310f9006e00881310a5e05ec00f812f0252022c028803504f60dd400180cd107a093c36f8f450b1208a475a80c10c92116c15a4011804a0dd422b801b0776008401280150006019c01d801b003e115c010808d073e0eec01283ad00063bc40b2801100be00f40e38179058209d45d98e32807b11340b383670256082c01e8b4b14f62c4402381be811b2f8434680f1031500ee22b801b073e0eec1d08021004a00541d680031de20b04033803b19da3dc47c840678b2e3cfa01dc44d0022017c0b3806700fa12dc11687a5175a2eac53d8b7116222d8c04384150076052407387db03322dfa033c44d039e29ec588814903c9017e578829900f6274414b81cf027a087a00dc45700363b041df405d80ce0d0a02dc7230b6616da01cc5ff03c9009600180cd08ae007c295882f0b6e16cc02d802107420e7c09c803902a212dc0128ced01e2066a02dc45700360efa02ac0bf05e2112a028ccab04fd00be29584bb04a20072007c3cf08ad002e2d9813500b60172001c023005e0b8c1728003023a002c007808f006a0fd4028800b005e0b94011800305c6003c54a808f006a0e9409a852b179a0fd402f83f10b0e166c00f802500aa147c127808d062a11a404d82631512061a04dc52b003e09fc04d844f067215cc2db408d803e023413f80a1013603642278143035221f42b4802c811b007c1318187029609dc2de4055803e14646738467058216da007c00308aa002c01782e305ca14ac2c38523011a00d41d583cd0046000c08e82d508b211cc0078d810022276c2d186b90c760bbc46b400f804600bc2c382e305ca000c005852b0a3a148c0468035026a2f341d5845908e611841e5824f023a007c233800f00a307c407c89da801f0b9409a802501963c4c00780a1048606ba01cc5650899002e001805b00aa14ac00f80510b55000e01782e505c6161c295859b003e000c00d803908f2115c2d58e5b0016014618d89ab0b6d00e6001801b08fd007628f84ed0a45006e00d852b003e2f3404e801d1cb60e3c0728154800700bc17282e30b0e14ac00f8003106a00d422b8a95073e1474291824f004a00e45e6838f092a1344131805f054202940288389064208fa052cec51d963a2a02fc2e503ae3b2c3244039805e0b8c172801f0a56000c41a805f00690096615820f0d19000e0178587004600947ba8002804b00bc17182e5006a161c012803900bf029c23f40398a56007c22b8189152a099c2914025805e0b94171808b006a00940d386b11d95009601782e305ca022c01a814f03e2) (q (ReplayFast.packedGroup 6 0x2eec361807503e6010404188570dfe219460286c30cba1adc5dd86b90c9a3c7470382050b620da41858197051603ac20f85d480d300e44ed802d180a1b0c32e86b90c9a01a4011808900f222c403683530a5601bc4508e47115501be016802313b6015404a88da80db022401188b113b63014361865d1d122122033c02d0092008c46c8089131a00e44ed895d00da381a01cc9db009202240d98507131a247c2c8803900ce223201cc9db03660124283891f00462364044802d05ae095401c895c80d30124011808913b607c40378507131a01a4016406f83e201bc03ac9db009231cc349891f018a1ae431d8c9312b901be0f8802d0046232402488d913b616340428db080d3276c2c681b30a0e247c46c806f1c990126011808913b63b04034898f116221c43b581f1009223fc03b8c7280d31dac4ed808b00d2248406286b90c76008c46e81f11926257a034c76b03e2276c0458069005a1634047808700e9023e4ed8ec110ae06cc75f886480d33b0401188a1109203140d986b90d7e18b42e3815900d1022e01689db0046022c1c988dc8117276c2c88ec10046022c06b88491d1238243b586590a6607c406d408b93b63b0401182ab109202643b586d103e238342aa8c7280c712bc294801d051a36e403182b2811300bc04489fb005e2754044c9db001e0224752888a8113276c019c00300f900be01989db0c7a00b42c6876b03e23234017408780ee276a042c3b10095020e003807881031b0c32e86b90c9a0dac1b48f87067d01ee284804a80f31bcc11b40778a1a012a038c505009501be31c863b1776196438585ae80db16341af8bc11d7e171429d804704ae07e201cc5010b1a00e44cc804f0d4602bc684404f9d2a0c0c4a286448073140401c86a31d2a0c0c3238555182100e668486570ca6155436987ea805700e4015836909b201b201cc58d0546013c141806f060613bc17e841f01d6064c01c406f8426136416581f11455013e6848bff0c9e07c4323804e80db196c3238e9480d72824007889080b32264283889a80972bf402c8af1009601ec01181b3001e2be434981f100d616dc09183410af101ae5fd807b06722bc414c8023018a1ae457c800f0c9a0c3402a84b112de00061138001036a3422025c05915fa01ec57e81b300b22bc4147806b0006008c5788afd108a21e42f4804a80d7003c57840598c7a0162033c2fb0b41010671e804080b3008c25e805900ce1ae431d876b03e2393457c406795fa008c25e8bb900b10196376867103723c5a01bc03700fd018603b8a7a80bf008c272402192f2008202dc35d01763b9a02cc0ad113901067068c07083e0b5c32e86410b920da41b58e4d17ee03ac0c9804080ab14d41854051847a22e2025c8610046252c578894d03f6229a024cf750aa209543068377056614a41d4400d801a08aa021c00d1b4501060068e30807f00342f3403d801a1a6201dc00d18d1005e006801680730034613403590e21e1444540338046235a017ce4d11ed00b64bf8a02804b0c5408b8c9e8043294453984dd14f9007e22a86e6801b007c01286b9018a00b439c8033010a00843938bb50c9e0b4400f8657004a1ae42c8859f0c8a3c5c054800d016600bc6f485071c9e2fca017c0850e4e2ed432780990ed100b600f8d79004b00943268083010a008c4e040258c9a00b2010c01f006a009403e8021004600bc38c87050e0e1c6c0098081010a00f432886530c5e1b4c71e82c900961dac48386f6805f009400f803500fa00e400f8c0b010602143b4802f0e71009600f80390189008600f8039004202ac011871b006a020c0428739068a07c457f803f03ea0dd43814021806a00ec70583231d8214b43b586e7095e0b4c3c1809f1d720b2401280208077007c01a807d00722bc43928591007614142938de1059100fe00f803901561da201dc59f003d00e601a8039003e01f401d875909021d1201ec083010a0d1a01dcec100761bec35c864d010a2ed437e403b807a008c01d403d8d7218b4042808104be07c43268a1d003e01f43b587368077007c03e86b90c5a02040428719120e1daa01cc0350d72193401c802d943a00b201cc6b90d3a00e4386801f03660b7439e81f11b0a131416484a50b32162201cc6b90c7a19340118a390e3100d601a8038805f00bc3b540358d72193401180348073007c5dc85a303661c7201ac709143a1ca2019c0230e3500be0f88344805b0134240872c804b0b240408085005a00945538aab0a32135c558402d859200840408085156a146402140258102136426d8ac50a321f22010c08701022b04556401f8eca12043a5401b897a01f4004801b001e12f400f885910ee164428583b10b3e018435c86b70c9a190c3038048803f120400dc00f00fa006c42a887f014616442cf86b90d6e1934321859110de218c3768f171912369c0198271031e04343148c4905ed006e03e84bd0011004628380ec801f003c419800f0022007c2b082df0042006c2d140218046003c35c863b004206cc28388f11c9e24ca010c023001e0cda00fc011001e284c16f8a170a0e37cc07440118f16003c72a88c0801f004403e81fb01561afc35b85c71776003c19a806f003e0ce4184800b0025007e008807d0672003c0fd833500de02ac35b8bbb0366163438888d70902233c16f82270026) (ReplayFast.packedGroup 6 0xe001800100220474023803b001e02142408013183601fa007c02f001e006c01581bd1c4500ee000859b0006012419c800b089a00f45c1803b010a01445a3404988aa0042022c03900190046022801108ae0eb40018049000201fc02681f500a90126008804508ae0eb40018049000207d4240800f00ab10ac17a8004808b000c02a40118086000c0008457004601ec1d680450022004c783842b09020142022c023008a00040fa8001008601ec22b83ad0856015a019c4a70066376c0174017805e048400b400986ea002202fc5b30069001601f80050001012e1eb804a80b70f74025405987aa012a005c0230015015e05a800e80ab004c240803280a300bc0fa8032809f10ec025403988d600e2024c481005d00060008126806f000401b404780020792022c001061d00a60008028808700040634041800202fa01fc001043d00f600081ce807300044ed403580023992019c001110d00be00088d2805700044c3401b8002278a00bc0011061004e0008894801f00044ab400589fe012a000c005018a003c35b8bbb0d72193400089ed002600ac2a040138002017a007c63d000900060008033097a0024000c023001e0004008c26500890006000801100fa031435c8527004616d431d81b31796048c2a980348003003c000833a801b11cc00640018026004403e8023001e031435c81b30036005c000804d087e00ba000c3390c9a0c3401c8001112100e6220804a80370044007807d00aa17a44364017802201f406286bf0b8e06cc2ad8533001e12f400b80ef00d5005e0088f3500f9004e008807d0046003c06286bf0b8e06cc4278055109a004c049855a8027008c022843f108d004600b8013003606cc6f9801080573c742d8814f090e11b400ec4750019005e43980130022004c00e80c50d721934361865d005621b431d8c97007206cc34e803d0d2607dc0f9889b007e1c0416c80170c56093419f403f85520da201ec3af009500e608f87888057004c015801d0366031435c864d0d6e2eec361865d0d2600e44358055012a21a201cc1651782381c78e85b106d2042c2f9821d0c15007600984bd0072141c02c886b003a216a01cc0390026004434981f30b3e35942e286b90d6e1b0c075863b0c9a2eec07982eb007a2dfc1af8193083e0a1c01f88510df2187201fc041003a21aa01ec0130072167c35b86430d721934008886d05f2217a01cc58d0b22217a01ac04d090200be43185131151004e0078f070026006c062802f006a008c007884f0a06011201ac63b0aa20122017c4bd0d7203140174013801e21ca008c02b0046006c06286bf0b8e0044009803500a2213a01ac0110036031435c80130d7e19d434e81650b1a01540258035115e22dc406808505c100d606286b90d3a0ebc361865d0d6e2eec34085b106d20c2c1028e89083e064c37a884708fa021401c84c68057008c17880c50d721a740d9812303e200ac04284c680570bc40d9812303e2031435c863b0d3a12f42628d850afa0bb446785991001007670e864f0da2007464485b108da003200ec64f0da2322405b85b0800b00d400281f10046125a002c02f0a5200d4011803d000a0d3401f8e7107763dd454b812902d6055c0314005807a00bc01a80050dce0eec0668529095e010c6888d61003a00ac016816104463ad2021c2611b72293c0618eb4807f1b9c017403d9d8200ba01ac76b005d00160178ec1005e001402d876a800b00bc2968d730646109c16685b51dae00d401785b306463a840118005106614b46b9853306e6172c23d80bb090e11dc006400595fe07c4191805706ce01fc203803d0fa6279444b81210122007c002403d857e013201ac6af119900be01a802f06ba0334025850b16f900be01a802f120616444c885a10d6e11ec006893d02de267a01dce5b057500be0118797007623a42c8802f192a28bc35c86b70d86011c32686430cba01944b6403b8f2e00d4011803d05ae00bc6d38a2f15ae1adc36181470c8600ea01ec073060a369a01dca2f05ae1644189865d1b4e2efc3658dd106d2107c143819301d616b401d403580fa242403e802f0d6e27b403e854102de1fe2017cc0b1f1500b629481dd145100ae02585971cd6046423a8459089a08ba006c02d001a276c01a802b04aa09ac01f8c05005e01c4502402f93b600d4017802b04aa0034135891f12ba0b6c6d4824b1c3e0cfa015c0350056257476080428057010c01a804f00563b0401e404f806a0224760898c808700d4006826b111900ae4ed858d001a01e40158ebf1c0e17140f88354805700bc01a802b1d82247a015c089005e010c02789db05b200d400685511d821d3c015404f806a223c7608a0480870b6401a89db005e003426a8da904960cfc5ff86530c9a07c436986590ed616c43f5836906d6223448f841f0326010c027403593b6006c017c02f010602244ed8035001e21c201ac9db010606cc0448067006a0812033c9db001e00be01789db018a00fe35c863b001a1544044898d0046257402488d8807b008c46c403985520abc2ab803d007e176433d8ce107de1022006c02300722374044898f13b6003406286b912be18ec024c2d901020bb2006c0890072263c4908049140e276c0168591004623743a8895f001a041a01cc08912fa276c033803900d237cc0168c050d6e))) (q (ReplayFast.packedGroup 4 0xf40064007800e00467918034800f000c066800f00460034000835d168a0044003802900a20214027807f01ea004a008c003019a0d740e68041164d00360068003069211347508011006a009c7698a9d008900460068ea10692000c1b180cd16f900365a58039001e00040018047002200c400b801b010a00345d481ab162211545798061028e2f845a040118006011c5c980cd002a003c000801117520214028801d800e00d200dc00f00020e8400b8019810a2ea200bc003008e2e4c0668015001e00040288007002e08c4579401188aa3d041df8af300a629ec030814d193e2d02007c01f0022003c22b8003019a0ef401a834d0119003e00f805f089a00f40018011019a011c007805d07020e2429485aa801f004400f805f007a1134001846308ba11840078a3115e6016c576400f9de200740668367008e003c5d78b2114f62eac2378bc900962eb45a08ba9074e0e041c48bef1a0a3a7a007c01d0032016402d8a6d147e0eec00787ff1bee10b40168021007d0066538814d167a00946834011808e007c02f803d089a2e4c00881e914be016c2308b888023007c7c48c2b008e007c02f803d089a00645718003165e051c5808ef1030600dc2408016801f29dc2378a78800718f40118035002204bc09487110006001411384f50edd) (q (ReplayFast.packedGroup 1 0x74001800b000e0044066400b800e000c0058632800f008c00780070002113401e817305fe115c0f181e1023a00640078001006639ac01f4007800e) (ReplayFast.packedGroup 0 0x78001000601ec021800f0006002408980048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22767 : (runProg 6 (evenMask 217) (s22767,get4 s22767 0) p22767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h64 h76 h84 h93 h100 h102 h106 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4967 u93 93) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z899,(R (R Z5821 u112 112) u124 124),Z899,Z899⟩,(R u46 Z1935 46),Z3428⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5262 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z6885,Z1129,Z1129⟩,(R u62 (R u46 Z2362 46) 62),Z3672⟩,⟨⟨(R u71 Z369 71),(R Z5436 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1331,(R Z7252 u28 28),Z1331,Z1331⟩,Z2671,(R Z4249 u127 127)⟩,⟨⟨Z692,(R Z5602 u102 102),Z692,Z692⟩,⟨Z1644,(R Z7742 u28 28),Z1644,Z1644⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4772 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4999 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),(R Z5860 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2007 71),Z3506⟩,⟨⟨(R Z295 u102 102),Z5319,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),(R Z6923 u31 31),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u46 Z2469 46),Z3780⟩,⟨⟨Z452,Z5485,Z452,Z452⟩,⟨Z1381,(R Z7390 u116 116),Z1381,Z1381⟩,(R (R u117 Z2769 117) u125 125),(R Z4341 u112 112)⟩,⟨⟨(R u71 Z740 71),(R Z5650 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R (R Z7789 u31 31) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4825 u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5041 u112 112) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6783 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2047,Z3570⟩,⟨⟨(R u71 Z320 71),(R Z5357 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),Z7016,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2576,Z3863⟩,⟨⟨(R u107 Z535 107),(R (R Z5524 u93 93) u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z7481 u116 116),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R Z2848 u53 53),(R Z4524 u102 102)⟩,⟨⟨Z780,(R Z5693 u100 100),Z780,Z780⟩,Z1765,Z3326,(R (R Z4854 u76 76) u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z5223 u93 93) u100 100),Z88,Z88⟩,⟨Z1103,(R (R Z6846 u28 28) u116 116),Z1103,Z1103⟩,(R u108 (R u107 Z2224 107) 108),Z3632⟩,⟨⟨(R u7 Z337 7),(R Z5398 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R Z7130 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2651,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨(R Z650 u93 93),(R (R Z5566 u93 93) u112 112),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z7603 u31 31) u116 116),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2907,(R (R Z4665 u112 112) u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z5735 u102 102) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1831,Z3378,(R (R (R Z4903 u76 76) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4974 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z5838 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1947 u54 54),Z3446⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5267 u102 102) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z6889,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2404,Z3692⟩,⟨⟨(R u1 Z389 1),(R Z5448 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u122 122),(R (R Z7263 u31 31) u116 116),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2678,Z4263⟩,⟨⟨(R Z703 u110 110),(R (R Z5607 u102 102) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1651,(R Z7749 u28 28),Z1651,Z1651⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z4783 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5005 u102 102) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z6724,Z969,Z969⟩,(R u71 Z2016 71),Z3522⟩,⟨⟨(R u7 Z302 7),(R (R Z5329 u93 93) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1191,(R Z6961 u28 28),Z1191,Z1191⟩,(R u57 Z2515 57),Z3823⟩,⟨⟨(R u106 Z473 106),(R (R Z5492 u112 112) u124 124),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1388,(R Z7445 u28 28),Z1388,Z1388⟩,(R u126 (R u117 Z2803 117) 126),(R Z4371 u93 93)⟩,⟨⟨(R u71 Z748 71),(R (R Z5658 u100 100) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z7810 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z3208 126),(R Z4835 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5200,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6791 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2054,Z3579⟩,⟨⟨(R u71 Z325 71),(R Z5365 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R Z7036 u116 116),Z1224,Z1224⟩,Z2596,Z3875⟩,⟨⟨Z548,(R (R Z5529 u93 93) u100 100),Z548,Z548⟩,⟨(R u126 Z1539 126),(R (R Z7537 u31 31) u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u117 Z2855 117),(R Z4542 u102 102)⟩,⟨⟨(R Z805 u76 76),(R Z5699 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,(R Z1791 u43 43),Z3339,(R (R Z4876 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5230 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,(R (R Z6854 u31 31) u116 116),Z1112,Z1112⟩,(R u107 (R Z2241 u105 105) 107),Z3642⟩,⟨⟨(R u7 Z341 7),(R Z5407 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,(R Z7140 u31 31),Z1288,Z1288⟩,Z2657,Z4057⟩,⟨⟨Z654,(R (R (R Z5571 u93 93) u112 112) u127 127),Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z7658 u31 31) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,Z2914,(R Z4691 u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5740 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1871,Z3385,(R Z4938 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4985,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R Z5845 u112 112) u124 124),Z915,Z915⟩,(R u7 Z1986 7),Z3471⟩,⟨⟨Z267,(R Z5293 u112 112),Z267,Z267⟩,⟨(R u71 Z1161 71),Z6893,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2425,Z3754⟩,⟨⟨(R u65 Z418 65),(R (R Z5453 u100 100) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z7285 u116 116),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u117 Z2746 117),Z4284⟩,⟨⟨(R u7 Z710 7),(R Z5632 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,(R Z7760 u28 28),Z1656,Z1656⟩,(R u57 Z3022 57),(R (R Z4797 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5010 u102 102) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),Z6743,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2022 71),Z3545⟩,⟨⟨(R u7 Z308 7),Z5344,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1203 u20 20),Z6970,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2542 121),Z3830⟩,⟨⟨(R u106 Z485 106),(R Z5502 u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1392,(R Z7450 u28 28),Z1392,Z1392⟩,(R u126 Z2816 126),(R (R Z4393 u93 93) u112 112)⟩,⟨⟨Z758,(R (R Z5680 u100 100) u112 112),Z758,Z758⟩,Z1724,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z4841 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5208 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1056 117),(R Z6816 u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2081 u100 100) u112 112),Z3594⟩,⟨⟨(R u71 Z329 71),(R Z5370 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,(R Z7058 u28 28),Z1228,Z1228⟩,(R Z2611 u122 122),Z3883⟩,⟨⟨Z609,(R (R Z5536 u93 93) u102 102),Z609,Z609⟩,⟨(R u126 Z1545 126),(R (R Z7588 u28 28) u31 31),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2878,Z4637⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R (R Z5707 u100 100) u124 124) u127 127),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R Z1814 u100 100),Z3353,(R (R (R Z4887 u76 76) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5239,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,Z6864,Z1119,Z1119⟩,Z2336,Z3649⟩,⟨⟨(R u71 Z361 71),(R Z5416 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7158,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2661 u116 116),(R Z4096 u112 112)⟩,⟨⟨Z663,(R (R (R Z5586 u93 93) u124 124) u127 127),Z663,Z663⟩,⟨Z1635,(R Z7725 u116 116),Z1635,Z1635⟩,(R Z2926 u116 116),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨Z864,(R (R Z5745 u102 102) u124 124),Z864,Z864⟩,(R u117 Z1909 117),Z3412,(R Z4945 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4991 u100 100) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5852 u112 112) u124 124) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1993 7),Z3500⟩,⟨⟨Z271,(R Z5302 u127 127),Z271,Z271⟩,⟨(R u71 Z1169 71),Z6898,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2451 u112 112) u127 127),Z3763⟩,⟨⟨(R u65 Z430 65),(R Z5461 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R (R Z7353 u28 28) u31 31),Z1373,Z1373⟩,(R u117 Z2761 117),Z4291⟩,⟨⟨(R u7 Z723 7),Z5638,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z7771 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3059 121),(R (R Z4811 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5036 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),Z6759,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2036,Z3563⟩,⟨⟨(R u7 Z316 7),(R Z5351 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,(R Z6995 u28 28),Z1212,Z1212⟩,(R u121 (R u117 Z2550 117) 121),Z3859⟩,⟨⟨Z514,(R (R Z5510 u93 93) u102 102),Z514,Z514⟩,⟨(R u84 Z1425 84),(R (R Z7459 u31 31) u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2833,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z774,(R (R Z5688 u100 100) u112 112),Z774,Z774⟩,(R Z1738 u42 42),Z3317,(R (R Z4846 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5215 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z6839 u28 28) u31 31),Z1079,Z1079⟩,(R u108 (R u107 Z2220 107) 108),Z3615⟩,⟨⟨(R u71 Z333 71),Z5391,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z7077,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2620,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨Z638,(R (R (R Z5541 u93 93) u102 102) u127 127),Z638,Z638⟩,⟨Z1585,(R Z7592 u28 28),Z1585,Z1585⟩,Z2897,(R Z4651 u112 112)⟩,⟨⟨(R u1 Z817 1),(R (R Z5730 u102 102) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1824,Z3372,(R (R Z4892 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5253 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1125,Z6875,Z1125,Z1125⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3661⟩,⟨⟨(R u71 Z365 71),(R (R Z5424 u93 93) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1320,(R Z7200 u116 116),Z1320,Z1320⟩,Z2665,Z4193⟩,⟨⟨Z680,(R Z5595 u100 100),Z680,Z680⟩,⟨Z1640,(R (R Z7736 u28 28) u31 31),Z1640,Z1640⟩,(R u57 Z2939 57),(R Z4746 u76 76)⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5752 u102 102) u124 124) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1925,Z3422,(R Z4954 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4968 u93 93) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),(R (R Z5822 u112 112) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1937,Z3430⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5263 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z6886,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 (R u46 Z2364 46) 62),Z3689⟩,⟨⟨(R u71 Z370 71),Z5437,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1336 u122 122),(R (R Z7255 u28 28) u116 116),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2672,(R Z4251 u127 127)⟩,⟨⟨(R Z700 u110 110),(R Z5603 u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1646,(R Z7743 u28 28),Z1646,Z1646⟩,(R u121 Z2955 121),(R (R Z4773 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5000 u100 100) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z947 84),(R Z5861 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2010 71),Z3517⟩,⟨⟨(R Z296 u102 102),(R Z5320 u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1182,(R Z6936 u28 28),Z1182,Z1182⟩,(R (R Z2479 u44 44) u64 64),Z3789⟩,⟨⟨Z461,(R Z5486 u124 124),Z461,Z461⟩,⟨Z1384,(R Z7402 u31 31),Z1384,Z1384⟩,(R (R u117 Z2770 117) u125 125),(R Z4344 u112 112)⟩,⟨⟨(R u71 Z742 71),(R (R Z5655 u100 100) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R (R Z7796 u31 31) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4826 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5056 u124 124) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6784 u31 31),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2048,Z3572⟩,⟨⟨(R u71 Z321 71),(R Z5360 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1221 84),(R Z7020 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2581 u54 54) u58 58),Z3864⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z7491 u28 28),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,Z2850,(R (R Z4528 u102 102) u112 112)⟩,⟨⟨Z782,(R Z5695 u100 100),Z782,Z782⟩,(R Z1787 u43 43),Z3328,(R (R Z4856 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5224 u93 93) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z6848 u31 31),Z1105,Z1105⟩,(R u108 (R u107 Z2225 107) 108),Z3633⟩,⟨⟨(R u7 Z338 7),(R Z5400 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z7132 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2652,(R Z4026 u76 76)⟩,⟨⟨(R Z651 u93 93),(R (R Z5567 u93 93) u112 112),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1604 u127 127),(R Z7625 u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2908,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5736 u102 102) u112 112) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1834,Z3380,(R Z4926 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4977 u93 93) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),(R Z5840 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1977,Z3447⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5285 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z6890,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2409,Z3696⟩,⟨⟨(R u1 Z392 1),(R Z5449 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u122 122),Z7265,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2680,(R Z4266 u100 100)⟩,⟨⟨(R Z704 u110 110),(R Z5625 u112 112),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1652,(R (R Z7752 u28 28) u116 116),Z1652,Z1652⟩,Z3018,(R (R Z4788 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5006 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z997 84),(R Z6738 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2018 71),Z3524⟩,⟨⟨(R u7 Z304 7),(R Z5332 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,Z6964,Z1197,Z1197⟩,(R u57 Z2516 57),Z3825⟩,⟨⟨(R u106 Z476 106),(R (R Z5493 u112 112) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1389,(R Z7446 u28 28),Z1389,Z1389⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u71 Z749 71),(R (R Z5660 u100 100) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1706 u105 105),(R Z7825 u116 116),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z4836 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5201 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z6808 u28 28),Z1023,Z1023⟩,Z2055,Z3589⟩,⟨⟨(R u71 Z326 71),(R (R Z5366 u102 102) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),(R Z7043 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2607 u116 116) u122 122),Z3880⟩,⟨⟨Z551,(R (R (R Z5530 u93 93) u100 100) u124 124),Z551,Z551⟩,⟨(R u126 Z1541 126),(R Z7559 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u117 Z2863 117),(R (R Z4547 u102 102) u124 124)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5700 u100 100) u124 124),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,(R u107 Z1802 107),Z3341,(R (R Z4883 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5232 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,Z6856,Z1113,Z1113⟩,Z2295,Z3644⟩,⟨⟨(R u7 Z342 7),(R Z5410 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1296,(R (R Z7143 u31 31) u116 116),Z1296,Z1296⟩,Z2658,Z4059⟩,⟨⟨(R u46 Z656 46),(R (R Z5575 u93 93) u124 124),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z7692 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,Z2920,Z4698⟩,⟨⟨(R u65 Z854 65),(R (R Z5741 u102 102) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1893,Z3386,(R Z4940 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4986,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5846 u112 112) u127 127),Z917,Z917⟩,(R u7 Z1987 7),Z3472⟩,⟨⟨Z268,(R Z5295 u112 112),Z268,Z268⟩,⟨(R u71 Z1163 71),Z6894,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2426 u43 43),Z3756⟩,⟨⟨(R u65 Z421 65),(R (R Z5457 u102 102) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z7297 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u117 Z2748 117),(R Z4285 u112 112)⟩,⟨⟨(R u7 Z714 7),(R Z5633 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1657,(R (R Z7761 u28 28) u116 116),Z1657,Z1657⟩,(R u57 Z3029 57),(R (R Z4801 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5011 u102 102) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),(R Z6746 u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u71 Z2023 71),Z3546⟩,⟨⟨(R u7 Z309 7),(R Z5345 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),Z6975,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 (R u117 Z2544 117) 121),Z3833⟩,⟨⟨(R u106 Z486 106),(R Z5507 u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1393,(R (R Z7451 u28 28) u116 116),Z1393,Z1393⟩,Z2825,(R (R Z4395 u93 93) u112 112)⟩,⟨⟨Z764,(R Z5681 u100 100),Z764,Z764⟩,(R Z1734 u42 42),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z4842 u76 76) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5210 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),Z6817,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R (R Z2082 u100 100) u102 102) u112 112),Z3596⟩,⟨⟨(R u71 Z330 71),(R (R Z5371 u102 102) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,(R Z7059 u31 31),Z1232,Z1232⟩,(R (R Z2612 u116 116) u122 122),Z3886⟩,⟨⟨Z621,(R (R Z5537 u93 93) u102 102),Z621,Z621⟩,⟨(R u126 Z1546 126),(R Z7589 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2884,(R Z4644 u124 124)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5725 u102 102) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,Z1819,Z3355,(R (R (R Z4888 u76 76) u112 112) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5240 u112 112),Z141,Z141⟩,⟨Z1121,(R Z6867 u116 116),Z1121,Z1121⟩,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3651⟩,⟨⟨(R u71 Z362 71),(R (R Z5419 u93 93) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7165 u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2662 u116 116),(R Z4116 u124 124)⟩,⟨⟨(R u46 Z665 46),(R Z5590 u100 100),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1637,(R (R Z7733 u28 28) u31 31),Z1637,Z1637⟩,(R Z2927 u116 116),(R (R Z4740 u76 76) u102 102)⟩,⟨⟨Z873,(R (R Z5746 u102 102) u127 127),Z873,Z873⟩,(R u117 Z1911 117),Z3413,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4994 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z5854,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u7 Z1995 7),Z3501⟩,⟨⟨Z287,(R Z5311 u127 127),Z287,Z287⟩,⟨(R u71 Z1171 71),(R Z6899 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u46 Z2456 46),Z3775⟩,⟨⟨(R Z436 u105 105),(R (R Z5462 u102 102) u124 124),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1375,(R Z7357 u28 28),Z1375,Z1375⟩,(R u117 Z2764 117),(R Z4311 u127 127)⟩,⟨⟨(R u71 Z733 71),Z5640,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z7774 u31 31) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 (R u107 Z3060 107) 121),(R (R (R Z4814 u76 76) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5037 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),(R Z6762 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2041,Z3564⟩,⟨⟨(R u7 Z317 7),(R (R Z5352 u100 100) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R Z6996 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u121 (R u117 Z2551 117) 121),Z3860⟩,⟨⟨(R Z515 u43 43),(R (R Z5514 u93 93) u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1431 84),Z7461,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2834,(R (R Z4470 u100 100) u102 102)⟩,⟨⟨Z775,(R (R Z5690 u100 100) u112 112),Z775,Z775⟩,(R u106 Z1746 106),Z3318,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5219,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z6840 u28 28),Z1088,Z1088⟩,(R u108 (R u107 Z2221 107) 108),Z3616⟩,⟨⟨Z334,Z5392,Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z7080 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2623,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R Z646 u93 93),(R (R Z5559 u93 93) u112 112),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1600 u93 93),(R Z7594 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R (R Z2899 u54 54) u64 64),(R Z4653 u112 112)⟩,⟨⟨(R u1 Z823 1),(R (R Z5731 u102 102) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1825,Z3373,(R (R Z4893 u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5255 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1126,(R Z6876 u116 116),Z1126,Z1126⟩,(R u62 (R u46 Z2351 46) 62),Z3663⟩,⟨⟨(R u71 Z366 71),(R Z5431 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,(R Z7217 u28 28),Z1322,Z1322⟩,Z2667,Z4195⟩,⟨⟨Z683,(R (R Z5597 u100 100) u127 127),Z683,Z683⟩,⟨Z1641,(R (R Z7738 u28 28) u31 31),Z1641,Z1641⟩,(R u57 Z2941 57),(R Z4748 u76 76)⟩,⟨⟨(R u84 Z891 84),(R Z5817 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1928,Z3424,(R Z4955 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4971 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),Z5823,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u46 Z1939 46),Z3443⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5265 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z6887,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 (R u46 Z2368 46) 62),Z3690⟩,⟨⟨Z386,(R (R Z5443 u100 100) u102 102),Z386,Z386⟩,⟨(R Z1337 u122 122),(R Z7258 u31 31),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2674,Z4255⟩,⟨⟨(R Z701 u110 110),(R Z5605 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1649,(R (R Z7746 u28 28) u116 116),Z1649,Z1649⟩,(R u121 Z2957 121),(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5001 u100 100) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),(R Z5866 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2012 71),Z3519⟩,⟨⟨(R Z297 u102 102),(R Z5325 u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1184,(R Z6937 u31 31),Z1184,Z1184⟩,Z2507,Z3799⟩,⟨⟨(R Z462 u42 42),(R Z5488 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1385,(R Z7413 u28 28),Z1385,Z1385⟩,(R (R u117 Z2771 117) u125 125),Z4347⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5656 u100 100) u102 102) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z7798,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z3201 126),(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5196 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6786,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2052,Z3574⟩,⟨⟨(R u71 Z322 71),(R (R Z5361 u100 100) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z7021,Z1222,Z1222⟩,(R (R Z2582 u54 54) u58 58),Z3866⟩,⟨⟨(R Z540 u76 76),(R (R Z5526 u93 93) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7522 u28 28) u31 31),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u117 Z2852 117),(R Z4531 u102 102)⟩,⟨⟨Z783,(R (R Z5696 u100 100) u124 124),Z783,Z783⟩,Z1788,Z3333,(R (R (R Z4857 u76 76) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5227 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R Z6849 u31 31),Z1107,Z1107⟩,(R u107 Z2232 107),Z3635⟩,⟨⟨(R u7 Z339 7),(R (R Z5401 u112 112) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R (R Z7135 u28 28) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2655,(R Z4030 u76 76)⟩,⟨⟨Z652,(R (R Z5569 u93 93) u112 112),Z652,Z652⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7647 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2912,(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5737 u102 102) u112 112) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1837,Z3382,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4980 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R (R Z5841 u112 112) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u7 Z1981 7),Z3449⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5286,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6891 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2411,Z3750⟩,⟨⟨(R u1 Z398 1),(R Z5451 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z7273,Z1341,Z1341⟩,Z2683,(R Z4271 u102 102)⟩,⟨⟨Z705,Z5626,Z705,Z705⟩,⟨Z1653,(R Z7753 u28 28),Z1653,Z1653⟩,(R u57 Z3019 57),(R (R Z4792 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5007 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z998 84),(R Z6739 u31 31),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2019 71),Z3528⟩,⟨⟨(R u7 Z305 7),(R (R Z5333 u93 93) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1198,Z6965,Z1198,Z1198⟩,(R u121 Z2535 121),Z3828⟩,⟨⟨Z483,(R Z5497 u124 124),Z483,Z483⟩,⟨Z1390,(R Z7447 u28 28),Z1390,Z1390⟩,(R u126 Z2809 126),(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5661 u100 100) u102 102) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z7835 u116 116),Z1712,Z1712⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4837 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5203,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u53 53),Z6811,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R (R (R Z2077 u100 100) u102 102) u112 112),Z3591⟩,⟨⟨(R u71 Z327 71),(R Z5367 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1226 84),Z7048,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2608 u116 116) u122 122),Z3881⟩,⟨⟨Z557,(R (R (R Z5531 u93 93) u100 100) u127 127),Z557,Z557⟩,⟨(R u126 Z1542 126),(R Z7568 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u117 Z2864 117),(R Z4624 u112 112)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5705 u100 100) u124 124),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,(R u107 Z1805 107),Z3351,(R (R Z4884 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5234 u93 93) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z6858,Z1114,Z1114⟩,(R u46 Z2299 46),Z3645⟩,⟨⟨(R u7 Z343 7),(R Z5411 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7153,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2659,(R Z4080 u102 102)⟩,⟨⟨Z657,(R (R Z5576 u93 93) u127 127),Z657,Z657⟩,⟨Z1633,(R (R Z7695 u28 28) u116 116),Z1633,Z1633⟩,Z2924,(R Z4702 u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R Z5742 u102 102) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1894 u53 53),Z3388,(R Z4941 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4989 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R (R Z5850 u112 112) u124 124),Z935,Z935⟩,(R u7 Z1990 7),Z3491⟩,⟨⟨Z269,(R (R Z5296 u112 112) u124 124),Z269,Z269⟩,⟨(R u71 Z1165 71),Z6895,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2438 107),Z3757⟩,⟨⟨(R u65 Z424 65),(R Z5458 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z7298 u31 31),Z1370,Z1370⟩,(R u117 Z2757 117),(R Z4287 u112 112)⟩,⟨⟨(R u7 Z716 7),(R (R Z5636 u112 112) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1658,(R (R Z7768 u28 28) u116 116),Z1658,Z1658⟩,(R u57 Z3031 57),(R (R Z4802 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5029 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),(R Z6754 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2030,Z3547⟩,⟨⟨(R u7 Z314 7),Z5346,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u20 20),(R Z6980 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u121 Z2547 121),Z3854⟩,⟨⟨(R Z487 u76 76),(R (R Z5508 u124 124) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1421,(R Z7454 u31 31),Z1421,Z1421⟩,Z2830,(R (R Z4396 u93 93) u112 112)⟩,⟨⟨Z770,(R Z5684 u100 100),Z770,Z770⟩,Z1735,(R u126 Z3305 126),(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5211 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z6822,Z1076,Z1076⟩,(R u108 (R u106 Z2177 106) 108),Z3613⟩,⟨⟨(R u71 Z331 71),(R (R Z5372 u102 102) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z7072 u28 28),Z1235,Z1235⟩,Z2613,(R Z3947 u112 112)⟩,⟨⟨Z629,(R (R Z5539 u93 93) u102 102),Z629,Z629⟩,⟨(R Z1547 u93 93),(R Z7590 u28 28),(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2885,(R Z4649 u112 112)⟩,⟨⟨Z811,(R Z5726 u102 102),Z811,Z811⟩,Z1821,Z3357,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5247 u100 100) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1123,Z6868,Z1123,Z1123⟩,(R (R (R Z2344 u105 105) u110 110) u125 125),Z3656⟩,⟨⟨(R u71 Z363 71),(R (R Z5420 u93 93) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1316,(R Z7192 u28 28),Z1316,Z1316⟩,(R Z2663 u116 116),Z4189⟩,⟨⟨(R u46 Z667 46),(R (R Z5591 u100 100) u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1638,(R (R Z7734 u28 28) u31 31),Z1638,Z1638⟩,(R Z2929 u116 116),(R (R Z4744 u76 76) u112 112)⟩,⟨⟨Z882,(R (R Z5750 u102 102) u124 124),Z882,Z882⟩,(R u117 Z1914 117),Z3415,(R Z4950 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4995 u100 100) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z5855 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1996 7),Z3503⟩,⟨⟨Z290,(R Z5315 u100 100),Z290,Z290⟩,⟨(R u71 Z1172 71),Z6900,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u46 Z2458 46),Z3776⟩,⟨⟨Z440,(R (R Z5463 u102 102) u127 127),Z440,Z440⟩,⟨Z1378,(R (R Z7360 u28 28) u116 116),Z1378,Z1378⟩,(R (R u117 Z2766 117) u125 125),Z4319⟩,⟨⟨(R u71 Z736 71),(R Z5641 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z7777 u31 31),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z4815 u76 76) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5039 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),Z6772,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2042,Z3566⟩,⟨⟨(R u71 Z318 71),(R Z5355 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),(R (R Z6999 u28 28) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2560,Z3861⟩,⟨⟨(R Z518 u43 43),(R Z5515 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1443 u76 76) u124 124),Z7469,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,Z2842,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z777,(R (R (R Z5691 u100 100) u112 112) u124 124),Z777,Z777⟩,(R u106 Z1758 106),Z3322,(R (R (R Z4848 u76 76) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5220 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6841 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u108 (R u107 Z2222 107) 108),Z3619⟩,⟨⟨(R u7 Z335 7),Z5394,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R Z7097 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2632,(R Z4020 u76 76)⟩,⟨⟨Z647,(R Z5560 u93 93),Z647,Z647⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z7595 u28 28) u116 116),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R Z2900 u54 54) u64 64),(R Z4654 u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R Z5732 u102 102) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1828,Z3375,(R (R Z4897 u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5260 u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1127,(R Z6883 u116 116),Z1127,Z1127⟩,(R u62 (R u46 Z2356 46) 62),Z3665⟩,⟨⟨(R u71 Z367 71),(R Z5432 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1325,(R (R Z7248 u28 28) u31 31),Z1325,Z1325⟩,Z2668,(R Z4199 u93 93)⟩,⟨⟨Z689,(R Z5600 u102 102),Z689,Z689⟩,⟨Z1642,(R (R (R Z7739 u28 28) u31 31) u116 116),Z1642,Z1642⟩,(R u57 Z2946 57),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u84 Z892 84),(R Z5818 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1931,Z3425,(R Z4959 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4972 u93 93) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),Z5825,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u46 Z1942 46),Z3445⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5266 u102 102) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z6888,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2401,Z3691⟩,⟨⟨Z387,(R (R Z5447 u100 100) u112 112),Z387,Z387⟩,⟨(R Z1338 u122 122),(R Z7259 u31 31),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2677,(R Z4259 u93 93)⟩,⟨⟨(R Z702 u110 110),(R (R Z5606 u102 102) u124 124),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1650,(R Z7747 u28 28),Z1650,Z1650⟩,(R u121 Z2962 121),(R (R Z4782 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5004 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),Z6713,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u71 Z2013 71),Z3521⟩,⟨⟨(R Z298 u102 102),(R (R Z5328 u93 93) u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1186,Z6959,Z1186,Z1186⟩,(R u57 Z2509 57),Z3818⟩,⟨⟨Z472,(R Z5491 u112 112),Z472,Z472⟩,⟨Z1386,(R (R Z7444 u28 28) u31 31),Z1386,Z1386⟩,(R u126 (R u117 Z2800 117) 126),(R Z4367 u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z5657 u100 100) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z7801 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z3203 126),(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5197 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6788,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2053,Z3575⟩,⟨⟨(R u71 Z324 71),(R (R Z5362 u100 100) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,(R Z7025 u116 116),Z1223,Z1223⟩,(R (R Z2586 u54 54) u58 58),Z3868⟩,⟨⟨Z547,(R (R Z5527 u93 93) u100 100),Z547,Z547⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z7526 u28 28),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u117 Z2854 117),(R Z4535 u102 102)⟩,⟨⟨Z798,(R (R Z5697 u100 100) u127 127),Z798,Z798⟩,(R Z1790 u43 43),Z3335,(R (R (R Z4858 u76 76) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5228 u93 93) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z6851 u31 31),Z1108,Z1108⟩,(R u107 Z2233 107),Z3641⟩,⟨⟨(R u7 Z340 7),(R (R Z5402 u112 112) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u93 93),(R Z7138 u31 31),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2656,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z653,(R (R (R Z5570 u93 93) u112 112) u124 124),Z653,Z653⟩,⟨Z1606,(R (R Z7650 u28 28) u116 116),Z1606,Z1606⟩,Z2913,(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R u65 Z851 65),(R Z5738 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1839 u44 44),Z3384,(R Z4930 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4984 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,(R (R Z5842 u112 112) u127 127),Z910,Z910⟩,(R u7 Z1984 7),Z3470⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5287,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z6892 u31 31),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2423 u43 43),Z3753⟩,⟨⟨(R u65 Z415 65),(R (R Z5452 u100 100) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z7276 u116 116),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R Z2689 u20 20),(R Z4272 u102 102)⟩,⟨⟨(R u7 Z707 7),Z5629,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1654,(R Z7754 u28 28),Z1654,Z1654⟩,(R u57 Z3020 57),(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5009 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),Z6741,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2021 71),Z3531⟩,⟨⟨(R u7 Z306 7),(R Z5341 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1202,(R Z6969 u116 116),Z1202,Z1202⟩,(R u121 (R u117 Z2538 117) 121),Z3829⟩,⟨⟨(R u106 Z484 106),(R Z5498 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1391,(R Z7448 u28 28),Z1391,Z1391⟩,(R u126 Z2813 126),(R Z4392 u93 93)⟩,⟨⟨Z754,(R (R (R Z5662 u100 100) u102 102) u127 127),Z754,Z754⟩,⟨Z1715,(R Z7846 u116 116),Z1715,Z1715⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z4838 u76 76) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5207 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1053 117),Z6813,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3593⟩,⟨⟨(R u71 Z328 71),(R Z5368 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),(R Z7051 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2610 u116 116) u122 122),Z3882⟩,⟨⟨Z599,(R (R (R Z5535 u93 93) u102 102) u112 112),Z599,Z599⟩,⟨(R u126 Z1544 126),(R Z7578 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2876 u127 127),Z4625⟩,⟨⟨(R Z808 u112 112),(R (R Z5706 u100 100) u127 127),(R Z808 u112 112),(R Z808 u112 112)⟩,(R u107 Z1808 107),Z3352,(R (R Z4886 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5236 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R Z6861 u116 116),Z1118,Z1118⟩,Z2310,Z3647⟩,⟨⟨(R u7 Z344 7),(R Z5415 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7156 u116 116),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2660 u116 116),Z4092⟩,⟨⟨(R u46 Z659 46),(R (R Z5584 u93 93) u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1634,(R (R Z7703 u31 31) u116 116),Z1634,Z1634⟩,(R Z2925 u116 116),(R Z4735 u76 76)⟩,⟨⟨Z859,(R Z5744 u102 102),Z859,Z859⟩,(R Z1897 u53 53),Z3390,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4990 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5851 u112 112) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1992 7),Z3498⟩,⟨⟨Z270,(R (R Z5297 u112 112) u127 127),Z270,Z270⟩,⟨(R u71 Z1167 71),Z6896,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2440 107),Z3762⟩,⟨⟨(R u65 Z427 65),(R Z5459 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z7322 u28 28),Z1372,Z1372⟩,(R u117 Z2758 117),(R Z4288 u112 112)⟩,⟨⟨(R u7 Z720 7),(R (R Z5637 u112 112) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z7769 u31 31),Z1659,Z1659⟩,(R u121 (R u107 Z3058 107) 121),(R Z4807 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z5035 u127 127),Z35,Z35⟩,⟨(R u84 Z1007 84),Z6757,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2035,Z3550⟩,⟨⟨(R u7 Z315 7),Z5347,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R Z6993 u28 28),Z1210,Z1210⟩,(R u121 Z2548 121),Z3858⟩,⟨⟨Z499,(R (R Z5509 u93 93) u100 100),Z499,Z499⟩,⟨(R u84 Z1422 84),(R Z7456 u31 31),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2832,(R Z4399 u93 93)⟩,⟨⟨Z771,(R (R Z5687 u100 100) u112 112),Z771,Z771⟩,(R Z1736 u42 42),(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R Z4844 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5214,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z6832,Z1077,Z1077⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3614⟩,⟨⟨(R u71 Z332 71),(R Z5390 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z7073 u31 31),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2619,(R Z3990 u76 76)⟩,⟨⟨Z632,(R (R (R Z5540 u93 93) u102 102) u124 124),Z632,Z632⟩,⟨Z1584,(R Z7591 u28 28),Z1584,Z1584⟩,Z2888,(R Z4650 u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z5727 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1822,Z3359,(R Z4891 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z5251 u100 100) u112 112),Z163,Z163⟩,⟨Z1124,Z6869,Z1124,Z1124⟩,(R (R Z2345 u110 110) u125 125),Z3658⟩,⟨⟨(R u71 Z364 71),(R Z5423 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1317,Z7197,Z1317,Z1317⟩,(R Z2664 u116 116),Z4191⟩,⟨⟨Z679,(R Z5592 u100 100),Z679,Z679⟩,⟨Z1639,(R (R Z7735 u28 28) u31 31),Z1639,Z1639⟩,(R Z2930 u116 116),(R Z4745 u76 76)⟩,⟨⟨Z884,(R (R Z5751 u102 102) u127 127),Z884,Z884⟩,(R Z1919 u102 102),Z3417,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4996 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5856 u127 127),Z943,Z943⟩,(R u7 Z1997 7),Z3505⟩,⟨⟨Z294,(R Z5316 u102 102),Z294,Z294⟩,⟨(R u71 Z1174 71),(R Z6922 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2463,Z3778⟩,⟨⟨Z443,Z5482,Z443,Z443⟩,⟨Z1379,Z7378,Z1379,Z1379⟩,(R (R u117 Z2767 117) u125 125),Z4340⟩,⟨⟨(R u71 Z739 71),(R Z5642 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R (R Z7780 u31 31) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4824 u76 76) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5040 u112 112) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),Z6774,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2044,Z3568⟩,⟨⟨(R u71 Z319 71),(R (R Z5356 u100 100) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,(R (R Z7007 u31 31) u116 116),Z1217,Z1217⟩,Z2564,Z3862⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5521 u93 93) u100 100) u102 102),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z7472 u116 116),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,Z2843,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z779,(R (R (R Z5692 u100 100) u112 112) u127 127),Z779,Z779⟩,(R (R Z1761 u100 100) u102 102),Z3325,(R (R (R Z4852 u76 76) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5221 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6843 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u108 (R u107 Z2223 107) 108),Z3620⟩,⟨⟨(R u7 Z336 7),(R Z5397 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R (R Z7128 u28 28) u31 31),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2634,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R Z649 u93 93),(R Z5563 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7596 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R (R Z2904 u54 54) u64 64),(R Z4655 u112 112)⟩,⟨⟨(R u65 Z843 65),(R (R Z5733 u102 102) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1830,Z3376,(R (R Z4901 u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5261 u102 102) u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1128,Z6884,Z1128,Z1128⟩,(R u62 (R u46 Z2358 46) 62),Z3670⟩,⟨⟨(R u71 Z368 71),Z5435,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1326,(R Z7250 u28 28),Z1326,Z1326⟩,Z2669,Z4221⟩,⟨⟨Z690,(R (R Z5601 u102 102) u112 112),Z690,Z690⟩,⟨Z1643,(R Z7741 u28 28),Z1643,Z1643⟩,(R u57 Z2947 57),(R (R Z4750 u76 76) u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z5820 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u46 Z1933 46),Z3427,(R Z4964 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22767 ok22767)
