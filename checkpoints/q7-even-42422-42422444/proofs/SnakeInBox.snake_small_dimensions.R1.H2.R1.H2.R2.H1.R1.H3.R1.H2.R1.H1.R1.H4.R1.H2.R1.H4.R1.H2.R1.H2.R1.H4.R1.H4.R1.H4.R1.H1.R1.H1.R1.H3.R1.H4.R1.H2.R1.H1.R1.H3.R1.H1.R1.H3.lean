import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33151 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10201686040) (lf 891800693458386976) (lf 90117)) (node (lf 10773132750418740527108) (lf 1116998268757737500) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13557596300) (lf 123159932829786) (lf 13557596300) (lf 13557596300)) (node (lf 1108019663920054450) (lf 936859778536783880) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1206988890263601156) (lf 1008906378532012039) (lf 891817184522125360) (lf 1206988890263601156)) (node (lf 169328347742228) (lf 126455380754476) (lf 169328347742228) (lf 169328347742228)) (node (lf 135804116066455) (lf 134699570413580) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 7674755338759085572108) (lf 3219847) (lf 3219847))) (node (node (lf 47830836387863) (lf 17046683655) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956087) (lf 7379535399074901999670) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338129) (lf 134704133701680) (lf 6510338129) (lf 6510338129)) (node (lf 3309867) (lf 7674728321559367811092) (lf 3309867) (lf 3309867))) (node (node (lf 1946378261) (lf 136349643374616) (lf 1946378261) (lf 1946378261)) (node (lf 43435608825923) (lf 125356808634426) (lf 43435608825923) (lf 43435608825923)) (node (lf 2040037) (lf 909809593067159560) (lf 2040037) (lf 2040037)) (node (lf 3277151) (lf 7969885235038023893014) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597573) (lf 102263641554972) (lf 909831583300042788) (lf 1597573)) (node (lf 12550774955) (lf 1008923970718318620) (lf 12550774955) (lf 12550774955)) (node (lf 13893198023) (lf 136354877866086) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 7231790286609372577804) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302663) (lf 981886979388424203) (lf 7305793463174249873470) (lf 1302663)) (node (lf 12819292311) (lf 7379517383576880857140) (lf 12819292311) (lf 12819292311)) (node (lf 66526963769369) (lf 134700241125398) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 693635709025861652) (lf 3227913) (lf 3227913))) (node (node (lf 7896026202252887867526) (lf 1080990363466727526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 140200551866543) (lf 8043681236124437119030) (lf 140200551866543) (lf 140200551866543)) (node (lf 140752589619360) (lf 1103496271203270726) (lf 140752589619360) (lf 140752589619360)) (node (lf 3473719) (lf 5903651740395191353366) (lf 3473719) (lf 3473719))) (node (node (lf 6375596055) (lf 864785690750451740) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 8043681241621995257920) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856897103) (lf 882793492458504200) (lf 62129856897103) (lf 62129856897103)) (node (lf 3285391) (lf 891797393312612378) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 819749699509993516) (lf 111055640854566) (lf 2483134469)) (node (lf 11611226252) (lf 6715425585324827770924) (lf 11611226252) (lf 11611226252)) (node (lf 15101206729) (lf 9150666050922397696102) (lf 15101206729) (lf 15101206729)) (node (lf 17249018073) (lf 8781325796003048243212) (lf 17249018073) (lf 17249018073))) (node (node (lf 3422740499) (lf 1080969471201902599) (lf 7969885260326791331908) (lf 3422740499)) (node (lf 16711688345) (lf 105565196386356) (lf 16711688345) (lf 16711688345)) (node (lf 1117015867454455960) (lf 134700912132128) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162391) (lf 8781370836397368541204) (lf 3162391) (lf 3162391))) (node (node (lf 10268893333) (lf 1143997876691763224) (lf 10268893333) (lf 10268893333)) (node (lf 12953575613) (lf 8855401025763917086774) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 720652908340805640) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 7969714098252183502870) (lf 3473729) (lf 3473729))) (node (node (lf 10625612834976808796184) (lf 981883680853491740) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 48933166948361) (lf 8412697187890150195264) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 107756703236104) (lf 16040911023) (lf 16040911023)) (node (lf 3449251) (lf 7674755346455666966554) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852209157) (lf 12080701492) (lf 972891874627551270) (lf 40133852209157)) (node (lf 3959873587) (lf 7379535393577343860780) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 134704133701640) (lf 14698569875) (lf 14698569875)) (node (lf 140754603131070) (lf 909804095509151756) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 29139004465171) (lf 1144024264971190283) (lf 29139004465171) (lf 29139004465171)) (node (lf 855787295844221082) (lf 139650057355316) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034767) (lf 16442441764) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 765693303735009300) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 9150404799263056248856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 9372026953419035902006) (lf 15235326147) (lf 15235326147)) (node (lf 16040911075) (lf 81367081844744) (lf 16040911075) (lf 16040911075)) (node (lf 3244363) (lf 891795194289455126) (lf 3244363) (lf 3244363))) (node (node (lf 1008911880453030032) (lf 1116992771199516700) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663051) (lf 136352864600136) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 6308626440) (lf 974947) (lf 974947)) (node (lf 105562176487435) (lf 972865486348140576) (lf 105562176487435) (lf 105562176487435))))) (node (node (node (node (lf 548871) (lf 1080947482513244184) (lf 7969930276531855818784) (lf 548871)) (node (lf 1324087979878400006) (lf 1035937872303685660) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5436465223) (lf 136354072559706) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 972891874627551240) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 1035927976698888199) (lf 909834881834975280) (lf 11610988677)) (node (lf 1098981675319574676) (lf 8855401020266358947884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076770979996205891734) (lf 134700106809364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3285391) (lf 972854491634925580) (lf 3285391) (lf 3285391))) (node (node (lf 84023517438318590189256710) (lf 1080981567373705302) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732696719620923932702) (lf 8486340043499488362550) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 53332689952801) (lf 1103489673596534846) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 7674737328758622568468) (lf 3178801) (lf 3178801))) (node (node (lf 2214830093) (lf 9371927857734559154200) (lf 2214830093) (lf 2214830093)) (node (lf 56630687899719) (lf 139650460008506) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040009) (lf 1071939182068416520) (lf 2040009) (lf 2040009)) (node (lf 3514795) (lf 909809594409762838) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 109955994845195) (lf 972885277557686308) (lf 1204363)) (node (lf 1417261) (lf 1035947767908483100) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 139654620758136) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 7969660049559096819724) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695903) (lf 1035930177937129530) (lf 7453376422963449479230) (lf 1695903)) (node (lf 1499317) (lf 8855256909476329340980) (lf 1499317) (lf 1499317)) (node (lf 123709622509769) (lf 1103496267982045206) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178765) (lf 7674539170375017906196) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 810731499300290584) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084410014100092207262) (lf 9371846809433940754486) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 1103496271471706186) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 7453178242589612261398) (lf 3440955) (lf 3440955))) (node (node (lf 12819112095) (lf 981879282806915100) (lf 12819112095) (lf 12819112095)) (node (lf 8486466154191170060422) (lf 9371846814931498893376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1648386740367253582) (lf 972865486348091400) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3408241) (lf 7305676349792728727578) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 11543830572) (lf 972881979022753830) (lf 4630814725)) (node (lf 12819226795) (lf 8043591158634331406380) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 134700106678280) (lf 16174948497) (lf 16174948497)) (node (lf 2007229) (lf 720652908743622668) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 13422362635) (lf 8781623064364780814404) (lf 10134659219)) (node (lf 34638576050203) (lf 8855301945472603127860) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107521051) (lf 1103492970118201376) (lf 6107521051) (lf 6107521051)) (node (lf 3293463) (lf 891794094777729044) (lf 3293463) (lf 3293463))) (node (node (lf 14563877015) (lf 94568200896536) (lf 14563877015) (lf 14563877015)) (node (lf 17248559265) (lf 8855419040162426601526) (lf 17248559265) (lf 17248559265)) (node (lf 1603336999258325028) (lf 882782497342062600) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195205) (lf 891795194289356822) (lf 3195205) (lf 3195205))) (node (node (lf 10625756967207516209176) (lf 1080962874132037660) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12101460473106039078920) (lf 9371972915721065496640) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140203773452463) (lf 118753161691144) (lf 140203773452463) (lf 140203773452463)) (node (lf 3187075) (lf 765699900402073632) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989885655097350) (lf 1008905281637974068) (lf 891806189405732906) (lf 1188989885655097350)) (node (lf 12148170899) (lf 105564659515436) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 1103463281961631756) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249067233) (lf 7453250294686092181516) (lf 17249067233) (lf 17249067233))) (node (node (lf 10182728842672787832836) (lf 14630871130) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953559227) (lf 8265123228703135580212) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 134703328296998) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227941) (lf 7969759133148945661972) (lf 3227941) (lf 3227941))) (node (node (lf 120407194820755) (lf 8855274908481676066840) (lf 120407194820755) (lf 120407194820755)) (node (lf 8338874188302428700867) (lf 8043645209526441345082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 936830091722391560) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 7305766419586253045782) (lf 3178833) (lf 3178833))) (node (node (lf 3422855203) (lf 12482723868) (lf 3422855203) (lf 3422855203)) (node (lf 12175256455500754599946) (lf 9150566955237920948296) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 936853181466918920) (lf 679987) (lf 679987)) (node (lf 126452897726475) (lf 909815090625511456) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 286739) (lf 94560953008139) (lf 111055640772644) (lf 286739)) (node (lf 1400875) (lf 14630469660) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 131956428636256) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447))) (node (node (lf 1216014782356865030) (lf 1080963973643681803) (lf 972886377069330480) (lf 1216014782356865030)) (node (lf 65425170161703) (lf 8486511174787770613804) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348809) (lf 1103486372243030036) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 675621311187435540) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 1026940568519524359) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115691405471) (lf 105565330604086) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287299617) (lf 1103512763341062206) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 7674755343157132083220) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 9371972893730832941080) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 8486511182484352008250) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040681643) (lf 909811792090447880) (lf 16040681643) (lf 16040681643)) (node (lf 3424613) (lf 972859989193064470) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597603) (lf 1138716) (lf 936859778536783908) (lf 1597603)) (node (lf 26941055082509) (lf 1144037459110920220) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076936) (lf 8412724223781565628506) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2039929) (lf 675616912335618060) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 900825487650652224) (lf 7674755366246876266558) (lf 14026940557)) (node (lf 1499289) (lf 102266661453876) (lf 1499289) (lf 1499289)) (node (lf 136904298930377) (lf 134700509462554) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 720657306790133780) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233367) (lf 10200776728) (lf 48930482233367) (lf 48930482233367)) (node (lf 9371810785588483047582) (lf 125356540198966) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913024035) (lf 1103500669920936016) (lf 6913024035) (lf 6913024035)) (node (lf 3211583) (lf 720658406167543830) (lf 3211583) (lf 3211583))) (node (node (lf 855771900802187414) (lf 1116987273641295900) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 44535120453701) (lf 125357211287616) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114734831) (lf 104457765683208) (lf 17114734831) (lf 17114734831)) (node (lf 3539313) (lf 972862187813339162) (lf 3539313) (lf 3539313)))) (node (node (node (lf 107762072780933) (lf 981879286095626284) (lf 107758448312358) (lf 107762072780933)) (node (lf 167130062790700) (lf 7084369473998944649260) (lf 167130062790700) (lf 167130062790700)) (node (lf 6107619411) (lf 16441966600) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 7674566187574735667212) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 7969930297422576746566) (lf 10403111059)) (node (lf 1414162721943142426) (lf 8855337974269622157364) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14698561690) (lf 16441983012) (lf 14698561690) (lf 14698561690)) (node (lf 3162395) (lf 81370168983572) (lf 3162395) (lf 3162395))) (node (node (lf 14563942553) (lf 9150359763266782461976) (lf 14563942553) (lf 14563942553)) (node (lf 5033730115) (lf 9150593966940080570422) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 972854491231649800) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260743) (lf 82469680611350) (lf 3260743) (lf 3260743))) (node (node (lf 123705863905425) (lf 864791188308672540) (lf 123705863905425) (lf 123705863905425)) (node (lf 119311039013063) (lf 9372026958916594040896) (lf 119311039013063) (lf 119311039013063)) (node (lf 202317723713616) (lf 909820588183601160) (lf 202317723713616) (lf 202317723713616)) (node (lf 3383707) (lf 909815090625413152) (lf 3383707) (lf 3383707)))) (node (node (node (lf 614411) (lf 900819990092513334) (lf 7453367404769078444074) (lf 614411)) (node (lf 12550824099) (lf 109962706092076) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 134699569938444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018049) (lf 7453340366678639755276) (lf 17249018049) (lf 17249018049))) (node (node (lf 98966248267922) (lf 15301640203) (lf 98966248267922) (lf 98966248267922)) (node (lf 12953559213) (lf 9371927873127721943092) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418639) (lf 134704670638118) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 936830091722620948) (lf 3227943) (lf 3227943))) (node (node (lf 981871590588432522) (lf 9371810764144247308312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1459205866317692932) (lf 9150449853951027707962) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15504023753) (lf 693636807732150280) (lf 15504023753) (lf 15504023753)) (node (lf 3227987) (lf 7305793441184017317910) (lf 3227987) (lf 3227987))) (node (node (lf 12013887651) (lf 1116994970222805020) (lf 12013887651) (lf 12013887651)) (node (lf 1794251) (lf 9372026963314640552008) (lf 1794251) (lf 1794251)) (node (lf 2007251) (lf 909834881834975240) (lf 2007251) (lf 2007251)) (node (lf 83571943637016) (lf 7969849211738563002400) (lf 83571943637016) (lf 83571943637016))))) (node (node (node (node (lf 1106053) (lf 98959536390155) (lf 108856349163556) (lf 1106053)) (node (lf 1342104577679573002) (lf 16107044892) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 7449862223) (lf 131956697071716) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 666609713215078412) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 1144014369366392843) (lf 111056983244848) (lf 1433745)) (node (lf 11437512784544503578646) (lf 9150620983040286703660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106505241) (lf 134700107284500) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 7674521155976508391444) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 1117015860944044043) (lf 118209782145171) (lf 118209782145171)) (node (lf 140200686117023) (lf 8855301946572114755638) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345441441) (lf 1103500669115629636) (lf 141302345441441) (lf 141302345441441)) (node (lf 3473717) (lf 7969930269934786052116) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 9372062965723380514840) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 9150666026733141884986) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973564586) (lf 87963480621064) (lf 15973564586) (lf 15973564586)) (node (lf 3424615) (lf 7305631313796454940698) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409359877) (lf 125351036682251) (lf 118753564753956) (lf 1409359877)) (node (lf 1351104630041640972) (lf 1144040757645852700) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448521) (lf 9372063002007264231514) (lf 14027448521) (lf 14027448521)) (node (lf 25233924184) (lf 7453160222693544607756) (lf 25233924184) (lf 25233924184))) (node (node (lf 1543675923) (lf 12885426187) (lf 936853182406590526) (lf 1543675923)) (node (lf 1482905) (lf 8486340042399976734772) (lf 1482905) (lf 1482905)) (node (lf 1008925627905540248) (lf 1103490770692259866) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293455) (lf 7453205263087864905748) (lf 3293455) (lf 3293455))) (node (node (lf 48929945329673) (lf 1026904284635299864) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028272) (lf 139650191573046) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 134706147213406) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7231844335302459260950) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 864790088797028380) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453641) (lf 139650862661696) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735759) (lf 114354578292744) (lf 140203907735759) (lf 140203907735759)) (node (lf 3252619) (lf 7305793443383040573466) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 837768496066019380) (lf 108857959956518) (lf 319495)) (node (lf 3691421747) (lf 8855256905078282829868) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 134702925594632) (lf 14698602707) (lf 14698602707)) (node (lf 141304358887615) (lf 909804095509135372) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14161240211) (lf 1080973869248479243) (lf 972888576495386698) (lf 14161240211)) (node (lf 103916399583387) (lf 125356405981236) (lf 103916399583387) (lf 103916399583387)) (node (lf 745501) (lf 134703462531108) (lf 745501) (lf 745501)) (node (lf 3293467) (lf 891794094777745428) (lf 3293467) (lf 3293467))) (node (node (lf 32437539397651) (lf 7084369463003828371480) (lf 32437539397651) (lf 32437539397651)) (node (lf 6644359235) (lf 8855473083357955145782) (lf 6644359235) (lf 6644359235)) (node (lf 65427854647335) (lf 720657306387382280) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457353) (lf 936831191234166806) (lf 3457353) (lf 3457353))) (node (node (lf 1008894837821472912) (lf 981884780365135900) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027399365) (lf 123158724870216) (lf 14027399365) (lf 14027399365)) (node (lf 16175194321) (lf 108856349163528) (lf 16175194321) (lf 16175194321)) (node (lf 3506559) (lf 882793492458553376) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1663115) (lf 963870384875814966) (lf 7674755355251759988778) (lf 1663115)) (node (lf 29140480991253) (lf 117659287601196) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 1103490769752735756) (lf 135804250415303) (lf 135804250415303)) (node (lf 9482770504547611443392) (lf 7453376395475658784780) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 9371954894725486215220) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424395685918) (lf 1103492970789290026) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162411) (lf 7674701299961603538964) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236565) (lf 123155503644696) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495621) (lf 9371846811632964010042) (lf 13490495621) (lf 13490495621)) (node (lf 16711999689) (lf 765694402843820040) (lf 16711999689) (lf 16711999689)) (node (lf 3277145) (lf 882787996645490710) (lf 3277145) (lf 3277145))) (node (node (lf 55528894275619) (lf 981890277923356700) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713357) (lf 126458199326806) (lf 13624713357) (lf 13624713357)) (node (lf 2023603) (lf 909835981346619400) (lf 2023603) (lf 2023603)) (node (lf 864774700399067160) (lf 882793494203629600) (lf 864774700399067160) (lf 864774700399067160)))))) (node (node (node (node (node (lf 155653) (lf 963853892201398296) (lf 7674755349754201849888) (lf 155653)) (node (lf 10773348923200854310916) (lf 1144019866924613660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13960249484) (lf 125358956118106) (lf 13960249484) (lf 13960249484)) (node (lf 2040053) (lf 972888576092618760) (lf 2040053) (lf 2040053))) (node (node (lf 1206988891270258698) (lf 1008906381149601846) (lf 909831583300042800) (lf 1206988891270258698)) (node (lf 12685058227) (lf 131952938975276) (lf 12685058227) (lf 12685058227)) (node (lf 1108004270019068102) (lf 1103512759985618956) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227907) (lf 7969903243938975268876) (lf 3227907) (lf 3227907))) (node (node (lf 47832447000599) (lf 17046683659) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956063) (lf 102266795671606) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510338081) (lf 134704670638128) (lf 6510338081) (lf 6510338081)) (node (lf 3391789) (lf 882786897133862932) (lf 3391789) (lf 3391789))) (node (node (lf 1946378253) (lf 139648178307096) (lf 1946378253) (lf 1946378253)) (node (lf 56629748359235) (lf 126456320278586) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876169) (lf 936831191234035720) (lf 1876169) (lf 1876169)) (node (lf 3318163) (lf 891795195900248086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 102258473926667) (lf 972881979022753828) (lf 1204359)) (node (lf 102816082649251) (lf 1026938369496236060) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 139653412798566) (lf 16040714443) (lf 16040714443)) (node (lf 17114783975) (lf 7305577262904345001996) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 1008908577555300359) (lf 7453367415764194721854) (lf 1433735)) (node (lf 16577388695) (lf 100067638165556) (lf 16577388695) (lf 16577388695)) (node (lf 66526426767385) (lf 1103489670912180246) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260681) (lf 693635709696950292) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551489900678) (lf 1117019160485757030) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 140200551866527) (lf 8486403093894271664182) (lf 140200551866527) (lf 140200551866527)) (node (lf 140752589553824) (lf 1103500669249847366) (lf 140752589553824) (lf 140752589553824)) (node (lf 3522871) (lf 7010456384819777716246) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 900814488306286620) (lf 6375858207) (lf 6375858207)) (node (lf 127008023109831) (lf 8412616123096857378880) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574799) (lf 891800691847462920) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309935) (lf 909811792090529818) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630618117) (lf 900814488306286599) (lf 118753161773094) (lf 4630618117)) (node (lf 103365704237196) (lf 6862999537914772619308) (lf 103365704237196) (lf 103365704237196)) (node (lf 14027399313) (lf 9372063008604333998182) (lf 14027399313) (lf 14027399313)) (node (lf 2040025) (lf 7305604284502109274124) (lf 2040025) (lf 2040025))) (node (node (lf 5570224147) (lf 1080969471201902603) (lf 891820484667686980) (lf 5570224147)) (node (lf 2039961) (lf 8043645206227906461748) (lf 2039961) (lf 2039961)) (node (lf 1794139) (lf 134700912214048) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 765693303332306964) (lf 3211543) (lf 3211543))) (node (node (lf 119307280507029) (lf 6715389545532692463640) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691421857) (lf 9150548930943806783542) (lf 106115691421857) (lf 106115691421857)) (node (lf 55531981545509) (lf 76968229961736) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522881) (lf 720658410059857942) (lf 3522881) (lf 3522881))) (node (node (lf 10625756950164884652056) (lf 1008905279020367900) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 48933703852041) (lf 9150566950839874437184) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718415) (lf 108856349081608) (lf 17114718415) (lf 17114718415)) (node (lf 3473785) (lf 7969903251635556663322) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1188963496369373188) (lf 12080021515) (lf 114355518177318) (lf 1188963496369373188)) (node (lf 3691405347) (lf 102266124582956) (lf 3691405347) (lf 3691405347)) (node (lf 981902380672499858) (lf 134704670638088) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140754603065534) (lf 972854491231862796) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 15944596496389) (lf 14362402902) (lf 15944596496389) (lf 15944596496389)) (node (lf 855787295844155546) (lf 8043744285419708792884) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701915) (lf 134706147213348) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 7231889370199221420052) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 9371765728147973521432) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 9372062982216054931510) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 882786895388639240) (lf 15504007367) (lf 15504007367)) (node (lf 3260747) (lf 909809593067372566) (lf 3260747) (lf 3260747))) (node (node (lf 1335331) (lf 1144014369366392860) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 139651399532616) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 882809985133166600) (lf 974899) (lf 974899)) (node (lf 1105931) (lf 7305676353091263610912) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 155659) (lf 1116976279532273688) (lf 936836689732173856) (lf 155659)) (node (lf 1324114368157466630) (lf 1117002666804314140) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6376005711) (lf 139652607492186) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 114355518177288) (lf 8523817079) (lf 8523817079))) (node (node (lf 774698310208405636) (lf 1035927978913873974) (lf 972885277557686320) (lf 774698310208405636)) (node (lf 1499191) (lf 8412697176895033917484) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 134700106825748) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293443) (lf 5903633724897170210836) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279848181766) (lf 1117010364392734806) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11732696719620923899934) (lf 8855274924974350483510) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 6510288977) (lf 1103490773108179006) (lf 6510288977) (lf 6510288977)) (node (lf 3211569) (lf 7969885233938512265236) (lf 3211569) (lf 3211569))) (node (node (lf 1946329101) (lf 8855446045267516456984) (lf 1946329101) (lf 1946329101)) (node (lf 56630151012419) (lf 8265105217603160948794) (lf 56630151012419) (lf 56630151012419)) (node (lf 1117024664420122824) (lf 720660604922314760) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3539297) (lf 8781559988681230073878) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597579) (lf 229383) (lf 909835981346619428) (lf 1597579)) (node (lf 26941055131685) (lf 1080983764853276700) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 9150611998930776129622) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 666609716973174796) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695919) (lf 1080966174210916410) (lf 7674737351848366751806) (lf 1695919)) (node (lf 1581239) (lf 9371765743541136310324) (lf 1581239) (lf 1581239)) (node (lf 136904298930391) (lf 1103500666028621846) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195149) (lf 7969687075554907602964) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 819738698689249304) (lf 13745439023113) (lf 13745439023113)) (node (lf 9371810785588751548590) (lf 117659958689846) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6778806339) (lf 1103500669518282826) (lf 6778806339) (lf 6778806339)) (node (lf 3473723) (lf 7674539171474529533974) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 1008900880973791260) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489772093574) (lf 117660629778496) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13503584177088541540430) (lf 87967238717448) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3441009) (lf 7453250302382673575962) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000375941) (lf 11543085067) (lf 891820483057057830) (lf 10000375941)) (node (lf 16040452267) (lf 8486313016404165951532) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 134700240912392) (lf 123709085524113) (lf 123709085524113)) (node (lf 17181868220) (lf 720652909414711308) (lf 17181868220) (lf 17181868220))) (node (node (lf 10403094675) (lf 13422911560) (lf 7674755370644922777670) (lf 10403094675)) (node (lf 1414164371814629418) (lf 9371810779537410097204) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909905995) (lf 1103496268653133856) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326231) (lf 909808493555646484) (lf 3326231) (lf 3326231))) (node (node (lf 10805780629) (lf 8264916047727113371672) (lf 10805780629) (lf 10805780629)) (node (lf 1153027620231151776) (lf 9150566945342316298294) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 195719848296484) (lf 891789696731021320) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162439) (lf 909809593067274262) (lf 3162439) (lf 3162439))) (node (node (lf 123705863954585) (lf 1116991671687872540) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455614661) (lf 8855473088855513284672) (lf 114912455614661) (lf 114912455614661)) (node (lf 9372026984762097385646) (lf 6308544520) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3219847) (lf 87964151742496) (lf 3219847) (lf 3219847)))) (node (node (node (lf 106507) (lf 1116991672695062580) (lf 909820588183650346) (lf 106507)) (node (lf 12550856883) (lf 8486367059599694495788) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1103464381473275916) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249067201) (lf 891789696731316236) (lf 17249067201) (lf 17249067201))) (node (node (lf 10182836929063844724740) (lf 15033491552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685107381) (lf 8412697181293080428596) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 134703462531110) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 882786895388868628) (lf 3309861) (lf 3309861))) (node (node (lf 120409073901723) (lf 9371783742546483036184) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 8265006138411358617658) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 972858889278226440) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 7453340372176197894166) (lf 3211601) (lf 3211601))) (node (node (lf 6644080675) (lf 981886979388424220) (lf 6644080675) (lf 6644080675)) (node (lf 14698537163) (lf 8486529204579442917448) (lf 14698537163) (lf 14698537163)) (node (lf 1666396739890462770) (lf 972881979022753800) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 131950455947275) (lf 972865486348222496) (lf 131950455947275) (lf 131950455947275))))) (node (node (node (node (lf 548883) (lf 94567328481308) (lf 118753161691172) (lf 548883)) (node (lf 10994520700901422022666) (lf 15033171996) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449731147) (lf 136354475212896) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 1080963975456096310) (lf 108857959956528) (lf 1187979)) (node (lf 65424633159703) (lf 9150593961442522431532) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 1103489670777962516) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 7231799298206673846292) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 1026940568519524363) (lf 118208171548823) (lf 118208171548823)) (node (lf 140200686117051) (lf 8043645207327418089526) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738332016672) (lf 1103490773510832196) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375413) (lf 7969903248337021779988) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 9371981900930087698456) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 9150593969139103825978) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15235375275) (lf 936833390257324040) (lf 15235375275) (lf 15235375275)) (node (lf 3457381) (lf 8781623039076013375510) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573212) (lf 972888576092618788) (lf 7158066364012550996100)) (node (lf 11068262641749675245580) (lf 1035953265466703900) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513271052884099144) (lf 8855446081551400173658) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 206716307161176) (lf 675616912469835788) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027071633) (lf 900825483422728203) (lf 7969903271426765963326) (lf 14027071633)) (node (lf 2039991) (lf 7896044232040197341236) (lf 2039991) (lf 2039991)) (node (lf 123709622395033) (lf 134700509478938) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211535) (lf 720657307461222420) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346057) (lf 963853888912588824) (lf 48929945346057) (lf 48929945346057)) (node (lf 9371806279240076607646) (lf 126456051843126) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1876195) (lf 134704133816400) (lf 1876195) (lf 1876195)) (node (lf 3244351) (lf 720658406301761558) (lf 3244351) (lf 3244351))) (node (node (lf 1318945) (lf 1144008871808172060) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 126456722931776) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194319) (lf 107756703219720) (lf 16175194319) (lf 16175194319)) (node (lf 3359091) (lf 7453340374375221149722) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1105927) (lf 1035922481355735084) (lf 909835981346619430) (lf 1105927)) (node (lf 167133284016172) (lf 100067101294636) (lf 167133284016172) (lf 167133284016172)) (node (lf 5839151171) (lf 16441982984) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640414) (lf 7969714092754625363980) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013723795) (lf 1035937874518523976) (lf 936857580453101638) (lf 12013723795)) (node (lf 105016045559979) (lf 117659824472116) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698496154) (lf 16442064932) (lf 14698496154) (lf 14698496154)) (node (lf 3195163) (lf 765693303332323348) (lf 3195163) (lf 3195163))) (node (node (lf 972865490711134356) (lf 9371720692151699734552) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5570601027) (lf 9371954895824997842998) (lf 5570601027) (lf 5570601027)) (node (lf 56631493189671) (lf 76972122275848) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 882787994900414486) (lf 3293511) (lf 3293511))) (node (node (lf 123708011454617) (lf 900819985864507420) (lf 123708011454617) (lf 123708011454617)) (node (lf 14027399367) (lf 9372062987713613070400) (lf 14027399367) (lf 14027399367)) (node (lf 202317723713584) (lf 936842186350477320) (lf 202317723713584) (lf 202317723713584)) (node (lf 3408255) (lf 936836688792289312) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1155211) (lf 900819985864507403) (lf 7453376411968333201450) (lf 1155211)) (node (lf 12550824083) (lf 8043681230626878980140) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 134699569954828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952545) (lf 7969849200743446724620) (lf 17248952545) (lf 17248952545))) (node (node (lf 810731505810817156) (lf 15436144742) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685058221) (lf 8486511179185817124916) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418591) (lf 16442441766) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260711) (lf 972858889278455828) (lf 3260711) (lf 3260711))) (node (node (lf 981886983952621706) (lf 109961363914776) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13490495683) (lf 9371810782835944980538) (lf 13490495683) (lf 13490495683)) (node (lf 1892581) (lf 720658405899026440) (lf 1892581) (lf 1892581)) (node (lf 3342675) (lf 7453367393773962166294) (lf 3342675) (lf 3342675))) (node (node (lf 15235113123) (lf 1144016568389681180) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 119861129461846) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 936856480001851400) (lf 2007219) (lf 2007219)) (node (lf 774702707851493400) (lf 7305793446681575456800) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 1138821) (lf 98965375057948) (lf 111055640854564) (lf 1138821)) (node (lf 102816082665643) (lf 16643981340) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 136354743648356) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 6272559594774731063308) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 900822189115768890) (lf 972891874627551280) (lf 1695889)) (node (lf 11437512780695877238806) (lf 9372062976718496792620) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882073) (lf 1103469879702585366) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 7969669061156398088212) (lf 3383707) (lf 3383707))) (node (node (lf 118209782210711) (lf 1035953267681312868) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911309487) (lf 9150449851752004452406) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345375905) (lf 134703328510020) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 936830092662407188) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 810742494416699420) (lf 4228112411) (lf 4228112411)) (node (lf 118210990497987) (lf 9372026955618059157562) (lf 118210990497987) (lf 118210990497987)) (node (lf 15168258218) (lf 765699900402040840) (lf 15168258218) (lf 15168258218)) (node (lf 3457383) (lf 7453205266386399789082) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 126452897726492) (lf 909820588183601190) (lf 2483101701)) (node (lf 1351106279510409228) (lf 1117024657037197340) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101206735) (lf 9372063005305799114848) (lf 15101206735) (lf 15101206735)) (node (lf 2040055) (lf 7674521151578461880332) (lf 2040055) (lf 2040055))) (node (node (lf 1812111379) (lf 12886040640) (lf 972881979425620030) (lf 1812111379)) (node (lf 2039989) (lf 8855274923874838855732) (lf 2039989) (lf 2039989)) (node (lf 1117015867454570648) (lf 1103496268250480666) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3326223) (lf 7674566191972782178324) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233353) (lf 1035911484024258584) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926223028256) (lf 8043744286519220420662) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 666609712007053320) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 7305631311597431685142) (lf 3375425) (lf 3375425))) (node (node (lf 53328528777241) (lf 900818886352863260) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964745) (lf 8043744292016778559552) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203907735727) (lf 118753161674760) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375481) (lf 7453376403172240179226) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 864790093830291508) (lf 936859778536783910) (lf 581639)) (node (lf 3959857203) (lf 9150404810258172526636) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 134703328296968) (lf 14430134467) (lf 14430134467)) (node (lf 140204310388927) (lf 972854491231846412) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7748434236364146507923) (lf 1117002667811340360) (lf 972891875030270032) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 126455917625396) (lf 105015911211163) (lf 105015911211163)) (node (lf 794653) (lf 134703730999332) (lf 794653) (lf 794653)) (node (lf 3391773) (lf 909808493555662868) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 100065759117336) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 9150620988537844842550) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 81366276538376) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490121) (lf 972859988790001686) (lf 3490121) (lf 3490121))) (node (node (lf 1008911880453079192) (lf 1008906378532012060) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14564270277) (lf 125357748158536) (lf 14564270277) (lf 14564270277)) (node (lf 141303419363537) (lf 111055640854536) (lf 141303419363537) (lf 141303419363537)) (node (lf 3539327) (lf 891800691847512096) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1155085) (lf 963870381587218443) (lf 7969903260431649685546) (lf 1155085)) (node (lf 169328347856932) (lf 119858310889516) (lf 169328347856932) (lf 169328347856932)) (node (lf 119311441649815) (lf 1103492968776024076) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 7674737324360576057356) (lf 3162371) (lf 3162371))) (node (node (lf 30238247673875) (lf 16107044875) (lf 30238247673875) (lf 30238247673875)) (node (lf 35738356244511) (lf 8855473082258443518004) (lf 35738356244511) (lf 35738356244511)) (node (lf 105785658223678075989245982) (lf 134702925594672) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 7969849205141493235732) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 125354526933016) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543813) (lf 117660227125306) (lf 15369543813) (lf 15369543813)) (node (lf 2040039) (lf 82466593488904) (lf 2040039) (lf 2040039)) (node (lf 3178845) (lf 8781532967083465801750) (lf 3178845) (lf 3178845))) (node (node (lf 29140078338053) (lf 1008911876090232860) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027366541) (lf 131955757547606) (lf 14027366541) (lf 14027366541)) (node (lf 1859795) (lf 936857579513495560) (lf 1859795) (lf 1859795)) (node (lf 900803497418096664) (lf 7453376406470775062560) (lf 900803497418096664) (lf 900803497418096664)))))) (node (node (node (node (node (lf 286725) (lf 1008889888475185176) (lf 7969903254934091546656) (lf 286725)) (node (lf 10773348927598900822020) (lf 13422362652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 126458467762266) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 111056983244808) (lf 2007269) (lf 2007269))) (node (node (lf 9731940485) (lf 1008906378532012043) (lf 972881979022753840) (lf 9731940485)) (node (lf 12148170901) (lf 136350985551916) (lf 12148170901) (lf 12148170901)) (node (lf 972895731106496662) (lf 1103464382010146836) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3252619) (lf 909804096851623948) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 1008923973335646294) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823216705591) (lf 8043618185729653817398) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 16442441776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 8781532965983954173972) (lf 3440941) (lf 3440941))) (node (node (lf 18143888187405) (lf 8043744270026546003992) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834058006599) (lf 131953878499386) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040049) (lf 972859988789870600) (lf 2040049) (lf 2040049)) (node (lf 3342687) (lf 7674755344256643710998) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335431) (lf 105557411463179) (lf 891820483057057828) (lf 1335431)) (node (lf 12550758563) (lf 1008926169741606940) (lf 12550758563) (lf 12550758563)) (node (lf 16040714439) (lf 136355548954736) (lf 16040714439) (lf 16040714439)) (node (lf 17114783959) (lf 7453151215494289850380) (lf 17114783959) (lf 17114783959))) (node (node (lf 1695879) (lf 1008908580172857402) (lf 7674728344649111994430) (lf 1695879)) (node (lf 135802505322647) (lf 8043600170231632674868) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691792317210438467608) (lf 1103490770423824406) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293449) (lf 7305604288900155785236) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551422750854) (lf 1117024658043895920) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140200551833775) (lf 8855337975369133785142) (lf 140200551833775) (lf 140200551833775)) (node (lf 1153045214162190496) (lf 134703462727750) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3359035) (lf 7231817313704694988822) (lf 3359035) (lf 3359035))) (node (node (lf 10805829787) (lf 11543085084) (lf 10805829787) (lf 10805829787)) (node (lf 7896134315035445444742) (lf 8486403099391829803072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438291535) (lf 909815090625380360) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342703) (lf 891797393312628762) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483200005) (lf 900814492534374444) (lf 891817184522125350) (lf 2483200005)) (node (lf 103365704237196) (lf 7379508371979579588652) (lf 103365704237196) (lf 103365704237196)) (node (lf 16175079633) (lf 9372063014101892137072) (lf 16175079633) (lf 16175079633)) (node (lf 2105589) (lf 7453178237092054122508) (lf 2105589) (lf 2105589))) (node (node (lf 3422773267) (lf 1116998269764829248) (lf 7969930296323065118788) (lf 3422773267)) (node (lf 1116998272919437464) (lf 8265006135112823734324) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6376087579) (lf 1103489671583268896) (lf 6376087579) (lf 6376087579)) (node (lf 3227927) (lf 81367081975828) (lf 3227927) (lf 3227927))) (node (node (lf 10805780631) (lf 6862963498122637312024) (lf 10805780631) (lf 10805780631)) (node (lf 12953575585) (lf 8265123229802647207990) (lf 12953575585) (lf 12953575585)) (node (lf 195719848542276) (lf 765688905285599240) (lf 195719848542276) (lf 195719848542276)) (node (lf 3547567) (lf 82465922514966) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516225564) (lf 1026919677798285340) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12101460473106039095364) (lf 9150593972437638709312) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114718383) (lf 111055640772616) (lf 17114718383) (lf 17114718383)) (node (lf 3506553) (lf 972862188216320026) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205143286557491204) (lf 12080734260) (lf 118753564753958) (lf 9740205143286557491204)) (node (lf 12550840499) (lf 9371783753541599313964) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 16442441736) (lf 1761367) (lf 1761367)) (node (lf 17249067257) (lf 76972122488844) (lf 17249067257) (lf 17249067257))) (node (node (lf 29139004497941) (lf 14630469639) (lf 29139004497941) (lf 29139004497941)) (node (lf 846779546229620890) (lf 8265105214304626065460) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701911) (lf 16442064934) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178789) (lf 7453250299084138692628) (lf 3178789) (lf 3178789))) (node (node (lf 85232590957989897410068490) (lf 7084387477402337886232) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 7379562422871689527354) (lf 14161600707) (lf 14161600707)) (node (lf 16577847527) (lf 891794094777597960) (lf 16577847527) (lf 16577847527)) (node (lf 3293515) (lf 936831191234248726) (lf 3293515) (lf 3293515))) (node (node (lf 2617548835) (lf 864793387331960860) (lf 2617548835) (lf 2617548835)) (node (lf 1486230763019452426) (lf 8265123239698251857992) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 811091) (lf 891817184522125320) (lf 811091) (lf 811091)) (node (lf 117656804573195) (lf 7453250305681208459296) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 286731) (lf 1143997877296545816) (lf 972865486751203360) (lf 286731)) (node (lf 1324114369164140550) (lf 1144024264971190300) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 7449747535) (lf 125359358771296) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 118753564753928) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 1080963973643681799) (lf 909835981346619440) (lf 253963)) (node (lf 30239992635415) (lf 9150566939844758159404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 1103475377126588436) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3318163) (lf 675621310382129172) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 1144031962157006934) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719070832541726) (lf 9150422830154240180278) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6510288929) (lf 1103496270666399806) (lf 6510288929) (lf 6510288929)) (node (lf 3244337) (lf 891794096388620308) (lf 3244337) (lf 3244337))) (node (node (lf 10477894764999764770828) (lf 9150593950447406153752) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 56630687883331) (lf 8265123232001670463546) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040878283) (lf 882790193923571720) (lf 16040878283) (lf 16040878283)) (node (lf 3375461) (lf 7969930271034297679894) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335443) (lf 1105948) (lf 936857579513495588) (lf 1335443)) (node (lf 26941055131661) (lf 1117012562409111580) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 9371981935014948159574) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577650871) (lf 8781316788803793485836) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842271574581133446) (lf 1080966172666970123) (lf 7969885257028256448574) (lf 7600842271574581133446)) (node (lf 12953510041) (lf 7084387492795500675124) (lf 12953510041) (lf 12953510041)) (node (lf 123709622509721) (lf 134700241502230) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 693635712783958036) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 837753097467166744) (lf 48929945346069) (lf 48929945346069)) (node (lf 9371810785588751548574) (lf 119858981978166) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6778806307) (lf 134703731163210) (lf 6778806307) (lf 6778806307)) (node (lf 3522875) (lf 7969687076654419230742) (lf 3522875) (lf 3522875))) (node (node (lf 12819095707) (lf 1035922479140667420) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 119859653066816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1648386740300070990) (lf 93461307228168) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3457393) (lf 891797393312710682) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 963864887317676076) (lf 909834881834975270) (lf 13221601413)) (node (lf 16040583343) (lf 9371756731943835041836) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609906933904) (lf 134700509380616) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2089087) (lf 7305631306099873546252) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 963880280480464968) (lf 7969903275824812474438) (lf 12013707411)) (node (lf 1414164371814629402) (lf 109963242962996) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 1103500666699710496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 936830091722522644) (lf 3408153) (lf 3408153))) (node (node (lf 119307817394325) (lf 8412490000317058220056) (lf 119307817394325) (lf 119307817394325)) (node (lf 1597507) (lf 9371927874227233570870) (lf 1597507) (lf 1597507)) (node (lf 134155788370116) (lf 909804095508938760) (lf 134155788370116) (lf 134155788370116)) (node (lf 3211591) (lf 936831191234150422) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454623) (lf 1144013269854748700) (lf 123708011454623) (lf 123708011454623)) (node (lf 119310502125765) (lf 9371981922920320254016) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 93461709930504) (lf 1974385) (lf 1974385)) (node (lf 3416479) (lf 855771894291660832) (lf 3416479) (lf 3416479)))) (node (node (node (lf 221195) (lf 1144013270727770164) (lf 7453340383171314171946) (lf 221195)) (node (lf 12282388643) (lf 8855301941074556616748) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 1103466580496564236) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018097) (lf 909804095509233676) (lf 17249018097) (lf 17249018097))) (node (node (lf 810731505810817156) (lf 15033524320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107373) (lf 8855419039062914973748) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938719) (lf 134703730999334) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162407) (lf 891794094777827348) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868947) (lf 105563317338136) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530236715075) (lf 8486367067296275890234) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941383) (lf 81370168852488) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244369) (lf 7969849206241004863510) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 1008908577555300380) (lf 2886000675) (lf 2886000675)) (node (lf 1695947) (lf 8855464086054305038408) (lf 1695947) (lf 1695947)) (node (lf 2023669) (lf 104459913379848) (lf 2023669) (lf 2023669)) (node (lf 136348502523915) (lf 7305766425083811184672) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 548899) (lf 98959536390151) (lf 891806189405683748) (lf 548899)) (node (lf 1342096881098178570) (lf 15301640220) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 6375989319) (lf 139653010145376) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 5903624713299868942348) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 936859778536783920) (lf 1187975)) (node (lf 11437260579116744491030) (lf 9371972904725949218860) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348761) (lf 1103490770289606676) (lf 53332287348761) (lf 53332287348761)) (node (lf 3482023) (lf 7305586274501646270484) (lf 3482023) (lf 3482023))) (node (node (lf 118209782161559) (lf 1117015860944044039) (lf 118209782161559) (lf 118209782161559)) (node (lf 140200686117047) (lf 8265006136212335362102) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345441489) (lf 1103492972534120516) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391797) (lf 909808494898135060) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 9150666008041444212760) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 9371954898024021098554) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15973761226) (lf 972862187813158920) (lf 15973761226) (lf 15973761226)) (node (lf 3539301) (lf 720660605190799386) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1089541) (lf 123154362794012) (lf 111056983244836) (lf 1089541)) (node (lf 1351106279510458404) (lf 1080989262411497500) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1513271053890756686) (lf 9150593986731289870426) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 25233924214) (lf 7231799293808627335180) (lf 25233924214) (lf 25233924214))) (node (node (lf 114359947894924) (lf 12885426183) (lf 909831584642318398) (lf 114359947894924)) (node (lf 16711606425) (lf 8043618184630142189620) (lf 16711606425) (lf 16711606425)) (node (lf 136904298930329) (lf 134700509560858) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244303) (lf 7231844334202947633172) (lf 3244303) (lf 3244303))) (node (node (lf 18143619751945) (lf 981868287690506264) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 134704670687320) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 720658406972850198) (lf 3277119) (lf 3277119))) (node (node (lf 35736342749213) (lf 819754091852234780) (lf 35736342749213) (lf 35736342749213)) (node (lf 40136939708425) (lf 131954281152576) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 108856349065224) (lf 16175194287) (lf 16175194287)) (node (lf 3391859) (lf 7969849208440028119066) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73735) (lf 1035922481624170540) (lf 936857579513495590) (lf 73735)) (node (lf 167133284139057) (lf 8043600165833586163756) (lf 167133284139057) (lf 167133284139057)) (node (lf 5839151123) (lf 134701583253512) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640382) (lf 720652912501719052) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161207443) (lf 1080973869248479239) (lf 972886377472131142) (lf 14161207443)) (node (lf 105016045559963) (lf 119858847760436) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410617757850) (lf 134702925594660) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244315) (lf 81367081992212) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 8855464076158700388406) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 675621309442588680) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342663) (lf 891795194289373206) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454609) (lf 12214255644) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564270279) (lf 117661166649416) (lf 14564270279) (lf 14564270279)) (node (lf 202317723467824) (lf 104457765781512) (lf 202317723467824) (lf 202317723467824)) (node (lf 3441023) (lf 972865486348124192) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1269899) (lf 12214919222) (lf 7674737340853250474026) (lf 1269899)) (node (lf 6863008549520194945170) (lf 8412616112101741101100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 134699570036748) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248952513) (lf 7305793435686459179020) (lf 17248952513) (lf 17248952513))) (node (node (lf 98966046916740) (lf 15435874315) (lf 98966046916740) (lf 98966046916740)) (node (lf 864795044787683500) (lf 8855446060660679245876) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 105784551419033653416149022) (lf 134706147213350) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 7305766418486741418004) (lf 3309863) (lf 3309863))) (node (node (lf 981886983751221386) (lf 117657945423896) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15369543875) (lf 109963645616186) (lf 15369543875) (lf 15369543875)) (node (lf 16712081639) (lf 82465788182536) (lf 16712081639) (lf 16712081639)) (node (lf 3359063) (lf 7674728322658879438870) (lf 3359063) (lf 3359063))) (node (node (lf 124256760709283) (lf 900825483422728220) (lf 124256760709283) (lf 124256760709283)) (node (lf 14027415749) (lf 123159664394326) (lf 14027415749) (lf 14027415749)) (node (lf 2023651) (lf 972885277557686280) (lf 2023651) (lf 2023651)) (node (lf 810731504870522904) (lf 7674728328156437577760) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 1204357) (lf 100059182235655) (lf 118753161773092) (lf 1204357)) (node (lf 11745468587) (lf 17046683676) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 139653278580836) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 666609713886167052) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 12483354682) (lf 118753564753968) (lf 1302667)) (node (lf 11437512784544503480342) (lf 6863008549512073887796) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769417) (lf 134700241027094) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 675621314274443284) (lf 3178761) (lf 3178761))) (node (node (lf 6715326495144419672198) (lf 1080989262411497483) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911309471) (lf 9371810780636921724982) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589619408) (lf 1103512763743715396) (lf 140752589619408) (lf 140752589619408)) (node (lf 3359031) (lf 972858889681436692) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 819749693805658140) (lf 6375596059) (lf 6375596059)) (node (lf 118211393167559) (lf 9372062984415078187066) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 87964151709704) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 7674566195271317061658) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630585349) (lf 131948911755275) (lf 104457765781542) (lf 4630585349)) (node (lf 103915460059277) (lf 1144046255204073500) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948559) (lf 9372026978707803340900) (lf 16174948559) (lf 16174948559)) (node (lf 16712130777) (lf 7969669056758351577100) (lf 16712130777) (lf 16712130777))) (node (node (lf 5570207763) (lf 963875882433953856) (lf 7453376426261984362564) (lf 5570207763)) (node (lf 1581209) (lf 9371783757939645825076) (lf 1581209) (lf 1581209)) (node (lf 1117012018962432152) (lf 134700509937690) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3195157) (lf 7969714097152671875092) (lf 3195157) (lf 3195157))) (node (node (lf 10330573015638421454868) (lf 1080947480969052184) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1441187619047604256) (lf 8265105215404137693238) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859779) (lf 675616911396012040) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 7453205264187376533526) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293661) (lf 12080021532) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 8855401031261475225664) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718439) (lf 3221536776) (lf 17114718439) (lf 17114718439)) (node (lf 3408249) (lf 7674737332057157451802) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1237127) (lf 900818890580885556) (lf 972888576092618790) (lf 1237127)) (node (lf 3557187619) (lf 9371765739143089799212) (lf 3557187619) (lf 3557187619)) (node (lf 14430134419) (lf 134703462531080) (lf 14430134419) (lf 14430134419)) (node (lf 140754603131118) (lf 882782497342275596) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1220629) (lf 1144024264971190279) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 131953475846196) (lf 102816351084699) (lf 102816351084699)) (node (lf 191321466421276) (lf 134704133701668) (lf 191321466421276) (lf 191321466421276)) (node (lf 3178785) (lf 936830091722539028) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 8264961083723387158552) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 9371981917422762115126) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 81366410756104) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 82469680627734) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880453079184) (lf 1035927976698888220) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14564335817) (lf 126457259802696) (lf 14564335817) (lf 14564335817)) (node (lf 17248952529) (lf 114354578391048) (lf 17248952529) (lf 17248952529)) (node (lf 83571943604235) (lf 909815090625429536) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 9887652997285959254020) (lf 981884783385329718) (lf 909820589526040618) (lf 9887652997285959254020)) (node (lf 169328347856916) (lf 123156845821996) (lf 169328347856916) (lf 169328347856916)) (node (lf 135804250415255) (lf 1103496267310956556) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 7969885229540465754124) (lf 3187075) (lf 3187075))) (node (node (lf 47830433718291) (lf 16644104312) (lf 47830433718291) (lf 47830433718291)) (node (lf 69823350956091) (lf 9371981916323250487348) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 134703328297008) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 7305793440084505690132) (lf 3244331) (lf 3244331))) (node (node (lf 2214830107) (lf 126454038577176) (lf 2214830107) (lf 2214830107)) (node (lf 1026930679425286276) (lf 119859250413626) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892553) (lf 882787994900283400) (lf 1892553) (lf 1892553)) (node (lf 3162463) (lf 7453376400973216923670) (lf 3162463) (lf 3162463))) (node (node (lf 55528894341157) (lf 1035933474257109020) (lf 55528894341157) (lf 55528894341157)) (node (lf 13960298692) (lf 136353804124246) (lf 13960298692) (lf 13960298692)) (node (lf 1859763) (lf 972886377069330440) (lf 1859763) (lf 1859763)) (node (lf 10201653272) (lf 7674737335355692335136) (lf 10201653272) (lf 10201653272)))))) (node (node (node (node (node (lf 548869) (lf 1035911486239457304) (lf 909815091967901728) (lf 548869)) (node (lf 56628540137507) (lf 981894675969933340) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465227) (lf 131956025983066) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 1071967769371164680) (lf 2007221) (lf 2007221))) (node (node (lf 11611021453) (lf 1026920777309929483) (lf 891820483057057840) (lf 11611021453)) (node (lf 12685058197) (lf 139649520484396) (lf 12685058197) (lf 12685058197)) (node (lf 1108004270019068054) (lf 1103469879568367636) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260675) (lf 7969930265536739541004) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 1035945571099918422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732417495893935570974) (lf 8264979114614571089974) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 53332690018337) (lf 134706147213360) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 7453376399873705295892) (lf 3457325) (lf 3457325))) (node (node (lf 2214830101) (lf 8486484142194890063896) (lf 2214830101) (lf 2214830101)) (node (lf 56630151028807) (lf 136351925076026) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974473) (lf 82469680496648) (lf 1974473) (lf 1974473)) (node (lf 3490145) (lf 7969903249436533407766) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 109960223064092) (lf 909834881834975268) (lf 1597575)) (node (lf 6862972516324592599178) (lf 1026940568519524380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 7674512144379207122956) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433759) (lf 1008908577555300363) (lf 7969876249829001691198) (lf 1433759)) (node (lf 1107989974220161174) (lf 8264961099116549947444) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691900407449987383320) (lf 1103492969447112726) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326217) (lf 7453178241490100633620) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 774702701744455704) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 9150485880549023481910) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 1103512763877933126) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7305604289999667413014) (lf 3391803) (lf 3391803))) (node (node (lf 10805829783) (lf 963864884028997660) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 8855337980866691924032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1648379043718676558) (lf 936836688792256520) (lf 1648379043718676558) (lf 1648379043718676558)) (node (lf 3375473) (lf 909811792090546202) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630683653) (lf 11543085063) (lf 909831583300042790) (lf 4630683653)) (node (lf 12617883788) (lf 98967589650476) (lf 12617883788) (lf 12617883788)) (node (lf 15101206673) (lf 134699569741832) (lf 15101206673) (lf 15101206673)) (node (lf 2105533) (lf 7674539165976971395084) (lf 2105533) (lf 2105533))) (node (node (lf 5570256915) (lf 13422878792) (lf 972885277960503364) (lf 5570256915)) (node (lf 1531963) (lf 8486367063997741006900) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 1103490771094913056) (lf 6107586587) (lf 6107586587)) (node (lf 3277079) (lf 882786895388770324) (lf 3277079) (lf 3277079))) (node (node (lf 119307817394327) (lf 7084324427007554584600) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953559201) (lf 8412697182392592056374) (lf 12953559201) (lf 12953559201)) (node (lf 195719848542244) (lf 76969035268104) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178821) (lf 882787994900398102) (lf 3178821) (lf 3178821))) (node (node (lf 10625756967207516225560) (lf 1035926877187244060) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12101460473106039095304) (lf 9371954901322555981888) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140203773452495) (lf 114354578309128) (lf 140203773452495) (lf 140203773452495)) (node (lf 3539321) (lf 87963480653856) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1188989884648439812) (lf 963869285364187188) (lf 1071975465952673830) (lf 1188989884648439812)) (node (lf 12148170915) (lf 7379562415175108132908) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 134706147213320) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249067249) (lf 7305676342096147333132) (lf 17249067249) (lf 17249067249))) (node (node (lf 29139004465157) (lf 14630469643) (lf 29139004465157) (lf 29139004465157)) (node (lf 855786745484361882) (lf 9371909858729212428340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701903) (lf 134702925594662) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 7674611227969055965204) (lf 3195173) (lf 3195173))) (node (node (lf 102815008776339) (lf 102264782405656) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235342531) (lf 105565599039546) (lf 15235342531) (lf 15235342531)) (node (lf 16040911047) (lf 909808493555515400) (lf 16040911047) (lf 16040911047)) (node (lf 3342667) (lf 972859988790083606) (lf 3342667) (lf 3342667))) (node (node (lf 2885984291) (lf 900822184887795740) (lf 2885984291) (lf 2885984291)) (node (lf 1486237360290619402) (lf 8486484168583169130568) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 811059) (lf 909831583300042760) (lf 811059) (lf 811059)) (node (lf 123154362793995) (lf 891800691847594016) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548875) (lf 94567060045852) (lf 108856349081636) (lf 548875)) (node (lf 10847144912192639614982) (lf 14362001436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 126458870415456) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 1071975465952673800) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 1080963975187660854) (lf 936857579513495600) (lf 647199)) (node (lf 34638307581975) (lf 8412724198492798189612) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 134700106907668) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 675621310516346900) (lf 3326211) (lf 3326211))) (node (node (lf 100615582834835) (lf 1144031961552699403) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115691405487) (lf 7379562420672666271798) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510223393) (lf 1103500668712976446) (lf 6510223393) (lf 6510223393)) (node (lf 3260721) (lf 8781541973183208931348) (lf 3260721) (lf 3260721))) (node (node (lf 1302559) (lf 9371954879332323426328) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 9150566947541339553850) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040878251) (lf 891797393312530440) (lf 16040878251) (lf 16040878251)) (node (lf 3391845) (lf 936831192174034966) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597587) (lf 229387) (lf 972886377069330468) (lf 1597587)) (node (lf 24741897609229) (lf 1035951066443415580) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 9150666042126304673878) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372063017957162926262) (lf 5903633720499123699724) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10805715085) (lf 900825483422728199) (lf 891817186132803646) (lf 10805715085)) (node (lf 16711688375) (lf 7379535397975390371892) (lf 16711688375) (lf 16711688375)) (node (lf 119311441666201) (lf 1103469879971020826) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293453) (lf 720657306655916052) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768329) (lf 864774695634042904) (lf 18143619768329) (lf 18143619768329)) (node (lf 9371810785588751483038) (lf 123157516910646) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913024067) (lf 1103512764146368586) (lf 6913024067) (lf 6913024067)) (node (lf 3162431) (lf 693636812295585814) (lf 3162431) (lf 3162431))) (node (node (lf 12819095703) (lf 1080958476085461020) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 3221520392) (lf 16175194343) (lf 16175194343)) (node (lf 3482023) (lf 909811792090628122) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 963864887586111532) (lf 972885277557686310) (lf 13221666949)) (node (lf 62126769446957) (lf 6863008545114027376684) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 134700912082952) (lf 1728595) (lf 1728595)) (node (lf 69826975096895) (lf 7453205258689818394636) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161191059) (lf 1008916274136809479) (lf 909835982688829510) (lf 14161191059)) (node (lf 1414164371814563866) (lf 8486403092794760036404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14698561738) (lf 134700912590880) (lf 14698561738) (lf 14698561738)) (node (lf 3490073) (lf 972858889278357524) (lf 3490073) (lf 3490073))) (node (node (lf 14563877013) (lf 8855211858086892765208) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 8486511180285328752694) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 936825693675814920) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 972859988789985302) (lf 3227975) (lf 3227975))) (node (node (lf 106113677861009) (lf 837769590141796380) (lf 106113677861009) (lf 106113677861009)) (node (lf 13490512069) (lf 9150666030031676768320) (lf 13490512069) (lf 13490512069)) (node (lf 62129856716849) (lf 882798990016725000) (lf 62129856716849) (lf 62129856716849)) (node (lf 3359103) (lf 891800691847495712) (lf 3359103) (lf 3359103)))) (node (node (node (lf 352267) (lf 900819985864507399) (lf 7969849217236121141290) (lf 352267)) (node (lf 12282388627) (lf 9371810775139363586092) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 1103469879031496716) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018081) (lf 7305766414088694906892) (lf 17249018081) (lf 17249018081))) (node (node (lf 83572884127876) (lf 15301927012) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953559221) (lf 9150566944242804670516) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451407) (lf 134704133701670) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 909808493555744788) (lf 3211559) (lf 3211559))) (node (node (lf 837756402512576650) (lf 8855301930079440338968) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530236715013) (lf 8855301948771138011194) (lf 55530236715013) (lf 55530236715013)) (node (lf 1108016365720846534) (lf 1071938082556772360) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342673) (lf 855766398881218582) (lf 3342673) (lf 3342673))) (node (node (lf 6644097059) (lf 1080966172666970140) (lf 6644097059) (lf 6644097059)) (node (lf 1663171) (lf 9371981927318366765128) (lf 1663171) (lf 1663171)) (node (lf 2007267) (lf 891820483057057800) (lf 2007267) (lf 2007267)) (node (lf 139647037456395) (lf 7453340377673756033056) (lf 139647037456395) (lf 139647037456395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965106622492) (lf 909820588183601188) (lf 77978150488493595035746308)) (node (lf 1342104577746755594) (lf 15435874332) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 7449731143) (lf 126459138850916) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 666609713080860684) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302673) (lf 1144014369970962486) (lf 972888576092618800) (lf 1302673)) (node (lf 11437512784544503578662) (lf 8855473077860397006892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 1103496267847827476) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 7453160227091591118868) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 1117015861950873696) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200686117039) (lf 8486367065097252634678) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709622460577) (lf 1103496271069052996) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424565) (lf 8781559987581718446100) (lf 3424565) (lf 3424565))) (node (node (lf 6375612447) (lf 9372026936926361485336) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 9371981919621785370682) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15973761194) (lf 87963346403336) (lf 15973761194) (lf 15973761194)) (node (lf 3359079) (lf 720660605325017114) (lf 3359079) (lf 3359079)))) (node (node (node (lf 872488965) (lf 125353386082332) (lf 972891874627551268) (lf 872488965)) (node (lf 1351106279510458380) (lf 1144039658134208540) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396716473473078771784) (lf 9150612001129799385178) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 206716307161176) (lf 7305586270103599759372) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 12886007872) (lf 7969930293024530235454) (lf 1204243)) (node (lf 1581237) (lf 8264979113515059462196) (lf 1581237) (lf 1581237)) (node (lf 1117015867454570696) (lf 1103489671180615706) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3260687) (lf 7305631310497920057364) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233365) (lf 1008889885857382424) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356162593) (lf 136351656640566) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892579) (lf 1103512765085892696) (lf 1892579) (lf 1892579)) (node (lf 3309887) (lf 7010483406417541988374) (lf 3309887) (lf 3309887))) (node (node (lf 35736342749209) (lf 837768490630152220) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852103) (lf 136352327729216) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203907735783) (lf 111055640756232) (lf 140203907735783) (lf 140203907735783)) (node (lf 3473779) (lf 855768597904474138) (lf 3473779) (lf 3473779)))) (node (node (node (lf 188423) (lf 1116987274648551468) (lf 972886377069330470) (lf 188423)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 12470404365078690807826) (lf 16442064904) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1720444884563509310) (lf 76968364376076) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013756563) (lf 1080973870792310856) (lf 8781623065464292442182) (lf 12013756563)) (node (lf 103916399648939) (lf 123157382692916) (lf 103916399648939) (lf 103916399648939)) (node (lf 794715) (lf 134703328296996) (lf 794715) (lf 794715)) (node (lf 3277083) (lf 882786895388786708) (lf 3277083) (lf 3277083))) (node (node (lf 32437673631771) (lf 6863008534118911098904) (lf 32437673631771) (lf 32437673631771)) (node (lf 5570617411) (lf 9371972910223507357750) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 693635708220506120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424585) (lf 909809593067290646) (lf 3424585) (lf 3424585))) (node (node (lf 864779649745617040) (lf 963870381587218460) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 119311039013061) (lf 119860189937736) (lf 119311039013061) (lf 119311039013061)) (node (lf 17248952559) (lf 107756703318024) (lf 17248952559) (lf 17248952559)) (node (lf 3473791) (lf 87964151758880) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1400971) (lf 12214255627) (lf 7969885246033140170794) (lf 1400971)) (node (lf 1482805) (lf 9371846803936382615596) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1103489670241091596) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248821441) (lf 7969876222341210996748) (lf 17248821441) (lf 17248821441))) (node (node (lf 98966248267908) (lf 16107044871) (lf 98966248267908) (lf 98966248267908)) (node (lf 1564735) (lf 9150593965840568942644) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664186910) (lf 1103490771766001706) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3326247) (lf 7453340371076686266388) (lf 3326247) (lf 3326247))) (node (node (lf 8043618172539877081226) (lf 119856968712216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369576645) (lf 8486403096093294919738) (lf 15369576645) (lf 15369576645)) (node (lf 1974503) (lf 82465922400264) (lf 1974503) (lf 1974503)) (node (lf 3490135) (lf 7969876227838769135638) (lf 3490135) (lf 3490135))) (node (node (lf 29140078338083) (lf 12885426204) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027415693) (lf 125358687682646) (lf 14027415693) (lf 14027415693)) (node (lf 2023635) (lf 107758448312328) (lf 2023635) (lf 2023635)) (node (lf 819738704125280280) (lf 7969876233336327274528) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 1335429) (lf 100059182235659) (lf 891817184522125348) (lf 1335429)) (node (lf 11611234467) (lf 981902372551442460) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 131956831289446) (lf 16040730831) (lf 16040730831)) (node (lf 17114800375) (lf 7010429357724455305228) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 12482723851) (lf 1071975465952673840) (lf 1695883)) (node (lf 12282388631) (lf 7084369478396991160372) (lf 12282388631) (lf 12282388631)) (node (lf 53332287234073) (lf 134700241043478) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 8781325800401094754324) (lf 3211529) (lf 3211529))) (node (node (lf 7895918115861830975622) (lf 1117018060974129252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 140200551866551) (lf 109963377180726) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709555343520) (lf 1103492972668338246) (lf 123709555343520) (lf 123709555343520)) (node (lf 3424567) (lf 8781623037976501747732) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 837764092583575580) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 109964048269376) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574823) (lf 855771894291628040) (lf 69826572574823) (lf 69826572574823)) (node (lf 3260783) (lf 7969714100451206758426) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1409392645) (lf 136348502523932) (lf 108856349163558) (lf 1409392645)) (node (lf 12617883818) (lf 1144050653250650140) (lf 12617883818) (lf 12617883818)) (node (lf 123709085573321) (lf 9372063007504822370404) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105593) (lf 675616916227932172) (lf 2105593) (lf 2105593))) (node (node (lf 1812127763) (lf 1008911878707740736) (lf 7674737355146901635140) (lf 1812127763)) (node (lf 2040001) (lf 7379562419573154644020) (lf 2040001) (lf 2040001)) (node (lf 9150593986187843141784) (lf 134700912115744) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3227925) (lf 720657310548230164) (lf 3227925) (lf 3227925))) (node (node (lf 88520954929301) (lf 1116976278524887064) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926222913568) (lf 8486466144289054965814) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859747) (lf 693631310173929480) (lf 1859747) (lf 1859747)) (node (lf 3440961) (lf 7674566193072293806102) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 963869282075574300) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 8265123235300205346880) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 104457765699592) (lf 16040911055) (lf 16040911055)) (node (lf 3424633) (lf 7969885237237047148570) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1630343) (lf 12080021511) (lf 111056983244838) (lf 1630343)) (node (lf 3557187603) (lf 7084387488397454164012) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 134703730999304) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708850118846) (lf 891789696731234316) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 15944596496403) (lf 1144024265575612488) (lf 15944596496403) (lf 15944596496403)) (node (lf 855787295844221098) (lf 136351522422836) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034775) (lf 134704670638116) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 972858889278373908) (lf 3211553) (lf 3211553))) (node (node (lf 50031738707987) (lf 8855256894083166552088) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 9150666024534118629430) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 765693303332175880) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 7453250300183650320406) (lf 3195211) (lf 3195211))) (node (node (lf 8265006124671624741008) (lf 1080963973643681820) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 972891882211819716) (lf 131954818023496) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140753663541456) (lf 118753161773064) (lf 140753663541456) (lf 140753663541456)) (node (lf 100064618266635) (lf 936836688792305696) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1206980094170578948) (lf 981884783653765174) (lf 8781559999676346351658) (lf 1206980094170578948)) (node (lf 1387137825643986964) (lf 125355869110316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 1103500665357533196) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 891789698342109196) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 16643981323) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356211743) (lf 9372026952319524274228) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338137) (lf 134703462531120) (lf 6510338137) (lf 6510338137)) (node (lf 3260715) (lf 7453367392674450538516) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 131951596797976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 1974501) (lf 891795194289242120) (lf 1974501) (lf 1974501)) (node (lf 3244383) (lf 7674737329858134196246) (lf 3244383) (lf 3244383))) (node (node (lf 55528894275589) (lf 1080969471201902620) (lf 55528894275589) (lf 55528894275589)) (node (lf 13960298636) (lf 139652339056726) (lf 13960298636) (lf 13960298636)) (node (lf 1728691) (lf 108857959956488) (lf 1728691) (lf 1728691)) (node (lf 10200743947) (lf 7969885240535582031904) (lf 10200743947) (lf 10200743947)))))))
set_option maxRecDepth 524288 in
private def p33151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf458282e70bfa166a3b3c7390ecd1b463e486d0a2c3107c1ff46f5802e458437a5261817204a4083525f8a42113292ec1a70159496e1ad837ca38b471410c51498122173c8a4525980b2082a92bc40b0121495635b8090a4a712cc292525194660202927c9cf06022792910c09124421ac2926c12b00c5492e3a5869ca4931ec43a28743067d1d363b1874ca48f05140eb524583ae1482921c22904a148ee039807907fd45e68bc80908ebf1f2c3af517b80aa024435887c90d3a019c00291508e9f02448bd81088d6b024435886b50f921ee434e874f24760e42920c769086148fe1df8430a46f066c0369236a47b173c219523b800e019a91cc28f22b948de05f828f237148d610c801102c148ce1169231806e0202917c4fd09f148b68dd86fca45701541dc8392a45300dc8ba46bb8d760242913c0910d621f2434e8066a44b01540978108a447058426c8164a1f3142487c52218f921da4219521f88de46e290ec6b1012145268a48254a4370ee42185151a2a2082a902d2050121486628b91008f6b1f343da85eaa3cb479437a5217829e03b2906c055241948561648306a42746ec3865211825e483e02a8068a41b00ec031520b825e4572904c05522d9481e19b8254a313142421b515d80aa46243c186f504120044002915ca313015435286c9231145e68bc820ca40b1adc39ac7a10e69480e8be86d487c7005c04883e30cfd48063c18700a3ff03248e447558e721d528fec7370f061b62519ca33012147ee3598090a1f3024421b90f90d6147e68f1833ea3ef46f40e051f5a3761ab28f9c0bf020d084e0378212a3e30bf419c51ef8fa61c9e3e68726a3db1e8437f51eb842a47a603e91e78e0247963c186aea3c71efc39f468d8d1a1dba8b0c7830d1544ce8b081c48e4b44cc39247bf8f821efa3ecc6b901211dde3bb87890fb14786094827ca3bf096c13e51dda3ba1be28d0c1ed2342453a8eec7c90e12094289bc339226e1c928edc4450bbd476630a84e50cad475e12d827aa3ab182c31a51d384c20c1416651d1815e45ca3e7c7d10f9e45128e7c25b059a473639287d10f7618d28e5c41f01591eb604b809d0f59472602e81af054204728dbc25b236d471e10a91c581220f8c37d51c38f921be28e0c12f00c546fe3dc86f0a37b1b848ddc7b90d41469e02c91a6a373015c048917b021946de13d91b5a2560b328d9c7d10e4946c6059851703bd46be0358231010146b613d91aba27a18d28d4c6fb2306094a8d3c03900c544fe89f86348d571f2c355514ba296094a8d2d0ed0f1945562f591550f19468e037805903da46448d0c215233f1bbc8cec7cb0df545e68bc86f0a33701648c8519980e602c40455175832205ec048807f14671ac43e486a88ddb26b44e381fd14651a463aa868d81221a4435d467d8dda1bd433e868d0d3a1d4c8ba51978d6a02428bad17500cd46563dc874ea3271bd43c18752a32307b4105518f824e46361a281d6a3170d542378398a313018c0018106a30f01f412891858d56460e3e5870aa30301e420d80aca2ff45ec0485177a2ee02428bec7b90d8945ee36291798f721ad28bbc6b72212041a388c68d0e2145d60038392a2e701cc3d646c18f921b02342c0570d0945c602b916f807604bc8b6c06321df0244877869ca2d71e8436b5159a2b21bb28b4c199020d459e3e486ec8ec71f2c369474b8f921d2a344c1630d03024436983e38f961aca004c1630da61b5c34086890d661d8c048800907c5459636b87a10ec5458e36e81c2a2c3024487786dc8d0b02fc04886b10d661ad433e86810d0a1b7436986c50386058c26f8108a2bf032408e46c78d8e1e84379515d820e018c8adc6c122b31f2434e51578f961af28aac7d10f65454e34686f4a2a31bd4048868d0d7105ce03a8172a29f07b4104514d84a2452e04891498e1243be3e486b08f5b012c04546958d2a1eb2391c60b0d3619520bbc07502ed0cb630590ee86570cb4053832a8d331a64391512ba2561c928a3d1350d371a6c3e751458c16195a892d1250e49450e12d91418c6e44fe13e913d8f7a1c563e687148d271efc349873f06711a6e34d87bb0c6d44ee30c838908e144e63058636a26f1a6c39d51358c2e195a899c69b0e760cea898c33b053244be39d871d8fa21c7238bc71706761a4c39f512d8f9e44ae3e88712a253096413e512782060a62367c61f0cbd1a5e34b86cea24b1f443dd51238d261c7c14c47758fa21dd2890c7c10e2d447e1248226a23b0dc400b87470f9219ea88dc3f107f9446632985d10f9e1f443d351178c2e0c0414b51159cee08c48455113819203b2888c2ed05c91cbe3e4872ea21f19ac886c2f10c95442e02f83a70c520e92884c7a10d8d441e02f8421220b0e9c2b185690c011216314848500be10841d3510380be10841d251018c8605442604463819e118a87fc5f50bf6121a0a6c14d09811df63e4877ca1fb02540f0c0a103b9076e0f0809703b543ee218874b21f31f243b4448b891617dc24250f78a36192a87ac41d00be0f2c1ad83a6a1e718d42a390f18f7a1e3e3e6878e889717c4325443f887e112c05650ef8c6a19543dd90ed8fa21f3a875c60f093618da874c0d902e1439e608849317f543963088636a1c718dc2f1827aa1c3093c2ea50df84c20be41654235849e08d286ec3890789) (ReplayFast.packedGroup 6 0xed4931d07907f641c2921d1a7246b1a7c35ec7cb0d7a03a28f4c2390e0f1c6437cc7af0e0d1b4e034923523d21b4c1488d911f361be40a08ea6852307b4037805d0592498c10c86fd0df61ee43e586f10d661b7c385873102820b240cd8059024e01bc75c8337038e481c048926523220c2421682910b42139c88c46d39b8a3e9c7ee819b05920cdc36981411db547a602e924323d236447cd86f91d4e0324934c11d0192488e02580ed0f5a0a1c11f46f983da01bc09a91a70d3a1f2437c9222a3d30174931926923d149ae01e83c100cd49a6064804b01dd498e03781ed0592086437d87cb0d661bf43dc86f10d421a0c0cd8059017629540bc8da5007202448c8801700ce10142a7834d07060ebc1d38ffaa3d301bc0f682c904321bec3e587310e161acc37e87b90de2066c02c805d1d720cdc0489191240e0c24202854f0b9a16843268f170b96026405391e90239490e037805d1b8a3e9c7ee819b05920cdc3698edb0192048482f9243249b1f2c37d86d6a487015435986df0e620244184841509ce414c0e3847b02764172369c13502f21b4c0e0523580d247ce0a281a700ba047400e91f2a447085490ac22b1f4548160f6805900de1bf437d87b90f961a0c35086f10d66005c033919101220e0c1d7854f080a0e9c7dd51fd815e01cc04581d705e208fa8f9c0af00e6022c0ec81d70cee0bc432585ef0b3547a600e82c900de01cc10c86fb0f96022c3859242a38301b405b80c902c205fc77751a185e608fa8cfc2150df61f2c3859020a30708b40bd910ca2e702dc0648a5522e605ec0bc8e24a2e7393c0bf8eb8a21b01bc16482190e021e0c3578a55000601f2810c33704a13e2e11682150df61f2c3858251066a075a52ac06f03360b2452a81608da701bc37186df0f421f2c37f86d324693e268c186fa9ed747a410b44e18cee4432105c19b00b20a3c8f9406989c2082c82390831f6641b46f380691ed52d2626b81c280d306640f6806d00b22d247f7812f0d8a468c10a854f0dfa1bec3dc87cb0d421acc385806300d20244129803d070e468267cd2570816142435887c90dba1da40e3824f08692d260cc81ed00da01640578b49024e04cc09590b31dee45cc11490b5042a1bec3e586b30e16495c12890b1066a145c0ed4b4983da01b436282150dfa1ee4350920d20411b16115902084171384105903b1b8a3e9c7ab806f0592066c05f86c524451b5e037821903ce4042362c055059201bc36a86d70f721e8435086ff0432085c00282290d8a47047ee46c580aa47449268eda861702fc0cd8055059201bc185816520be198e33191b9021a13bc36492670619198e27584e9240a0c32185c05500de1b5436b87b90f421b1437f91f3042e04bc09582291fba474476d420b89c20164185828f1e523d8c6c08f5f00da066c16481ed04321bf437d87010f721f2c3c186a10dd21bc435987310db2082c2a786631f120244202925709de105420c8f8506123df47c580b121ea0cdc7b98f3d007a019c1d783c11f0e225e2ec86b98a2e1132331c06d02ca02dc00180bb00c63a5c093804b01da09dc7a5822b04010c2e02c830b1b223eac794806f03da067c905914f22ba3e6c378812b0f723a9c37e91d104520852185c05900da1ae40cd8f5f1ba233e49058fe522ba049c099812b20f63b9402586630616076c28c864b050e03da331d19f03b6498c33486610bea166a270d1fd09c2198c820903b1b8a3e9c730806f059208b410b87010f061abc9184663851e49ac79444e1969247f4331806d03361384820903b1b8a3d5c73082c900aa02fc11682170dfa1bec3dc87cb0d8a1cc4086830d09d6417a270c19b00da01642708ddb20d63d8c73682c903da02fc01b82190dfa1bec3dc87cb0d061b1437886b3002e043410780910e6f0d341c584650a9e1014399d08d075b017c1d644e180b201b427086b9859207b410c86fd0f721bc48a744e19ebe3744734830b03364574099907b024e482c7f2803700b201b483e84e103b6146428b866120f2187c92b82c50d6209dc3e490170dca0794118820089c348540cd915d026641ec9058fe500b201b427088970a2e41e492b840b0d6248dc8bc87c908ca11bc2a7869d20e6019c1d783bf07520d6c838430b866a41f405f8059033601b490a830b0e661cdc3dc87830d8a1ae408684e90121485627784eb246d138690a923709de13845a9521589d6137c5a951fda08e420c7d9906d1bce39c403681ed006e08b49348214a34310ac85190a921ea42c2331d26f0cc62d267d38faf1c8a3eac02c806b045a4682331d26f00da066c936819b00da198c8358f63059207b405f816514ab47b410c46638336198c19a8b4924ca2954905915d1fca04cc095919f868e0b8c1a4907d09a62c1415b82bf154a2d2c8ef871b0e8a1f1c8cf8b4d0cc2182431b519f8c9e18da5a4c19b00da37446c082c9242a02fc8fe816494ab01640368f5f1c720b248a7822d233e085a331d26309a62c4c3318b49049e29542cd82430bea191c33046638b62199c331526fa4de3e9c1478f28a4df01b40cd926b24db410481d8f571cc20b2405f822d02ca085c8f6d1ed0dad49ae036828f1ec636047af8e39059207b401b822d043249a638087830d5e0202933c7830e6d499602c819b242a453c37887b90e65498e2698b13169a)) (q (ReplayFast.packedGroup 6 0x440e23d906d87aa0eaa39ac46507550e0610b806905160e0439a5047825e3bda1c0c21700d21b147d5906d1ba201b40cd83811fca0cdc7d98ee50516012c836805920fa411c874d1910411411e8a991670fb21c24205902120f208a48cc4381a08e051482381a720da066c036828b216a3b9405d9191070142c628b907d081641e2851d0f708990e060d390b51dca00e402c82090dde454c35287d9080a42c409c80670cfe41ec1d7834d0702428c83950b5809647f2858c063006a47f2823d06d033601b41458f5f017e4574093812b1dca012c8fe907d0152488c017826f054e18ac31683ad20e6105490f46c5842e01a414581ed208e3dac377919d0d8a0852851c47b0749411e14581ed1ed61bbc8ce8219042a0b2490a4735a1063ebc83582c903da1cc610c86fd0daf46fc104430ba3260e4a10bcfa7208e40ec82082c906163984116821724021abc3cc8dc486173e9c823819b20760b248208069051637141858fdd066e0c1c926873086173e9c1858f57028a3e9c1858f57034e066c16480af03ae1b5c19a86ff0e6a0c1a331c1a30cc51a160ce8684801301c400447d180d6461a3e6c06b24a11f2e02c91508f9301648bc47c18c22473a3dcc05f220919f602d867c8f6f064c8b84485890a121a3d9c363220d1ebe20591888f4b10448c547a3832649823d0c19324491e760c9920a8f371024915479980d648c2033c05500cd018e02a806280cb0154032416180da0582104c059041102060358080842b01bc10a416380da058a0b2c06d02c90e5602d83948727016c1c9407d80d601f21f2c07107c90e4602d83908733016c1cc439780b60e5a107c059041d083602c820c821b015c086410980ae0422085c0570215041e02b810687cf01c41f3407f80d601fa041c06b01050866037821887d301c41f4421780de085a3cbc7c10f311d5e3e087568e3f1f0438f47918f821e42381c7cd0e051b6e3e686da88af1ee422b46838f721a0a374c7b90dd11afe3dc86be8f131f2490e467b8f9219ea3aec7c90f391d163e4875c8e871d143a1472d8e8a1cb238dc7450e351e1e3c487868eb71e243ad47938f5e1e6a3acc7af0eb11e163d787928ee31f443b847398fa21e5a347c7390d1d1e0e39c87a48f031ce43c2476f8e721dba3bdc7830f451bae3c186ea8ef31e843c047738f421de2371c7a10dc519fe3e5867e8e931f2c3a446e78f961b9a2f5c7b70bd51dc63d985ea89bb1dec26e44578ee2115a347c77308ad005e34780168d171a2c00b46878d0e005a341c683002d19fe33f80168cf719ec00b4fef80aa457a7d9c055032204d401c817922bd3dae02c914e9def02fc02b91688da706443694e7180ee447a144c6070511089e03b8226874f017c1d3411d80ba0472091c05d0245049602e8124811701cc045412180ba048208fc05d023d1536302854c8df701d4874417180ea05c20b7c07502dd05d603a81748753017c1d443ab80be0eaa1d2c05f07491ade0a091fe8d670d8c88142918cd2192a048c24d239501a60348291208e420c35b8fef1f660644836806d1bce1c0477b814101211a868ee82148123032402e8121216a1b140f68059042a468c37e86fb0a9e1ee43e586a10d66024492b8415216242a487a847b214649ac8594701817604d40bc86d98072490a35bd06d03da3ecc0369083027e3bdc9378e71045a00fc0bf91ea852301a435b82911f5e41048358e6d00da066c16481ed04321c043c186d923820e2c7f4817b221a08bc80d4a558276070a1c5c05d034e2952148c38b05223e9c7228fab1f3601ac11681ed233d0a460368f6b052237447348fe5006e0cdc0bd918722e708c480b515fa3ee018a148c059033601b402e82c903da0a448b9821902421bf437d87010f721f2c3c186a10d661abc8af809100da48149198e4f1d0a04ec20a8e8324c711ec73c520580b248340319183806e39628afcda5230635327b5c06d207637147ee8e61059205ec01b822d1ed50e2e1c58fab1cd2051481d8dd1027e3b940d3805d0246457c8c8c1e5202d457e02c819b00da00e405d915f027241ec23d907320fa1ac620a809122a21ac435987c90f961a7433f80670706005a8afc17f0de300e405d9242871704fc0d3805d00de0e2c7538fa71b22391401c805903da08b410a86fd0df61c043dc87cb0f061a84378870b0d5e469c8a7825100fa049c06f82ff023a00bc902438b827e069c02e819b0592457c1c58a55828a04721c5c06f059207b410c86fb0f961acc37e87b90de21a843418059033600bc05b8a5523e602448c884050a9e498c0bf8039002e019c1c583af074e39e2931c54f080a389401b801700ce0e2c1d783a71e0d47ce6b3817f1a99457e0378e611db608b405d817f042e47b40b0413f834e017409f915e8d6f01a435b8faf208241ac036819b059207b410c87010f061b648f98fe90da63bbc0a086d31dde032402e92688da701b405d817902c11ade03486d31f5640ec6e8806d033601649378fe5066e49c477281410d6d41c629e80328d6f032402e81210d6e04ec83d926d0076405a35bd07d066e1adc0e385090a0e41e483d83fb24da00f483846b78dc21b8c3dc87a10d421adc0319257007a498a938c13502f247dc8d3526f828a069c02e811d003a47f2936c47b20e641f420a80910d621f2434e80670772) (ReplayFast.packedGroup 6 0x11ec3c486bb1e0e1a743aa83b900ce001c1c846f1a2f21bc40bc8eca9d0301a40c191f31f35393e5a48fa69bf3102c84c46b1881641f2350c24d0b950e3e0c18b49071e02c470081910d610e3e0348b4903060e3c0c886a1024e053c70186b71b0202fc025911f03da085437e917d22d11a860348b4903060e3c35b8d81009606440f6805900de1a840988e031d0a1ac470086b71b0202fc6db840503da0164037822b234608542a786fd1c0a10546fc90f507a237c41d38049069a1a0a358c1ed00b201bc74087d92402393a350c0691692060c1c7805903da06443588f3d1d023804202804b036601bc04582290d42462c11f83350b9a191c14382c50b12190c92f4f3d809601bc742c7d9240247da1c7c19103da3cf4093838f0162359c70081790176482c742505f8212480c0b14fdd9e22102c78a4f3d832207b402c806f071e026404b80b11ace38040bc80bb240a0b1c7428129026e360470182a102460ca423d83351bf2381420a850922653a1604b80990322016403786b106520cd40e086dd0f123a062058e048d630a2c150905f1b010e3e0f6838f0d62393e8c382148fa3473c19446b180e6064402c806f233a48048fd8d670252360402e81af0fa2381420c8e06871f359c0bc80bb1fba36da0e7c35b0759060e5a481ed03060e3c0e78e851c9d073e1c78183169201a40d486b1013202cc7408127039e409c34e814b1e793a0674091709d0b08b410a92010d5e1e62740d18f03520d1435b90270d52460c0d481ed00b201bc7408e3903324854163832905163dac8a98e850fb148560378219233a47ec742c40b1d09463e0d48345204e1a748c78e251d0200e4095813900ce38e474183b90542498c091518f8d52460e1168798a2e345e40d48345204e1a748c18062a04f07b48b391c3200f082410c828b1fa30b1c1944f3da34e018c01b8e248d630e3c0c18b4900d21ac40a58f3c9f1708b401b91709e7b06a40f68f3d1f1606a40f6805900de0d1435b81df1c7213f40cc81331d06145c7408e8508161f6492a915324021de410482190516040c16384f90c9a0caa7c5c1ed03523cf472cd1791cb11ac61c7818316921ac409381ed00b201bc0a281511f1608b47128e391d0602ec01c91a703321a743c486c122ce19ec202810923360d34232846b0a9e0eb473c4f8b83da468c10a854f0dfa46ec8134f3d80de3e2a358d1f300d10e3e0c18b4903da01bc034838f242a1ac475c90070162400c35b8f3d03323f440f6805900de08548ce918f23f5401e1c7806900de2d240f68183242a1ac475c81270d6e3cf40999005009607b4803828b1ed61bbc8ce91f69fa308ac7e85007809607b4037808b04521a8411f833505e6190c16246b1824e016405d8039025604e479e9005054206bc091847b1ff6401c0ce86b0a42b0e3c0c191791fa1482e163920582c247b410c518f8816401a1c7c183169201a48c7838ea3ff46ec03351fd8ed248fa841c42506b60e9a1c7c38f210510ce1e18432a3ef447c10a5027a34e483c8fb8f1307860eec78890f51e0d0e3e8bc80af03da0164037814b028a0e3c7658f4b045202ec8d380390332022c34e867b0f12008402686c122ce1014813810923360d3c232854f075a40aa8fbd1a700c600f477f5179845645e28f9c1a9231947ae303860305891bc61c7822b0de23b2a8f3c7710e250e3e0f69179042a3b2c37e91bb234d060e1c78d4d045a060c6db438f9b4a0e3c034918f815e06a48c751dd86560ca431291cf849a19728e0c4fd03bd1f4612680ad080a1f640ce8e04871f2d243e8838f1b4946a60d7919f819204721c7c1ed00b201bc6a6822d234608542a786fd240245f48df86af04120a2c8cf813f1b02066405f81090fb211941c784051bf20eb41a6835b0d16010c6f8519f9a9a47cc6b3803f00f91f465a480690fa236940f6806f035202bc8e882290d420cd48c8c14b03ad1f463e88da4a31746a410a4fdd83da08ac7ee82148fa32d243e88068a3130d6c1e7837c8fa3359c3e89187845636da3e8c345017607b410a86fd22fa1f440a281511b02380c0cc9169821211a47024fdd8dfa1afc7ee505f9ed61b1c77b4fdd808a03a27abc2c7066a0ca25a4d05f1fba01a46e28b491cc208b40bd803700fa1ab48dd916900c63b6c09786b71ead10b60e3842d04a9416e002904da376018a808c19102f200e47f74b49a2d23b6c35b8f57169208ac8084b49825e01540c8806f02fa2d24002803d042a413437e919d23761c2c8fd920f04a610ac82d4b49832204bc05f80630d3a1a8c36886e31692058a8bcc1e7007645c610a922d00c545a60bc8135017600e48afd23500c5453e03e91e70429417e82f8e61229e40428a8d15b00c5453e11681838082079c10a92010d5e060a1b0c74306750d7e1b0835f0c01447e114808aa21b06743c450e980c6456c77b505b87f6416a219c5cf081a10ca82fcdc500d206a482f8edb216b052c85a505f817600e48418127028a05440318f5720ba1a740cc86c1021211a482f5083868a1f4605781a903ad1cc633483818c4a197210bc6e90df901a6034821707023ebc835908303da0b2414587308d8b010411887d0870301a410b86c51f560e0473490e91ba1441e87791a6a1d343a480b80370dde1aac1188183830601f2874c28b21d1441634f86ab00fd))) (q (q (ReplayFast.packedGroup 6 0x3d8e20e83a69ebf11a40844f4b8b721972794c1e5241a3bbe8ac82089dcb0f3c1d34ecb88f63a12753c05d035e02b2736c6251cd319a43304e598ede10da722c6c122c537462d8859899f307b40378059232e1f648df9201200d2d2602e925c8e6b00dc03147338c861302378c33104d60b92188c3110159085e0f38215042e080a358c5370b3516ce2d980ac812306bc02e8090885b070c03f86ab0dbd0d7e1af837c871f14cc2cd41838d7e1ab2041d1bd038501a6034838f010641047d7906b1cda01b42168fe90322376c399803703063bbc35b87351ec5060e3998182885b41ac7d7806d1cda0d146ed8037085a3bbc35b814b1ec6066405f8cf90266425c0d481ed00b2076c0eb85170132026c84a9099204e102c34e91970f96019c341854f075e0e0c1a683a7211910b61a281a903da01b402c80bb02fe060c09381390256425c7b182a10246119423d9099211a067420a920524aa0b1c3bc832b0652193404c91c109f1060e0bf80bb006e457a041c38f00d210b40c180831f5639140f6822d042a1bf48dd86b11d4e1adc7948d91006e04bc03146b1830a00fc358408381061bc47348737026a04bc77286b71ebd1cde01b817b220a018a380c25b05951bc60f68701006e1bc2380c7011c4a1adc71c812f1cb1020e6e881ed1a9a08b40bd821524021abc04146f182f61ac6116914e830710b41c781831f5639140f6822d042a480435787991b21060e2168059071e01a403681831cd23f940d48dd1006e1ac409387371ebe0a8435b81231dca05fc09c907b08f641f4839819d082a1e2435486f08e6f049c1a281a9026641ec8d883fe8d63374401b80630d3e1aac3588f5f0d6e3b940bf86f1a2e601f2358c03700c61a7c8ab869d0d820d140d4806d00b2066405f81090f121ac483c80b30de23b940a581df216241ec234907c8de305fc074442d9f4e2d2481d438f80d20e3c8208faf20d6376c2168fe90e661bc439b90949d0b10741d24e8184f61c5439e83388e6f1ccc0c8873700c61a7c8ab8cf91ec61adc77780bb02f203a267cc06d0e6b02fc39a4737807a3a0239ac1ed00b2018c34e86c122ce1e2433d81090e6e466a399c135025e3bbc35b8f628de306443998f630d6e3bbc01c819100da1bc2399c0bf00da1ccc01d901a8e6707b402c80630d3a1b048b387890cf604248cd840508120d342328732885b3ebc835842d0e6a3d8c777812b007201b40cc8cf9017e0d140d481ed00b23a14032869d0d82459c813867b0212466c055834d08ca0e34399c54f0e653a161a281a91d09393e6fc8e4e9d0b02bc0eb815107f6425c1e090889d030fec8444e4f815e428a6fcc5dd0c9533e684a86f180b2018c34e8df90f110e3e034838f20763eac6e8806d0de23b9435b8f5f033202fc39a8fe5202e04bc02c81e5241a00ec3db869d0d3e19fc20286c122ce0d34084925908ca0e342a783ad20e51cd60d490b48de33eac05d80390de23f940bc813524851bc6378907901623eac036805900e606a42168f5f033204ac8d3869d0f121cd483f841920f91cd6202824d015a017c839841520f91bc67d5806d00b21bc47f28191026a469c34e86b10f111bc67d5806d00b21ac42168f5f033204ac883442d868a02bc0d49246871f10b40588e4f00d233e41c78d9122663a9c02586b71e5204bc0c98734871f10b40588cf91c9e01a41c786f10d6e3a0409d812f1f0e0f743218e8504563d2a742c1ed042a468c8c586fd0a9e1734374858b0a823d2c01d82029d031adc025819101621cd688f81ed00b201bc10a91a30dfa46742a791bb22fa47ec031920f080a000c01e83af070e0fec7b990bd0e6a1e82378c191016207b403780730de2049c09a813b025e3c4c74b805d054206bc091847b1e2a3c1c20a87cb0aae024478b4cf99f463a02216ce85015e393c0348f9b085a36447e09171012e02640f682f7026a469c34e86a322ce470c81386e30412466c10c83350c36098416687290e3e0a64287818703260712216ce85015e3e6c04b80991c9e01640378069071e06447ee812722f233e40a790311d961a7435186a50f12409c3718711066a10b2765d20f078640ca67cc127206a06440f6805923063b2c093819100b201bc67c8f14a06b025c04c8fb3234e0cd4813869c9fbb06440f680591fba1adc8b48fdd0d6e45e48659031032201640378cf9206940c68bc90309fbb064404b805900de460c3788135027604bc7898e970542048c23d84651e0e10241dc86b49f37060c7cd4e859d0a049c72781ed00b201a47d191871b223f048998ea700961adc79481931fb9461e7428fa3024e393c034838f230e012c3785187824e461c35b911f219706440f6805900de08548d18ecb0dfa46742a78f85237645f48fd80bf241e1e842028387075e11941d590caa30f049c37851838e023c427d1c12703063e8c6c84e8580d23a047428d91226645c675386b71e5204bc7d15133826a3e8e8bc8fa29d0b3a047278069071e3a1400e804b23921bc409a812f1d2d3a160c881ed00b23a1435b913322d304bc7c28f4b00de08ac01d821523161bf48ce91bb23f610ac033513383da01648bc819120623f7688f8eca9e7b190c25e4ecb80de08548c586fd233a46ec8fd842b241d3a160c8805900de1bc409a813b025e3c447898e97054206bc0918fdd08ca) (ReplayFast.packedGroup 6 0x200a2bcc8eb093e231a2bac0a5012a15d42bc844c8583017c02e8e0d1b0e11ac6ff42af80ba361c16082af100621e40988ded068a36aa88cc6132231434e02e805f0916029404a844d21b63e3c86983bb08d6233288cc59f22314c8e011801901dd4c8610786c702194c7e050809503b14c766fc844ca63704ac0978ebe9bdb01746c3828f1bd94c661809135262f0ce498ac7430fb522c646887fb037e22c2989c12f026a3a62978d2f10ff94c4613582a6a5c3029404a92e0a61f1a8c3a883b90722001c0325099832a426233ec67d24b144c60cc819b22614c3613582ed05c14c2e0f29258a3ff10c48ff876ca61310941d34f4b8cce3d2a3b2c6270cbd169e1f285a70ef61d92983c4cd02c94c16037806d1ba60b6c6c95303833202fc086530180ae06843ec52ff815e022a97ec19f0219417e0cc80bf02f204a482f52fb837e2d068bc86389127224c5c28b410c2239b418f8b3496b34bec1944893968239b417b86690c1a183c30885e3177a03dc0aa82cd0e4e1cf44498b5925ef45cc19d4b5996821824432845901ee1cc481884231cda06b412692f7091a017c5ac52f796821cc42118e6d049a111c7534bbd980e136450c4b59888e02b25a0c60f17f5224e4498b4125862ef2449ce6d0e62093497b92c306322d64449888f0b8e4bee05692f983aa111c29152f78e6216f45e552f595b22854072897aa5e701740e98152a5e320b40728860a5df1ef43c78544a5db0ba432552eb8b6e188c32e52c38c4e0c5496152e988b2133c915848ca5cf06a493d52e587e21002912c30106751ac603c80770d611e463c887aa8f2b48943ca4f9b9f36019a971c2f70cbd4b862ec844c91d320c426c886511d14b7e8768654a5b301e403b838f00e600ac00d92d8a5bb167432a52db8f7a1c548ef52d988020ffc220837ca5af184487952d58a8e1e1438c52d38f7a18d2968c25901ca09f2967c30506594b363de871523ad4b2e03c8073088a0ffa432c07900ea134a400c8311002039443251278c3a449a2b0c5610c014b261798244848701cc03b8242a57b0a6495e8634a57301e403b8dd0813b4ae404e52bf8c224afa95ac1d30a41027604e8029024a4ad447452c79df605fc7395123a2461f52962c625258719ac33052c1a57a0a6295fc2990c6e4af634c87c685df181c17752bb889a0ffa95cc4d910614ad603c807525694ade308826105f244c2723c18502f2391a95ac45909a917962f085e508e14ace0f881f30c014ac603787d8a55f01640f2867a9dcb0d6c77252ad88260d542ab8398a55702fc3a752a980e210443c452a78346465a952c1e504014a8e28284f8a54306b416d816ea53f184c32a529d835202b294dc425075543c605f819900ae47ec8cb91b90cfe46fc1c6820ea1c70cec39e873f0e2a1efc87147cf8f9e1eea2a5c54b21e218d2946c05d25194a6693d80ad00ea0b9294bc5d3252b1a543e15293a2f2439283fd07f07214a4671481331c214a3e09581391ecd4a3602f848aa517109432e50b1816602bc713429d88120ee48588396852b0a542f1829ca50b0f0c1df8f76a4d30a2c1a285f9250a49a4139838b251549a60d4832924d202640ef528b8bf217fc1a2826503b60d1416284ab090d4a260cc80bf02c14a1e2e7804123094a162fc85ff02a24a0e0a28486a50300dc03f527fa2a2042293ed06708261d3a93dc077049202b293cc3f51c4948d61e0923500c949de05c80bf1c2549d633f869ea4e7018c938c69f0d561e62937c03900c51d3e02b874ea4db08b4935c1ed042549a6194832b049a498e334865ca4c30bc40438242a4bf0d441a7908c9f1309447c48212a4bb079c1158214a30b08c4040918504a5495e2e78254a4a306ac0688124a4571084915517f832645fc085524d835a0b6c1248328a48f0b6c7385243a2421cfa8a3c305228d48fe2948546a46719c432540f788b21342078c0f7003a03c2918c249066148b6301866d0c9548ae1b183a6a44b1c6c13d522387e240c290fc26505c9487617e82cea42b18b4246520b8ce6192a902c25906020a62177c2ef0c9547de220911aa39f0fc426a51c5844244428e0c5330b2946f61f884ce865f092419751b78c0a192a8c5d18b04f9463e1b58544a317178c31b518785da192a8c1c5bb015945e68f1833aa2e706cc2914237849e08da8b8c2f7067545a61108596a2c7088416f515f84b60b428a7c7bf0c6d44ce02c8753232a454c882d197001a4962865c07108261e2285ec073015e02b27dbc35b079a0e92791cf23033242f2791d0cb1e4606847db50cb833e066c0d18f2ea17b06740cd8f6ea16b0e4c858d24b00cd428e0c2807ca1330cdc18350958a6e1652844c3370fb2499c183507fa496019283ed07921220f048435079876a0eec8455071804605c2835c1ab01a205ba820c4b30a3d3fbe19b81951fdd40ee1588124a06b067c147810681d745e40f68039234e02e434e869f22ce470c8ab8f6b04320a3c8db80ea9f1707b47c5503188b2133a80dc1a502dd03660b7817301b2133a80bc22b03ce462a803c69d00cd3fa637a92589fcb14643254fab88f60f440908fab1d093f7601d80669f8314fc8384faf8ad615b430040a7814e075a7d5c29f05460d961b383650c013e9e3aa83909f4701bc16491c49f37456492c4f73851e02e47b586c7020d)) (q (ReplayFast.packedGroup 6 0x1746aa81931aba017c6b2805325c235bc20b85570ea20e6400780130e9d1d463a891952212465c005810899270ebc2604553902e13f42bc8551075e017c2a993511bf9205e27e93448aa70ebc2bc9351014a02541d785510aa61134970857926b6383c6e485570eb715dc47945598c720f243ad87c48aa710a42bc8eb926b63822060c05323f61f643e5867f22a615642a980c1018608243b880fb0f7618cc4054551875e15e46499351192610a41d78817076a0eec2a886390f7a1f143c787150f0e144c26b90d321b64b847638cdf050237e414388609d8f06cc02e805300763b1c82790671eb623441fa819300c64174865869c9d8f3b1c7bb8f9307ea105c2ab8f8726160d541f4875f0ddd3b1e0f2803b025e1e74031828d0d3a1a7c13e91670dce08149a092589d830174845909f1ece40741fa8417212e01c43db455188520ebc2a890d2923f01747c680a1012a049c09781d92011154640b83bb076a324c21483af0af2009c00c8577124615449a18555a18a4b848644551882e16742bc87ed07760ed41c485570aa215546789061209e17741fa864b20ba0a1c435891f10164c7c468491f80ba3d6c029812702963f840c9917f24fa096406191e704f9205e2bc935b192610a41d78579014a025402f90d1089a205c2bf902f123e4ccc7ff491f8076017c82b805d1f02028c050812f03261e74405923900c60a2c15e82b9215a1a74813891f0652088483b481780be415c868805d1f02348c31c87bd0f8a1c543c385130f3a136c1468df904fa0a1c40b4eb9875e15e49a84ea38cea4bb274fc7150501324e21483af0af2017c6498f0925c23c3c9ad8e9f11fa00ec02f805d1d2a3c2402986390f8a1e1c289812f0326136c906869d0d3e432c3558f0700fe3a861fb8e229d3f017c7644c938852324a74bc0a1012a4d32649c3bb075e0ed4085c7990b4e3c647808edd00ba3a642bc80270032009426084b722020df409384651d7615047668193007648340f2869d0d3e1b04373810b0f42080c778828f017e08a41158ef91d52491c7734799804e0064302837d1925169e0528095089a17742e692e11d2e3c1477584170f32169c77f83f725da388403590fd1d7208c476345a79dae155c20b80a5012a11342e685a68f333b5c7828557082e17343cc85a71dfd1e6676b8eeb0b9a028c01283f71bf238840358ea3044e3b8c116919b23ca1e6274bc5cd07ea0fec6fc8e9f1d423b047898e971da7054498f4ec19d3e028c0128071081e3a8c1138e97263e049c0a88ef31c523e2c7744ea381420254029802304520bc40b781dd1d723acc70e92291d453ae602e80532296094c38586ab0f3238540c98e109d43028404a805d00a6008c7478edb1c32103c01b8ea104520bc43e6816f03ba06640c98f969d43028c01282270b313a7e050809500ba014c17481dd1d2e3ac476a8e8f1db638640c98071081e00dc3e69175045a3a8416c8ed29d2f01740298e971d3e3b0478b8e2d025e064c038840f26c93a5e02e8053082e4d6475c8e971c4a04bc0c9806b26cb00dc8b653598aae105c2d3c3550b4d4d162bc935aa66315e425b44bfa23e094a0c1c185030510a69ac8429075e15e49a29331097e12dc9b24f99a6ce3e640bf8e4ca6cf06140bc8e42a6cb049c1e19364a6634cc4999c14b263d4cc69ac83c3268a017c25f814f0a1e3ffa25fc42926b20f0c1d78579097e4cca214d35907860ebc2bc8429024e4d9c98f935126614d9e214812726b20f0c9a283af0af2017c02e9367025613047c05367a68a4d6421483c3024e0ebc2bc805f09823c2a9afc05f00ba3cec0958eb688534d649a2842926be1ff41e1936500be01747c1846526ce017c9b4869d241a49bc764536980a61b04084800b0f114d9e0a8805f032640029b2c05f00ba3e0482b8f0b02a640bc05c920d0d3a1b0481a90ad068a43f29b1c60b0ca54d861f88594a6bf4d641e1934508521ff4232805f029e052c7ff805d00be3e04817935da41a1a7436087a100161eda9adc49d11f94d669a2805f1bfd4d5e23284b6a68b10bc9a288f8a6ab0d140ef535383ca1f2a9a8c14f09814d3e1d784b6a69b05440ef514585fa45129a2c3b107724d146fb534b86aa0fa29a4c199255541c60509070a68f009c00c9342a68b009c00c83af268715fc1be491f90ae21ac0fe891ea68314a42a252dba5b618e299fc28f22ed4cf699d8d591a7605ec6ab533ba67635040bf8d8aa67706140bc8d3e830701fc0c180e88af3190c2bc53398e2e477a85ac015000a42d299bc7490d3d4cd61df8f70a64b017c99283b9077e3bf2992c05f1aca0ec46b148b18b0a242207dc0ff01f60f8a2bcc579264a22c4999c05f1c1a0ee486a533180be01741dc8f81025e3ffa458c589058615e4050809500ba008c00c87fb057e0aec0ef88b11e8236a409580f31d794cbe877920c8af30b0c2c485789d030964740532d80be0edc1e18dc2a64b0b0c992532b8f2a48fa994c05f1c1e155c6fe5327a426094a992c643057e0294050809500be01740ef85890af6161422685791c123e348689037201204bc45887dd100e0e1c3db45798af21ff26f6cf4f1b7604bc7ea48d180ba37247ad812f1fc121e602e88791aee04e47474879826604b46ae449590f21254482849f1199125624a849911a121e640287fb0922) (q (ReplayFast.packedGroup 6 0x17c02e8e951db2014c16382d51dea3bb4147908886af04bc39b4293875e017c146810b00ba0fd475c8e951e0e0684208805f1d720fec711864300be3594035805d1d2a014c26084b7024e1194458428d82164a3402e828d0aa60a4c2ba841506ae36146e4846f0fca4c046dd915303ca0824145828f1bd62134433c6850a39213605080951e2a052c9aa43578aea4a341d783b708ce0d5c24a8905029641621abd28d06ad15d602f928d00ba37ec6fe8d7f0a0a11a448283578a3a147c31f814b1216128c4014293a51a017c02e829306ae0f0c7bf813308d2200c161814b1216147c24e890486af017c02e90d11f02102c40b835726663ffc28487e70f6d0d5e05080950a3a147c33b919085274a3402e841507760ee48308f8d034211bc76090370fca049c03081e5123e1f2c28e83830c7e0302146c10b075e017402983570aea0a341da83bb20120a4c4268e9b1ece3ddc84990f71e9e3d0401d83fb032e0e1c71e484d82160a341d783570aea0ed41dd829320124a340508095109a3b04093812f1e32075c75e484d88de06841d783bb076a402494680a500a6424c6fc8909109a41e47608061025e3fdc8148e4f070e39da149d009251a017476f8f5b209e424c2378292851b042c1ab8575251a0ebc02f805d051a415c76c8f5519d60f0423490930526412a146c10b06ae15d402f805d00a60a346528f811d2a0f048498f7121ee3d2479d83f5007604ec0cb8f7d00c64aa434e42938c9617744268908851b042c1ab857500be0a34099812f1e16348c7ff909321ed0a361ab810b034215d4946915d24720a2c149828d1c1e11a440182c30572242c89f88669c1f017c7858d23215a424c32586858146028433b8669066115d694683af014a028c050809500be0174226857525c2383c7858d231f02415c86b8df9034210647688fff025e1e7491c828b215a0d0419482ed05a60b5477590771f7e39f4037817b0d09383e1d792e1251a15d40528095089a008c00c83b5201237e42d38ed1050e383c8068f0d024e03b2806c415251a01747ad8fe108de1f943db90129e1b0ed4946805d00a63b047a08f77032e0fec7a78e3d00760e1a760c41500a6068423787e51161383e1da8ec11fd522c63c4874f0d3a000c0314575875e12544588491092e0b0c48b4357a0ce042c94683af1e1a0d5c24a814b0aea119c458457580be01748064357875e4a3402f805d1bfa361420a81a108de1f946e4805d1b0a017c6fe805325c2383c99489070aea0d5c4854f0da0ce042c02f805d21263c346ef8dfd1b0a10540d0846f251a318c3f28dc900ba361402f8dfd00a6192c78c90f70c7e19a445e8da91216243419b83570e453c36085906721264a3402f805d213a31746ec8d7f08d2192c05180a100be18fc33b86690a36242c45e8da309460cdc7868802a13b4a3423388e2909b109c6f083fb048e2134325863f0cee19a448588bd121a438494a91d4a127191c7688520a0cf042c94683af00be01740298d611aca31246aa8d6b082a068423783b31ac6419c45e88b1088a24241fd824f1a761f340208d5a91630ebc0528095089a24142e6849d1162242a833d28d014a025402e8f19089a12546fc834702a53c6633b864b068e14822a9c05f0aa63c6478583c31e113c661dd83b91e31154e02f85531ac941662838da6a01b35fc6d184690a0e2412805cd230782344a78bcd21077e344a78ad28d00ba36a47048d850a1211bc4824ec78046006417980ec8aa3155c98542af83da1f2a085c5511d8e0abc78b8f151dae042a78ac3af076a0eec8048f150c9540266f08d189e2f15440858ec71e2e0aba47cc8b7049e23e2800c925049e23127fac05f201e397c01d8f97846249ca78dc21121bd3c5e78a805f1a4a1484768864a9e2b017c78a90930776427278ac05d00a63c541dc83b50776419486390db1f22146c81c900d07f600ec0c983871d113c5602f90591e2e3c5402f902f02663c6c7c5c19f24713c6e33786690cee028c050805f215e0cc478d8f050562202a78dc2b110193c5e78a86690cee028c050805f21aa04cc794828b051e0cc48574f1580be01747c142af9d8e1544157810a9e1b379415883309e0b1f3c8ea4ed18296008c00c8ed09e07363c77fc2ed02dd3be61d98dd8870f079411883869dd7025400c808a870f1f3404083870d5a3b9e8df92589dab028c0128229044e3b546a1822b1a893b8e3088edba35644a276bc2871bed3b5611682311b5937de011801901e9378601380190c0a0df2157c05f1c1a37fc94682c1076e0ecc7058df7055e191c33b8673117a24246f083fb049e091c42642af9c1a0b049468dcb01420254290814b1006128c48582af03ad3b4614380ec9d8f3ae40854ebf9fe60ee47fa4eb9804600640a780ee9d5b008c00c812701dd3a7680583b9200115462a888ea9adb18b49884c9380be415c9969054902f40bc1e1902c8217017c7868d6d07760ed41dc83af021635b41da83bb0772017478e8f1b1d3a3c0c28b8ebf26360fd440b8f151d5a103c1aa907109860fa43b091bb241a3b4240bc3fb0e6e38aa1acc06b00e234ec1fc8d6686af155c8cb91950732004c1ac835723720a4c14686330ee21eea2a9cd6b076e35a22a8c3af09fa10a42a88579102e154c6b58c9302a2356425b81271ad213f41d784650ea3) (ReplayFast.packedGroup 6 0xd1c0eb47378e6e11943ccc3af1e791cde0a887370182017c08581511b4601746bf819309fa02e46e1805310ae070c370917d0f4640d4145879890af061c06047998d0a379239bc10b0e6e148a3a8c05f00ba35fc0c980b91b86028c05080530ea2070c37086df22fa1d8c3d19035051637941a08329058e0b543698d8e8ea3017c0c28d4b0142025402f8023003205e4781808a885b061421647378182017c02e8d7f02161cdc6d1812901ba1d443cc81530ff91e66060805f00ba35fc0948427091e190c1e387590f8618e440582b100be190c28a805d1afe370c62e8895051e37946ec864b014602841a0832920020bb442b4751888a042a39bc05f00ba35fc28b85a79bfe11a46fe4495858612da085c10b0586017c02e8d7f051a37f4232934e851b11a424884970af2245a085c3af08ca017c24a84b91bf903061d7805f02160a342d3879901821cdc7508d648e6f0ebc02e864322023a846aa8d5908de1d4409384c0818303042d387371acd357602f8da11b4e0ec46d14d578762371a426cd4f076235223f9cdd7076237723ccc5a701820a34085805f0f3221346ae87f31b463a346b247f39aba1fcc6b18e8d1b411fce74985171b3a017474985171ae611bc6ac814f06b2145420a8d5d0c9637dc3f98d569d270ec46ae8d671d1a369a426c5a7051a017c4268eb91ac93a4628a864a9bef3b1c7754d6980ba35f41d88d82909b042c06085a7051a35743cc884d0c96145475c8d67a64a35a26aec0230032181c90b8c48909b01744268eb91aa9213623781b30c8e148c20a819709fa35741fb8df71dae065c0298d5b1ac2359c038884d229537de04a8019223d35766ae8ed71ac135763f98d571d72358a6abc0a100a6008c1a7884905da0bcc6fb816f1ab634ec6ab81e5009201ac87880fb25551fce76a82eb1bee356c1188d3a8f33169c1468eb91ab9169e14683af00be01742d38799077e3a4476c8f5520aa33ac0a787330a2e14547ed812f0c96053c02f8ec71dd61fcc8078e5f046240fa748c799007a169c146810b1d223a6428b8ead032e145427e80a30142017c02e8eb9192a3a54325812f1d5e3a4c3ce92391dea0a2c19482eb1d653a4e1a08e931de93ace02f80950032022c711805d1d2a04bc17a8e8f247205ec77a82d51d493abe02f805d1d2a04bc64a80a301421384176879d24720a2c1948ef49d5b017c75c8eb69d33169c14683af1d32017c8808eb71d43053c3994e999d220ebc3cc803d0b4e0a34085819700be01740298eb91d2a04bc9708f0f0832018c34e92a90f123c1c0358ea09d231e641df85a701820a3408583af00be01747848f7f1e2e053c0d086431d221302749c28f0f393a4602e805f1efe028c0508e8d1ffa148c097879d0cee19a491c828b066242aa747c12f0107020c0314e0f8d3a018a406cf49235e38da3ccc5a701820a34085805f1dfa344c3cc8e0f101a3fcc746ced11fc9203602f8643217e3bf40a7805d1ee2123c0d9812f1016148c33b86690ce61fe44068809210e393e2e783370e45383e02f90bf029e01747b8931f1d7e142409788048f33017c06085a7051a3bf40a783af0e6603042d3805f00ba3dc414685171fe604bc2138efd029e123c1e286430eb2202c3e186388b4f169c09383b9076a03043cc8e0f0b4e0ed4060828d00ba145c7278e93025e3ad2727cead0b4d383e2d38127051a1a361d787328b4f042c1d7828d01820ed41dc868d091e1ff40a785a7095a3b023ccd3231e01169e3cc85a71e0135be27a86918f021b2a346c05d1d723a4a1e4c5570fd21f2a060c28d1d7203021acc05d032e06846b9429383420e1a060c10b05260a3434686911c1e11bc27e841506d6123c32180c11ad20d641e484450eb21f0c31c8925109a356a060c28d0c86042c149868d0d22383c23781a1082a123c6b78e4f07f60fe40608edc9c9f014c71383f50a2e389470a80711d1935be20a8e0f034211bc029806b1ade145c7278eb322de3b12727c03700d6014c7278e8d825e22c2727c0531d620e1c7574e0f80ba3a641fd85171c223a2c0cb8e9100ba355401b8e8f00a60e1c74646918d1a0a4c1d78de106d60a34247810b00ba1a442378d550b4e3a62348c68d02160a4c20a83af1bc20dac146848f00ba1a4432185a71d323b740d08e0f1c4e0fe4060cf1106aa01c402988b1232e049c030919501820e6400882072371383e1d78de1091e0dac2d38d6f9de200dc76e8053070e3b32348c41500ba35a46aa835907ea06846b38d5d00a64b846b7869125591a360858293082a0a341d7805d07723554237868d09fa14248808d588d1b0d646ad805d1aaa0684029884d0d1a10d2426cd5d03ca01746aa81a100a61aec3c084f90f9619342e680a50146153c2cf85cb1add0a4e146810b00be0a4c39b8f09109a13f42848ed31d6d213602f8d650c86017474a81a108163b641d78053109a465c35d91bb0dd246fc3b78e0f086a17342c5854f24b207947644e0f8a823b2401d81e5241a08143db8209024e09dc75b828b051e0b141a28ef4923f0794104484d80be01ac0388e2307f23c1a39bceb9051915d62cf855a8aa7017c02e85fb0bea12321abc59f06024a7a149c28d02160ebc1498eb900be378428a864b0a2e3adc02f8d6500ba3a540d080a107ea0fec7838e2300e210441ab8ea501b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac05c91a70d3a1b043689035215a43f487b8d6721aa3efc0ce806d1dee1e24084828b09d20ca416381648857017c02e813907823dc482580b9234e1a7436090fd00be01747b8904b206a428487b8d6721863ee40ce8f5e8853145c74b428d851a0f0c1e090be851b43041df90d08393028404a815103ad03ae02f80eb1fce030402f805d01d63cec05c8fdb01ba042c9af80a10046469c34e91c30d8240d47f681c9051a39347cc92a102de3f8c163926c851b030408580eb00be017479d80b901ba4d7c7ed91a70d3a1b0481a8fed0d4a1c4434f86e722ce00e41d780950032022c114825304a20cd402f8fdb198e4d7c7e785cd0452028c05081e51e52080c92c828b0a82153c19483310b160bb4105c6650c95072602f805d1e7602e406e935f0db23f6a075c0c1021600e41d7805f00ba04d421580eb0416023c0c98f551efe3d841df81b5234e3dc434f86a30d4e1b9c371876f0392017402f8f55004e00641be8f490a82079421a824f0405082e08580c1026a00e41d7805f00ba082c82a8f7f0172469c34e8e8f0d8213f43d08465051a0584868420b8216030409a8039010606d627e842882c3125425c40eb8856042c0608135012a017c02e8019030a05e40758f7f1cf63ef40c9808b0452008c050816f058e017402f8f7f20aa469c91c869d2156470c950926b20e903ae0608185021604d402f809500ba014c00c83bf01d63d5471b8f7101160fe41148f7d1ec201c420391a70d3a1a943c48711036a0942075c0c102160efc0c2805f01d6397c82583f920a601c420387b7201d03ae0c980c10046042c1df820b02f2061409a805f02c239ac91c8e6f254203ac733416182c210ac08580c110d2064c1df813500be0fe478b90c30c961e74284840b24720a2c40290a10d0a1f9a434c0a10046064c0b7813500be21a4402840b080e433a434c06f00e241cc16d9239215120160c981350072014c8b6420b82f204d402f805d00a63e647d28f271f72064c1fc8fbb00e2101c88341618856191c291842b0216030409a80390146028402f8da302c201ec0c28d7f1b1e1fc421490551f7a0af4158806321d21a7414786d121563f4494441618856368c08580c1026a00e405180a100be017402980630d3a1a8c36086d10dc637fc0b090551efe3ef43d1817925124044105828b058e0cd419490aa82c3042c06081350072018c34e86d100be01741e18429100a0af415c82b1058622fc4348883122e09644528f27257e064405d817905f20582452c1350072018c34e86c1012a017c00c80b903263a3c0bc808b1f4a0bb481a87c1114937fe2158da30216030409a805f1afe3e6473d81930852070a6d1c10b018204d402f8d271afe064c6d18e7b1cbe10a4402879d05160af46ec92391cdd376605180a105aa0ca26d1c0c1030a349c6bf8193021604d401c80a100be008c6c7842920aa05bc16a92392155363e0c98e8e9aff030402f805d1efe38dc369c4290da5349e05080950046006477f808a8da7061441a442b8856064c02e805f032e3e0a25fc3af085f029404a931c8857042c060813500720ebc05280950856113421784bf0da637e23a8ce9323ea469a369c05f00ba329463c80b9030512fe0528095075e113409a805f00ba014c1fd83f71bf2180c6528d131a3e0f040388d23096e17642328d27082622c2217c3af014a0254215844d0216030421785cd026a00e405180a100be017402980630d3a1a7c35286c10da21aac3888e931c6e39ac3d1920704aa0a2c737833506520b5416386d31c8510be0528095075e10ac226810b018204d401c83fb07ee018c34e86a50e22173401c842f012a006425f442f80be4234038805f00ba40fc7b09087203202e492f92ae8857042c0608135007210ac82686e0885713f408580c1026a028402f805d0046070c0c2842b1cbe3e6471b816f085e0b5416c8e6f1ee6399a217c0c1021610ac0c2813501ba017402f8e3718f2192c73f851502a639f49468d7e885705e4050802307f60fdc215842f0ea205c26bfc46910051d461fb87511adb17c4267475187ee037402e8e91099e054c2ff828925e110be02f8cb91f723a441e08fbe8857025400c808b02f204d401c80a100be01740298023047a0bb40b78fbb1f423ea47dc8fa51e4e0d4490680b91d1a1a7a085c05f0182042c6ee8dfd1ada368c215842f1bf613f402f805d1afe04a462e87511d2110be27e805f00ba35fc0c980b9025204248be86e10d961e040508023038605e46c78171098637fc20584f48857017c02e8d7f0182042c6b68da3032602e4094810922fa1b8436487110d860ebc74c8dfb0852070c0c2842b1a9510a628484288857017c02e8d7f032602e409481090d921c4488480531bb210bc21587e724a93a6602f8da3014a025422685cd1d3200fc0238d4b07f637ba74cc6ab00be3a4c6a58dd9812a0064045822900be094c6ec4e93830a01fa746c06f03da19fa6e1c03f00fd35b602f8ddd1bfa01746bf80b902a2017c6e1805d1afe028404a802303ae07646ff83450a2e06846f28dfb051e102c91b91b91b1e1f7c3f28d6d02dd37de24588029bbb123c2d3c05f00ba122c471410b80be01746bf810b0b4d359e05080230e6f0b540b7410b80be042c060805d1afe317439b81270252368c6b1c5191aab192c050809510af) (ReplayFast.packedGroup 6 0x8c160807f045a05fc7e68fc925423e520f4c0eb0182049c02985a703c203ac1da80c10072049c0ee80b9075e155425684b503d2454410283fb20a107a627e8193018202e407581e91cba41440c28e45040907a60ee84fd0326123c06080b901d6014c1fa84e9085a39847328e57081e0d54237820512161b0c36586390ebe19fc3aa87bd07d207ac0f487a5099618343da4555807202e4321855489d301ac0388e6083c303ac06081dd02a2049c0f0857909d1169e0c980b9234e1a748dd86c122ce1e841c48385220915e632183af007202e42aac0630d3a1b049ab87a089d30ed41dc80390172017c75f8fdf09d239441608fd289d33f4c7ef803900a607941fc900300e20d5493a91a685830794035920d0d3a459c957838324b10ab6471838911e507860938151017200e4031869d0d8208141dc9063040a0ee481a805f0a463a7485c879d05161a120eec0c1017203ac0f083bb077204ac0ee9061234e1a74360820521b5077606081e1025603ac05c80dd00ba07740a982ad058112e6163816e858303ac1dd83b5218e0fd41fd84b8855b11bc15641dd81d60784060812b01724a3416083f507f60774401846f09710b0694680c103c204ac07583b507763b0486341dd818203740ee92f3251a06cc27e80eb03c20eec09580b900a60fd41fd84b903421054237820505821f9445e86cb0f0218e427a84f90f8e1d0c19d830105fa198a25cc0eb018200e41dd90651d1243640358355234e1a749579038858311bc16041dd8182078409580eb09720774237928d0582200a0eec0eb097213a40f083bb018204ac1dc80b901ba01742bc880b02a606cc289878b0e8607742aa9061057a23148d3869d0d8240d419d4555875e0eec1da9009085d07760508095068e0772274c9170af211bc94689048973029404a83af097211342e680c103c204ac07583b9076a0eec05c84e9209e15548d384170aae1a74360875d040a40d478285aa89d30ebc052809509724d1c22644b980be017424580eb03c20ee41dd84b908de436a25cc0c103c204ac07583b900720eec05c80dd00ba2414401863902a61f140d987870a26081426d86bd0d8507860f080eb08d6169a160c2c312150ab602f805d1bed078606080b901d618fc0f08da903260ab42048385081e38240848e030d860fd43558df5008e3a4c1fb8d50855b18fc06080dd00ba07840a987dd1b5203ac0c980b90e9e11bc16041e18c7e03ac06081e11c120ec42048df5097213a40cf82ad1bd513a605c805322ee01ac0388d5107f2380a156c1e1055a06646ca8d6709d112e60f082ad1b920a2c14788671bd50ab607581e1018202e431f8e09081243f46e48053068a37ac147819f22ee1f7415687de83c318fc63180eb01820ebc05280950d8a11340f086750971078604a80c101d618fc36281e08db3199c32546c58172028401184fd251a38340d0841508de08143658781106613d426181711b2a05fc2668d5107ee380a31fc0c1025236a4631863f06930d2425c463f8182049c0948da9014202540eb44e981d638242048c631b92030405c864b0c7e19a43398ddf251a38340d0846f12121f94485890d0b9e46e4147832c885300fc035819314663a4a146c6eb040508160d0846f0211042e8f1863881d7042c060805f00ba0a340758205251e42441e1908f00be0fec735803908521a7c031442980be01747b0903f0072008c355807f010205fc80c8fad045e41a479492a1051e4202102c0eb075e0a34060810b0072017c04a802700320814095842907f6324c8d3869f0dce205c0f2837d0a82447c1014429840a04ac01c805f0852324c8d3869d0d3e1b0435584e91cf60f0c73e442987ea04ac01c80630d3a1a7c36086ab1fea10a4274c05f004a01fc040817f235e08a411687f51f42491c80a442980be014c73f8e7903424aa2102c03900be01747c083c302723dfc031869f0d560fec40640eb875e0a346f080c1021603ac02f805d02a21254321820502563dfc7b08f4909d23da436284291c6d1b1602e805f02563d540a8803900a601ac11886c501ca4a947c186e908164a9a362c23103ca1b1403e83350d5a1ba48df92a5041209dc14582c48853028404a801903ae0764270808a80fb08c403e420582160304075805f051a190c0a8848f0072017421480630d3a1b043fb82051ec202e481a86d921011fde02f8039207e017402f8f5502a21f7402980630d3a13a4822819f0f12101c7fa83f920a513a60a886d8840b202c3ee81b30072017c02e91a70d3a1a7c35286c122ce1b9c38884e90c2218cc3e187c70f261d0c36c87f503ca49641028f6901724abc297855b0676495a102d16703ca49643ee80530fee156c2978529255e081407087f08fef495c20682ff0f111fd602f805d1e92407c05c90348db3028404a918c89d3017c02e87f71e52082415582a91e9200443fc87f5206a438a214c10b01d6017c14684950c860544405848f06d641541e287590f8618cc81686111e510726325834703910a36075810b00be0304214828d02a213a409587fc8bbb093c19f44e980be017499a8f7e885723e4424442989d2017c21584951e3210a2274c05f08560ebc0528095089a10a42ee84b9868e192a24ac1510a2e4c7a215c3af2432402a214c05f0146028402e80530852402c2158f8120ae)) (q (ReplayFast.packedGroup 6 0x1b947498203223e34f20c1d16724b2153c15640fb875e03ac03d808100ba030406e8039077203ec79f93131e9a483434e869f0e8a1aac7498e3b07f23e14207835507c903ee6f081c0810301746b483b507723dd203dc0c100f604ac07d407b810201ec0ee80c1017203ac1d780fb0252190c34687990392145c28a8c4f1b42154c1a780470c9607a4222854d030507260ee807b0f32017c02e81c9052717c42f6848c839303040ee807b010203ec094868d1aba070628c81c881f701ec3fe408180f6077424780c106d603ec32180810252202c2ac8081018200e40ee864300f604a40c983af017212f4232927e81030ebc0ee8de10382190c03d80a1012a020426041c181f601ec07580c10ffa014c0958d991b4e0fec6a08d9d007e07020f0c69b0ca5058601f842c81f70774321807b018203ec09487dd032603ac20480b9075e12f4232874e81f70ebc03d81dd0e66058407583af00f6077406080fb0a3237846aa40fb877203ec0228d9681f70ee46a083f91b4a0d540388d99075e190c20480b900a612f46cb846503ca078433f80fb03d71bbc10441839b32014c2c5854f0306365a0b0c0eb00f607740b080c08383365c0f291af070e1ab407f86d682c300fc1dc83af1bc2014c3468d631b32365c6d582931b39020628c88570c9501ee07580c103ba02040e082c100f610240b08dc500e205446cc8193024e02e43a7846f1b95058606080eb03ba02040e082c100f6054409380b900a605846d281e100e20d541c48d97008a060a0b0c1c103ba058406080eb01020b0403d84ad09fa102409380b9085211bc0f580711c0907ae0c980b900a607ac0c381c28853064c3f2874e82c303ac06081dd01020704160807b0812054409380b902c211940f08193036a1f9c3a743858d2618e20f0c40901723694038863f0e9d05860ee83af02c1060e0f28fe880f70e140a88127007e02e403d81831b3101ee02984291b4a103c1aa863f00a610a401f807b00d602e4011917703c20a3c3558e8d1b3e01fc6cd92a1267510a601f806b0172064c2148e92870b049c05c838507f63534038840f0aa90e160a88da7075e064c700840f00e2371c6f081270172014c33181eb22ee1194237828b051e37a499884fd0d0a070c0e38179066a192c6ec8d92858307041fc83af03ba0fd4040815101d6009c00c82c100d6353c6a081b50fce12b41be87e5071215cc3f442c183820fe40ee83f50102054407580c10582369c6ce8d41081218fc01f80530f9a08c46cb42c183820fe41fa8081024e030405c80eb0582353c20485548583064c09380c1017203ac02985a6838302040ee8151024e030405c80eb00a6070416084cb09d2064c1fb83851a92169e0c28dc308531aac0f0438587ee011c02985a708de0e142148d528b4f064c05c81090d861aac7498d53082a198a2aac5a71aa513a605c8dab0342105427444cb81d6077404081c10582054409380c10172014c2658555081e0d5435e8dc11b42378c0c9933e8d7b02e402980470d7a36646cf90350d8619fc0f28d968d7b011c05c80530d7a37546de90350d8619fc0f28dae8d7b064c02380b9075e014c35e8dbf0c860cdc33181eb08ca071c27e84b68d7b064c05c8053232e45dc341828f03ca36c22aac3af00a636946e28ddb1bce064c19b828f03d6071c8bb84fd082e4b8470344cb81d6077404081c10582054409380c10172014c2658da51b8a37c40c9834f008e078433f81e51b6d132e05180a109960d042008555012a0064176808a8cc7064c3a744cb81d6077404081c10582054409384cb018118fe0d08daa8997103c05c84cb1d2231942d3c1a109d311bc3a744cb875e029404a844d09d2064c26544e9989e37e2265c3af081e1d3c232846f26610b0626581e900e20ebc052809507ee317c16044cb83d201ac1d780a5012a311c160cdf91d2211320f4c06d00d601bc050802303d234fc6a282d902dd07a603680711a4e0fdc6c841e18d8607a48fd41c181d602043f981dd02a235740c98127018202e402984cb038206d40e381eb057a1f820e0c1e102a235740c981270172028401182c1206a0a3c364917d24ce1b8484c81c1058e05e40b78d92858337cc023834f02a235740f081271bd20af40c980b900a61f840f581c10b4e0b046e98e8d23f5132e04080eb0996102416044cb810203ac3f981dd02a2357419b8335099621340f08193024e0304050809500a6008c00c84e9076206d46f1863f038605e40458d8d045205bc95082c71b9e07b41099201256118fe0c980b900a61b840f5917d00de01b43d18dcf1b1a15e6145924c89d305446ae833703c2190c0c9812701720ebc0298df31bd20d3c023857903d647ec7468dd30b4e070c27e84e88b4f008c0bc92a11b2515e619a80a301424c142aac2b1065113a605c93570e9d132e075808103ba05446ae8193024e030405c805300d606140f581c3036a10a4160c4151c1507ae37086dd22fa1e240f4c385021107866ab8dc0810307740a8812701d603041da81e103d202041fd8fd90172469c34e86c1040a3fe2040c1e9018200e40ee8151024e02047248fc71f2e3f5a040c1e903ba03ac0608151024e02e416091a70d3a1b041028e55234e1a7c355803903d60202160c0390172392c1608fca83d702e48d3869d0d8240d434f86ab0072) (ReplayFast.packedGroup 6 0x7f42948d67a5aa245a6b1c1b322e13576294860d21e5355e12c861b0ee1355626d8c129aa71ef438a827b0bce43ca6a7c59d0bbd353626d8ad69a83136c60a4d3fa4860a0269ec4450a45349e222851c999b18a41cf84829957187c32e4c938c1a18d2519c1fd122f096413d47e785d21f9a38bc3010e2d2436230816d09a1242e18f86270cc10d861b087da8de305c437845158a2a1982484c26b063a0b7a482c6250c0123e6314856e918b0bc412347ef8fde18da45fc7290c16453a45ec2f925251d76332875c914b002446d488386024a4a434c15b22bd219e017802101e509fe12c827e8887110c056485d8c0619bc3254857a3f218ca426c61706021952424c6110c6920d622286730bbd20ce8958700904f0bf48ea91250e01205e8ef913d23a92036311856e900b194c3f0c7e10fa9200e2fd85f509051fe62cf87228fef03440b847178e2e44a23fac4410a39194e309859f0ca51fce89082808fe3124c24e8bd48217042c19f47ef9d3e1ef23f6c03304e61fa622e86008fcf180c91947cf8f9e18da3f2c37b0a991f863df91d48fbf167c94f47dd810e091a3d2c72721bd1e8e004885c8f330024413478b8012231a3aec61f0cc11d4618291d323de1952399c7330a0a144466747458b3e4b3a39bc60b0c222aaa399cccd0a1234d2372c4a125f51b5e30b91468da705247d546cf83363e8a2bac6130ae91b1602c92a68d87102c95146bd808246ba34dc19d260d1a3601d92a48d0b19a4290403f807e428a33ec05b0f4903ee20380fa8c7f00fc74945a7860244d22acc0570f4510be335842e8aab199c97545538cca1b3a2a8c5770b0e0e9a29dc55703c11466036806f22bd14562fc82de89d307f411c44cb8f7e18d225fc21b015910be18a8764885b0074017837c88530d947b143c98baa4a5431c4359a2b6019216ac13500723fba160c26505d60b820f4c34f0729078685a867c83bb4b1c7da41d992ee136449841c98a7600ca0e0c60b03c106d61ad8e84830719d42ef40fb86a20fa2075c33306620ba417240c18ace4c22052c0d12391028e29e83ef0b29022e110823e8107167c32a87d50e3e1e5c14b85e70ab90206026808a80fb076427081d680f7183429492ef0c69009e2ab9258801301741d780c101d601ec0048027077600e41da83b91eb63ddc7c683fb1c7a3d9c03e92e11f26155c7a791af23ca4c2a03ec00900f603ac060805d004e0eec1da8f7707723e341fd8e3d01ba01f40a98f41030a04d43f8407d804e0eec02e8cab1e32028404a81d700ba009c1dd8f5b1e9e07949468127234e060c34e402780ba36146c3846700ba37746c2400980ba01ec07580a1012a009c004807d010602046b94083875e0ed405180a5012a4c741dc805d0142025479f808182a2076203ec009004e017403d80eb01820ebc03e8039076a0ee409a80a3010210bc7ac87511c7502061d783b50146029404a931d026a0ee402e805301023d641fc8f8500e2103c8d3869d0f12065c7c7407d80f601740048027018201f46c181b5030e20d203ec05d189612fa004c02700f603ac06083af00ba3b4c03e836b076a011c6b48d7325c2362420b80831a4e0fdc6b88d81017605e40c88009099a361a041c05d1ae6077469e818501f60d646c3407d804e3b4c02e807b01d60304029807d1ae607746be80831b060fec1fa8d3d1b0200fc20783551d261aa43a283e9098641c48ba8d70810701ec02e80c1036a020c69e8d271ae205e441a40838da6030203eced300ba037401c83b901063d3479f9313241a1a7434f86ab1eca459c02e8f5903ca49641c1807d1c76349c795806d01764aba03ec18500f9020e01c805d075e029404a844d092a173404183fb038238bc79a91851e6107061d783fb25c2070409a803900ba018c34e869f22ce1aac7498e330aa239020e0c1350072017471887511e89020e02e84951e723d4c09a92e11ef6469c2ab869d22ce4c2c7a3402780f603ac06083af004e07041da80831d22028e02e8de11945020e28b80a30142017404181c9026a06440ca81971e5e3dbc7ae82d506820ca47a8828b1e51072602e80a100463d0c0ce81a31e421cdc79b4083876a00e428b805d00a6020c79c8f331e860fec20a8e2f1e6a01ac8fd87890d561b9c34e80631e620794118807d01ca0802041c3b500ba014c09a808303923de47a98e35082a349c79291a700da43ba0e4c05d00a60fec1fa8e331c7e38e420a8071220d020e09a803909fa061404141c1804e145c02e807b01d603046258d731b0e0d6474881c903d2070469e41c9882a01741fd8d271afa0fdc6b8834f1b0202ec0bc84cd07d245940b141c180ba01ec01380eb0a2e361c1ac84151ae6030401f818501f701740298d7b23f61aac03e8d74804f017403d80fb1b060ebc07580811bc2190c06081c11af635dc6ba81e50392192c01382f325e1009e03d80fb075e03ac040805d018235ec6bb8d7503ca011401380191dd634f4118837d235e1504156c6ad0dd2080a0eec0a300ba0094037806b00da35e469e8d71047a0b6411341c9881201746bb848f0a3219cc33b86691ae6361c1ac81c90a9e1f2c3f687e10fd6393c3f741c980ba35dc05280a30b960f246c441c1875e0174013801902a212b46b9837d0a8235d402e8d7703ca060c02e8d7703ca011404a80190d52))) (q (q (ReplayFast.packedGroup 6 0xe4a7fcc26105993e260f3822b1f113fd62a7930a9e1f03447874ff388420d8c1d64fef801e28c600a87ca837728c45e389710376280a518cfef146206e44c74fef837e06f44a04fe3883216b214dc05700b20a6a33dc6c105363f8c02b84530cf51a0e8be868308a63c227f6c141019204826a9c1af024514e66a985e10a71354e6a986349fd34c9c0334fe788aa19fa7f2c2eb05113f8e14b829b033e04227efc5ff0bf2121a7edc949094229f2740ce8115091e462e887910a893f663c987d69faf117c7e9c3f3099d3f462e981a31f953f3e3ef91a5247d3f360fd91d69f97102c8a64fc98c2e448c89a468786a201243434fc780aa489a7dfc1a108d23c227dec40f06aa0e427dcc0bb0322058a0f9c22703e6165252ac507032e29527d6c03924693eae1a783b306e13ea629985969f2b3e5439e4f4180be01747a0846f1ffd222e2be888a9f4b1a8c03248098b0e20227d1c53722d13e8612d8dc49f2f0be47c2430b882e07941854f958e4e3e127c9c8eb1f1f136c4164f8584b60b327c1c15523a53dfe94a86349efb04a419d4f7b84b61dc27bcc03b255e401a7bbc40923fd3dd693a80669ee7199c3b24f7184c20be414b4f6f842208fa7b4c2ed22c51bd60f286f5123d022e176808a9ecb0164997438780b60e1a7b0c19122613d7e0ca90889ebb155c956919304190c2e2ab830b004d3d661df803d00c93d5637986a300c6001492c4f53825e4c3c1dc91090f42004c001907e9ea301b49a44f4d8cd2148a7a4c59d0ba13d1e179864a9e8b02cc8e54f43a2f218d219ec24f06793cfe12d8f3d81ca45022dcc5b923050c5e18c8317015938fe71f8efc9e73138c89a4f3780e601e420044d580ea01e426a4eed9daa3bb236ac6d522fa4c0a29ac53504da07d24abc2fd12ad3cd602780f29e5f09bc0bb4eff9dfe2f4a795c45b06d138c63168e309e4f0a8c3004f258b6a177a790c5b50b2d3c6611583388fd318a43f44da980f236a278ac30105fa293a788c2fd05993c3e0d5811e9e1b010c03f4ebd8356034408e4da986ba00ca6b5cda91d7a35ac0978e9a9e1302e40844da99b52361409a8f409b5304a40958da8967b2cf45a24f039f620cdc7cf4f018c2e481277fcb9d05f22d8a77ec2fd0675198e05f86629def182c96091389da318ac76a86009d733ae47684ef586b609a2778c0d50c013bb631687e89dd7166c2da822684d3099c13480329dab09b476a4edd853e180276cc0a9074d3b5e23e84770c013b5613780329da725cc2508bd8916301644584ed196e20c1458d4e37930238dc6094e939d262eda766c45109d644ea764cb8923ae2b82586c84d161a1952763c2fd05953b0617c896a9d7f2d9c1828b109d730c04586c2fd16193ad659c8b8921be2ee2759c71f0fa9033e17e889a819b033406786009d5f026c05481de9d5b096c12c8b069d434b348ea4e9f81a61222367c1ed0d9d3a7617e87de8ff718d48ea87fa86230c04391430f861e0c4274ccbff130612645f14e9797562e7c24c896c9d272eac24d896c9d1f0c041964e8d94e2128c4a44e89894625d2740ca790936252273fcbfd130212645f04e7b8132025c1984e7982563ca2737c35b075139ae22083de9ccf0c0419c4e6586d601ea730c3131cd9397e334851c9cbb44548144e57888212f26e1c24f1b85395698a86549c9f0c041b0884c9c9b11049294dd38eee45ca3cac3211ba60b7a3bbc447087602b22f1c1fd0f2914e62f18546839318a43008539039111ce3bb84728f9f182c3e74493892629e2725c7030e79392696f87a69c8b49543bc84f48fe714a43da423983fa1fcc11c4e43a4921752720c24f21c238d419c4e3fa48609f2366c7150d9938ee00f802d01e5110e21c84429c73012c0794e37893e2f8271ac6950e8138ce311865e8aa7167417b85529c63116c3004e2f85ca48c41704e0b849e174a39cc7390f4d381e3e187930ab938160df833e9c0318946e54dffa2d61a1a6fcc24f0d2537de308860d166537c630b86549bcf135c5eb4c15982a12844c140838c2e020a6f0c2590c220a5a3fdc60d15f9027e03980790126027c95d47f180121fea248cde10fe21242111c27105bd009601281f5044602b26f0cbf51826125c5ec449197fa12445f04ddd8c1618443068b5c95c7108c65544df95c62bc426f8ae695c713942718ae29bb70b84171807704e109ce03a807705c509c61388273006537661278338967b114459e4dd38496197a6e7c60f0c222cf26e5c66b062619826e3c6050db1371630591409b874c5c32a4dc1a52e47526dfc59f0ba136f621283a48fe71fcc3824db784d60c7c16f4dab83fa182c3ca4cab8cca32aa6d3c24f03fa3a023cacd5323a9178e2f187949b4b136c4e64da381ca06e438b4da19b42270c26c8ae89b43135c26d89c093f727e426b89fa9b3f17f416f4d9d891e18e257bcaf709b6272a6cdc26b06360b7a6ccc3011b2e143427f833b262a44d26cbc30121ca220c3dd850321da44d26c9c4d915a9364653d84d714f91a4e34986349b1f2eb46c6c4d913ed362660484d91435361e60584d91439360e60184d91429360613582e69afb35f426c84d7142535fe1808e809afb300426d8a108de305c437882e29aeb0e2424b8d749af305ac19184d10bee19826bacd750c6d35de39c87ba9aeb1f0c3c9855a9ad3) (ReplayFast.packedGroup 6 0x19243018607058a312c6278ebd03aa47cc73682e118b2287418289e8808f004c01280e52446076201fc1fd265500963038975141e03945694013857a049c01f906700260094023816103d2019434e91670562181430186070b16153c0f78be1159a2f6c4648b1f0c22096431a85390f7a1eec0fc85430e3a1ed498580bd0cf507be2a78ce92616335a0f4c3c10786345a0b0c013007e011c83381270c0a180c0b083c10b16153c6748cd7261645649374161824e00fc8338013004a019435187730d3a459c0b0841d0c0a1924301858b0a9e07a46728bdf173e129412784fd06e107a6302860324b208340f781e517c24b5c5ed4161802600fc0239067004a049c302860320e2019434e874b22ce162c2a7816119d64c2c66c416183d20e54674807f802a4962023c025024e123c2f685f1008e01fc0a28487036a018c1d1869d07761b046528fbf1a4901fe1fd812702c20eec03f8063198e31e4089c69f0d5618fa03fc3fb01ba123c0a983f5024e17c40da8113099e1fdc7bf80630d3e1a8c35586e300fe31bc52a8c8082c30fec06e848f02a60fd409385f100ca1a7434f874b0d5605840da8113099e1fdc7bf8a0482c3058431f839c82c331e47de8c7a808f011c0b083c3053a0e8e24785ed0be205142448bd4853b123c2f686450c0617c42928483092105860939067004a011c031869d1a420eec14e4047891e0094093864520c201341ff922b074614940238bd90786332c63e8d33032e05821d1c127028a0e8c1e180650d3a1a7c35386c122ce1aac3b78433193a3c242b3808f19c648f466944338a9e159c219930b19c910ce35e843319050e8e2a78cdd18fa33bc680839b9e8a4c2a1b4c40908610a768b3874b0c0a180c2c5854f053a3ef41cb8395082a005492c8cef07ea34b201fc013007e316c62890670c0a180c2c5854f004a049c2478c5318ae01640f292590dde1bcc37b86ab0ee61d541b4839b077a31841d186bd188d0e8e20e8645016211341fb8c5f00e20d4433f80b918960514290439b8c0a180c2c5856718ce315c324860717be2f545f08acd17b612942e783a3205a13f4630837194e21f74226436998b6317483881e8807f314483380130c0a180c2c5854f18a6315c0f292590dde1bdc35587550d7a311c026803f2312317201fc03f07660edc62d83fb18c100fe30281e9072a316c1a6837c804b00e40228c508027123c09384ff01ba054c158809d007e0094009848f0c8a14945098047891e1ccc1cd8cca80270ebc05883d307b20da4023801286d3316c6628ce919fa344c29d82d51a3a0244684401386d23174032869f1f5a1d24009837086d30d3c1fb837119721d1c032874b1f7a317a012c0dd091e13fc01f857d0562054c1d78127097e32bc1ec8025198e33146588c4e804b02c404e805d075e17bc2f985f102f210e41fb8369189a06ac83580d1004a00cc01a8cb900ca316c62f8c5d196e3ef43a5874699731a7434f874b0e9232dc6898fbd1a2932de7d5837106a2347a626ccb7189a32e4658c0471f564cdc0324caf89fe123c158803f0afa12fc1d7812707be32bc1fc8cb118c2317c62e8511081243ec7de4cb18072019434e874b19623ef46908511080e47fa658cd1f1a5214447bb4caf998e313c01c80650d3a1d2c7de83f9199112fe24780dd02a6027402e83af0c920f3c1e983fd1fe610840898cb1195e32ec11f8087097e41aa658cccf198a313c66580470e6632c265dc1790736313465d8cbd007232c620591fe995f180c24786450a4a1814303839b15ae304c6068c6da05a29f21cdc5070a2234ca01fc4ff007e0e6a1ceccc71f7a33221cdc649189e311c0c28c51048e315c11889a4807f037424784ff0562054c1d781270072019434f86ab07363dfc01f8039075e019434f9157017603a21cdc0dd013a017424785ed0be206ac928906b01a2120c1ce839b0bde17cc1e7805107a602d40128032807f32bc636803f196208c465a4c2f8a52355a5fec19f1e1113fe27f848f0bda17c494144ffa0ee419c3018c2f17ea06cc2f6864517562ff42be8bf919261eec3e390ed0e860cec17b866117fe13fc3295077891e19143fa4f218bde3c82833d067091e1914693507583961482838d0711a260eec62d507187660f0462e50678b0e419a834c6111e85419e2bb9067245617c42678d7ca0cf123c30184910bda17c4241506385ee1982830c60524b54166301860720ab2b7c4c080e5143520063038800822717b42f88113090d30be30190e7185d414631582a6a09b14dc2cb504b86261d723d2c7a50e793dbe7b790dea08b093c2e983390b3a4b8a816c1fd0a7136e66dc83bb205910be2de842ea07f0efc8454eed9dda00ca536c6250cc129ae5378a6b0fbe29b281cc199032235ca800d001241911ce30a84730cad407e182826105953d1637786ab0d792f362d7909496db01dc1258f44962f2f345b68305162d14ee20b853aa033065435d5015883a0eaa809d0df05f244da808c66b062e1982807d3152449403628e80b30a413dfe7bf8caf030a31b27bfc17f02f231ba752ce231d6e05ec75245d59efe1752156c04104620ab435e470f8dc61c3a6bdcd7b027604bc7b34d7b9af604c46ef500b817e0422804d2b3044d401e0d682db01b1400e3b784309ce34acc7385001a42609427fec355081e)) (q (ReplayFast.packedGroup 6 0x71669d8e1900b2063c0e28e1f035206bc0d68f951c2a384470992771c5601b410283d91c460e4c36e91090f4211940da8e21007a45b236ec1c51c3e3e5435185aba41a385a1c9c419082238b41c98e2487b3071470f81ad1c2601b471581af1c223e5470c818f082a11bc4584205875e0f641e98e211c4600f41ac8204838b071470e439386c603020e2c1c5112e38440d38e150356384c0368e2b031e02a404b83370726071c27e85ab0a0e11341ee8e288b57386402c818f0b9a17649038e2d19621c221c9c1c5112e38440d58e1300da38ac70c8059031e1b7c36e86e3233a1e247aa9067082a153c71685ab1c45071644b8e11034e38540d58e1300da38ac70c8059031e02a404b812700fe0e4c71683dd0bb2113432184fd2112388c20a92550dc6387419b81c4912f02a404b906d00fe0e4c0978e2d07ba225c70a506d9c320a3c7948e169f2b06a40d78e15025e384265bc3931c3201640c7916d00da384c0d581ad1caa387a2d5ce19031e1044712922b07a239540d58e130b22386c0f68cb6838b05f40e2407f80fe0e4e71492910276069c70a407fa0ce015403f8e15034e06940d48e111c2638ac70f8e1920fe16aa03fce190152049c833812f1c22190c8448e23031e01540d58e1300da465c8df919520da01fc23284bd075e0f6c7ca839280ff01fc1cc508987aa421e23d84bca0db153c2ab91031c4516ae328806d031e02a435d92370f06119423785ab1c46153c836507f8152025c2e68e1d0b9e389c35cc3dd0d711e7e21283ac873f38b42e7840d0a9e02ac232839f0f3e38441078e18a0f31944715420f833e015c1479077232e46e48df8011041d41de005800d26411e7e1d0879ea0e307b4147820f0d8e4c0a833c4191c55418680081c69de3034c7785059a2b2019a800c127025e3d5e08e8e10895f119470a84af1c521444715840b032e13e2109c22b20023d5c109503b881643e2807c3af1c4e42c41e88e151a7638a409d920e9fb7004492c4111829205140884fbfa16227b62048407081a388c7128e2d0ace3fca088c115021e04444f64e8587a63a127d6c40b1c553eae7bb805b0076019c34e874b22ce38640f28ec5041238b414584231c5638949548fbd034206742328e1124a2384a7cdd0b11a763ddc7ee4f99882a38aa6d7c2c706651d4e6d785570ea6454c9854f95869e38827bfc46f1c553dde1dc8d3a9e971acc7114f1580b21aec3e58767002a0fa2157c06f055d3bfe9268e129c1f08343e491670002383a769c015004d3b161dc853a9d830fd47104eb9a6a6385a752c001001a3e6a72ace11252248e271fc1491a760eec7144e379b9a38541c58e0981a237d67098de7833a38aa6e6c1971c551e7e20683a5074e119423d854f1c5638a432881a30b561b0c3bc879e9b5f155c1a784170731154623285511c56113420c8651034648ba6d6d30324064a222b0c5650ac1351e1e780c09a8b3d2c0564ccb999637d41dc90c499970ec41da8e0892f338dc76984a3093a25e25cbcc931aee332a58bcb17172e0be45ae4b09962e0c0417e8b0888f311e423a86009a8729945288a5f060a29ba532cf1514ba0be4532497192ae3b044b8495792ae258a696ceb91dfd2d5e8728b569a2b2c541828b6a999714a42af4cc9826604e409d8e8a92b30bb44ac4cbd9fb62a1265dc4810c0132e64a489a501ca291a65bc2c9043104b60968d30996310643c44caf80263122640c517098131ee026906092b344440d682de92af255c4ac4c6f8bfa163c0754c4d85fa150a5dfc2fd06022c1a52ac0d702dd27fe59c8b8905f22ee24fecde717c927ee027911293db40ec0a9407980f201dc2cd48eda1ca449486f48c980e601dc964485f9062136c96588ec9003403c2d347fb80e601dc3238244845f08bc1168ec48fef11446ab474d84b638fa1bbc15702b20f8a04fc09f06ee3cda3a4c07700ea09ac88847479f323a9237ac6f50e8e350c1158d468e8f08b41178dae8e6701dc03a82eb243d19f633e874d0d351bd66a28dad04623732347c07900e611041ff467ba4563d8c1ff454393d213fe26d8b7e897f27fc50187df13f912965d784db13ed122626d8a14887f2df426c89e8887310e45c684db13d510e626c84d713d910ce4fd84db09b22efa1f5c3eb099d0e8e03b8079071d0e7617e8e551df9038612f80e104f90dc617e8f951df90a7621186a083df180c61241618772336209bc56f0b1504b61dc8d2281c7079410740478c2246ac48b40258bce09ea009c0131002123c30285ed0c0e17c497a92f1004a011c09690590946128407180e5140a284c2be81370b0e285c50e8a190a52324c3e187930aea0dfc24140e3a0b20a2c30392f10c0a4bd44008863137a217c5668ad701c6037c2be813715b62b843fd860d0a521ef43e1878f0f26161c56e859f247e15d403d855d069e1bd2096c0130c0e04b44aa41379cda397c1938325087d04b60098931025a136c4bc412d80260094023848f055625b482c860725e2181497a8649205a252411f8211025a260c413808b12cd04b673687311cbe1a141938b6c817b1a3c00b4065a2aa1512023c013004a181c82c8065008e255409684a1026e04e456b86030c0e0b1455185f30c92312c6278ebd068a39b41708c5915c20c145584065a0b224c409684a1026e04e450989d50be6) (q (ReplayFast.packedGroup 6 0x142688484819eaa3862221ce2b005e041c1d3854f074a119407d8e11016e068420591b920ee3862083ce191a76041c88486a30d92454c1d7841b80ce0014104410781f6384408383e9834238aa1acc3d31c4d041e07d8e11016e041c173cd3b07aa4a42164c4211c56133471242a5851e082207dc0b7005e31a406880d301aa384c03680fb1c120a94716824d0496387c70d8e19059201641ac82e71c4638ac2848e250d36104434042e781f60a947168e1d01a2384c1268e1f0496386c1648e09016e34ec17381271c7e05149078e150d3a1a8c19b86d10dc6071c26b816485cf03ec1528e2d1c320fa41258e1b013238741268e1f1ed60a2c0688e130592034c173807f0246385c120822b1f12299419a83371cda077c70a43e981f60a947168e1901a2384c1268e1f0496386c16481ed0d9d0d6607d82a51c5a38641258e1b049a387c0688e130a9e225a152ce191c56106469d8e0900b20344709806d232e46543ec915300fe0a947118557004e1f2400a800505160e648b68465024e048a152ce0901a2384c03680fb01560354069802f18d20a941d787b8854b45ec7e3854f007a1b7a08cc3af22f503ee0688e131bce00a4011807f083602b408c8e1521620a94716840d1c320344709806d01f63ae208cc2a51c5a419c0688e13032203ec1528e2d1c32016403687d90ef60fa42d640fb81f6388c08c8e2508360344709806d005e153c7f983a708f63b941e98e291c56388471383591a750fa60688e13032201b420d8e1900b21aec3b780fb1c460a94716802f07d2153c2cf83a7075e0f4c71587af1c4d0fa670c841b01f6388c08c8e2501aa034c0178c69055e386c2c98601090215a41d640fb854a38b4014802300fe106c05680fb1c3e386402c80d11c2601b405b8557082e110c70a819124aa1f643e491330f9645ac3bd8e2b051600541cc85ad09d619346d7816482330a947168029004601fc20d80ad1c3201640688e1300da104c08c864d07d2388c2ab84431c2a06443ec877b0b59110e8588f770a7634ea1f4c11908360354069802f18d20fa41d686230ac618021f4c1190c9a0a9471684131c3201640688e1300da1194715819d099a49543bc84fa82330a94716841300fe03ec70f8e1900b20344709806d016e0fa408c83331c560b1c0ce86810d350fa61f48e23054a38b4209807f083603ec70f8e1901a2384c05b802f075a153c3cf43e9854a38b470c855714610a9603f80fb1c3e386402c80d11c2601b406a80d3005e31a432d84431c4a32dc15286dd0c02163c6378e1b051604640f68f6b0dde46fc8ce875f232e08640ae83e8854b196c20d8cb70b961734634807f01a2034c06a80fb1c3e110c7128e13016e0a941998331058e0cd470e82550e161d8c6584cb798d201fc06880d301aa03ec70f84431c4a196c2a78faf1462388a221c58d0b22110c3004a3180fe03ec70f8e1901a2384c05b840f0f3f38ac02c806d033a1f2492a828b22d60ccc163869a8cb703ec70f8e1900b20344709806d01aa034c0178c690c9a196c3008e2b033a16347128411099a495435d87790ece13ec23283e98a6e0fa43cf83551c45110e32d82a501d5106e07d8e1f08360a8471b441b880a386402c80d11c2601b43ec91970d76454c8ca8767088638b451884210836388c71385571da61e6c69d4a3181a2384c5188e1899631a6c7154a319c4a101403680590d761d9c51884cd1c5528c620283e68887101421284231c4638ac71284cd269503ee07d80d11c26066c70c806d01aa034c63484430a9e3ebc71188971c3616447158e25082a133478a489783da0b248cd86cf8dde467410c444381f60344709806d0336386402c802f01a6035436e86bb0ece110c8b580b718d238ac3678e25099a1a6c1648e1b0b1e18041f483551c4612043cf46cf9c2601642c886cf1c351b766348e2b082a10447118e250a131e7c2c68cba888703ec0688e130336386402c806d01aa034c0178023005201fc3519255080a02b47158c69081610547118faf201e4c2207dce2d01a2384c0cd8e1900b201b4284906724aa465c3bc919501f611942218e230aae28c41cc444388ca0344709819b005e008c014807f08f638ac71486510d86389c2218f6281f70344709806d0336386402c90670d761d9c3ec877b005e38ac36e85571c463fcc1d48e851c4a0f3c71384cd01f6388236ec6511fc514267168e1900b20344833854f1c5a384c0cd806d0fb21dec83c85ac87b31a6c7124393834638dc1508e1e86b30154282840b0f1247f2137c1972075071613780d51e4d01fe69d8359075e071471383931c46386405483c3077e38a47108ee51f6e153c2b3846508f638ac7168e11040a01fc1078f511c3e06b47094359838a389c7d68d3b0a12385470c83d900da00040058e13035606b47088e1f025e0d6481a43d987b238640c7917a8a130f6470c818f034a34ec709806d22f50f6669d854f0726388c0c780a90a120e9c915835b1c4a388403883d88a13153c1c98e230152142436e86df9dca388236ec03d196d14261c983d51c450f6601e8fc68727071471383931c22069c70a84090356384c036818f1c3201643c487691c56142490d8d3a87273dfc0e28e27072638542048f531a750e4e0e28e27081238640d281a91c2638ac70f846f246d081620a83931c45) (ReplayFast.packedGroup 6 0x49c07f8f568a1315b42218e271a76386427d81091c5a07841da8e210bb214247ae92788a13049c013807f08ca040428445d99c32110c71384fb1a7608348b3869d0dee1d542b681e1077638a4013807f00c6001c6e683991c2a11942c985ad87d238422c9c147023d15b670c84431c4e13ec69d802700fe105c07d8465024a047c14581271c1d13ee2ab846881f703ec20784fb1c4903ee2218e271c3203ec23444fb8886389c69d84fb076a3b0227dc4431c4e386469d853b08d1105e2218e27082e11a60848e2c882f386470884171efe03ea221c37f1c3234ec03f8ec508860ee42048e2d09f6386c03b824b015a017470883e908d215ae02a8789232e3f1c35a869d237e00149078103041113ee70c8d3b1d8a38b41bf844309f6387c126856b07d2384475380751be915ae70c81ed00de102469d83b900aa009c03f8789232e1ad434e91bf08ca483c10481270206142227dce1903da01bc2048d3b07720154013807f09f61e248cb86b50d3a46fc232920f0412049c1478509823e384227dc4091a760ee470c802700fe067c70884fb04121bdc8b3869d00ce483c0038127023e11947d344fb833e38441458e3687270e4c0d08e10892b0ee40334481a0023852101c1e50076019c10186eb0d49038e071803b20b111ae093811c8887388c70b8fab1a7510de0cb8e1487b3009c03f91bb237e483c20d812725220a2c08e43ad86b610dc2e78d471c590d9e708819f1ca90d261dd83c11c4643d471043338a661532084c41f1c3a0ccc70a8d3b00aa386470b81091c5204ec1d6920f0d3a470c92e8348821334ec70b803b066638542ec841f004e01fc63483dd0c8604241b38e2307b2110c2a780670b161a7429991c3080a49747088e1b0f6e11a62c880711c490d9e2b38ee50182162c1b3854c8887190c013807f18d20f642a783890b1614cc2028e11025e4d72202c149023e047423b847d1db90f660f2802700fe49648b3869d241a049c09790011c220a8408f8e1f08ca06540754109821238aa1a4ce2b1c3604641a44359a542384a199c4051c520ccc1ec8e1b0d3a0d6470c44058166176420f86b887b334ec20f83ad00ce00ec70b43ad87820eec7108e230ace3b921acc02700fe459c7b5828b071638441478e1f049a0d1481343339a7602cc20f807f00ee092c5b68b4900be00247088e23092a38a4948846b241e492c7de834886530d6c6a3420582ee384a08cc1972551043619b81c68213105471183d30409041e2a78f54804f041c7118f991c5638640138d3a81f7155c075402781f638440d081071c4611bc07585571c5a009c03780710692386a013c0fb1c2206840838e2308de009c70980d7016e01fc3a791b9024e04bc948828b051e38543218e1f068a0b141268fe5065103ae8998fef0731009e07d8e11033201b402b811923f6467470c8109051e387c145810d02aa00bc00e8023005201fc1998e1b01d638640f680271c5a01fc634865904320b1c19483410c950cce0838e2301f638440138e2d021a04241458e19051e387c715846f033201b402b81190d761e048fd8763016e0ccc32684fb099a0d262c88e24866701fc1998591058e0f6208cc1071f32388a075c33304e203aa084c1070212388a086c0271c5a386407d8e11020e388c1268e1f051e04267cc8108804f041c71184171c32155c07d8e11033201b402b87d90d76454c3aa810d004e34ec00a80050732040c8b6410d820e388c20b80fb1c2206640368e190aae1f22084c1071c4603ec708806d033202dc7bf91b8820f386407d8e1107d2387407d8e11020e0a3c70f8d3b069204342a780b7005e0eb42128119068a38540978f552212042423283a5075e3a948bd4119821a0eb42b5856d084a0d242a78d3b055e386c07d8e11020e0a3c70f8359051600bc00e8023005200b403f8c69065249343f68e13074a01b408c43ad869204342a782af1c3603ec7088107051e387c1ac828b080a3ae41d6806d066a3bfa202c10d0ad2158c7168107051600bc00e8023005200b403f8c690b9e389c742845d0fda0ca4199910f1ce10eb675c8255001a3b9c386435984920abc70d43499a7610140868107051603ec708802f003a008c014802d00fe31a41a4812f20ce3854716856d0ad638641478e1f049a0d1405683290fda3efa1a4c349011e1014086854f01f6384405b802f241e0ebc1d284650a1204221a4c08f01f6384405b869d0d820424232834913da389a1a4c02f080a02dc04780fb1c221a74360810908ca0f4c1d242e79c3e49ec70d410d805e04341d383591c5603ec70881a1081634ec017810d074e0ebc1d6846501f6384405b82e702121d3c88480011f490b9e017810d074e03ec173410d820e03ec70880b7013610142108e2b1c4a38640d08071051e387c086874f024e47cc69d812f1c29043620e8e2701f6384402b84051c5606842108e2500e21e2434e8107005e11940818469075238a41e68e211eb234ea083c0fb1c2202dc0178107080a10847158e25034201c48dc846508d238a408683d5075104360838e2b01f6384420281a10842389403880570fb2454c2a7820d1c31041e69d84431c4e00bc08383a508ca0e9c07d8e11016e01fc63485931c56068408691090902049c0978e15069246c2240c54f0901164e0178107074a117488580fb090d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384407d8d3b21621e7470a400b84ca3f92000ce190002001c70880fb013234ec013807f1c2e0794007869d2386459c104828b001a38741098e1b00160d1470a87b700da0d62005cd3b00fe385c0f280fb01320004007869d22ce0824145800d238638741098e1b000e3844005924d1eca0664709400d800e384470b81e5001e1a748b38209000234ec02a812f0bb238543c483450019003e70b81e51a7600ec00080071c2203ec04d8c6900c6019c948812f075e38548588205092a388471181251f6e0d6c772846508ea153c3dc87cb24d241da006c06f00da003470d8e130af20822005c0071c2234ec037806d011a386c709857922b9000670e80fb1a7601540038e111c3e067c0059197237e45f43c4869d0002026c00a8e211c320a3c91c87c908360a94007854f00c2004424a92fd1c4611940e740159a7600f400a400b8016385a00ac0fb1a76009c03f820500c642c4240400b80e238940058001000e384470f819f01f634ec0838e1521623864147891f06ce005437991671c42442434e83db25fa3e6c2328f4a820f34ec0368e130016001c708819f004e01fc0978337241a1a74351816f0e5e1b0437182c71c561e8483084e5061100060008e18801f001c70880fb1a760154013807f2162385470e90471ebe12e47094001800e384470f819f1a7648e414580071c22387c0cf80fb013634ec948812f1c2a42c400780151c423edc71183b90ad600040068eef00cd005601e8205077e3f1c34e800d22ce0822007cd3b01f6001c70892911c3e0254049802700fe11943169237041e0a9c709854f0bfe09ac0bb800f099e4ba41b183cd00a23b52007d215000f044469d8e1d000e388c23d8e291c56003c34e8769002a389c20583c30a0a08141d68e20802b03ec69d80b31c2a04ec2d5400f8222001c711847b1c52386469d80fb002a0f0c71390b1001e38541a486e30276041a00ac111000e388c715847b1c5234ec70c83d90dc21db40078e2708161414218400f8efa04440038e231c5611ec7148e1d1a76119407d80550166385409d81970a0e04640e38e25066a0cdc70f82a11cf6193427c841907a638b42de922a800f38640888465000e1a743a59167001e0b2427d9259002a0e52164c11108ca001c34e874b001e386407d9167004e389c05a840907220054104828b0715003e003869d1c3204442328d3b0772389c27d800f1c55001e69d802700fe001c08e81271c7e483a003ce19022211941458e2b1a7603ec20a82c9032e38548588f77092a106c0038fa70ded0b2669d805501d613ec71383b90d6a000424a400f882a1d2c07d8d3b00aa0e5c1cc83b9001e42c421b87888223009c03f811081f703ec092c3931c5504261ad83a481f70424713812501f6388c02f8e1d1c3234ec013807f069a386c03b82c91c4200f41df82051f8e3a9434e86a500e200342a791670efa1c44712922b1fe60824210828b24f602b470f824b051e38b47089257023a0e2c18084ae85930d3470d80770212389c09280fb1c46017c70e8e191a76015403f835b0592465c0388e25084249ec0568e1f04960b9c2a7839f1d4a0ebc35942e781f6388c0388e2508423b92164c34d1c3601dc0848e2701f6388c02f8e1d00fe0b9c16483a724f602b41d28e1f04960e7a164c2e7237e049407d8e231c321084712807105920ea42a78eb8859334ec02a8e1d024a386407d8e230842389403891fb0ec638ac95487090212389c2128e2d0b9e095419a80ab069a386c03f846507ce387c1f4864d06620cbc14582c705b608247098011059205921f4ce1d1a76015409280fb1c46108471280710d761e0c0848e27084a38b42e785a887cf387469d8055024a03ec71184211c4a01c435d87811c564aa438481091c4e109471685cf04aa0cd432892070d8613e470a8e2909fa0544757434d8212389c09280fb1c46387470c8d3b00aa01fc03781ed055e4ac48cb854f24021dec8dd82051c420d6c1739309074e38b405585cf229208642d4833505fa33e470f42e79a7638640848e272376081471080fb1c460ebc1e683d8840b00f41df80668213042407d8e23083a017c69d8e1900fe0b9c221927b1c3608142a790f51c4200f41a68761237646fc03185d91ed50d3620b80fb1c461074102854f074e0d341f48e25024a0f92102c3e91c4a03ec711841d00fe017c173844324f6386c70c81ed024a009c8cd86ef233a1d7c10c82c707ce130c0ae820485cf0fa4712807101f6388c20e812500be386403f846b055e11a4173446b87d238940388d3b00aa049435d876701f6388c20e84170a9e0e9c1a683e488d3049470c8d3b00aa009c03f87cb0f920014145828f22da11ac70844439c3e068c715441781f60f4c71143e981f6388c1f480fb1c46153c1e98e2d082e387c07d8e230d66049470c8465041e384423f8363083a34ec63487b908863d543bc85508887009c03f8127053e047220bc0fb1c460d8c20e812500be34ec70c807f24f6386c1e98e852456153c1fa919b055e38848b3803d0d3a019c1e08e2908f616b21f4c3d3245507862b3929a824b38ac205841908d2389a07dc02700fe0784047841701f61194088c11f022204920f0ce190886389c27d8d3b004e01fc0f083bb1c5215b4284828b07d2384408e8147086e38aa1f4c3e90ad91766145802700fe) (ReplayFast.packedGroup 6 0x27ca449c78313d11f264a089290f0624b226ac0f702aa13544aa89830f06259a26ac4d50f672b840dc877d8d762ac226ac1b909aa44e435d87171b8a1f1c58182570e8618b419d82f7054d135696d8b8880a31dec176842109ca12b417984a9114a03dc835903105e2116432482c5242a1ecc21084ad05e6116417680f720d640c490a83630c8e03c426a80d71daa1df41fb83f500a1139632382ed090a10863bd82f105da0bcc27284208f732ab48e98a9e89cb0e043fa87b909b600544f484e513ed1ee626d89bc88430bcc56b82ed16fe108431682f10ef60bb41c087f5175e304c5978bbf01ee05543e044b982fa0cea210c45909a21164176906b091a121c1ea8420892b18345cb4421892a116426782ed20d612341b1842100be121c247815505e20e0426a82f30c921ee412b8ed512ae18e43de84b90f92150c3c184a48f93123c17683810f9218e43de872722be0844044824089731c9c44984b9156e3c4456249578ef600523e4cb9509b627ca257c4db13e11256176838108b241ac243848f02aa1dec179849515ee12bc57c8aa70f922ada257c2ed07020bcc6d282f305da0bc425c449585e20bb43bd8381091e125460984af172a2f1c5a98f97117f449487244af8a861e0c3e48b14892b0e04261846509b622fc4f889e1140228fc2578494917f136c45f86110c6e1ef4393895713e63e5c501495789b6474c6cb89e4917f273c4f1878313a1225e17c8ff88973136c4db84b91371224e6d28af890ff0bf417c89e290fb35344de4867837a3bf23fccc4d09491fd66a08a1c8ef70bb42c4877b0c4215ec97447d183721d323c1c8bf0ef10e0622c86490c8e0e043c1858d099d1c2e20c870a8d771aec89c47c98c2e18dc3de80f70e4e3e0a3d8c9e901ca259a24ac2f904c212542d344859fae40c428e844109091e860de90688f3f182c79f448588b203dc83584848f3b05e477e479185fa1f3a3c1c45901ee18943308905035a29523bec0f72036148a3bdd06b01ed1de617e8f848edb16f42cb447188a213ac238400f8166003a3b3c40f269508ce27e82328727199c1c94593834e164a3b1c1791f7110de33484368ec3183c6ba45ad8b5a39fa3a7c67725f11c2e6b78f08836b1acc0da83fe8e0f0664805417782ee332c1dd83b7076637ca0bbc1770e0e0f041de8dfa8e0f42fc1e18dee82ef05dc86046f38cde1472375c6731a4d1b8618287f88dbf098489346dda52e18d2367c59f06591b3609384168b67167c30985b28d9312cc3fa46c785ee2d02007c41f001d16e635c84450ce6072c0e885b90bbd1b0e02692fe8d77478c77e46b98ce634f20bbc17721a11ad61be804d07fd1a6e61c815b147d1a06035805526c9196e0cb81950f9d17861f884cf08c203bc2ecc04f0ba7012c97245c98a52194c2e3cfd90ae916de2cd85950496172a177c67705dd16ce72485d08277167c09d45ad8b5a125c74445ad92e6126c5ea45ab80de471a2d4c04f06f915e615882a901e115b62cf87df1fb215721e6c103079915ae11281f48ab31364539449fa25e0a5a249c493093e162453845518b3e3702284c4db1349124e27e8d91150a488c249450784c21ed224fc49f093a2a1416189488a0b15ec5c1402583fa1e3c38a80250a8d140e29385e125ba165a27dc02709f317ec8e744b985fa44e43e787c70a0612e2272c2fd0c1612bc32b87cf0fb6143425cc7431df912567e487d30fb61c543938743092a477a257c50301ee05541b844959dfa417c788448185fa476223acfc10b3511ae00488a5065a237a234c12f026235420e1c1930385110e07289f6886f188c2e3865c884b18348d6441b80be3bd2001c4130005105e027886706f9010e01b8041008636ca016c01f005a03ba053c099014d0fa650b897d01ca2b6a1f3c67725d90f963e8866087b3357c6b0822b1ab50f36072813d0d9a44a2122c59b07f209121d6c5ed09c10e9601882270496028a1cfc3f11ba10e5e29f8026872b08841768244872716c432f436785f20d660dc906886a3245c896884c869b16d42d9434985e609a4144433d84663002152c1b9168108ce30782a504661cc45f9432f8c8e41d2119c233054b182c605427b85e60a22119c27b0b6e08cc1528c0085cf374c5a042a58cd2171c2e48611054a0b9c736832f10fe21f458983191cc22d62197d2c317590b9e152860f0c222cec9618bba8593093c19e8e350ba50a962ce8609054a109c2e887ab0f621efc3a18e691ac6367434242a58cd21824734851d0a460bdc247828f83662d0213dc60d180908ce4498c32842728640728adc841f28440728ad4841b110420141cf84d63cba0bbcccb077e37f20b7c5370a66162a09dc5290f21049612c8f3c823308cc383827a8223181c7a341078b3a3ea207dd01f23a60854046d1ed02c501fe18282610206126c77b40618442166a013c3f10b3500566aa8a1a8023102c0d18788801f093494e400d92ae25c4180830512c9001e14785590d8e0832001c35107c9000607d800100063eb48584003800203ec05a800d1c4a38547cc8e23000e384469d8e1900061a74360916707a61acc91584650a9e3f6c3d0400d882238aa001ce151c32001c7088d3b025e03ec05a800d00023e647118063002a0f4c0018e2121ea06d42a784651eaa44243d0400d80020a2c70c8fad000e)) (q (ReplayFast.packedGroup 6 0x14fc0fa466387e24252328c59d26c1127e24f833a89cb1364576442189b62bca1b2cac31372056c556432f85f21c9444b420f847a15341fc859a833718941ad928b074d046e2de909480fb06a4536406989ae24d2028c06900a235f2034c05108ca0bcc17682f109fa01a4247832f02360d940cd807d05f2198c27286510daa1c9c7fc820f14220be424786d50e4e3fe421084c510011086247864708411946323848f0d0a139450e8647091e1a1430882f90d8e4b4a107c2610c223d840ad8179041e0e74400870b256d1396323848f0d0a1394614842106e2200432884c51459198e0cd832f00fa0be4130864705e20bb4034848f02361a141b2805108ca0bcc36484e504fa1c4c876871d23663fe428c869b0c2e1d3458685a71e02106409886628d93066c197807d0c8e01a424786c88dab191c365c73d08420cea364c2f9084241a2173c4210e2d066e19782f302360bb4178805100d20b9c323848f0d0a066c323848f0a4206cc35d89d5165a056c1b846858c4a198434281a907c91b1e3938ff902b6302a1b2c069091e0bc4324864706c91aee55284d913691a4617c90688d0f01cc120465182b63022327c2fd0c6f0cec8f191d482370ac408d44f7930628740728ae0823718b4034848f05e2191c29084d5023606a47ef82a689cb2bbc26c89ca899b13944e6436586ca14721c0c1b9199235621b2c621028a122c7ef8364828b14840a281a709a90d961b283d30af63d8a197c2f100a22eb41788d8c80fb0144176843e80d301f4256864700d21472173cb0509b2273a0cdcb4d09b2278a04ec1a5249d01a603e82b100fa12b41768051013a05cc0348fb1024e13f423282f10c8e47747da819b1e0607440a58145251a3f1424590ff1e463aac79682e71e12015c7e1917d00e210448cb419b88ca08a4093819b1f3e052c0a28eab1e5a3654937915b17f9066e0ca81dc813b12b4197406980fa191c2569075251a1484806815505da0bc40cd809d091643fc1c0841d05ce4b9c03443e187a6030204ec115013a0244398832a87034a34245841d25ce43fc1f0859a833701f432384ad20ea4a34290900d024e13f4232819b217606740a28f6d091643fc38382e70d9642cc3c084cd082213d2173c6470c6d066e0cd807d0c8e12b483a928d0a42403409384fd08ca051424590ff07020b9c27b8637a3020d8c364821d0b2e17047b144f79f0e380c7c5905c87033e447068f8b20c90b9e03684cd082239147a880551b090776128870f038d069643f8a03060a27420b2c20f12ed01f617980f109ee01f4173805108ca0bb41788647034a147429084d5034e06a40b2863700da0e047b681dd00ae02fc38383f7047a0fec88490b320de408c85381e70d0d0e0617882ed05ce13dc0d286470a4213540d381a905e6014403e81651fbe19341c046379fbe19347da8381801a18b415341658c8e148426a81a9036603c40b28fc51f6a3aac327865101ca1a441ce8ac082cb191c29084d5034e122c0d4818f0a3a03c4232816502b6083c77d82fd060a2c4c159838082cb1a4477d8e9b0c6e02fc5b4816506021b52348c0e5156118de78e8e9b0ca2133478f8f130b220fbc1fb8ee9088219ec2a790711dbd13de03e82e709fa014423282f305da0bc43238637034a148426a818f034e06a4536898301ca03c45dc8eab1df63a6c78e843f05f2056c981869109ed18de03e82e700a20bcc17886470a4213540d48a6d09cb1364578407d85e601f44de44d5a01a491203ec6470c920bc417682f305ce135449881a50a3a403429081b300fa069c0d4848b08ca03c427289f706fe109c77e82fd0e9a1cfc7b6875702560f4c1e38a0489cb27943d88e9b1df63aac1808dac89ab403429081d7035229b450e400f8cc2397c0078684884306cc29042e780a20bcc17684ab08420b9c26a89bd143624c421f860b0c6e1ef438a91df0f061e44262820e89ab0b9c21084ab05e6014417684d512aa06e43be8ade89ab13540dc80e50e9a10fa26ac4d520aa1ec43c1815b12ed13564c08fa112cd0b9e21084ab00a20bcc176864705ce135427282f71cda136460544e589ca25dc4c0896702b63e1439487bf0c7113960dc80e509ca136460444e586761cf439f87150f7e462a26acae115be2554312866103721b1a242c1b922f10b9e17989bd095612a43cc842105da191c50e89e9143624c441886250cba198412d824d05ee4b6c17386370f7a1f1c393874305960cec10881b30252148c95f8241083e2754058832701590b9e17b824d106218444ea832705cd1086255805105e60bb4178842113ee191c5608bad12da2ee45b380e50c4a198412d815b23be0bdc8da442185e20bcc176838189aa27da028c2f305da0bc43bd8381084203dc0288485034a123c2728a03140227944dc892f04b6110c6e244e5891e0e045dc84d592da2b045b3879f176d06963248647201a14840d2807c890b0bb42108647095a1212028c42109ca12b424782ed01ee055427e838109861194179805109aa1aec3d9895513061e0c3d847b381ca1eca35dc7c90d761ec43c18a1c89ab014421084e5095a123c17982ed01ee41ac0aa84fd0702130c23284d50f92224c35dc9cd136e206440a82fd0f221aec3918419036e3912449c2ed05e60e0421080f702aa139424784ad00a241ac26a889325b6) (ReplayFast.packedGroup 6 0x1743328b75071a187c65580a11cd2167425a82f712e628140dc8437159a04441648a70886f06e407293388633219418c405d97c20174147cbd909b6281202ec009071a2194147874f086e017421d90110bee46f202ed2c30cd23d3402e851c851f19a41c68b75173e11ac147848f0142148431381b30d222c7a235c6090c1a498c2de8bdc851f002443284fd098618cc3de87c70e4e1d0c2358b1f0c4e498c73482f7049a0c9c3bb828f1e9911ae130889705f24afc7b0833b017e05f40b186d109b910de0048623086e404218cc0090c3e1d743a7831920222b8c06cc0d909a501760e9805c885713645eb43918b62199c2f6865c871b2f5c26c8a0482bf034c8e4415d82ba057c1f14381801e1cc2185c52900c9077e04283fe82a708846cf806082671ad488d4107a37a17ec07e41018f52382a07ec3f1004e401c26940f58012117c7e9803281c717ec2fa84cf0b1a498a06fc66900ba1352050c00910ca003c931407f8bba38d4705405f8422041a02ec4bd0c4a014e07b8ebd25d1008e778811e80131e2c2c4800880330d3c185400981fa037c00c83dd091e03d40298009114a1fc43d187990c720aac3de88710e2a4b4200cc0f501be109c029805f00ba008c00c80e3107e21ac07e80ed101603941558009114a028444a807f0b0e4b4449189250e321a542e885571aca3c2c0998e9481c703d402980fd25e21e2c15580e310c2014c15586350f7a1c54894887481fb0af402940df81be03d615b805281c71844306888a81bf218406f8053055621d206fc78b11fa184431a87bd0e2a037c2c180e3091e184431a87bd0e2a014c41b8a33101e0af4978914301162082071c05f07be0dac2c1857d106e01ec41d40dfa5a2014c15e87fc817b03fc0d192be814321e476f409588120e42029c78b00a602542548f92812b20b407a87fd0f16014c050809501ea075c011801901de3e3c47584b1116e02f4004805f00ba06e447987e311fa238c0718f331ae63cec745838d01be3de479840e3817a23cc30687e301ea008c00c80ef014202540eb8053091e002402f810301fa21d4154886125e21fbc6ac8eb11d6e0e347bc40bd801202f403f40cf84b2185c180884d0fa61f5472787150e3e478414c40bd8f620024067810100be02f42ce853711f102f62be80bc819f15f402984650c6203d425e40bd8c62014c2478009116e01740a9846b06220bdc17e889b10e209ac828405381ea002405e8381019e077c3f888d300fe014c213928d01c623320efc009017a0e0406780f50b1215f4403892300a6109c946890701c743ac24d87c30d2a17440ef805f00ba038c6fe846f1b09038e02f805d0856415c7c0902f0206038a215c05d0a7611bc7ad41df80be3834832853b21a9033e46b857d124101fe2bd857d11b5014e00480bd00fe014c067928d0201054e2be88de820315f446640cfa51a241a03fc5730b06234a029c8b70c1e18d43e186950c620e04004807f1c16014c2c588450f62022c23580cf11bd014e03f805f07be0dac2be860f0c6a1f0c34a87bd0f1e02f407a800900be017440388f51236054c24d85450ba214b429580531bfa37246c2840902024d4a029c05f00ba014c01d80671eea1a7407e874b0f363e0203fc60f0c6a1f1c3a180bd01ea017c2ce807f07be0dac2be88070936077c3be859d0c6a1ef4393878f017a002402e80530afa23d448d885302a6151404585270bce14b4295859711520c2c10882d11b923d6c05f803b1ee901fe30786350f8e1d0c318838101ea002402f87f10b16077c3d88537108a237c2b7808b0c56226c03f887087031d6c05ec0bd11fa162405e88a505761e8c07a87f1116e028404a805d004600641c040bd8f16160c05e88ee83bf22dc02e824f1af6177205ec60d116e014c2948c930f7a1f0c3dd87270f261c742a588090856077c2ad855d0552144c44787eb040e01ec879834f00921d4c45582f904c2225c2839127018e131c05e478785f23c6486f475381ea008c00c80ef0015144e2c3878a8857399445b80f50142025402e8023003210ac3d1838183ae1e6407680e5070235aa0efc8b71926152c40487c50f0e03d4050809500be39943c583df084e110447581df094206fc28988d11faa3ffc7fb8f410ea5202607a88090fe1152e2e685410c62153c2c58c930f7a1e3c294854506d610ae7c9805f1cd503d6158800901ea231a0a9c54b123503d615c8023003203d4161880d0b0e21d445b805d02a612cc416842b037a23aa406c1b30b0e21d4161842b91fa184445b90690c6a0be43e3889d0e860cfc045842a8f9319a471947bf9bae3be46ef47b38a52381a3d8c05f0a6e16f4406479fa6c21e462fd91bc85bb180416e90088aa716542cd824b201113ae2a9833882f713ac0bf817b1d7513ae00081791ca1036e2f885f301b5137e26f84eb15d11e0e322851c8f0310348a4477da1a2173c848477b9c623bb2230c60108bf118422f8032828b0514243400f8cd2003a211c061084645a23abc1d1016908560f682148e9b40e46c581931ae11c5e09586808e1f01b488641a5812e02a4226409d813a06944f944eb95f213ac572470b88b2121a383c95b1656126c59b422f845e000236ac32b04e238ba364c039026a018a1b0c3610fbd1b1e1ff808181020ff234dc777015a074429141f5843e))) (q (q (ReplayFast.packedGroup 6 0x26c2e5453d8a7a24da4b2c9ff128f3afc17e8301160525162cd82270b29147e10683db0a3d1b864a2894f12a6251c4a186e1055d256e22f91bc92af19e4325491b8cde148236ad0b71bd60ee485643a7923637aa055c3a7261248ac05581f2835f1b5476c81ae926f3bac2ca417182e238ba49acebd23520b82497cdeb076a42b2496c6250b861972494c53d124b0fbc2cd49238bc235f2490c48707aa123209fc13f09190e3e1f7838e91c7238c743491ba16e0efc85344798ac611e2475c91b11d60ed41df90aa923742946f183b92141241e29b81c98fd20724019406980d224da47ece8d150923ce7c692851b0923be6ef909b07724242234ce3d08d2394a475cde5076237a2471c3c3077239f246fc6b325364702113c24b044d237602785ba91b736ec81b83b9205d236676f812b1eb5235646a8dc891af00bc01080ee91ab413c1da905691a700e401b800091a34a6c65548cd9aa639a2465c58100b91c2e02785a9005e03ba08ac62d095a045438548c783b2128c1c648b79aee18d2455cd9313791d6e54a8c3d0eb62642454cfd70a591e763bc879d23bd229618287de913b061c912489b97f6125c5ef489589b62fd2272c4e51391041617f81050531224e4db84d9156905e617c889702f241a2447cff307bd222e30886350f761c7413082f9053204c483448838422407a43fc8dd20064062221c44312d917de2fb8e688427084c4bf48798bf20faa43ac5731765203e8168a528fdb061c2ee41678c4a203a014c02902cd178e31885e28337066c73744718c2a11c2341c4450805054e1768152870f19a43f6437780da0dda061c0c30d0509ce0208386824b1844092422384e6088a24dc96709362dea438ce91080521ae165843e90c3136c04e4853854a25fa41fc83f17c521162518982907f125c5ff483b941e13645f94837965a13644ea48318f8e1d0c3e18695208920b649984d9130920a64ce84db14ad208612791f0902b3f5c6be44dd86460c8426e452b9256136c4ae44a9895214aa407c4a9001d19f626d898a8a57116466641d38cee074c72644a1965e12844ad40bf817e19f210dc16b09a5059e176802f003a088c295821b02ce02b2406cb09162d202e306880a86cb0d943dc43eb8bfe120a0d7c1af0915099e13383ea9017183c3088b3e863b0c7460747878e4e1d0c3c3480982b60b423a7c60505210c5e736874f062d201e59784db13a90c4687287c70e860c4420c88831cce065c8a547fd894625ea0e7cf0f039e0a9a3f8c5b90a3d16ee06680ee88930c942dd8f728877136c57a41178876148a011c2a3022e008a21ec449087a02b23f6c627064f0c9c330431d89b6285a0f9c1f30b310c6e18d831d015902161ff84cf010a117a3cacc1109b628621b9c37307f9003e334800e8daf3c3c15344898912303222dcd4f1099072622d81c88bc7178c36b879517b629c46d58acc8fd7032c077479581160e7a2f1c2b709a30e7c58f87eb0dae18448ea87bb0f8e43b438e87430f2a134446c88d5174e2b44180884d0b4e178c7808339083206848a544d1973e47543e387430f761c7487687bd0e2a0c0442685a706ae18dc2ce841909a2065c02391291bc2061c41493528f2b2fb43ca8ba28fd72e7c1cf8b1f0dae2f7c8ea87c70e860c04196859d0b3e18dc733824f0fd515662ac89a28fd729c43f581b9057225ca3f5cfa314111e5618091d5065a1f1c2ce859f0e862fac7338fa3049e29d2268c4d10eee2912268cfa3159d0e7e5f0879509a228141cf87e3891e1baa268c6d7163e2dd489c87bd0e4e407c10891d302aa1eec308830521da0e34268844f0a06141a3d8c72702fa3fe23d1c1b30d711e6e0be90688f330844281479597c20e3402e8be30c162dd458f8bdf060a1e2c39687db0caa1f7c2ce866317b91e2e8e9901f0efb055410884fa8ef714dc01346d780ba2f8a157c30504c2182c18890e5117a1ef43dd86d7032e1c9c38e8419203e0abc14b4777849e399a2dfc5bf0b8202b2164c2c92129003e007865c8eb706e42ee47538c8e197a091c1a7024516e604d80a903ad11866bd8fea8857187c0078caa81bf093c36e405d80ba037c825805d01be380406f82bd17aa16b44b98be10c1e037c5f082b725862b345028125163d0fae016828881bf037c2c283ea879b06e41e640df851e01741f588cb140a10ac3338d790aaa242c2dc80de80130024230445f8012117a007c009001d1d2e004877a8dab002436a45b9801216e223ac00908e90d260048348839300240e4434d80120d32368c0091a891a6e0048ed08d2300243f6463380122db2111c00904450c5e00483168adf00246d4430f80120c3a134c00904d1152e00487768a5b002476a4271801209c2295c0091bb5144e00492e689bb002494c44b1801242f2056c009015900ce004803288d70bac303920a87d70a3c5ed8b9f00ba0fac23582c312e511ae3018a050cd22f7c0dc82bb159a03948c38a7103fa34fc2ee43eb8012281433488cb17c211ac566902d14e20bb425884d917ae35e48c3844b0be617b41f587950d3512c6334890b058911ae30382eb05210e060de85dc8143002430f84ab07010176050858500b90e7e26d8bd8863340b456642498b620fc41cf936103e617d4124839285931acc2b740a1871a01740508319051d02861478bdf173e) (ReplayFast.packedGroup 6 0xaec15c80971a5a01fc5ce899917a62d8c13080c51536468410882cb0e4e1cf40e4833a80ff0adc15d80cd012e00b42c1857306660ae403f40c5849e390419c903d1baa42043a083b90d2a14ec705407f976e34b41958533006a01fc179824707f216dc05480d91b1101fe03f824f1c8240f46ea90810772282c29d80c480ff2a644d8859f00fd025e07781af056e00b42b98ddd0c6a1f1c3a187bd0e4e033415c80972342084475a409792ca025a077c1af056e0aec0168573019a160c19982b91bba18d43e387430a6600d40778257091e16b4139887904f509ce746824f12ca0ce212bcddd0c6a1f1c3a187bb21da1f0c34a83a30a660dec1ba834904e6382c328825684e7350c37087df054a26b212bc24f23e210fa077c533006a181c02780ef11ba2594064862f0bc20cb42ce8fa9091608442478936835f06bc15b8bb8835f0adc06682731b1d033615d8257184a095c016800b056e0bac132858306660ae45da80cd17e2265c2518997009e28f414282a4819b0adc15c802d0666160c29982650ad6095c15d85730016013c13282eb019a0a1419640cd80162ed4027826505d60e8c29986070b3a47042b7835d01960334170862f05ee06bc24788531431095e016833300160adc29982650ad6022c2b982bb0572095c61482b705760ae401685730666022c005853304ca15ac12b8289055e0b7c70587a721da21345ad807f13c10b7e15b82bb005a15cc199808b001614cc132856b0572095c54242af8b3e3082144c2b705760ae401685730666022c005853304ca15ac12b8bb6850b0bdc3f582e084af013c1d18ddd0c6a1f1c3a1825717720a1413282eb01960b8417b809684af013c13282eb07460a246ee82570c6a1f1c3a1804f04ca0bac2ce859f238215bc06582e105ee0ce41278a8084af013c13282eb0746095c144c32d05ee0b84065828586ea00ca12bc59f176508060dc8a3a839306e451f407f8392258403f8a5a83930c041ab83610fae06e434a8e0b12a10316542898100ff06e403f409992d206e44f7409786720cec1278953037226ca016c09703920adc15d82b9005a02646108c291a5a0bcc61287df0fa61c9c5db8b8706c23dbc4b081b913c1026601682f3012e072415b8ddd013218d43de872717722e247b78b38813307246ee802d012e0adc04c80c50b3e259419640c5856e072404b802d05e6377404c88f5101a18d4782832d0f7a168c3938bb30c6e065c8d0821117063dbc90e8ec7111213140be80c50d11026615b8c1f176a06dc31a87bd0f8e1c9c3a18098836f0bf41808b0a81330bcc11482b9065a16945c28f6f23e23bf4446889112be06dc8a5402d8576025c0e4802d056e0ae404c41f396e6098458e40998402362400a83f108821b1c04c809b03e508066ee825704e618d43e387430402259459c8bb9184641a403d81bb06d647da139c96504d30cb4133c59d0f3d095e6c38ddd12ca360c6c78837087e076431a832d11161f1c49b82af0e8635742cf90170671025e045802d05720aec15b800b04ca0bac30389570882095c3f58e2f05c20b9404b80a90f5a144c28f4257809e012c1064201946e1d6c5e441c98afa00b20bac2df0662010e16f81ad05c900b615d802d0b1500d691590830b2900b615b82bb057219e401a802d008612f49118d88808712f4314800b12ca010c2ff825702ea123c911848d01f24afc41b4175801612f44b280430ace002c12b853712ca12f491185970422123c31c886b0f79010e247853700160cac31486070512180423c8ed70fd2191c22c88f90d6205d42e080430a4606cc0d8cb411b1d010e28b81b10a9500b601a8679056e0aec15c8287050a181c38584bd005a0cac1cf896508f23a44475402d850e0a1439984bd005a1c2c3038907009621c201ac679056e0aec15c80350016072414185fd0bf217fc1cf89650656153c30392d90086091c04482690402028c2b38924840317e41fd841b07d6259a021c0430aa50726005860705120bcc195839f12ca153c29b83a5008642544a285650182007c1af892480870e7c4b2832b07e2010c4638d8880874124842902303ca49647a28e7307ee0fe41d340358cf20ae415d82b7050e0a14303827704ce1c2c021832b073e259449285630ad216ec300801b006a012c0e485e11b110726195839f0e162594492837f11ae17842318247039243dc23f88c7084e0802021c28704ce0a1430382770e66010c3858d89121a174c07a4043811614dc268870b0c960724213851b008605c602591988087022c26889350e164b9446381710fd638bc0c782730086396c01d8d5082e3022c00e803502e2063c139c20106fe23541e3907d076a39dc1399028878f36ec6ef82731aa1080631c87bb0e3a1f0c3ac83c703b237b423484610d7a08c435686af14a61ba438886110d1a08047f0826320420a5a0e4c40302ee0ff402581c90d6519e615d858b05760adc15c86790c0e153c37382eb0c951b9e4bc84c104ee0cac0ed8965209242147f890231bd6079401d92590dde459c7a286e70d3a39cc10086c9241a08a477d812f0f5a467c7b6453d91c63542055d22b015600c429e492592e224944974971a142378c1dd90a692cf16b436a49379b1e20dc476843e924b0f041d98de490d71c9c43543a5874a24922e5cb95178e0be45a9409b8132)) (q (ReplayFast.packedGroup 6 0x60c0e686b883ab08847d185c102e907360e681d4873b1ef43e387150e4e1d0c3ce436784220d9a1bfc66906fd0e0602882f486ff0e1c31382010cb9094e31385bd0afa094a1b3c59d20990d6629b869a8693209c17e87988623271c57d8a4b07022bca179cac1205a29a2175c211104d0b8602382591d1e3c042d391170b4606849a942df8a521fda13dc27b023905768168098821f2b648948b30818714dc3b6409380da057202bc0570185008e0878022810b024c042420f8a66083a07ac86501e90b3e1108514859716f43e442c98cee12b495a42bb89be451215cc26b0dae0b82157cbab0f8e1d0c3de87270e2a2ffc5698a0f0f3a2dea154c1470a450a9655e8ab906ae2ab20eac1d5069902a61f880610b6e02a406c424585da08841224289804e0a1e10f895a850b49c439a41dd866e077213dc45d0c4a3a7c4824273839607441a6409b87e24d842db809b083e1b1a132cc1f17f60e245ef4257908a2f8a129c537059109262cc82018b8a170c05641f38c22098495e41db8a1229f20e4c4510fe506fe2de873080170aec00541bb86fa3cda016c54b07fd002e00582a9005906de33385b1257210f42ef41af87fe1b0c291400b801606b600a80691b1105ce2498a9282b312cc0074131898225e46b54111a392198207fc173035a1982005c2b90c0e002c154802d05e60a4446482470112248c40a834881fb08bc76140f78a4e463a077c34d0b2d038e01983f308e9033631386670b621972062c60f0c1a2fe205ec36b084e446a055c59f1c1502664d284d914f5025e44783fc806b225c3be90de8017025c154802d006a002c1248d7c812f0aa4016803500ff199c2d891da806b0aa415b800b005a0ae401a86070cd218c4148828700d201fc24786851d261c1c24d888b03b101fe034843f106e363c0ec88ed117a0be4130821103724afc094812f07b22692034c0e3237a03f42fb4035856e0aa401682b9001635f491183f10236202c2a184a5100e1e5417c809700fd002e303802d05d60a44175802d0c0e1b6413282eb006a0bdc170800b05721fac2ec8d7c806b0ae401a80690f2a025e372809713b620a426c8df9168a488c6e740978dca18448348df9037226aa03fcdf91296250c3d0892680d314ac30880691bf219f449e40699296136c4934035856e1292016c02d0afe0adc01a809712c900d603f8035057601a461f82b90576266451f8b63012e2e7401685771886186c29481b906760cbc39e815502b6141c61c844f239d01a615d807f166e026401a809700fe00b403482bb015602f43d18617065e20041ce84c50b3a1e7c51640bd84c2185c27e81b906760cbc400839d0e7a1cfc39d81551ec205640ad84190f1e1c9c38f90ed203e1b7c10884f50a061dfc05e85450a0e0d4c22b40bd986e03dc61540ab93e206e4727859d09b21e7c5c7409985720aec4c0807f805a01a43398111005a00d404b82b90aee01fc04c896316ba278c2428c92813302ac04c8c1d06ce26cc51c8c931aba1ef43c387c68133250404c8992815725ac1ac89f280ff00b4034807f0069026664987bd0f6241a203fc7a30c6d00d603f82b7006901fe15b8bb9056e2c4415b809716ce01fc7fc8155203e084427d8d8e80ff182c8e64069856e025c0348861013101a6016807f2342084411482bb056e025c2e682b900d202ac61d8b9316a224545e2898d1232185c86f826120261ca4396871f0fb60a6489a884d01fe10648a540ab80d201fc8d08211056e025c15c80ab017a2e544c78b530c2203bc47640bd856e0ae404b802d00fe46841088069015608a42e6860b017a031406684a101df437c13087290e4e1c7c39e829902620cea066c60b12ba473486f40c5812e2dfa05ec7cf0e4644e420c87bd0f8e1c9c3a1833904a61c2405e88ed059e220438740bd960e228c453831081572f1c5b58b150c16473480f40698576025c034807f2342084415b82b9015602f45ce899916c606fc39290de817b12bc05e81bf06761cf439d872721da407c167848109ae2d2c5a1815501ed02f649f89610f4a219a055cb1b17a62dc430b901f0e5a1f6c79c865504ce2f0a034c07f005a468415d82b7012e0ae41088069093a161c1cf4069815601a40dd929309b6278a034c723227216743e3879f0e860cec0df81bd00d102ae05581f316e62c7445f82ca81571f3c391913909c616743de879f0e4e2da480f8b128133172c5df8d1480ff00b42c382bb002a00b404b807f01560ae415d82b71afa25e41f881db065625942608ff1204642b485981bb0cb601c420790490e46155c9a94097812e0bac01686070bae192a04bc02d05d6181c905879f1af901fe2bb802c806b0aec5db402d805a0adc15d82b90ae6033403f8035188226545e78b5f188a2e6430982011dfa0e7439e859d0e4e3c6c7d4403580fe0adc066832b005a160c2b982b91bba18d43de87c70e4e1d0c01a8bf1132e2e6c5e88b6109460be483490df04c20ce495f9017025e36c201ac2b7005a15cc6ee86350f7a1c9c03f80cd0656160c1998533006a0dac15c8097036e0cb42ce8fa9042206dc31b809921be2c944af89df09460a9204bc6350f761c7487687c30eb22e9c5e58b1916de23044b788c3259e0c1489a8261094602f414b8557078a1e04840407f856e0334195802d0b0615cc1998533006a) (q (ReplayFast.packedGroup 6 0x3de81686110c6a1eec38e90ed0436268204ec6110c6a1f1c3a187bb21da02740828aff159603dc5268153099903de31a87c30d2a1ef43c78e0b062643842ce83f1084e4d8407b83fc820b022c30886350f8e1d0c3dd90ed020a13645608e67109a093c2ce879f14910416564884d0b3a1e7c272409d937227344e48e67109a0d5c127859d138e3e8c4cd408d80ae2a8c816808b14a5015e03f8085020a08a40ad817d0c223b8c31a87bd0f8e1c9c3a1808d00ae05e444e8b8880af184431a87bd0f761c74771804703f207fc5b38bb90e4e146438a92d104b21844182839f203e474c6f082990a4e08540ab87b500ae1bf2046c0850c2218d43dd871d21da1ef43938ee304b208a404e8de1035e06dc01a90df112e3dbc8d180510a52355c263808c836f27cc4f78823039106be30886350f7643b450189e5035e12fa0bec15b020a08a403f817d0f7a06da0bec17d036f475459c417d82fa1f1c3a181b716060e7459c41b78e4e1c540be8085013a277c4e789e3103a0cec782832d0e02475c0cb85a303f216aa0bec0851621056e0828229010a01fc39b86350f7a1eec3e3872721da1c743a1815b036e073444990df112e0be47b882611ec20cec02c81ed0b5605f44e689c90b4621320e6c3f1006a2aec55e8e8f039a0a920dbcacb155a1ee41b2839f02aa13e20adc085153e2aac54e82fd065a16743cf86ba820b021403f830f0c6a1ef43dd87c70e2a1c9c876871d0e8604148168d4302b63b8c0db833b030e086e4d98811135e07261ab82e0836f29bc52f8a6b035f14dc1cf415b94ba2674528879d149d041603f8085061e18d43e387430f7a1c9c08281af06ca06dc0ad889705f212e20dbc085013a27246fc899a835f1c9c560803502b72aec52187771579041654f8aab15522a744108a4080ff06bc10d866700fe0bb41678323064206da03fc21b072606bc1c8822900fe0e9c2aa880b02b60b7c31a87bd0e2a0eb40e482592252136c31a87bb0e3a1ef439384d7011b27ac50f90df112e3dc40828215017602320e4c3930aaa202c16f86350f76136c4e789d713b2277422881c8875b02141c9807f08650b7e40580851d5a10cc31a913f0f7a1eec39383ad078a05e45c68b8b05be2e421e2ca25145e0b7c51043ad960e2d3c59e81c98a523dea0adc08504360e4c0d7807f07220e9c2aa880b02b618d43de84db03910e9e02886d882b72ba455389c3158a2adc308815b0c6a449444b42ef82b61f0210dc21b1afa021410d83f1179a377431a87bb21da1ef439381af02a60bbc5dc8807006a2e22177c2ef100e0e96133884c85df021425242af8712125c238421b85de377404281af05de19cc157821a86cb0d9456542ef888a19cc2d785de855f0bb411091871e4217cc0ba421b874a02143398445035e05a431a821b0f8e1d0c3dd82ef12ca0abc22892f7176630bc58842ef8c6a1f1c3a187bb21da1ef43938715010a2eb4177845b1b0d0e960428673088a06bc028920b0be63c941d2822102e90e963398085088a06bc028920b0bbe167431a87bd0e4e1c542e6832b12ca0cb467d8eb5202e3b22177cb4d160a1e744ec421b8f7643b45708ac108b62a8a0b4d2cb088a19cc1f882ef22360ffc0268087047a177c27d847502d20d320d7c1af043635f41c9c5b126c217d408383928437036c0d783a5010a1294403821b1b3226aa1d2cdab10f90c3e3058611061e1cda189d02d09990a1e1f8911b1fae1ad20d7c15d088a19cc1f881af22350216005808481b70e945704085878a0e9c17880850cd60c4c06d80851afa19ac07fc2f105dd036e04292d9078e19ac03483ad01fe1384178843f106e184476d863501ba231415e87bd047e02240ec88cd0e4e084410f80e501b6457c5088a0f0066132408183ef194d021617880851b0e2194462823f01120a1a189c313059d0e9e1d3887c878f19dc4968316839326dc4da89c1138e26fc13081c8878b0f1c1e2902d03b50f1e43e83c5810a0e9c8168a8700d202621d3c08515c201a445543a5a05a2a1a187d02d14b9086e26d8c6d10f907362ce909482a70fc40838152830708847b4842324c20c3a042c00b030647543de8727010a07346d0902d1b220bc4045823f110610e20e6c085030647543de87270e2a07341788da1047e0844110843923be457c0c08a1309ae27620e6c8291b563682042c08505e2060c8ea87bd0e4e201c045823f1106150a042c18310ca0fc40e691d50f861a541d28537212a009c2ce8807259e1e542a185d10436089421380850b7d0e960e6864d0f22026a0e6c00b0aee19d40c181cd05e235f4177c64b0be246f20e6c18310fa40b40e684db14f907360c191d50f7626ac4d6899d133614a46ab84d7089e46f44d44183830619dc178844b237a0bbc8ea87bd039a1c5415e883711564b440ec41cd830613842f7867705e2112c8de8837073e022c4f4418383060bbc0e68537074e0e941cf8ab1205a298a1d3c2ef07ce17c48de815c873f47543de8727259e407c2ce82110b2d07368ea87bd05de1c9c38a839f039a0e941d39129205a06048e98a62874f2b7456d874515610e964078aa2873f0bbc32683e70bde026c0aec15d11550736177839f0a820e94023902d0dda07343a2899e874b271c4db874513910e7e4ce8dab1369060e9658182839b26bc4098183888a) (ReplayFast.packedGroup 6 0xb0c02940bd863a14a402188070c36096405e87190e421cac3a085eb08a6115406c8a3303b50366021880704b235f426182f105da12942a182f9122e225c894851905360cec0ff81f91bfe1d8a05ec52900f635f43c285470a8a07f41b5813303b502b6323800b10fa01ec3ca8043100e35f401181db0ae6160c2c0831d051e005430d8ee30c6a1f0c34a811b094a3f5c91183a9039612dc248838906820d1c84890ad1ffe37f40c382d480f702f402180350b0a0052021c07b015a48b400a804303b603643fa8dc7091240b405140d980f602b491680150086076c005887d1b5602f62bf8488808735f403d80ad245a005405e87f502a6010c3fc8268817b01ec056885f0cce189c22487dd064e1b42056c2ab0f2a01ec6be84a5015a093c0ed8243048e02240ab895a815b129415980150f2a01ec6be800b056215e443e80ad091202f4816831d03b618ac2be8247011a0a3c4bc84c101120f246ef8d0311520d7c81f40ad8566005414585730b060c744bc84c10c1a215c7799043203a377c09a8f2880f701ec051c00b10f901ee05681db01460c7432380d903c6008c2c2848900f600520f1c0ad03b6191c0f180230911078e06c80a3063a02b40ed805103961864176854304b60a2c2948587051e0e241b7836d0b0a005431a8d5d092a1ef40fc805904121c9c3da86ef0a323f9a06cc0a3063a02b40ed805103961864176854304b6191c01184890a524cac0ff81f901b20ebc2c480150c6a01ec3de87270f6a14642298455223a016402d849481b3028c18e80ad03b601440e5864700461224294861905da150c12d80d91af9072e44a8a0e81b303641b58065089e46f205ecd7d0c1a02f42ea40ad815a0acc00a40ad815a028c18e860d0c6a40b43e184890d2a046c2bf8794823735f40be8e0a8147028c056c2ab0949028e05181db05da0cd42bd80151afa0fc484a811b0b3a1fd43fc832c8147002c2bd887d002a40b42b98488804714cc302864b041e02340da854d0c0a192c00580230b020bc4162826d0512028c0a8848f0afe148c21383f5238216746c486390f861a542e88bbc8147002c302864b05e20b140518241011a14840e5821d0159008e2c186050c9601442c082a50c0a192c02885810b06008c15885ac80470a2c2a6808d06ea1f9411486050a8215e40f1829d02ae00cc01182cf1cb635447318e791c790b3e16782e11b760b7c7a742e1855a3d9c73c8dde853b000414e8ece83c7078c019802305c2396c0f28e6285c30b3c0f28dbb1e9e3b3c16fc12b05090b3e6e488d905090a2604681b51af909b61368288854b0ac425e429d855a3bca144c3ed22c24702136c605041e192a0b6c0112481038e0b680e284474bd401a905483931b5411181c884c300443b442498516049c081864304c209240918fed1bfa3ffc09a8f0a84c30ebc73783a9202a00bc09088f28493190c7c0415b8c1a1ecc64940fd82b603f2111c3c3077642aa0eacb5f006a2d520c1c83323bd018629987e50c0a0bb40a9822122d201841c7822304e20a748e2818312b2075437d8358848b14cc1228332847b185c14b8eb3226904060128100845f36dc18f87528437236c6dc83c3076e36d2106c7430e361cb43ce42018c6a47543068bee8153234c031407180b601c42079196813702a404d41f58cee46da0f9c83f1851073609c8734835306a43ae41c99bca0edc6f441c3875640543f8417ba67a05ec1dc8746837712f429041b7842613dc2cf83e882f705ec7ce817b1c8e3aa20dac5330fca0a220d7c6130ad905f62ce81798a664d820aec37506f614b205ac0870169056e000822f04623b820abc26d03e904ce97283f10266446a06cc3f12236069406c4133810e08f40d2824882531acc0da840080530c6c014410587e2446c9728945003e466207fc315258903de135856a8147111c0438756805702241bc820c8037006c01581ba811b01dc343408587de0dca03fc3f10265015e0518597044a00ca021c67501fd00d6005807f00ae023407b8035010a184431a902d008604a40ae87c30d2a1ef43c7806907e2041408d836b2682136c548412980ae00d407b8043205a01fc54140858c2218d481687bd0f861e3c34a8043135e05741f8810502360dac9a089ac806b00d407b808d0c22015c04286351dc61ef4393812902ae05e421f41298c2218d43de87271dc601a4252817909fd00d60468057010a00d46be805701ee0214816808d006a055c27e843f0c2218d43dd871d0f7a1c9c77182f91ee2437c0f99069042a04a437f86e30385055e0428d8e806b184431a87bd0e4e01a425280350a8503de046861100fe18d402b80f711561f0c34a87bd0f1e01a41f8811b087604141b593410841041688d842704ce174207bc0f7011a1844042807f0c6a1f1c3a187c30d2a015c4dc88ab139201a41f881530236266c18890e1017b02f403d40f7810a023402b80f70c2218d43de8727020a136455a8ac305f21e6c44b41058c2218d43de872700d2136c55b8035158903de0468611010a26e44db86350f7a1c9c01a88aa80870bb411083950112021c494807304e2088c02184dd040202761f68598811b015c41b8069100d015e03f808500ae023404e902d01ee022c54340f7810a01fc02b808d013a18440428635205a1f1c3a18ee3011603dc0c3922514d1))))) (q (q (q (ReplayFast.packedGroup 6 0x3b5c79582d707ae3a4426086410c950246115902a804300840188149239242a4787859302423eec7fd828b20a63ecc9328f0720e603cc1608226805f05241e8847b051e00bc36986030979023e20881f5212e0ae47418073016205c40488f132166023c80281a70549023e208808f1f6604d43648fc30d3a1a8c39786e320d6071c16384e7061105c611482b902e23a0a15cc2312065069e0d38632854b41ec115903283eb105420881f506c60f8214ec5670b150a3e1e8847b1b7907d6866909107ee06fe73e8231205d06ee1b183d11d95044e08986c8835703440d58149080a3c3c23d8cfe8277052475e41198bd211ca07fc58903bd037e30b875080df01ac09d406d8cd2189430f8441037501ae036806b0f7a01bc31a860d11ea037c12980df00da01ac3de86350c1a23d40df801481bf01b403587bd01fd01be037806b0f7a01b4424806b0f7a01b444c86350c72183c306887b11ea06fc4428035093a221c2c1887280df01ac3de91d500d901ae03582b904ee022c147406b81be1c0c035806f023223c206fc84b00d6037c381806f046e15fc47d4119909613a415c40ffa3aa240a06fc06d01be18d4036860d11ea182c30788b9023203fc217890e81ff01b430588b901fe240a08cc06d0c2221da06fc8b90232037c0fa428f8e4e227c28c886283eb01b40b588f081bf07d406f88fa83eb07d400587bd0e4e14642bf8adc83eb15fc4564119917207d415c806d006a1ef43938519053a0464036803511e217342998573051d046648988a105d2046214ec4d9105d0a3e00a823980d2026a0fac2ab117104660fa801480db0b3c08c806d1095046647f811905861ffa08cc2b9023223fc035806f0372039414e82390549046608c881f056623fa08cc00b10320a3c412806d102201ac037811905aa47a448b42d5849e20f40fe857f1071046603688110016206412c88ff00d601bc08c81fd0b0220e2036c06d105e136447342cf851e22e2036c1c900da240a15cc00b10c501b614788b902a6227c15c806d00de487439687db1d3a23d42bd88fe858b05a400a42b991f6161447f429d80d601bc14e42a58b0a160448e429d846e392c2ee428f857e23fa144c00b158101361be804d048d09ee02c878882bf0ba4172815f05c509b60058ad280fb39b4398865900fa200c245878304f509a683e87be839301a400a400d9292003415f866f0c06461c13682b30655019610e87de801b25242c286030cde461c15982bf04d209b400689730c8615ec0e181c9124a109c1b583f500ca133c2fd809a80cb0034144882d09b2114449d8941125614a40324289930e16cc4c4426d80d20762134c05110b9019612c861700c9098642e8014849316145ef40f7860a37c2077c53f01ed01e603c80ee8267034c099422f8c4e08ba098c1270261080601d920883e70ebc47e4061849201845ed416d8076416448f40618b0205b400a8be1074614cc135860500c22f543168e310ad60ccc1bd869080c30aac1d1857f00c22f7c27e84650c1e15cc31a87c30f8e1a543a1820111c22ea453b81f321c2093c2ee8e0b070a103443f42018c1e18d43dd90ed0f861a545388bdd0ca6167c3ef8dbf09e2382c21888b3115e09820b6c581002a2f840b680230ff606d41c6416d89fa0aac2b9857f17be08043de87c30f761f1c393869521da1d0c134851902da2ea453b8bef049e438470585dd0b4221fc19c416d97be09b419680ad26c622bc5d2816d1b7d09b65ef859d0b3e3ea41758ba484d32de45b28a61049e15442b98b7684cf093c021424997b62ca4439886f0afe16042b98bdf164e2c8c4e9823ba3aa1f0c34a859f065a20146df84db02d90876294859f0fa61f543eb878f0f2e1a549a0857507621742107c61b0b3e0c046e1420b846a017c7054189841607f4127823b0312062c14041898e2a1cf40c485dc841707f438286f922421d043f6828082774d043c787a90f1a43b42cf87df0276194c1ab8fd083c7052c07841df80160b120b6c40b02d9076e39c85d0839714cc04d417d8cde00520b5c2ab0069030606a802f0182120a0a1c48b1fbe159c2144133853e0482085c3890491038e076810b01c5046e0a189fa81c70fc443284fb072e1664071816b0b6a0d3421e81de82170fc46b6864b05b2134a07ac445002903b6339801481bf181475140cb8c0a1382025c04b019603b206cc60d116e157205ec31f057102b617e832c8147110400a407b84ce02f2029c57b1665010e021850f0a16042a021c3c90a1a390a00ac01500f61e5200ac0150b3a014c3fa8d7d0b3e198c18e4015808602b42448035002a014c3fa8d7d100e02f42a1815303b61f9c252884d0fa61c5405684890086201c51980a2817b185c18280de815b010c40380530fea185c6be8605015a02f400a867125da150c18280d901bf19543e987270f1503660be8d7c817b014c3fa8043100e02f418285431afa24341998533004e08941bd80f4817b010c40380530fea185c6be80bd04ce195205ec0530fc21fd2056c0530fea010c4038d7d094a0c042c0801502f21674196409f849e35fa029c07b0f2a010c4038d7d00a602b42448605013e192c3358665094a005430881b502f2076c2ce80de815b010c01a80150c06082c029c0ad0086122401a80150c3e002c43e8d7d0b1215ec00d80bd0396) (ReplayFast.packedGroup 6 0x1b20b1c66b0a4504ee96181c9026700d46c1411f83020cba06cc84d0b4e106418082590e861c6c34c833b122e445c0cb81a48143002c560807901422d9c0a98d8e8143028409d8bb7018a1ef438a91df0562110a03cc079176615ec06c8bb114d22edc816828881b321d403cc0790b3a069c5d881791b1d01e603c8233176d024e205811e80f307fc5dc80a1051601e45da88b504320cb43e1869501260b1c40281a31b7e102c0fa8306812707fc05082190f861a543de87270e2a2ee41968079176a20140d1828b116a2d9c10b8a690aa236fc205800b023e04cc560915322d63a8440b825b1f9a247c0fb822b01b20b4429780bb06ee024c0b1421796ce028410c87bd0e4e2ee40d38bb100162b04750881713ee011412d8229117606d45d68217101108ce0d385811761069e0d381ff1771069e0508079176a07ac5db81a70b122e7a116c6130b3e14a43c28793247e247c2ae41eb8b3e1934294828b043203644028d5d065a1f0c48f87930d2a46fc2ba8dbf0812057a0d3c079176a193405088b5001608740328ac10ca6068c09d8bb7043215446d587c30d2a069c6df413b85660286588813b176608bc5db8603045a2ec400a866f0142461c534800b1ad22b02050c22f176e00541168bb102762ecc0f58b9f00f22ed41198bb905860282119c94700c908be01a8bb1045b14cc03c813b03fe026c6c741ff802a01a46c7413b8af62edc2b9813a83d7160c2c48bb7027700d45d84079802a15dc5d9857f176214a41168585176e002c560813b084a096412d8b1116ce07ac17687bd0f1e15241b5920b0d0608842f78087121201e209dc585176e15fc5d880350afe2ec40058ac103f207fc2c38b9f0aee2ecc2c28bb70c1a14a445a828b03d61ef43e187150f2620d42ce89f702b6156c0708383027508b62bf822d0b0a2eda116c00b05e62ec2085c465021502864b688bb01422eac1598b110b122e7c74b857b02162eca08ac099115600942b98d82820f041c1f8811509a5089e8168c18822b0ac47879050818b045410c82530c6a045406242198c72475408a883f0c6a183c306857d1859045600a82b1022a19a41c382ab0c72123c26a41158c6a18348ea8c2323aa045431c91d50562305208acd870c72475408a84a904ad08060ca840d061a07d6933811e83d700543f18638827704ec0f541378bde181409b406b80d609ea0e7c06b0475071e035911c838b01ac100401180d600420dec06b04dd06ee03583e2834f01ac7e541a580d64d4a0c2c06b116105c6035930082bf01ac362415980d6488200bc06b002d04ee035867e826701ac92a412380d61e22090c06b232d047e03587d8823b01ac34540fd80d61f2a079c06b23710356035914a81a301ac3db40bd8c9a1614021409183fa359a021cbbd1b0e002c56a80910086199430182c312ee461c5088b7d086e0be41598b2c8087361c0058ad5008629ea048c2bf1b1d010e127802502021cf4275402f9b0e00bc021805d0b0e301a021c57f0b062f7a017cd87008600bc2c189fd006319a4011402f9b0e00bc018805d002a300c0488669121600d2048cd87001608cc60186350f7a1c5422080352476189c5be91df02b20592017cd87005e3022021cd87005e02440218be90b0600bc5468bc301a200c461b80bd169609645198da7007e1c5417b8c210e7a17742de87c9186a06f451640bd951a07f4127831f017a08bc3b282110cd208d461a86f90e8238141588980817b2a342ce81008087361c04880d1006202f4816804301aa16742c180f31781035606a831f0eca160c334902d1782099c61840d5a05a160c5e08b4700d61844127902d12220b1c02386931dc618d436e85d503ee0bfc3de87c7081a1c0c3a185dd0fb2480410c8237030a289a021cba1049e017401880f30b3a035431a86930f8e0bdc3a180430bba2c847718187140d035630680d481e7093c07986dc8087189c32f866900862f9205eca73017a160c54540bd9b0e034401a8a7310a2189c135831f002a19a40b383870eca0a9c15880bd039e047c3248d810b1e0712068c02f00622f5c07e8583151a30dc5c781fd04b6034207ec03117ae160c53d902d180503ce021833c81ab15cc5f340919b0e00c40178bd70b06361c6018091006a2d2c12c8a8d03fa0346995857d184102463138dcb01222a345c781fd04b64cac2178c20812340b453d408f80162b52018c00b115500be2c488ca8043104420a808f004206ec2c8803107ee00ba018c4150822023c0108091053e05242c68ed7056600c2048c415082200840dd81490b22163404880d123920474090838b08ee034c30080d5050603cc32181de81e704ec0a483f502be09d41fb8e3b066603f415f822281ab034c74880d50bb60f740d240d58c96034e3228649069647aa068c0d301aa0fdc01786008123052431e847d0063395c25d402f98f233dc1168cfe80430524017908d0042034c06a80d101923eec7838031054611f40918fb31ff500c668f86010b1e0242010c02f211a347c0a491c9215200840188f0f0266164c0908fbb1ff60a2c15190531f66499478390730b1e18042698462806300bc8468229006202460489072806311f423b8149239200bc68f858f0496069c80482dd05823eec7fd8fb301e23c1a010c031005e347c0a4822900420244839858f044e)) (q (ReplayFast.packedGroup 6 0x1aac08d8cfb17fa328208dd30b0d7a31ca075c6030166145c22684b701bb107414940d38c06034c28b814c81a703742f685f3054e03cc06940458c060a4c25e40218c0e046c07880410c06046c25e847b0982145c27e803f0226123c2f68045076a33fc6858cc7192a34940ca8337026a077409b8021038901160208603023612f423d84650982145c049854f0bda04dc0228d131a12331468d8ce9032a105407540458b3a1924322834b0c0a181c1fa83fb2062091c022411b82920102089c0410c0e33541ee803f033233641da8cd707ea0fec66d8c71081e067c64e811b1912044c09381470d02065465f41138c06130428b8113197d067e3028607033e1c5c34086cd191106661ee860319a2028c64e8f8b025e049c6408cbe8147180c0a490868083024c2be80a30126153c01f80fb0082318c0becd031a460ed468c83fb18fe0e6c6784041807e05ec62b8c5918ba016c1d98c5b07ea0fec62f8c47081e010411887cd034631920bdc03f0c92180c1e083bb1a2633fc1fd824718f208c4142812703e503ee6288cd90776337a051c605083a0f4c01f80a318a2337c1e08cd702120d6c2d4846500dd028e04983d30ace03ec051416798ae0f0467e40fb807e024c2a7860501f6315c67283c1261633f48b383fb06b616a434e8c75039a323a07dc093007e153c30280fb025211941d08013026616a408e83c10277314c1cd8c468267322c1cd8000823b33a41cd8c7681f70fdc2f785948147024c2b3854f1a06343c69b8cf126160e6c8df8c7f07ee34ac209815f1a69006662d8c5d18a2006462940938c0a180c051858a8093024c62d804918a103ce093814f029231246458c911f16321206fc6050796496a063c6050c060f4c14e40bb832606ea049c03d0076335a037c0131911018600a86450a4501766298c5d0aae319a01fc13b17ba017401f88cb17c500fe01f806100ba002c1598aa0807f01bc030803f0016291408e8aae80df03cc5ed81330a520c1401f861317be167c4528fcf0106037c3e98059040e141c0378353018e01240e3406180ba16140308093060a096401f861317be167c45280df0fa61f5438a87270e3e245c8ef87010532060405d81e703320e3426180fa8127018412c803f00ba059c53087e70126299c5ef830106ae0d843e9871504fa061c4d1416796ea047602e82ed04c1018608e803f14e2018402e8603002a069c58089d302c613845874061807e017430187e701262f7c0308a6702fa461a049c05d0c0619b48c380e30ab10186326859f00c2059c02c8179060605ec995923f04ba1e343c7820921da1ea48a98653012617420bdc17b0606016448f91bf024105ee294859f0c2605ec2e4855b0816076a0bdc409082a44620bcc5290b3e4a7c1b085b30faa1f5c116850f0f2e1bdc2ba876f06d1059e294859f007e184c02e8603035e15743c987970fae1eac32985d10a02102c21887690022233c421866f230d00fe326816702662f7c2cf817902f6017401f87e702ce2c3c0d3c2b300b900fe0bc81670c9a0174030803f04b60acc580417b820201820bcc00b1599059e0b380f317b6002c02e8d69057e2afa0b3c05d041e09220b1ce9d041a1f6a09dc57b00b904ce2c2805c823b092402ecbe101e604742f182ab02662f84079811d0bc6002c02e8bdf17b604ec50689bb13ea279c0f58827015a0d9c504413b80162b3402e8be3014203141ce8b74826703cc5ed8be100160e340a9831914e104760798bdb17c200d40798be1023a005453881690719047606287bd00162f6c0128acc81e715fc079411786ae0362079c0150a6615cc11c838c818716748ed40b5834211bc079409984620942036c4990215005e00b801480af002c026c099005b22ac8168d82802f013400b8669001e00b400591b712160bd2026c0691b0600b400b80c50f7a002c03480479156009404c4045813222ac6c78d8302022ef200bc03500d2360c2bf8069177a19a48db800f005a002c17a801701860b4c1654017801e00b40058669236e0bd4299860525b2005c6fb83330fca0dd41388601089e18d43de87150afe00d4005800f005a19a40348017045e22ac41b8047106244a412c8045134a2a0442387b501c200c6298852f051a0472016c0690cd200c4007802d25b20dfc00b80c50f8e1d0c8318631009a06cc0e881b106763a4a026c447016900b601883871cda014419292d90e9e059c1bf854b010e100c016835d0099006e347801a806300d403480311b05005e30f81ad002a01b42bf800f0c3e18242fa86230c6a1f0c3ac87bd0e2a1eec3a7800b022e189c117866900d213f431282f5008e160c19988df06d6005c41b88ab071a015c60280e989b2285a02bc3330fca18d43e387430f761c743e186950f7a1c5412c829b2252011404c80dd074637642ee8e0b21c206540d9859d0b42109c29285972382015c09084bd05b20fe405b86bf024e05ec07440178eea2fec56e8c1f166a23dc541889b180e28641328bdf0fee07dc0fd90dd0bca0384297840b086a1dbc00b40478c6a1ef43e187030d2a04cc02388368267291c1058adc822f0054018806d802a01a430f8d89002a01a43138132801f003c09d88e9002a19ac8db83171cda0d0c08b400f8276160c15e801511d201b431884bd001d01b609d866b236e0d1c00a8163057a) (q (ReplayFast.packedGroup 6 0x1c0108019007d012600981ef002e309c022848f000e008401f81c100330f5400c4045800601063c180148027001c00183fd004200fc016800318c215f42e78c670c92191430186070b223154628823f045601040228c5d07aa3fcc6318465197a004c29281e31891011602080070006100c0168c610b9e319c2c88c5518a208ac324823f0c0e01148e88cb9189101160038c5b069e000c63084090082100c01685cf18ce164462a8c510456192411f804918a607b402c8607008a312471c804b016e03243a681ba808b181c65c4041800e01246298021007e00b40018c610b9e319c2c88c5503da316c02c804107aa053c0a8814918ba31246278c4b08120d3c05c80ba80830ac4010803f005a000c630857d0b9e319c2c88c5518a208ac324823f000e1814322860318c6025c2498465002631240a5852502e600d454740078006314c02c8c61004200fc1ed83cf18c631742048007008201141fc8c5f18c6181c0098fbd1892465479a804b03c60484064874c8083318c6288c53005a000c2f686490c8a180c2f88247188e08c47a28cbd1d02247c2928465051604fc6574007804200fc1e7800700ba314c62e800318c210241ed8c630c9201041fc85910dea091c62a806f0ed6124c218406fa33a0852020c00318c210246318c5300b2008462f835500de004c04a8c49232a052c0a08041024101be631804588ce3192003c021007e0f3c62e8c5318a20794016925907361bdc6238755000d008601680030c0a180c1d7802118c2314c0228c5b18a2162c0f2854f24b20e6c37786f7237e311c3af875518f60fe462e8c5f08120d540388767073213b463240458006008463083b118ba181430183af0b16159c633840d0a9e0ef46318c5318a2028c0d28c4b03423192010c3af000618143018607004233bc0228d1703d20ed46988d210b16153c0518cdd19524c2c8b3869d241a049c095806381e2325a022c00300420ebc0228d21077634c430286030006162c2a780451a4233bc0168cdd26160e6c37b916718fa1d5434e83f9241a34a40938355081e12f42328398808b000c677802d06b631ec33d8c7d19ba153c1cd4021875e00b41df83b9004233a46758c7b065231cc668928719e9008601683c3077e0ebc00186050c06162c022802119ae337c1ad8c7b0652028c2d48c7119c6338464e8c89081a068438b40458a9e0ee41e183bf075e4c2c37791bf22ce454c355869d241a011478b8d190ace028c68e8ca3081a05c468d4045824e1814303842d082e1af40228c9518f204ac1fc8ca51a3e47242038d2502be342a022c1270c0e181420b8c7b0252000463f847b025631aa016c0030c0a180c6808c5719ca011434e9167005a0ebc2c58ff519a500b601680030c0e03c4322814f0296149400a402d8006340462b8ce5007e018c02286a30ee6180c037802d1436136c01f8015094e12cc681402d98ae339415880350c0a181c2f88cd3040646f4016406f991e018c30186071302005c10984f70aa215f41f44063808a1a7c35591bb0d3a01540938063191e04e409a812b1a06330c650806f012602bc8f98cfb00223412049ccb5191e31d40bf8f0d07b633f2037c5ef014a06ac67d840902be3412031c127009f181c07840458c0e0114033920f0072049c0788c8e808b081467e8605075e0f0c1dc8d0319fe0d6c63d85a90252323c054847b02563282020cc4b0326313a010c16119b9001e1fc8ffd18bd000e00a84410c0a180c01f80070b16153c0108c5718c631440208c5b076631742b38c6718a64c2c1cd86ef188e1d7c1fb800318bd01066288c5707f604ea010c6050c06001c2c5854f007e008420e804119be0f0466b810901be1194027806e8083181430180070b16153c0108567083a0104022810901be31ec232804f002604cc6474045807e001c30286030b16153c010856700820f042f78167023a0fdc2ca40419a0634dc678930b07361bbc63f875f07ee31ec69580031a31008601f80fb02f605f2003c6050c06162c00380630082153c0108093014601146698cc31a0e328420c80d0808b01540228cbf19c6334464e81970832048407e812f20b501160228419082233d4697839b07ee320a022c0451982326c0d081a4808b065c0d280d1193d001e0698063000e010420f86a1049a1ac42a786050c06181c06380dd008a05248d48ea70162088c64781331911011620f86a10a9e09342f98649008a049c15e832b06620b1c0ba82db031e164405f8cd919d6347c20881a4817f105405f8c9d034a327a05fc41508de061467680bf1965037615882a10089034e2f686450cba181430185bd0b15018e00380630081024e2f68603026d018e01086050c063384667858b0a9e33cc98591670d3a4834364812f19321adc65640418042313c63281970c0a180c2c5854f18a2315c629839b034a311c20883f718bd00863018020800f180c02083dd000e008628b80eb028e1302003c00718a2316462b80930a9e313c0ca8c530736069462383f718be1044632400780820f7408980410126153c01080d301d6018c27e86490c8a0d2c2f685f3054e47ac09380f3000e483434e86a322ce1b8c9858cf31982339c0d1810c800f33ec6618ce5000e3282031c0eb0c06130425b813108ca03cc03180dd0899018e01d80b100c61a7434f86c122ce) (ReplayFast.packedGroup 6 0xafc07f800b0af6066c0d481d7016601f401f821b0b72029c258858106d601a4008801900c2255426c805e80c700344a6405f9266114402f406180c2136437680630932042c477853d04622672031ca2313ae35a44d3406189b226fc4da806d138d017e4958933127224ec12c861d061501762c18008800300040a1405580020d62027c00105210126000874a808b00041f340438002482a020c00106bd009600084e08013000401e800b0082010c299801706660dd43f283a3001209c40228025002a47541f387bb0f8e08bc8768837022e22aa022c00101361dec9b0822508be1582004c03d0016010402180170012012431c87bd0f7643b40228011106e13646c3843f022a229450b40458a66005c0224049807a14cc00b8041008a00fc00a84970946002c021802523aa1eec3e390ed106e22ac08b80a103b20b2441d4009807a002c02080430a66005c19983750fca0e8c0048011002a032c4b2804915c2287459c82ef1711012600b91d50d9e1eec3e390ed0091012e5708a1d10d22e22024c011002a20dc26c88ab1b0e032c06c89f68013000404d877b26c2087c2b2803308be002406b91ce8087010401e8043143101162b9809a808715cc2998017013600e2020c57f007b00d4007c00f0077001c598400f807e0adc15e80350ffa003c01d87bd0e2a4bd4087403ba2722d5a01cc4d9002100de8ea87bb21da1ef43938779104e4514056819d083216aa017c583007d009600b8d86802300440128d88805b0c0438a86ca804b0b0c01281d88023009400881d88027209c21f40118562004c6c780110afe005c6c38837177a0c0436785731809009601b8025007e00b42c18a26805b00dc0168025005e00fc60188e50afe15c460381cf180900de00588ab142200b401a8025005e36ac06287c7006e083401d402d981200942c4803e804b002c45581271422002c0b2801509fa004c012836b005a0cf425180171b0e371489c81251e7e1fbc2f3825d0f7a1f1c3c786db0e8602845968b7d03720cfc19d82f70a8a300c156857f031a301c0aa85dd261a29ea016c02d1b1100960168d891422005427e833d0946005c6c391391e7e1ef401c802500772df40458a7a80730ccc601402d802600e44fc857b1452160451380bd1b0e16141598a2b005a276201cc08f0026028415985850b022cb46018da3008500de0098d8e805b08741ab402180ca05e200cc001230d004e1558013057e3622009c0010022003c6c3860b002a20dc26583e70e521f5421f901f00be03da008c0351805001e14580351762001c1458035002e3072003c28b006a1844003800b0c6a1eec3e390ed01b2271426c83a515d5001e00a800b06021b3c3088f4303661ae41458035146a2b740c38ee2800b065c06a4003a3b60052000c00101ea004400c800718960014631847b18ba3184000801318b60ec40014013800a00446318007189605246308c65081600042e686050c060f6c260842d09fa472421a8c590ed2314c0d1806a802300640038005000219142ef85cd0c0a17b430185f100aa0084016803700060ebc1dc83bf002610b419484831a4a13048e4840b09fa342c0088434806f34c423d8d21000634cc20a86050c8a180c1d783b50982345c291842d23920e2c6778d0d0516057c8df891f19b900b600086450bbe001c00c8021000a00b40a48d30805b000400180010c8a177c0038019004200142f685f1077e004c19481490905004e68c847b002500862f685f119522484149803f06520efc65140198002161c00c401180221da200cc007000a000432285df0c06078400c8c4b18c612f415484b6803300fc3228603025a12f425b8523028e32a41dc8ca4800f001400086450bbe180c2c3803f000e0784010812d097a191430180188043001c0008587000a19143018c63097a006625b81510a45004e6898d170772316a003c0010b0e15dc07c8293245619142ef832907f9001624780408007161c01f4001802a0004002815100061e0a002c003004200fc00080150c8a494a000c00300c2000c303800100c6000c0008cef000e008430286030c0e33740b6828b04450006010803f0afa00b400285cf0006001c02a80210c060064033869d000233d4671816d0516077c1a28d11002234e2000c00100761814301860725ea41540ad83e88003019c35287110c0a180c303804f0026000464492f520aa35741f440018c0605b414581df066a0944114822b0c0a180c30382230002323405785910101004e03386a50e221a7c3558603002605b404c828b066a077a009cc8903164a02002c0130c06181c56e8003000e008401686050c92191401b803d066a0aac15e834b04aa075417b870d04b246ec8df8fdd00ce001401c925904fe186c389871d053248440788c86807b00b40018021000e004c01b803d23d60a2c0b68cdd197e02843038add051605b402a8605037a0cdc0f780171e0a14e461e403d80060084009803f2082005201bccef1982012401c803d006e01146458ce918e6049c0a783f9241e33c467686a70a22101c72c404980ce1a9c3b787af19e5011601c803b8c0e03c46454013800e008401680131fd2006630380390076078c644401383de181c56e8605044d001e0098c5300b2000c6308021008a123c0f78017184e012420580070e46068c0ac4007808a)))) (q (q (ReplayFast.packedGroup 6 0x19bc050800b056a2b4c4ba80e50fa22dec00c8a79031216145fd4011800e008c25586210cde00440a2402992fe368c59a40278566001a012c581000d008e15f8006804315ec003401f8b0a001a00ec2590c2e127a00dc1191f91005e24c803e80270e2401f401188b20042007c053003500262828012800f00540118017001e009401480090056001c0508153002601ec17e801d0042009a00ec023002e003c00a8153002601ec00d802501420bf400e800b0ef608440c182b1003d00a600a802302d2003e00a802300563f5c0078009088a161c03f400f805e00a40158007003a005c011800f002601ec00d82ab03120282017c01d0056001c01780290046038c00482ab01420624007402f8046038c004801d0056001c01481fd002e005400d8045013e028200ec00b003900ae2bf80090ae600aa00bc015004601a400b402b8b9a005401180690395001e0038c1a8053001c5424027800e3082011c0071b11007e0039054803b001c56f401b800e2cda00bc0071851004e0038b86801f001c50d4009984a001e003805d0556001c2c1803f0026128c00487c50d2e1f0c3c987bd0e2a0174145857f0ae6007400b80a10036004400792db04fa179c12f801f170a2e244f48b83037220142ba813d09de02d200fc027048a001a007c013004e001c2bf8573001e007400b800b09ee06dc07280ad048a27a200dc027000e008c3fd81b48027009c00380230ff6003c0da81d8800f003c009897b0052182c00f8013001602840078027003a005c97a8007142a2cc40dc80c51e8644fc3de87c700360bdc12e86db0e2a1d0c9868281067e0554156818c8053005c0098c1c801f003c158805c801f00a400982b1001d00a615e80130b060ac401d4027802a00a42bf801d002e00bc4808a87184e00cc5c4825b005603143de87c30f8e1c0c38a87270d2a1d0c8ef857318460aac03c80270bba382c2ce85a11f52048c10886a90c7e08da019c017005e2a1c014857f184e2404163804500f2017414580c50f861f1c34a87431c1643842ee82011bb100be014805d005e0aac050402f80520e8c2bf802f00560ccc0ae85330fca00cc0248573006e00fc89c87bb0eea1f0c34a80170136004401a80e90b3e3b347058a78806b307c7668bfa805f00a42bf8035005d00de2c18028806b00a429987e50746125c01580c50f861a542b9833302ba00cc0248a7917f202ac5fd4033805215cc06287c30d2a007429a80ef0422209c5c18a6301562e12015c05d0053004c00f803b018a1f0c34a8013003e2ec400b8c1d14fe002c00d804d01c6306470580ab0b3a198c60b401f802a004c155803d1662004c00e800b03a64bd4771401d8016004c56c8017001615cc2bf8533013622aa00dc013183a028456c8a15073a2e02009c0350562007c0b5801b0a82004c0458287003a09dc00b8035018a1ef438a87c7003e08a4050843f23ae477c0fc84f7006e08344154013803e00a400b816b0116006c00e8277006a03143de87270c6200ac108803307e200440508013009500ce318801f006a006c014801d04ee022c21380c50f861a543de87150a82162c84a859d0ba2084c8ef8b84805709041fb816f0b3500a600f808d0052005441a82730d7100a60b5801d04ee007c045801b0c620054222867300860e0425e851c8037006c15880348037006c00a8441003e00d406287bd0f1e1c5400e827d0bce15141b583fd23be022c1f8843e8037007c2a08587002a006c0158017003a09dc01a80c50f7643b410984f703d6182c1f4802900aa009422784430a7209e40ab808b0ee2117c1a4843e80531104042401d803e00741628035003a007c005816b0066033401c822105da366c48483950de2021c014834d013900e600e8035019a007400f803900a2010c00a4039803a03b40b5800b006a00742bb80c50f761dd48768587007e00e457e8ae70a521d84061801480730044020803915720abc5594041958e0abc5d54039a28a193c3d184de806703143dd90ed003e01d403b874904864ae4965886d10b2216c27d838105750076005801d00ea01dc40d84fb007100760058add006a007c0ab8033003a256c4554033818a01043e186950066022445583f1237a0ffc2fd84271e924d82020cfd71155007e0b5801e804f0bec19d81910599007e00a804700160bd401a80c50f7a1e3c2a0805f0a8a149c027804300ae01341f8802701362514315801f03e215f4020405f808e002c2a0836b00af01343c88104808f0054023854100ad011e91180470016017a023c035018a1ef423580e3008d017e01a826b0a82017c030902d15ba01340f5810715b5018601a805f04d6150454181eb009a041c540405f802e036a004c0c500110006321805f0586018403180010b1200fc2c2857b056601940358a9714b22a24036894e80c70b0c03180018b121cc430f866f0de60004060811080c7019c0328061088200fc16182b30b0215ec03580630856210442a806d109d018e030800b00c62552035c06b00e610aa033c06700cb1624032406b84d201ac0378db304623522037c06f046235441d98d4a80df36d41d98dba80d701ac1e083b5037d01ae72e83bb204a08c473a406782ee0f7c01f40658af62342030c64300c1017e15982c300bd0186046842a80bf0afc30f866f123606a41f2866f1236) (ReplayFast.packedGroup 4 0x5e0068a14802700344ea4011801a24c2007c9bd001b0054004c007004e00440048589000e00040058ae116720b0c01184650142260c74c83cc8013008c0038011014219bc013800b0b0216142c4857b001e002459a8b331662058c0c48b030032294a004c023000e0044013800b001a16042c28589096a15ec007866f01420b9c0118007001216142c08c1901420044013800b0b1215ec0078c1f0a520244541866f030e060400c83711709002601180070022009c005800d0b0216142c484b50af6003c050866f0026305c0c48a81005a00648948009030e047a009c30100260d5c2cf820f01061f4c3ea835100b21c543cb912901c215d407385290061003e01180a115462b7456d8ad900260d5c29485c6801b001c2c480070b0a008c00580110c2a02840138029001a2a8c4aa8301020606e400b801b244a0d8427884f30e7e1c7c14c829504c603f2006c027001600a40078023000e02842c0800d12f5003e0038023004e002c078801108ca02846d1801701ca003c2bd86430026070c7854029804602840148adc801b06240064011804a008c003801509b200440008bff0cde02845fb802b165600bc5fd800b15a6062453c80190af62dec0b18bf8805f008c003801500022ffc05086eb096a25d46d1826c8057008c003800117fe)) (q (ReplayFast.packedGroup 3 0x167c00f8b348007000c005859f003e2b72001c5a50b3e184c12c80030a5200e4015802f005a0c0400e8059000a3c0407c803700661cf43da844f08da121c01a40399ad2000e012859d0b3e3064076800280670cec0198338806f20040199318806b167c00f8bfa8067064c06a40058d321c7c3ed873f0cae0cec0028338803b14a412c83010c26007414b823d032e1c8438f87930e7e157c19c805b01a900c612c87d30faa1f6c38a871f0e8609f47be8f008013002450e400d80620052003c00d142d000600080068047008c4b240318cde001a017c63b000d00b601180a08057190c0034029801a286200dc2c3000d) (q (ReplayFast.packedGroup 1 0x6c008400180020034013800f000a000c01681010012033c5294009805a193400c8013004600c44264005804a005a000c01500020022001c0270006) (ReplayFast.packedGroup 0 0xb0002008400340018002007c01440018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33151 : (runProg 6 (evenMask 217) (s33151,get4 s33151 0) p33151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116 h117
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33151 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4012 u42 42) u106 106),(R Z7471 u111 111),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),(R Z4989 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z5761 u42 42) u106 106),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6869 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4341,(R Z7698 u88 88),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5272 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2235,(R Z6090 u111 111),Z2235,Z2235⟩,⟨Z3320,Z7022,Z3320,Z3320⟩⟩,⟨⟨Z500,(R (R Z4585 u42 42) u106 106),Z500,Z500⟩,⟨Z1560,Z5419,Z1560,Z1560⟩,⟨(R u46 Z2456 46),(R Z6514 u88 88),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3524,Z7147,Z3524,Z3524⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4866 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1766,(R (R Z5545 u42 42) u106 106),Z1766,Z1766⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6758 u68 68),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3754,Z7274,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4066 u78 78),(R Z7533 u82 82),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R Z5022 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2016 71),(R (R Z5781 u42 42) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),Z6893,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4391,Z7769,(R u71 Z327 71)⟩,⟨(R u92 Z1373 92),Z5315,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2261,(R Z6190 u88 88),Z2261,Z2261⟩,⟨Z3353,(R Z7055 u83 83),Z3353,Z3353⟩⟩,⟨⟨Z543,Z4698,Z543,Z543⟩,⟨Z1594,Z5446,Z1594,Z1594⟩,⟨(R (R Z2503 u110 110) u111 111),Z6634,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3577,Z7173,Z3577,Z3577⟩⟩,⟨⟨(R u7 Z723 7),(R Z4924 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,Z5590,Z1805,Z1805⟩,⟨Z2831,(R Z6785 u68 68),Z2831,Z2831⟩,⟨Z3823,(R Z7313 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4196,(R (R Z7582 u83 83) u88 88),(R u1 Z41 1)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5193,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u102 Z2067 102),Z5866,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u92 Z3116 92),Z6916,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u1 Z401 1),Z4457,Z7799,(R u1 Z401 1)⟩,⟨(R u92 Z1439 92),(R (R Z5342 u42 42) u106 106),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2294 u106 106),(R Z6298 u83 83),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3422,Z7081,Z3422,Z3422⟩⟩,⟨⟨(R u92 Z575 92),(R Z4750 u78 78),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1633 92),Z5478,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2560,(R Z6716 u68 68),Z2560,Z2560⟩,⟨Z3617,Z7198,Z3617,Z3617⟩⟩,⟨⟨(R Z779 u8 8),(R Z4944 u78 78),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1833,Z5626,Z1833,Z1833⟩,⟨(R u117 Z2864 117),(R (R Z6810 u68 68) u83 83),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3861,Z7383,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4274 u42 42) u106 106),(R Z7623 u83 83),Z156⟩,⟨(R u57 Z1248 57),Z5223,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z6010 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z6965 u83 83),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z446,Z4511,Z446,Z446⟩,⟨(R Z1496 u125 125),(R (R Z5381 u42 42) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2403,(R (R Z6390 u82 82) u111 111),Z2403,Z2403⟩,⟨Z3471,(R Z7107 u88 88),Z3471,Z3471⟩⟩,⟨⟨Z620,Z4811,Z620,Z620⟩,⟨(R u65 Z1695 65),Z5507,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2640 116),(R (R Z6737 u68 68) u88 88),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3665,(R Z7241 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R Z810 u78 78),(R Z4964 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1871,(R (R Z5670 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R (R (R Z6836 u68 68) u88 88) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3923,(R Z7419 u83 83),Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4038,Z7479,(R u1 Z11 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4997 u78 78),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u7 Z1984 7),(R (R Z5766 u42 42) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z6874 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z292 102),Z4349,(R Z7706 u88 88),(R u102 Z292 102)⟩,⟨(R Z1339 u82 82),Z5282,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2239,(R Z6114 u82 82),Z2239,Z2239⟩,⟨Z3324,(R Z7031 u111 111),Z3324,Z3324⟩⟩,⟨⟨Z515,Z4610,Z515,Z515⟩,⟨(R Z1577 u23 23),Z5426,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2463,Z6570,Z2463,Z2463⟩,⟨Z3545,Z7153,Z3545,Z3545⟩⟩,⟨⟨(R u46 Z667 46),Z4882,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1773,(R (R Z5550 u42 42) u106 106),Z1773,Z1773⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6763 u68 68),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3763,(R Z7280 u111 111),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4075 u78 78),(R Z7542 u82 82),(R u65 Z28 65)⟩,⟨Z1076,(R Z5031 u78 78),Z1076,Z1076⟩,⟨Z2035,(R (R Z5788 u42 42) u106 106),Z2035,Z2035⟩,⟨(R u121 Z3058 121),Z6897,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4402,Z7776,(R u71 Z331 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5324,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2273,Z6214,Z2273,Z2273⟩,⟨Z3372,Z7063,Z3372,Z3372⟩⟩,⟨⟨Z547,(R Z4735 u78 78),Z547,Z547⟩,⟨Z1600,Z5453,Z1600,Z1600⟩,⟨(R u57 Z2509 57),Z6654,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z7182,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z739 71),(R Z4929 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1815,Z5597,Z1815,Z1815⟩,⟨(R (R Z2849 u23 23) u53 53),(R Z6789 u68 68),(R (R Z2849 u23 23) u53 53),(R (R Z2849 u23 23) u53 53)⟩,⟨Z3827,Z7336,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4214 u42 42) u106 106),(R Z7601 u83 83),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),Z5200,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2072 102),(R Z5958 u68 68),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3206 126),(R Z6933 u83 83),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4475 u42 42) u106 106),Z7814,(R u65 Z415 65)⟩,⟨Z1461,Z5349,Z1461,Z1461⟩,⟨(R u46 Z2304 46),Z6326,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3428,(R Z7088 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R u92 Z582 92),(R (R Z4774 u42 42) u106 106),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u92 Z1651 92),Z5485,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6723 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3633,(R Z7208 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R Z784 u8 8),(R Z4949 u78 78),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R Z1844 u52 52),Z5642,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2869,(R (R Z6814 u68 68) u83 83),Z2869,Z2869⟩,⟨Z3866,(R Z7399 u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4286,(R Z7636 u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨(R u121 Z1271 121),(R (R Z5237 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨(R u126 Z3293 126),Z6976,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4560 u42 42) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u126 Z1530 126),Z5390,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2412,(R Z6418 u83 83),Z2412,Z2412⟩,⟨Z3491,Z7114,Z3491,Z3491⟩⟩,⟨⟨Z638,Z4823,Z638,Z638⟩,⟨Z1706,Z5513,Z1706,Z1706⟩,⟨(R u116 Z2647 116),(R Z6743 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3689,Z7258,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4969 u42 42) u78 78) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1897 u53 53),Z5685,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),(R Z6851 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3955,(R Z7438 u88 88),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4055 u78 78),(R (R Z7495 u82 82) u83 83),(R u1 Z15 1)⟩,⟨Z1023,(R (R (R Z5013 u42 42) u78 78) u106 106),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R (R Z5771 u42 42) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z4359,(R Z7714 u88 88),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1359,Z5293,Z1359,Z1359⟩,⟨Z2247,Z6134,Z2247,Z2247⟩,⟨Z3328,(R Z7042 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z525,Z4625,Z525,Z525⟩,⟨Z1582,(R (R Z5433 u42 42) u106 106),Z1582,Z1582⟩,⟨Z2472,Z6598,Z2472,Z2472⟩,⟨Z3550,Z7158,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),Z4893,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,Z5567,Z1787,Z1787⟩,⟨(R u117 Z2761 117),(R Z6773 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3778,(R Z7287 u111 111),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4084 u42 42) u78 78) u106 106),(R Z7552 u82 82),(R u65 Z33 65)⟩,⟨Z1088,(R Z5041 u78 78),Z1088,Z1088⟩,⟨(R (R Z2052 u8 8) u38 38),Z5817,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨Z3071,(R Z6903 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),Z4422,Z7782,(R u71 Z364 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5330 u42 42) u106 106),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2285,(R Z6238 u82 82),Z2285,Z2285⟩,⟨Z3382,(R Z7069 u83 83),Z3382,Z3382⟩⟩,⟨⟨Z553,(R (R (R Z4741 u42 42) u78 78) u106 106),Z553,Z553⟩,⟨Z1604,(R (R Z5467 u42 42) u106 106),Z1604,Z1604⟩,⟨(R u57 Z2522 57),Z6674,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3608,(R Z7188 u82 82),Z3608,Z3608⟩⟩,⟨⟨(R Z754 u111 111),(R Z4935 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1819,(R (R Z5611 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u117 Z2853 117),(R (R Z6797 u68 68) u82 82),(R u117 Z2853 117),(R u117 Z2853 117)⟩,⟨Z3832,(R Z7349 u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4224,(R (R Z7609 u83 83) u111 111),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5209,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2095 57),(R (R Z5974 u68 68) u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,Z6941,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),Z4486,Z7823,(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5360,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z6350 u82 82) u83 83),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3441,(R (R Z7092 u82 82) u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u92 Z591 92),Z4782,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u1 Z1666 1),Z5492,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,(R Z6727 u68 68),Z2625,Z2625⟩,⟨Z3647,(R (R Z7212 u82 82) u111 111),Z3647,Z3647⟩⟩,⟨⟨Z802,(R Z4953 u78 78),Z802,Z802⟩,⟨Z1849,Z5651,Z1849,Z1849⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6823 u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3881,(R Z7405 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4322,Z7661,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5248 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z6046 u82 82),Z2210,Z2210⟩,⟨(R u126 Z3303 126),Z7003,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z4567 u42 42) u106 106),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u126 Z1541 126),Z5396,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2418,(R Z6434 u83 83),Z2418,Z2418⟩,⟨Z3501,(R Z7123 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z647 u78 78),Z4837,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5519,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 Z2695 116),(R Z6748 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3701,Z7265,Z3701,Z3701⟩⟩,⟨⟨(R u65 Z854 65),(R Z4977 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5706,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2952 121),(R Z6857 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3974 u78 78),Z7457,(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4059 u78 78),(R (R Z7515 u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R (R Z1049 u23 23) u53 53),(R (R (R Z5018 u42 42) u78 78) u106 106),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R u7 Z1997 7),(R (R Z5776 u42 42) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z6888 u83 83),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4367,(R (R Z7720 u88 88) u111 111),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),Z5305,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2251,(R Z6158 u111 111),Z2251,Z2251⟩,⟨Z3339,Z7048,Z3339,Z3339⟩⟩,⟨⟨Z535,Z4667,Z535,Z535⟩,⟨Z1589,Z5440,Z1589,Z1589⟩,⟨Z2499,Z6614,Z2499,Z2499⟩,⟨Z3568,Z7163,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),Z4903,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z5584,Z1791,Z1791⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6780 u68 68) u83 83),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3787,Z7300,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4099 u78 78),(R (R Z7561 u82 82) u111 111),(R u1 Z37 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5050 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2057 102),Z5837,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6911,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4431 u42 42) u106 106),(R Z7788 u111 111),(R u1 Z389 1)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5335,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2290 u106 106),Z6266,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3388,Z7076,Z3388,Z3388⟩⟩,⟨⟨Z561,(R Z4745 u78 78),Z561,Z561⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5472 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6706 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7194,Z3613,Z3613⟩⟩,⟨⟨Z770,(R Z4939 u78 78),Z770,Z770⟩,⟨Z1825,(R (R Z5616 u42 42) u106 106),Z1825,Z1825⟩,⟨Z2859,(R (R Z6801 u68 68) u82 82),Z2859,Z2859⟩,⟨Z3854,Z7370,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4260,(R (R Z7615 u83 83) u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1239 57),Z5219,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),(R Z5994 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3246,(R Z6953 u82 82),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z431 65),Z4503,(R Z7837 u111 111),(R u65 Z431 65)⟩,⟨Z1481,(R (R Z5376 u42 42) u106 106),Z1481,Z1481⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6374 u82 82),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3447,(R Z7100 u83 83),Z3447,Z3447⟩⟩,⟨⟨Z605,Z4800,Z605,Z605⟩,⟨(R u1 Z1675 1),Z5500,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2633,(R Z6733 u68 68),Z2633,Z2633⟩,⟨Z3656,(R Z7222 u83 83),Z3656,Z3656⟩⟩,⟨⟨(R Z806 u78 78),(R Z4958 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u116 Z1856 116),(R (R Z5665 u42 42) u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2910 116),(R (R Z6832 u68 68) u88 88),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z3885,(R Z7415 u83 83),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4334,Z7673,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1296,(R (R Z5268 u42 42) u106 106),Z1296,Z1296⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨Z3315,Z7016,Z3315,Z3315⟩⟩,⟨⟨Z493,(R (R Z4578 u42 42) u106 106),Z493,Z493⟩,⟨Z1554,Z5402,Z1554,Z1554⟩,⟨Z2426,Z6470,Z2426,Z2426⟩,⟨Z3517,Z7140,Z3517,Z3517⟩⟩,⟨⟨Z653,(R (R Z4861 u42 42) u106 106),Z653,Z653⟩,⟨(R u102 Z1751 102),Z5531,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2700 116),(R Z6752 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3729,(R Z7269 u111 111),Z3729,Z3729⟩⟩,⟨⟨Z873,(R Z4983 u78 78),Z873,Z873⟩,⟨(R u102 Z1957 102),(R (R Z5756 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2957 121),(R Z6863 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3998,(R Z7465 u111 111),Z3998,Z3998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,Z7474,(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z4990 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R Z5762 u42 42) u106 106),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6870 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4342,(R Z7699 u88 88),(R (R Z271 u8 8) u38 38)⟩,⟨(R u92 Z1315 92),(R (R Z5274 u42 42) u106 106),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2236 u111 111),Z6098,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3321,Z7023,Z3321,Z3321⟩⟩,⟨⟨Z503,(R (R Z4587 u42 42) u106 106),Z503,Z503⟩,⟨Z1563,(R (R Z5421 u42 42) u106 106),Z1563,Z1563⟩,⟨(R u46 Z2458 46),(R Z6518 u88 88),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3528,(R Z7149 u111 111),Z3528,Z3528⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4867 u42 42) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1768,(R (R Z5546 u42 42) u106 106),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6759 u68 68),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3756,(R Z7275 u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4067 u78 78),(R Z7535 u82 82),(R u65 Z25 65)⟩,⟨Z1060,(R Z5023 u78 78),Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R (R Z5782 u42 42) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3055 121),Z6894,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4393,Z7770,(R u71 Z328 71)⟩,⟨(R u92 Z1377 92),(R (R Z5317 u42 42) u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2262,Z6202,Z2262,Z2262⟩,⟨Z3355,(R Z7057 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z544,Z4702,Z544,Z544⟩,⟨Z1595,Z5449,Z1595,Z1595⟩,⟨(R (R Z2504 u110 110) u111 111),Z6638,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3579,Z7179,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z4925 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1808,Z5592,Z1808,Z1808⟩,⟨Z2833,(R Z6786 u68 68),Z2833,Z2833⟩,⟨Z3824,(R Z7314 u82 82),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4205,(R (R Z7584 u83 83) u88 88),(R u1 Z42 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5194,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u102 Z2069 102),Z5868,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u116 (R u92 Z3117 92) 116),Z6925,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4459,(R Z7800 u111 111),(R u1 Z402 1)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5344,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2295,(R Z6306 u88 88),Z2295,Z2295⟩,⟨Z3424,(R Z7083 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z576,Z4769,Z576,Z576⟩,⟨Z1635,Z5479,Z1635,Z1635⟩,⟨Z2570,(R (R Z6717 u68 68) u82 82),Z2570,Z2570⟩,⟨Z3619,(R Z7199 u111 111),Z3619,Z3619⟩⟩,⟨⟨(R Z780 u8 8),(R Z4945 u78 78),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1836,Z5630,Z1836,Z1836⟩,⟨(R u117 Z2865 117),(R (R Z6811 u68 68) u83 83),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3862,Z7384,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4275 u42 42) u106 106),(R (R Z7624 u83 83) u111 111),(R (R Z162 u8 8) u20 20)⟩,⟨(R u57 Z1250 57),(R (R Z5225 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2131 u106 106),(R Z6014 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z6967 u83 83),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z451,(R (R Z4554 u42 42) u106 106),Z451,Z451⟩,⟨(R Z1497 u125 125),Z5382,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2404,(R Z6398 u82 82),Z2404,Z2404⟩,⟨Z3472,Z7110,Z3472,Z3472⟩⟩,⟨⟨Z621,Z4812,Z621,Z621⟩,⟨(R u65 Z1698 65),Z5508,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2642 116),(R Z6740 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3666,(R Z7242 u88 88),Z3666,Z3666⟩⟩,⟨⟨Z811,(R Z4965 u78 78),Z811,Z811⟩,⟨(R Z1893 u38 38),(R (R Z5671 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2941 57),(R Z6848 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z3935 u42 42) u106 106),Z7427,(R (R Z3935 u42 42) u106 106),(R (R Z3935 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4042,(R Z7480 u111 111),(R u1 Z12 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5000 u78 78),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u7 Z1986 7),(R (R Z5767 u42 42) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R (R Z6875 u68 68) u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4350,(R Z7708 u88 88),(R Z294 u78 78)⟩,⟨Z1341,Z5286,Z1341,Z1341⟩,⟨(R Z2240 u111 111),(R Z6118 u83 83),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3325,Z7038,Z3325,Z3325⟩⟩,⟨⟨Z518,Z4614,Z518,Z518⟩,⟨(R Z1578 u23 23),Z5428,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u46 Z2465 46),Z6574,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3546,Z7154,Z3546,Z3546⟩⟩,⟨⟨(R u46 Z670 46),Z4886,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1777,Z5552,Z1777,Z1777⟩,⟨(R u116 Z2713 116),(R Z6764 u68 68),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3764,Z7282,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4081 u42 42) u78 78) u106 106),(R Z7546 u82 82),(R u65 Z30 65)⟩,⟨Z1077,(R Z5033 u78 78),Z1077,Z1077⟩,⟨Z2036,Z5805,Z2036,Z2036⟩,⟨(R u121 Z3059 121),(R Z6898 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4410,Z7777,(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5326,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2274,Z6218,Z2274,Z2274⟩,⟨Z3373,Z7064,Z3373,Z3373⟩⟩,⟨⟨Z548,(R Z4736 u78 78),Z548,Z548⟩,⟨Z1601,(R (R Z5464 u42 42) u106 106),Z1601,Z1601⟩,⟨(R u57 Z2515 57),Z6658,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3594,Z7183,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),(R Z4930 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1816,(R (R Z5608 u42 42) u106 106),Z1816,Z1816⟩,⟨(R Z2850 u23 23),(R (R Z6790 u68 68) u111 111),(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z3828,Z7337,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4215 u42 42) u106 106),(R Z7605 u83 83),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z5203,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R Z5962 u68 68),Z2074,Z2074⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R Z6935 u88 88),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4476 u42 42) u106 106),Z7818,(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5351,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2306,Z6330,Z2306,Z2306⟩,⟨Z3430,(R Z7089 u82 82),Z3430,Z3430⟩⟩,⟨⟨(R u92 Z584 92),Z4777,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R Z1656 u88 88),Z5486,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6724 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3642,(R Z7209 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z791,(R Z4950 u78 78),Z791,Z791⟩,⟨Z1845,Z5644,Z1845,Z1845⟩,⟨Z2876,(R (R (R Z6815 u68 68) u83 83) u111 111),Z2876,Z2876⟩,⟨Z3868,(R (R Z7400 u82 82) u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4306,(R Z7637 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),Z5242,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨(R u126 Z3294 126),(R Z6985 u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4562 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u126 Z1533 126),Z5391,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2413,(R Z6422 u83 83),Z2413,Z2413⟩,⟨Z3495,(R Z7120 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z641,Z4825,Z641,Z641⟩,⟨Z1712,Z5514,Z1712,Z1712⟩,⟨Z2651,(R Z6744 u68 68),Z2651,Z2651⟩,⟨Z3690,Z7259,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z821 1),(R Z4971 u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u102 Z1899 102),Z5693,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6852 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z3963,(R Z7440 u88 88),Z3963,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4056 u78 78),(R (R Z7497 u82 82) u83 83),(R u1 Z16 1)⟩,⟨(R Z1044 u23 23),(R (R (R Z5014 u42 42) u78 78) u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1993 7),(R (R Z5772 u42 42) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z6885,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4360,(R (R Z7715 u88 88) u111 111),(R u71 Z318 71)⟩,⟨Z1361,Z5296,Z1361,Z1361⟩,⟨Z2248,Z6138,Z2248,Z2248⟩,⟨Z3333,Z7045,Z3333,Z3333⟩⟩,⟨⟨Z526,Z4627,Z526,Z526⟩,⟨Z1583,Z5435,Z1583,Z1583⟩,⟨(R Z2479 u64 64),Z6602,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3563,Z7159,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),Z4897,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z5570,Z1788,Z1788⟩,⟨(R u117 Z2764 117),(R Z6774 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3780,Z7289,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4086 u78 78),(R Z7553 u82 82),(R u65 Z34 65)⟩,⟨(R Z1097 u30 30),(R Z5042 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2053 u8 8) u38 38),Z5820,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6904 u83 83),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4423,Z7783,(R u71 Z369 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5331,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2286,(R Z6242 u83 83),Z2286,Z2286⟩,⟨Z3384,(R Z7071 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z555,(R Z4742 u78 78),Z555,Z555⟩,⟨Z1605,(R (R Z5468 u42 42) u106 106),Z1605,Z1605⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6678 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3609,(R Z7189 u83 83),Z3609,Z3609⟩⟩,⟨⟨Z758,(R Z4936 u78 78),Z758,Z758⟩,⟨Z1820,(R (R Z5612 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u117 Z2854 117),(R (R Z6798 u68 68) u82 82),(R u117 Z2854 117),(R u117 Z2854 117)⟩,⟨Z3833,Z7364,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z88,Z4234,(R Z7612 u83 83),Z88⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R Z5212 u42 42) u106 106),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2097 57),(R (R Z5978 u68 68) u83 83),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6942,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R Z7824 u111 111),(R u65 Z427 65)⟩,⟨Z1475,(R (R Z5373 u42 42) u106 106),Z1475,Z1475⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R Z6358 u82 82) u88 88),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3443,(R Z7095 u83 83),Z3443,Z3443⟩⟩,⟨⟨(R Z594 u68 68),Z4783,(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R u1 Z1668 1),Z5493,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2629,(R (R Z6728 u68 68) u111 111),Z2629,Z2629⟩,⟨Z3649,(R Z7219 u83 83),Z3649,Z3649⟩⟩,⟨⟨Z803,(R Z4954 u78 78),Z803,Z803⟩,⟨(R u116 Z1850 116),Z5652,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6824 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3882,(R Z7406 u82 82),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4323,Z7667,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1280 121),Z5250,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z6050 u83 83),Z2212,Z2212⟩,⟨(R u126 Z3304 126),Z7005,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4570 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u126 Z1544 126),Z5398,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2420,(R (R Z6438 u83 83) u111 111),Z2420,Z2420⟩,⟨Z3503,(R Z7124 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4839 u42 42) u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u102 Z1739 102),Z5520,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6749 u68 68),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3706,Z7266,Z3706,Z3706⟩⟩,⟨⟨(R u65 Z856 65),(R Z4978 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1914 117),(R (R Z5753 u42 42) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2953 121),(R Z6858 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3982,Z7461,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4060 u78 78),(R (R Z7516 u82 82) u88 88),(R u65 Z20 65)⟩,⟨Z1051,(R (R (R Z5019 u42 42) u78 78) u106 106),Z1051,Z1051⟩,⟨(R u71 Z2007 71),(R (R Z5777 u42 42) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z6889,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4374,(R Z7723 u88 88),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),Z5312,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2252,Z6174,Z2252,Z2252⟩,⟨Z3341,Z7049,Z3341,Z3341⟩⟩,⟨⟨Z538,Z4674,Z538,Z538⟩,⟨Z1590,Z5441,Z1590,Z1590⟩,⟨Z2500,(R Z6618 u111 111),Z2500,Z2500⟩,⟨Z3570,(R Z7164 u111 111),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),(R Z4921 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1793,Z5585,Z1793,Z1793⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6781 u68 68),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3789,Z7301,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4102 u78 78),(R Z7572 u83 83),(R u1 Z38 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5054 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z2058 102),Z5852,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u116 (R u92 Z3106 92) 116),Z6912,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4432 u42 42) u106 106),(R Z7791 u111 111),(R u1 Z392 1)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5337,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2291 u106 106),Z6274,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3390,Z7077,Z3390,Z3390⟩⟩,⟨⟨Z564,(R Z4746 u78 78),Z564,Z564⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5473,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6713 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z7195,Z3614,Z3614⟩⟩,⟨⟨Z771,(R Z4940 u78 78),Z771,Z771⟩,⟨Z1827,Z5617,Z1827,Z1827⟩,⟨Z2860,(R (R Z6802 u68 68) u82 82),Z2860,Z2860⟩,⟨Z3858,Z7377,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4264,(R Z7618 u83 83),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1242 57),Z5220,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R Z5998 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3255,(R Z6955 u82 82),Z3255,Z3255⟩⟩,⟨⟨Z436,Z4506,(R Z7843 u111 111),Z436⟩,⟨Z1487,(R (R Z5377 u42 42) u106 106),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6378 u82 82),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3452,(R Z7101 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z609,(R (R Z4803 u42 42) u106 106),Z609,Z609⟩,⟨(R u65 Z1689 65),Z5501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),(R (R Z6734 u68 68) u82 82),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3658,(R Z7223 u83 83),Z3658,Z3658⟩⟩,⟨⟨(R Z807 u78 78),(R Z4959 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u116 Z1858 116),(R (R Z5666 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2912,(R (R Z6833 u68 68) u88 88),Z2912,Z2912⟩,⟨Z3886,(R Z7416 u83 83),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z247,Z4335,Z7674,Z247⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5269 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨Z3317,Z7017,Z3317,Z3317⟩⟩,⟨⟨Z496,(R (R Z4579 u42 42) u106 106),Z496,Z496⟩,⟨Z1556,Z5409,Z1556,Z1556⟩,⟨Z2427,(R Z6498 u88 88),Z2427,Z2427⟩,⟨Z3519,Z7141,Z3519,Z3519⟩⟩,⟨⟨Z654,(R (R Z4862 u42 42) u106 106),Z654,Z654⟩,⟨(R u102 Z1757 102),(R (R Z5542 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6753 u68 68) u88 88),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3742,Z7271,Z3742,Z3742⟩⟩,⟨⟨Z881,(R Z4984 u78 78),Z881,Z881⟩,⟨(R u102 Z1963 102),(R (R Z5758 u42 42) u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2961 121),(R Z6864 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4002,Z7468,Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4022,Z7475,(R u1 Z6 1)⟩,⟨(R Z888 u20 20),(R (R (R Z4992 u42 42) u78 78) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1977,(R (R Z5763 u42 42) u106 106),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6871 u68 68) u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u102 Z286 102),Z4343,(R Z7701 u88 88),(R u102 Z286 102)⟩,⟨(R u92 Z1317 92),(R (R Z5275 u42 42) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2237 u111 111),Z6102,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3322,(R Z7024 u111 111),Z3322,Z3322⟩⟩,⟨⟨Z512,Z4594,Z512,Z512⟩,⟨Z1566,Z5423,Z1566,Z1566⟩,⟨Z2459,(R (R Z6522 u88 88) u111 111),Z2459,Z2459⟩,⟨Z3530,Z7151,Z3530,Z3530⟩⟩,⟨⟨Z663,Z4868,Z663,Z663⟩,⟨Z1770,(R (R Z5548 u42 42) u106 106),Z1770,Z1770⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6760 u68 68),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3757,Z7278,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4071 u78 78),(R Z7539 u82 82),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z5029 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2022 71),(R (R Z5786 u42 42) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3056 121),Z6895,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4394,Z7771,(R u71 Z329 71)⟩,⟨Z1386,Z5319,Z1386,Z1386⟩,⟨(R Z2264 u42 42),Z6206,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3357,Z7061,Z3357,Z3357⟩⟩,⟨⟨Z545,Z4722,Z545,Z545⟩,⟨Z1597,Z5451,Z1597,Z1597⟩,⟨(R Z2506 u110 110),(R Z6642 u111 111),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3589,Z7180,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4927 u42 42) u78 78) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1813,Z5593,Z1813,Z1813⟩,⟨Z2842,(R Z6787 u68 68),Z2842,Z2842⟩,⟨Z3825,(R Z7325 u83 83),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4206,(R Z7598 u83 83),(R u1 Z43 1)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5196,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u102 Z2070 102),Z5872,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3200 126),Z6926,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4462,Z7808,(R u1 Z404 1)⟩,⟨(R u92 Z1443 92),Z5345,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u46 Z2299 46),Z6318,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3425,(R (R Z7084 u82 82) u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u92 Z578 92),Z4770,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1638 92),Z5481,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6719 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3620,(R (R Z7202 u82 82) u83 83),Z3620,Z3620⟩⟩,⟨⟨(R Z782 u8 8),(R Z4946 u78 78),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1839 u52 52),Z5636,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u117 Z2866 117),(R (R Z6812 u68 68) u83 83),(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3863,(R Z7392 u111 111),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4276 u42 42) u106 106),(R (R Z7627 u83 83) u111 111),(R Z163 u8 8)⟩,⟨(R u121 Z1268 121),Z5234,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R (R Z6018 u68 68) u111 111),Z2189,Z2189⟩,⟨(R u126 Z3291 126),(R (R Z6968 u83 83) u111 111),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z452,(R (R Z4557 u42 42) u106 106),Z452,Z452⟩,⟨(R Z1498 u125 125),Z5383,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2407,(R (R Z6406 u83 83) u88 88),Z2407,Z2407⟩,⟨Z3488,Z7112,Z3488,Z3488⟩⟩,⟨⟨Z625,Z4813,Z625,Z625⟩,⟨(R u65 Z1700 65),Z5509,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2644 116),(R Z6741 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3668,(R Z7243 u88 88),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z814 1),(R Z4966 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5680,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2945 57),(R Z6849 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3939,Z7428,Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4046,(R Z7483 u111 111),(R u1 Z13 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5001 u78 78),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u7 Z1987 7),(R (R Z5768 u42 42) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R (R Z6878 u68 68) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4357,(R Z7712 u88 88),(R u7 Z308 7)⟩,⟨Z1355,Z5290,Z1355,Z1355⟩,⟨(R Z2241 u111 111),Z6122,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3326,(R Z7039 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z519,Z4618,Z519,Z519⟩,⟨(R Z1579 u23 23),Z5429,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u46 Z2467 46),Z6582,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3547,(R Z7155 u111 111),Z3547,Z3547⟩⟩,⟨⟨(R Z673 u30 30),Z4887,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1779,Z5559,Z1779,Z1779⟩,⟨(R u117 Z2757 117),(R Z6771 u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3775,Z7283,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4082 u42 42) u78 78) u106 106),(R Z7547 u82 82),(R u65 Z31 65)⟩,⟨Z1079,(R Z5034 u78 78),Z1079,Z1079⟩,⟨Z2038,Z5810,Z2038,Z2038⟩,⟨(R u121 Z3060 121),Z6900,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4411,Z7778,(R u71 Z333 71)⟩,⟨(R u92 Z1426 92),Z5327,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2275,(R Z6222 u111 111),Z2275,Z2275⟩,⟨Z3375,(R Z7065 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z550,(R Z4737 u78 78),Z550,Z550⟩,⟨Z1602,(R (R Z5465 u42 42) u106 106),Z1602,Z1602⟩,⟨(R u57 Z2516 57),(R Z6662 u111 111),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3596,Z7184,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z745 71),(R Z4932 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1817,(R (R Z5609 u42 42) u106 106),Z1817,Z1817⟩,⟨(R (R Z2851 u23 23) u53 53),(R (R Z6794 u68 68) u82 82),(R (R Z2851 u23 23) u53 53),(R (R Z2851 u23 23) u53 53)⟩,⟨Z3829,(R Z7346 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4218,(R Z7606 u83 83),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),Z5207,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2081,(R Z5966 u68 68),Z2081,Z2081⟩,⟨Z3211,Z6939,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),Z4478,Z7819,(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5353 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z6334,Z2310,Z2310⟩,⟨Z3433,(R Z7090 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z585,Z4778,Z585,Z585⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z6725 u68 68),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3644,(R Z7210 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z794,(R Z4951 u78 78),Z794,Z794⟩,⟨Z1846,Z5646,Z1846,Z1846⟩,⟨Z2878,(R (R Z6818 u68 68) u88 88),Z2878,Z2878⟩,⟨Z3875,(R Z7402 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4312,Z7654,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z5244,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,Z6038,Z2202,Z2202⟩,⟨(R u126 Z3301 126),(R Z6986 u88 88),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4564 u42 42) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u126 Z1535 126),Z5394,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2414,(R Z6426 u83 83),Z2414,Z2414⟩,⟨Z3498,(R Z7121 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z644,(R (R Z4828 u42 42) u106 106),Z644,Z644⟩,⟨Z1715,Z5516,Z1715,Z1715⟩,⟨Z2656,(R (R Z6745 u68 68) u111 111),Z2656,Z2656⟩,⟨Z3691,Z7261,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R Z4972 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5695,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z2949 121),(R (R Z6853 u68 68) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3967,Z7454,Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4057 u78 78),(R Z7505 u82 82),(R u1 Z17 1)⟩,⟨(R (R Z1046 u23 23) u53 53),(R (R (R Z5015 u42 42) u78 78) u106 106),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u7 Z1995 7),(R (R Z5773 u42 42) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z6886,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R Z7718 u88 88),(R u71 Z319 71)⟩,⟨(R Z1362 u28 28),Z5302,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2249,Z6142,Z2249,Z2249⟩,⟨Z3335,Z7046,Z3335,Z3335⟩⟩,⟨⟨Z529,Z4665,Z529,Z529⟩,⟨Z1586,Z5436,Z1586,Z1586⟩,⟨Z2497,Z6606,Z2497,Z2497⟩,⟨Z3564,(R Z7160 u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),Z4901,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,Z5571,Z1789,Z1789⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6775 u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3783,(R Z7293 u82 82),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z35,(R Z4094 u78 78),(R (R Z7554 u82 82) u111 111),Z35⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5044 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2054 u8 8) u38 38),Z5821,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6909,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z4429 u42 42) u106 106),(R Z7784 u111 111),(R (R Z386 u68 68) u88 88)⟩,⟨(R u92 Z1430 92),Z5332,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2287,(R Z6250 u88 88),Z2287,Z2287⟩,⟨Z3385,Z7074,Z3385,Z3385⟩⟩,⟨⟨Z557,(R Z4743 u78 78),Z557,Z557⟩,⟨Z1606,(R (R Z5470 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z6690 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z7191 u88 88),Z3610,Z3610⟩⟩,⟨⟨Z761,(R Z4937 u78 78),Z761,Z761⟩,⟨Z1822,(R (R Z5614 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u117 Z2855 117),(R (R Z6799 u68 68) u82 82),(R u117 Z2855 117),(R u117 Z2855 117)⟩,⟨Z3835,Z7366,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4236,(R Z7613 u83 83),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5214,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2099 57),(R Z5982 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6943 u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4501,(R Z7827 u111 111),(R u65 Z428 65)⟩,⟨Z1476,(R (R Z5374 u42 42) u106 106),Z1476,Z1476⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6366 u82 82),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3445,(R (R Z7096 u83 83) u88 88),Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R Z4789 u42 42) u106 106),Z599,Z599⟩,⟨(R u1 Z1672 1),Z5496,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,(R Z6731 u68 68),Z2630,Z2630⟩,⟨Z3651,(R Z7220 u83 83),Z3651,Z3651⟩⟩,⟨⟨Z804,(R (R (R Z4956 u42 42) u78 78) u106 106),Z804,Z804⟩,⟨(R u116 Z1852 116),(R (R Z5663 u42 42) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6830 u68 68) u88 88),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3883,(R Z7407 u82 82),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4330 u42 42) u106 106),Z7668,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1282,Z5252,Z1282,Z1282⟩,⟨Z2217,(R Z6058 u88 88),Z2217,Z2217⟩,⟨(R u126 Z3305 126),Z7009,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4571 u42 42) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1547 u78 78),Z5400,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2423,(R Z6446 u83 83),Z2423,Z2423⟩,⟨Z3505,Z7138,Z3505,Z3505⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4859 u42 42) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u102 Z1744 102),(R (R Z5522 u42 42) u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 Z2697 116),(R (R Z6750 u68 68) u82 82),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3716,Z7267,Z3716,Z3716⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z4979 u78 78),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u102 Z1951 102),(R (R Z5754 u42 42) u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2955 121),(R Z6859 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3986,Z7463,Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4061 u78 78),(R (R Z7518 u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5020 u42 42) u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),(R (R Z5778 u42 42) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),(R Z6890 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4382 u42 42) u106 106),(R (R Z7727 u88 88) u111 111),(R u71 Z324 71)⟩,⟨(R Z1366 u28 28),Z5313,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2259,(R Z6178 u82 82),Z2259,Z2259⟩,⟨Z3351,(R Z7050 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z540,Z4683,Z540,Z540⟩,⟨Z1591,Z5442,Z1591,Z1591⟩,⟨(R (R Z2501 u110 110) u111 111),Z6626,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3572,(R Z7167 u111 111),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R Z4922 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1796,Z5586,Z1796,Z1796⟩,⟨Z2825,(R (R Z6782 u68 68) u88 88),Z2825,Z2825⟩,⟨Z3818,Z7302,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4111 u78 78),(R (R Z7579 u83 83) u88 88),(R u1 Z39 1)⟩,⟨Z1110,(R Z5055 u78 78),Z1110,Z1110⟩,⟨(R u102 Z2059 102),Z5861,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u92 Z3107 92),Z6913,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u1 Z396 1),Z4434,Z7797,(R u1 Z396 1)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5339,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2292 u106 106),(R Z6282 u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3413,Z7078,Z3413,Z3413⟩⟩,⟨⟨(R Z569 u28 28),(R Z4748 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5474,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6714 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,Z7196,Z3615,Z3615⟩⟩,⟨⟨Z774,(R (R (R Z4942 u42 42) u78 78) u106 106),Z774,Z774⟩,⟨Z1829,Z5622,Z1829,Z1829⟩,⟨(R u117 Z2862 117),(R (R (R Z6807 u68 68) u83 83) u88 88),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3859,Z7378,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4266,(R Z7619 u83 83),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1244 57),Z5221,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2125 121),(R Z6002 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z6963 u83 83),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z440,Z4509,Z440,Z440⟩,⟨Z1490,(R (R Z5379 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6382 u82 82),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3469,(R Z7102 u83 83),Z3469,Z3469⟩⟩,⟨⟨Z615,Z4806,Z615,Z615⟩,⟨(R u65 Z1692 65),Z5502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),(R (R Z6735 u68 68) u83 83),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,(R (R Z7224 u83 83) u111 111),Z3661,Z3661⟩⟩,⟨⟨(R Z808 u78 78),(R Z4961 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u116 Z1861 116),(R (R Z5667 u42 42) u106 106),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2921 116),(R (R Z6834 u68 68) u88 88),(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z3895,(R Z7417 u83 83),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4338,(R Z7675 u111 111),(R Z268 u8 8)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5270 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2225,Z6082,Z2225,Z2225⟩,⟨Z3318,Z7018,Z3318,Z3318⟩⟩,⟨⟨Z497,(R (R Z4582 u42 42) u106 106),Z497,Z497⟩,⟨Z1557,Z5411,Z1557,Z1557⟩,⟨Z2454,(R Z6502 u88 88),Z2454,Z2454⟩,⟨Z3521,Z7145,Z3521,Z3521⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4863 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1762 u106 106),(R (R Z5543 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6756 u68 68),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3750,Z7272,Z3750,Z3750⟩⟩,⟨⟨Z882,(R Z4986 u78 78),Z882,Z882⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z5759 u42 42) u106 106),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u121 Z2962 121),(R Z6865 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4010 u42 42) u106 106),Z7469,(R (R Z4010 u42 42) u106 106),(R (R Z4010 u42 42) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4030,(R Z7476 u111 111),(R u1 Z7 1)⟩,⟨Z932,(R Z4994 u78 78),Z932,Z932⟩,⟨(R u7 Z1981 7),(R (R Z5765 u42 42) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6873 u68 68),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4347,(R Z7705 u88 88),(R u102 Z289 102)⟩,⟨(R u92 Z1326 92),(R (R Z5276 u42 42) u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2238 u111 111),Z6110,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3323,Z7027,Z3323,Z3323⟩⟩,⟨⟨Z514,Z4602,Z514,Z514⟩,⟨(R Z1574 u23 23),Z5424,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2461,(R Z6530 u88 88),Z2461,Z2461⟩,⟨Z3531,Z7152,Z3531,Z3531⟩⟩,⟨⟨(R u46 Z665 46),Z4878,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1771,(R (R Z5549 u42 42) u106 106),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6761 u68 68) u111 111),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3762,Z7279,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4074 u78 78),(R Z7540 u82 82),(R u65 Z27 65)⟩,⟨Z1070,(R Z5030 u78 78),Z1070,Z1070⟩,⟨Z2030,(R (R Z5787 u42 42) u106 106),Z2030,Z2030⟩,⟨(R u121 Z3057 121),Z6896,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4395,Z7772,(R u71 Z330 71)⟩,⟨(R Z1393 u83 83),Z5320,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R Z2268 u42 42),Z6210,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3359,Z7062,Z3359,Z3359⟩⟩,⟨⟨Z546,(R Z4734 u78 78),Z546,Z546⟩,⟨Z1598,Z5452,Z1598,Z1598⟩,⟨Z2507,Z6650,Z2507,Z2507⟩,⟨Z3591,Z7181,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z736 71),(R Z4928 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,Z5595,Z1814,Z1814⟩,⟨(R (R Z2848 u23 23) u53 53),(R Z6788 u68 68),(R (R Z2848 u23 23) u53 53),(R (R Z2848 u23 23) u53 53)⟩,⟨Z3826,(R Z7326 u83 83),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4213 u42 42) u106 106),(R Z7599 u83 83),(R u1 Z44 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R Z5198 u42 42) u106 106),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u102 Z2071 102),(R Z5954 u68 68),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3203 126),Z6927,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4474 u42 42) u106 106),(R Z7812 u111 111),(R u1 Z405 1)⟩,⟨Z1447,Z5347,Z1447,Z1447⟩,⟨(R u46 Z2302 46),Z6322,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3427,(R Z7087 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z579,Z4771,Z579,Z579⟩,⟨(R u92 Z1644 92),Z5482,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6720 u68 68) u88 88),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3632,(R Z7207 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R Z783 u8 8),(R Z4947 u78 78),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R Z1843 u52 52),Z5637,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2868,(R (R Z6813 u68 68) u83 83),Z2868,Z2868⟩,⟨Z3864,(R (R Z7398 u82 82) u83 83),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4278,(R Z7629 u83 83),(R (R Z164 u8 8) u20 20)⟩,⟨(R u121 Z1270 121),Z5235,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z6026 u68 68),Z2194,Z2194⟩,⟨(R u126 Z3292 126),Z6975,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z457,(R (R Z4559 u42 42) u106 106),Z457,Z457⟩,⟨(R Z1499 u125 125),Z5389,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2409,(R Z6414 u83 83),Z2409,Z2409⟩,⟨Z3489,Z7113,Z3489,Z3489⟩⟩,⟨⟨Z637,(R (R Z4816 u42 42) u106 106),Z637,Z637⟩,⟨(R u65 Z1701 65),(R (R Z5511 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2645 116),(R Z6742 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3670,(R Z7244 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z817 1),(R Z4967 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5682,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z2946 57),(R Z6850 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3947,(R Z7437 u88 88),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4054 u78 78),(R (R Z7494 u82 82) u83 83),(R u1 Z14 1)⟩,⟨(R Z943 u23 23),(R (R (R Z5012 u42 42) u78 78) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1990 7),(R (R Z5769 u42 42) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z6880 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4358,(R Z7713 u88 88),(R u7 Z315 7)⟩,⟨Z1358,Z5292,Z1358,Z1358⟩,⟨Z2242,(R Z6126 u88 88),Z2242,Z2242⟩,⟨Z3327,(R Z7040 u83 83),Z3327,Z3327⟩⟩,⟨⟨Z522,Z4619,Z522,Z522⟩,⟨Z1581,Z5431,Z1581,Z1581⟩,⟨(R u46 Z2469 46),Z6586,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3548,Z7157,Z3548,Z3548⟩⟩,⟨⟨Z705,Z4888,Z705,Z705⟩,⟨Z1782,Z5564,Z1782,Z1782⟩,⟨(R u117 Z2758 117),(R Z6772 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3776,(R Z7284 u111 111),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4083 u42 42) u78 78) u106 106),(R Z7548 u82 82),(R u65 Z32 65)⟩,⟨Z1082,(R Z5037 u78 78),Z1082,Z1082⟩,⟨Z2047,Z5814,Z2047,Z2047⟩,⟨Z3069,Z6902,Z3069,Z3069⟩⟩,⟨⟨(R u71 Z362 71),Z4421,(R Z7779 u111 111),(R u71 Z362 71)⟩,⟨(R u92 Z1427 92),Z5328,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2277,Z6234,Z2277,Z2277⟩,⟨Z3378,(R Z7068 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z551,(R Z4738 u78 78),Z551,Z551⟩,⟨Z1603,(R (R Z5466 u42 42) u106 106),Z1603,Z1603⟩,⟨(R u57 Z2521 57),Z6670,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3606,(R Z7185 u111 111),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z748 71),(R Z4934 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R (R Z5610 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u117 Z2852 117),(R (R (R Z6795 u68 68) u82 82) u88 88),(R u117 Z2852 117),(R u117 Z2852 117)⟩,⟨Z3830,(R Z7347 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4220,(R Z7608 u83 83),(R u65 Z70 65)⟩,⟨Z1197,Z5208,Z1197,Z1197⟩,⟨Z2083,(R Z5970 u68 68),Z2083,Z2083⟩,⟨Z3230,Z6940,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z422 65),Z4485,(R Z7820 u111 111),(R u65 Z422 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5358,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6338 u111 111),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3437,(R Z7091 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u92 Z588 92),Z4781,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u1 Z1663 1),Z5489,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6726 u68 68),Z2613,Z2613⟩,⟨Z3645,(R Z7211 u82 82),Z3645,Z3645⟩⟩,⟨⟨Z801,(R Z4952 u78 78),Z801,Z801⟩,⟨(R u116 Z1847 116),Z5650,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2888,(R Z6821 u68 68),Z2888,Z2888⟩,⟨Z3880,(R Z7404 u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4321,Z7656,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z5246,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z6042,Z2207,Z2207⟩,⟨(R u126 Z3302 126),Z7002,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4566 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u126 Z1539 126),Z5395,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2415,(R Z6430 u83 83),Z2415,Z2415⟩,⟨Z3500,(R Z7122 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z646 u78 78),Z4835,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1728,Z5518,Z1728,Z1728⟩,⟨(R Z2665 u83 83),(R Z6747 u68 68),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3696,(R Z7262 u111 111),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z827 1),(R Z4976 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5701,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z2951 121),(R Z6856 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3971,Z7455,Z3971,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4058 u78 78),(R Z7506 u82 82),(R u1 Z18 1)⟩,⟨(R (R Z1047 u23 23) u53 53),(R (R (R Z5016 u42 42) u78 78) u106 106),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨(R u7 Z1996 7),(R (R Z5774 u42 42) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z6887 u82 82),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4366,(R Z7719 u88 88),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z5304,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z6150,Z2250,Z2250⟩,⟨Z3337,Z7047,Z3337,Z3337⟩⟩,⟨⟨Z531,Z4666,Z531,Z531⟩,⟨Z1588,Z5438,Z1588,Z1588⟩,⟨Z2498,Z6610,Z2498,Z2498⟩,⟨Z3566,Z7162,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z714 7),Z4902,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,Z5580,Z1790,Z1790⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6779 u68 68) u82 82),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3784,(R Z7294 u83 83),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4098 u78 78),(R Z7557 u82 82),(R u1 Z36 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5046 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2055 u8 8),Z5826,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6910,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4430 u42 42) u106 106),Z7787,Z387⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5333,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2289 u106 106),Z6262,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3386,Z7075,Z3386,Z3386⟩⟩,⟨⟨Z559,(R Z4744 u78 78),Z559,Z559⟩,⟨Z1614,(R (R Z5471 u42 42) u106 106),Z1614,Z1614⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6698,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3611,Z7193,Z3611,Z3611⟩⟩,⟨⟨Z764,(R Z4938 u78 78),Z764,Z764⟩,⟨Z1823,(R (R Z5615 u42 42) u106 106),Z1823,Z1823⟩,⟨Z2856,(R (R Z6800 u68 68) u82 82),Z2856,Z2856⟩,⟨Z3839,(R Z7367 u111 111),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4246,(R Z7614 u83 83),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨(R Z2105 u42 42),(R (R Z5986 u68 68) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6946 u82 82) u83 83),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4502,Z7829,(R u65 Z430 65)⟩,⟨Z1478,(R (R Z5375 u42 42) u106 106),Z1478,Z1478⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6370 u82 82),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3446,(R Z7099 u83 83),Z3446,Z3446⟩⟩,⟨⟨Z602,Z4799,Z602,Z602⟩,⟨(R u1 Z1674 1),Z5498,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,(R Z6732 u68 68),Z2632,Z2632⟩,⟨Z3654,(R Z7221 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R Z805 u78 78),(R Z4957 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1855,(R (R Z5664 u42 42) u106 106),Z1855,Z1855⟩,⟨(R u116 Z2909 116),(R (R Z6831 u68 68) u88 88),(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨Z3884,(R (R Z7412 u83 83) u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4331 u42 42) u106 106),Z7669,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1288,Z5257,Z1288,Z1288⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨(R u126 Z3306 126),Z7012,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4577 u42 42) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1553,Z5401,Z1553,Z1553⟩,⟨Z2424,Z6466,Z2424,Z2424⟩,⟨Z3506,Z7139,Z3506,Z3506⟩⟩,⟨⟨Z651,(R (R Z4860 u42 42) u106 106),Z651,Z651⟩,⟨(R u102 Z1750 102),Z5527,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6751 u68 68) u83 83),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3722,Z7268,Z3722,Z3722⟩⟩,⟨⟨Z869,(R (R (R Z4981 u42 42) u78 78) u106 106),Z869,Z869⟩,⟨(R u102 Z1954 102),(R (R Z5755 u42 42) u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2956 121),(R (R Z6860 u68 68) u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3990,Z7464,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4063 u78 78),(R Z7532 u82 82),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R Z5021 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2013 71),(R (R Z5780 u42 42) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3045 121),Z6892,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4383 u42 42) u106 106),(R Z7729 u88 88),(R u71 Z326 71)⟩,⟨(R u92 Z1370 92),Z5314,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2260,(R Z6182 u83 83),Z2260,Z2260⟩,⟨Z3352,Z7052,Z3352,Z3352⟩⟩,⟨⟨Z541,Z4686,Z541,Z541⟩,⟨Z1592,(R (R Z5444 u42 42) u106 106),Z1592,Z1592⟩,⟨(R (R Z2502 u110 110) u111 111),Z6630,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3575,Z7169,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R Z4923 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1799,(R (R Z5588 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2830,(R Z6784 u68 68),Z2830,Z2830⟩,⟨Z3822,Z7303,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4114 u78 78),(R (R Z7581 u83 83) u88 88),(R u1 Z40 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5056 u78 78),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2061,Z5862,Z2061,Z2061⟩,⟨(R u116 (R u92 Z3115 92) 116),(R Z6914 u111 111),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4442,Z7798,(R u1 Z398 1)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5340,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2293,(R Z6294 u82 82),Z2293,Z2293⟩,⟨Z3415,(R Z7079 u111 111),Z3415,Z3415⟩⟩,⟨⟨Z573,(R Z4749 u78 78),Z573,Z573⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5476,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6715 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3616,Z7197,Z3616,Z3616⟩⟩,⟨⟨Z777,(R Z4943 u78 78),Z777,Z777⟩,⟨Z1831,Z5625,Z1831,Z1831⟩,⟨(R u117 Z2863 117),(R (R Z6809 u68 68) u83 83),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3860,Z7379,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4273 u42 42) u106 106),(R (R Z7620 u83 83) u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1245 57),Z5222,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),(R Z6006 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3259 u125 125),(R Z6964 u83 83),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z441,Z4510,Z441,Z441⟩,⟨(R Z1495 u125 125),(R (R Z5380 u42 42) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2402,(R Z6386 u82 82),Z2402,Z2402⟩,⟨Z3470,(R Z7103 u83 83),Z3470,Z3470⟩⟩,⟨⟨Z618,Z4810,Z618,Z618⟩,⟨(R u65 Z1694 65),Z5506,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),(R Z6736 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,Z7232,Z3663,Z3663⟩⟩,⟨⟨Z809,(R Z4963 u78 78),Z809,Z809⟩,⟨(R Z1866 u68 68),(R (R Z5669 u42 42) u106 106),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2928 u88 88) u118 118),(R (R Z6835 u68 68) u88 88),(R (R Z2928 u88 88) u118 118),(R (R Z2928 u88 88) u118 118)⟩,⟨Z3915,(R Z7418 u83 83),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4340,Z7677,(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5271 u42 42) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2230,Z6086,Z2230,Z2230⟩,⟨Z3319,(R Z7019 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z499,(R (R Z4583 u42 42) u106 106),Z499,Z499⟩,⟨Z1559,Z5416,Z1559,Z1559⟩,⟨(R u46 Z2455 46),(R Z6506 u88 88),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3522,Z7146,Z3522,Z3522⟩⟩,⟨⟨Z657,(R (R Z4865 u42 42) u106 106),Z657,Z657⟩,⟨Z1765,(R (R Z5544 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6757 u68 68),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3753,Z7273,Z3753,Z3753⟩⟩,⟨⟨Z884,(R Z4988 u78 78),Z884,Z884⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R Z5760 u42 42) u106 106),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u121 Z2963 121),(R (R Z6866 u68 68) u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4011 u42 42) u106 106),Z7470,(R (R Z4011 u42 42) u106 106),(R (R Z4011 u42 42) u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33151 ok33151)
