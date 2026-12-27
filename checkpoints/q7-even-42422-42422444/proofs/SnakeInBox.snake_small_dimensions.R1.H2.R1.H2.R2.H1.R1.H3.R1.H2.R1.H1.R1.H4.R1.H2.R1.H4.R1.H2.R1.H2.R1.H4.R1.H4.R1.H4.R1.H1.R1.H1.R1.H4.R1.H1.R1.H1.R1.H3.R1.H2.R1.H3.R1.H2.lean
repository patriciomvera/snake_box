import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s22123 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822122132363240767512) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 1035927976699150390) (lf 55528894275619) (lf 55528894275619)) (node (lf 1062970472097464516) (lf 7305793433487435923464) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007253)) (node (node (lf 9887580933094851559428) (lf 8855446045267516456984) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 9150503900445091135552) (lf 7449485359) (lf 7449485359)) (node (lf 65426780905495) (lf 891813891356016662) (lf 65426780905495) (lf 65426780905495)) (lf 3195157)) (node (node (lf 46732801187861) (lf 1008892084881113116) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 1053968763756265558) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321423) (lf 7969885260326791331908) (lf 15101321423) (lf 15101321423)) (lf 3375461)) (node (node (lf 972878684850651272) (lf 8486457135990288580660) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 6778560579) (lf 666607513789169672) (lf 6778560579) (lf 6778560579)) (lf 2040037) (lf 1026919680415924276))) (node (node (node (lf 1597579) (lf 8633886957998994522136) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 1008911876090232890) (lf 15369281669) (lf 15369281669)) (node (lf 16040714443) (lf 7969687071156861091852) (lf 16040714443) (lf 16040714443)) (lf 206716307161176)) (node (node (lf 1433745) (lf 8264952078723155656732) (lf 1433745) (lf 1433745)) (node (lf 1369129474381430800) (lf 8412697187890150195264) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6510288981) (lf 7305793443383040573466) (lf 6510288981) (lf 6510288981)) (lf 3227941)) (node (node (lf 117108525670533) (lf 8634103132980131954716) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 1103500665089097736) (lf 12416622745) (lf 12416622745)) (lf 1859683) (lf 3359091)) (node (node (lf 1946378261) (lf 8412724202890844700724) (lf 1946378261) (lf 1946378261)) (node (lf 1026937276495052932) (lf 828744803935240200) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906726117) (lf 105557411708939))) (node (node (node (lf 11074084997) (lf 1116976278525132824) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 1026937269984591930) (lf 1368229) (lf 1368229)) (node (lf 6107603027) (lf 7969687075554907602964) (lf 6107603027) (lf 6107603027)) (lf 16510730430)) (node (node (lf 2214731785) (lf 864776894657544220) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 9150639008433912496192) (lf 1466419) (lf 1466419)) (node (lf 1117015867454554264) (lf 999907975236206624) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3359031)) (node (node (lf 100615582834835) (lf 918833285130829876) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356244535) (lf 1103489671851704356) (lf 35738356244535) (lf 35738356244535)) (lf 195719848542276) (lf 105562176487435)) (node (node (lf 4228112411) (lf 918834384642457654) (lf 4228112411) (lf 4228112411)) (node (lf 581641) (lf 972852292208558088) (lf 581641) (lf 581641)) (lf 16175194343) (lf 1053947873035026443))) (node (node (node (lf 1630343) (lf 954846689658306584) (lf 1630343) (lf 1630343)) (node (lf 15772016811) (lf 1117015860944044090) (lf 15772016811) (lf 15772016811)) (node (lf 117112149942421) (lf 7453376399873705295892) (lf 117112149942421) (lf 117112149942421)) (lf 3227913)) (node (node (lf 10134659219) (lf 8486367050803601473564) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 8412724220483030745172) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305051) (lf 7969885243834116915238) (lf 15101305051) (lf 15101305051)) (lf 3375445)) (node (node (lf 48930482233353) (lf 8486367063997741006900) (lf 48930482233353) (lf 48930482233353)) (node (lf 5570601027) (lf 1103490773108179006) (lf 5570601027) (lf 5570601027)) (lf 13208400242012121219110) (lf 1116976279532273688)) (node (node (lf 87046200935750735069642768) (lf 8633941017687197483062) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129207314768067) (lf 8781397851398063046664) (lf 129207314768067) (lf 129207314768067)) (lf 811059) (lf 136348502523990)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486204919017992585240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 8486511180285328752694) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8707854107422429315212) (lf 8781532959386884407304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147479)) (node (node (lf 10537279629) (lf 8855464059666025971736) (lf 10537279629) (lf 10537279629)) (node (lf 7449468967) (lf 8412670166292385923136) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 7969885235038023893014) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227927)) (node (node (lf 86321931657363) (lf 1080949679992782876) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 1103458883646619656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1008928926708908190) (lf 3506533)) (node (node (lf 120407194837147) (lf 1008905279020646452) (lf 120407194837147) (lf 120407194837147)) (node (lf 6778691653) (lf 828743704423596040) (lf 6778691653) (lf 6778691653)) (lf 61030076604459) (lf 1080962875676033076))) (node (node (node (lf 7158066364012550996100) (lf 8412535036313332006936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 1080969471201902650) (lf 125906229436549) (lf 125906229436549)) (node (lf 794703) (lf 828753600296828940) (lf 794703) (lf 794703)) (lf 16712130745)) (node (node (lf 1302663) (lf 8855247889082935050268) (lf 1302663) (lf 1302663)) (node (lf 16174686383) (lf 8486511185782886891584) (lf 16174686383) (lf 16174686383)) (node (lf 5973385241) (lf 972867685371379744) (lf 5973385241) (lf 5973385241)) (lf 3227943)) (node (node (lf 7822122132367603810436) (lf 9150638988642703196188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711688377) (lf 1103473177566429196) (lf 16711688377) (lf 16711688377)) (lf 7181492323) (lf 3375481)) (node (node (lf 121506572181645) (lf 9150593965840568942644) (lf 121506572181645) (lf 121506572181645)) (node (lf 5839118407) (lf 693629111553441800) (lf 5839118407) (lf 5839118407)) (lf 16175177933) (lf 125351036928011))) (node (node (node (lf 13221601413) (lf 8043645190834743672856) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 125351037157434) (lf 12416589989) (lf 12416589989)) (node (lf 14698586323) (lf 972858889278324756) (lf 14698586323) (lf 14698586323)) (lf 3195139)) (node (node (lf 270353) (lf 981870486714007580) (lf 270353) (lf 270353)) (node (lf 3959873587) (lf 9150539935839179931724) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 7969885242734605287460) (lf 1794139) (lf 1794139)) (lf 3227975)) (node (node (lf 819742003801809030) (lf 1008905279020417076) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819292335) (lf 1103512761596231716) (lf 12819292335) (lf 12819292335)) (lf 195719848296484) (lf 126452897726475)) (node (node (lf 10671579287) (lf 1008906378532044854) (lf 10671579287) (lf 10671579287)) (node (lf 5973254153) (lf 828752500516749320) (lf 5973254153) (lf 5973254153)) (lf 16040943823) (lf 112159246434380))) (node (node (node (lf 10268778629) (lf 8634031073187070640152) (lf 10268778629) (lf 10268778629)) (node (lf 15906201741) (lf 1117018059967332410) (lf 15906201741) (lf 15906201741)) (node (lf 121510330671253) (lf 7305604289999667413014) (lf 121510330671253) (lf 121510330671253)) (lf 3195149)) (node (node (lf 10403111059) (lf 918820091662532636) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 8855464092651374805076) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305045) (lf 972878686393663536) (lf 15101305045) (lf 15101305045)) (lf 3359063)) (node (node (lf 10330573015638421438472) (lf 7822338320538517733428) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13356277955) (lf 1103500669249847366) (lf 13356277955) (lf 13356277955)) (lf 16577847527) (lf 1080949681536499740)) (node (node (lf 3422855203) (lf 8412634131997808754742) (lf 3422855203) (lf 3422855203)) (node (lf 8634058123378647646346) (lf 7231916385199915925512) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2007267) (lf 1053965467167572064)))) (node (node (node (node (lf 1335429) (lf 810731499703140376) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 8486529194683838267446) (lf 15369281699) (lf 15369281699)) (node (lf 778319) (lf 8781541966586139164680) (lf 778319) (lf 778319)) (lf 7986667575)) (node (node (lf 13758472325) (lf 9150666008041444212760) (lf 13758472325) (lf 13758472325)) (node (lf 11745452199) (lf 9150539929242110165056) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 972862187813208090) (lf 66526426882133) (lf 66526426882133)) (lf 3162395)) (node (node (lf 117108525670547) (lf 8855419025868775440412) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107974297) (lf 1103472077786349576) (lf 101717107974297) (lf 101717107974297)) (lf 6510288929) (lf 3441003)) (node (node (lf 8043492070650799079562) (lf 1080962874132316212) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 7453151213295266594824) (lf 125908377182403) (lf 125908377182403)) (lf 131407411962059) (lf 100064886734902))) (node (node (node (lf 1409392645) (lf 864774695634288664) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 981896874993221690) (lf 56628540203047) (lf 56628540203047)) (node (lf 7584096333) (lf 8191246158425383026700) (lf 7584096333) (lf 7584096333)) (lf 2007261)) (node (node (lf 1695903) (lf 7527091322972686172188) (lf 1695903) (lf 1695903)) (node (lf 1450129) (lf 8486529200181396406336) (lf 1450129) (lf 1450129)) (node (lf 66526963769369) (lf 891809487940616224) (lf 66526963769369) (lf 66526963769369)) (lf 3195179)) (node (node (lf 7822230220957885309060) (lf 7822239241346715402292) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 32439015923739) (lf 1103472078591655956) (lf 32439015923739) (lf 32439015923739)) (lf 15772459235) (lf 3473785)) (node (node (lf 990878240020267148) (lf 9150611980239078457396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 113263053914246) (lf 7305604282303086018568) (lf 113263053914246) (lf 113263053914246)) (lf 1941709) (lf 918839882200645639))) (node (node (node (lf 1105927) (lf 8633941001194523066392) (lf 1105927) (lf 1105927)) (node (lf 1351817) (lf 136347495612474) (lf 1351817) (lf 1351817)) (node (lf 14698569875) (lf 7305658332095684329492) (lf 14698569875) (lf 14698569875)) (lf 3318163)) (node (node (lf 11879456905) (lf 1053928081825677340) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 9150611993433217990732) (lf 12148170915) (lf 12148170915)) (node (lf 1558295504352788506) (lf 855785095410728998) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162443)) (node (node (lf 13745439023113) (lf 1080962874132086836) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592289) (lf 1103512761730449446) (lf 4362592289) (lf 4362592289)) (lf 130307497435301) (lf 918817895927611416)) (node (node (lf 14966579351) (lf 1080963973643714614) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 6494001586253917896712) (lf 58829979623499) (lf 58829979623499)) (lf 1974385) (lf 1080976070084001868))) (node (node (node (lf 221195) (lf 1026904284635775000) (lf 221195) (lf 221195)) (node (lf 129754184630436) (lf 1117024657037197370) (lf 129754184630436) (lf 129754184630436)) (node (lf 9003002017000365523092) (lf 999881586956828694) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326221)) (node (node (lf 1220629) (lf 9150503880653881835548) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1026940568519524438) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 891820490707484740) (lf 14832803997) (lf 14832803997)) (lf 3359067)) (node (node (lf 119309428007063) (lf 8412634130898297126964) (lf 119309428007063) (lf 119309428007063)) (node (lf 13624729795) (lf 630578716770140168) (lf 13624729795) (lf 13624729795)) (lf 9076870067985174806694) (lf 98965375107124)) (node (node (lf 11476967587) (lf 954863182332723254) (lf 11476967587) (lf 11476967587)) (node (lf 5167996941) (lf 882806691161735176) (lf 5167996941) (lf 5167996941)) (lf 2023635) (lf 1080989263955099748)))) (node (node (node (node (lf 1335431) (lf 810731501582188568) (lf 1335431) (lf 1335431)) (node (lf 1482917) (lf 918839882200645690) (lf 1482917) (lf 1482917)) (node (lf 7449731147) (lf 7305577262904345001996) (lf 7449731147) (lf 7449731147)) (lf 2023655)) (node (node (lf 81605370723245044590002182) (lf 7527082315773431414812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1035933474257289280) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 7305703371390492999706) (lf 53332287348761) (lf 53332287348761)) (lf 3277089)) (node (node (lf 99516071190661) (lf 8634085118581622439964) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 1103486371437723656) (lf 12416639129) (lf 12416639129)) (lf 123709958095064) (lf 3342703)) (node (node (lf 1286173) (lf 8486484157588052852788) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 675614713043927048) (lf 125908377182341) (lf 125908377182341)) (lf 1071986469458690218) (lf 1035927978913873974))) (node (node (node (lf 4630683653) (lf 1008889885857628184) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1117004865827602490) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 925713) (lf 7305586274501646270484) (lf 925713) (lf 925713)) (lf 16577847487)) (node (node (lf 1140957193) (lf 8412535038512355262492) (lf 1140957193) (lf 1140957193)) (node (lf 16174686353) (lf 8634112159970596012096) (lf 16174686353) (lf 16174686353)) (node (lf 136903762026649) (lf 122058139484192) (lf 136903762026649) (lf 136903762026649)) (lf 3260721)) (node (node (lf 47832447000599) (lf 8486322028001467220020) (lf 47832447000599) (lf 47832447000599)) (node (lf 532533) (lf 16443179040) (lf 532533) (lf 532533)) (lf 15772442819) (lf 3219847)) (node (node (lf 2214846487) (lf 8855491096656953032756) (lf 2214846487) (lf 2214846487)) (node (lf 581701) (lf 101164196823048) (lf 581701) (lf 581701)) (lf 61030076833839) (lf 1026926274868150279))) (node (node (node (lf 581639) (lf 918817892639277080) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 1117012562409111610) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1531272257522515988) (lf 891813891221798932) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3514795)) (node (node (lf 3422724115) (lf 7822284264148849655836) (lf 3422724115) (lf 3422724115)) (node (lf 819754100241744018) (lf 1035944469373567060) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 999920078253867162) (lf 972878685722574886) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391821)) (node (node (lf 48929945346057) (lf 864790090273521716) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953567416) (lf 134702926594110) (lf 12953567416) (lf 12953567416)) (lf 56631493189671) (lf 1008889888743620632)) (node (node (lf 53328528777241) (lf 864791189785149494) (lf 53328528777241) (lf 53328528777241)) (node (lf 120410282221763) (lf 7305658325498614562824) (lf 120410282221763) (lf 120410282221763)) (lf 132507124990128) (lf 123154631229526))) (node (node (node (lf 1269899) (lf 8265123213309972791320) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 8412634137495366893632) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 7305658333195195957270) (lf 52232641470487) (lf 52232641470487)) (lf 3260687)) (node (node (lf 46731190542357) (lf 8486457122796149047324) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578662) (lf 1117015860944044118) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 909835988728627270) (lf 53332690034775) (lf 53332690034775)) (lf 3408225)) (node (node (lf 828746454143238280) (lf 9150503893848021368884) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235375299) (lf 7305541231908302716936) (lf 15235375299) (lf 15235375299)) (lf 16712081639) (lf 98965106901044)) (node (node (lf 12013887651) (lf 8634031089679745056822) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 999900281473581064) (lf 130305886871749) (lf 130305886871749)) (lf 1728691) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 286725) (lf 702645110525100056) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 1053942375477067830) (lf 55528894275589) (lf 55528894275589)) (node (lf 990904631520952460) (lf 7453367386077380771848) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007221)) (node (node (lf 81000833945388945089052676) (lf 9150593950447406153752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 954868679890862144) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 972878684648833046) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227925)) (node (node (lf 83417800140907063963435012) (lf 1026906483659030556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 8486511200076538052698) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321375) (lf 8191246189211708604484) (lf 15101321375) (lf 15101321375)) (lf 3391845)) (node (node (lf 1269787) (lf 8634031088580233429044) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 6051198663690790535176) (lf 55531042021443) (lf 55531042021443)) (lf 2040049) (lf 1053941277911760948))) (node (node (node (lf 1335443) (lf 8855247886883911794712) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 1026926274868150330) (lf 12148056197) (lf 12148056197)) (node (lf 14966972615) (lf 101164465258508) (lf 14966972615) (lf 14966972615)) (lf 25233924214)) (node (node (lf 1695889) (lf 8412526031313100505116) (lf 1695889) (lf 1695889)) (node (lf 1369155862660497424) (lf 8855419045659984740416) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769429) (lf 7453376403172240179226) (lf 66526963769429) (lf 66526963769429)) (lf 3309861)) (node (node (lf 117110136348821) (lf 8855464061865049227292) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 1103503963624030216) (lf 16711622837) (lf 16711622837)) (lf 6913040483) (lf 3391859)) (node (node (lf 1946378253) (lf 8486511179185817124916) (lf 1946378253) (lf 1946378253)) (node (lf 8412670172895966150788) (lf 7231799291609604079624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726093) (lf 9060401210))) (node (node (node (lf 13221568645) (lf 7527136356769936703512) (lf 13221568645) (lf 13221568645)) (node (lf 1450151) (lf 1053958868151468090) (lf 1450151) (lf 1450151)) (node (lf 6107619411) (lf 101165002129428) (lf 6107619411) (lf 6107619411)) (lf 16510599358)) (node (node (lf 3288473609) (lf 918820090991296540) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 9150666030031676768320) (lf 3691421747) (lf 3691421747)) (node (lf 136354006204568) (lf 828753601907441700) (lf 136354006204568) (lf 136354006204568)) (lf 3522871)) (node (node (lf 6715326495144419672198) (lf 954862082686664756) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575607) (lf 1103490771363348516) (lf 12953575607) (lf 12953575607)) (lf 195719848542244) (lf 112159246352395)) (node (node (lf 6375596059) (lf 954863182198292534) (lf 6375596059) (lf 6375596059)) (node (lf 5973270537) (lf 999873890375434248) (lf 5973270537) (lf 5973270537)) (lf 16175194319) (lf 1080969472745799744))) (node (node (node (lf 1122313) (lf 8265096191712208519192) (lf 1122313) (lf 1122313)) (node (lf 15771984035) (lf 1035953265466703930) (lf 15771984035) (lf 15771984035)) (node (lf 121510599237829) (lf 7969885233938512265236) (lf 121510599237829) (lf 121510599237829)) (lf 3260681)) (node (node (lf 10403094675) (lf 8633941003393546321948) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 8486511196778003169364) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853205) (lf 8191246172719034187814) (lf 14832853205) (lf 14832853205)) (lf 3391829)) (node (node (lf 10330573015638421454868) (lf 8633941016587685855284) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033746499) (lf 1103490773510832196) (lf 5033746499) (lf 5033746499)) (lf 13208400238163494748198) (lf 810733698323546119)) (node (node (lf 87046201075363972919787536) (lf 8855301946572114755638) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8043708269824413548682) (lf 7231889363602151653384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 679987) (lf 1008926172358901850)))) (node (node (node (node (lf 1106053) (lf 8633778871607937433624) (lf 1106053) (lf 1106053)) (node (lf 1315106070263537668) (lf 8634085132875273601078) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1062970472097415308) (lf 7453376393276635529224) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8121147447)) (node (node (lf 112710479126669) (lf 9150611964845915668504) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 8486457142587358347328) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 8191246163922941165590) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 99516071190675) (lf 1116978477548617756) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 1103463281693196296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843297) (lf 3457383)) (node (node (lf 120407060603027) (lf 1026919677798563892) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 7010429355525432049672) (lf 55531042086981) (lf 55531042086981)) (lf 1630363545429098570) (lf 1116991672695062580))) (node (node (node (lf 872488965) (lf 8486322012608304431128) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1116998268757737530) (lf 1368103) (lf 1368103)) (node (lf 925775) (lf 882806691430170636) (lf 925775) (lf 925775)) (lf 16711884985)) (node (node (lf 1433735) (lf 9150395794262824747036) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 8634085138372831739968) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865689) (lf 101166210138144) (lf 66526426865689) (lf 66526426865689)) (lf 3309863)) (node (node (lf 7822230220957885309074) (lf 819754092120686644) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622809) (lf 134702523580428) (lf 16711622809) (lf 16711622809)) (lf 7181459523) (lf 3408249)) (node (node (lf 86321998758028) (lf 8486529193584326639668) (lf 86321998758028) (lf 86321998758028)) (node (lf 6912860231) (lf 6125012661583527231496) (lf 6912860231) (lf 6912860231)) (lf 1974509) (lf 136348502523962))) (node (node (node (lf 11074183301) (lf 8265006119719660945432) (lf 11074183301) (lf 11074183301)) (node (lf 1450149) (lf 126450683002938) (lf 1450149) (lf 1450149)) (node (lf 14295916739) (lf 7305649324896429572116) (lf 14295916739) (lf 14295916739)) (lf 3227907)) (node (node (lf 401425) (lf 1008892084880883740) (lf 401425) (lf 401425)) (node (lf 3691405347) (lf 1026932871938097228) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 8191246171619522560036) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 819742003734659206) (lf 1026919677798334516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 134702523793446) (lf 12819292319) (lf 12819292319)) (lf 15369789637) (lf 131950455947275)) (node (node (lf 12819095707) (lf 1026920777309962294) (lf 12819095707) (lf 12819095707)) (node (lf 729097) (lf 7231862342004387381256) (lf 729097) (lf 729097)) (lf 16040943791) (lf 1008918475777507404))) (node (node (node (lf 10268844169) (lf 8855392002071987912728) (lf 10268844169) (lf 10268844169)) (node (lf 15906250893) (lf 1053968763756265530) (lf 15906250893) (lf 15906250893)) (node (lf 9003002018649834406084) (lf 101165136347158) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244301)) (node (node (lf 14161207443) (lf 8412634117704157593628) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 9150611997831264501844) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305037) (lf 7305793455477668479024) (lf 15101305037) (lf 15101305037)) (lf 3408215)) (node (node (lf 84122774184073) (lf 918833285802065972) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713411) (lf 5460866824533992112136) (lf 13624713411) (lf 13624713411)) (lf 16040911047) (lf 1116978478555529244)) (node (node (lf 2886000675) (lf 8486421108292781178934) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 7305703361494888349704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007251) (lf 1080987063388209159)))) (node (node (node (node (lf 1597573) (lf 7084360455804573614104) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 8634103147273783115830) (lf 12148056227) (lf 12148056227)) (node (lf 909391) (lf 8191327221019652587528) (lf 909391) (lf 909391)) (lf 2040055)) (node (node (lf 13758603405) (lf 6715425576528734748700) (lf 13758603405) (lf 13758603405)) (node (lf 12819226795) (lf 981890277923536960) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603545) (lf 999883785980084250) (lf 48934106603545) (lf 48934106603545)) (lf 3178785)) (node (node (lf 117110136283283) (lf 9150566931048665137180) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614297269) (lf 1103473177297993736) (lf 136901614297269) (lf 136901614297269)) (lf 1585320401457315872) (lf 3457387)) (node (node (lf 981871590655615114) (lf 1116991671688151092) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377247941) (lf 7969660047360073564168) (lf 125908377247941) (lf 125908377247941)) (lf 131407411962027) (lf 864791193073483830))) (node (node (node (lf 2483134469) (lf 918817891968040984) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 1026932871938015290) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7583932433) (lf 675621310113693716) (lf 7583932433) (lf 7583932433)) (lf 1941725)) (node (node (lf 1695919) (lf 7822239228152575868956) (lf 1695919) (lf 1695919)) (node (lf 1974449) (lf 8634103152771341254720) (lf 1974449) (lf 1974449)) (node (lf 8120901657) (lf 972874282441244704) (lf 8120901657) (lf 8120901657)) (lf 3178801)) (node (node (lf 1237015) (lf 819754093999734836) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 1103490770289606676) (lf 532539) (lf 532539)) (lf 15369789635) (lf 3506553)) (node (node (lf 120956816359564) (lf 8634112153373526245428) (lf 120956816359564) (lf 120956816359564)) (node (lf 126457193447558) (lf 738665108095631368) (lf 126457193447558) (lf 126457193447558)) (lf 1957999) (lf 954868679756480519))) (node (node (node (lf 73735) (lf 8855301930079440338968) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 1008926169741606970) (lf 1515697) (lf 1515697)) (node (lf 981901281160872082) (lf 7969741118750436147220) (lf 981901281160872082) (lf 981901281160872082)) (lf 3326211)) (node (node (lf 96766755176584) (lf 1080949679992553500) (lf 96766755176584) (lf 96766755176584)) (node (lf 12148170899) (lf 9150666036628746534988) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 882806693175001126) (lf 122610245066907) (lf 122610245066907)) (lf 3195211)) (node (node (lf 48929945346069) (lf 1116991671687921716) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356162593) (lf 134702523875376) (lf 35738356162593) (lf 35738356162593)) (lf 9003074083391570215076) (lf 83571944112152)) (node (node (lf 14966841503) (lf 1116992771199549494) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 828753600028393480) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7584210993) (lf 1008922873824018516))) (node (node (node (lf 352267) (lf 1053925882802651160) (lf 352267) (lf 352267)) (node (lf 129754184630412) (lf 7822338327135587500096) (lf 129754184630412) (lf 129754184630412)) (node (lf 9003002018649834291348) (lf 7305649325995941199894) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162383)) (node (node (lf 29138736029715) (lf 954848888681562140) (lf 29138736029715) (lf 29138736029715)) (node (lf 30239992635415) (lf 1080983764853276758) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832738461) (lf 909834889216999492) (lf 14832738461) (lf 14832738461)) (lf 3391835)) (node (node (lf 119307280490633) (lf 8486421107193269551156) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161600707) (lf 6124949611188743929864) (lf 14161600707) (lf 14161600707)) (lf 16175128805) (lf 864790088797028363)) (node (node (lf 12013838499) (lf 8265096208204882935862) (lf 12013838499) (lf 12013838499)) (node (lf 5167947789) (lf 891813890416492552) (lf 5167947789) (lf 5167947789)) (lf 2023603) (lf 1117018060974129252)))) (node (node (node (node (lf 1597575) (lf 8264952076524132401176) (lf 1597575) (lf 1597575)) (node (lf 1876133) (lf 954868679756480570) (lf 1876133) (lf 1876133)) (node (lf 6375989319) (lf 7969660049559096819724) (lf 6375989319) (lf 6375989319)) (lf 2023607)) (node (node (lf 1187979) (lf 7822230220953321111580) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 1053947873035206720) (lf 16040583343) (lf 16040583343)) (node (lf 8120901719) (lf 882806692369694746) (lf 8120901719) (lf 8120901719)) (lf 3326241)) (node (node (lf 117108257235077) (lf 8855446047466539712540) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622839) (lf 1103489669972656136) (lf 16711622839) (lf 16711622839)) (lf 15101313244) (lf 3408241)) (node (node (lf 18143888236565) (lf 8634058110177997701172) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964839618) (lf 6051207670890045292552) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1071986469458493610) (lf 1053942377423388726))) (node (node (node (lf 4630814725) (lf 1026904284635545624) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 116554004594746) (lf 12282290339) (lf 12282290339)) (node (lf 12396716473472877428752) (lf 7969669061156398088212) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 16577716415)) (node (node (lf 2214731789) (lf 8486322014807327686684) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 8855473088855513284672) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930329) (lf 891820483057057824) (lf 136904298930329) (lf 136904298930329)) (lf 3309873)) (node (node (lf 84022336846697872777953286) (lf 8633895980591412068404) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532509) (lf 134703462531104) (lf 532509) (lf 532509)) (lf 15772442787) (lf 3416479)) (node (node (lf 4228128799) (lf 9150639001836842729524) (lf 4228128799) (lf 4228128799)) (node (lf 5973270597) (lf 882780298318970888) (lf 5973270597) (lf 5973270597)) (lf 13503521126143666798638) (lf 1026926274868150283))) (node (node (node (lf 1122439) (lf 8265060162915189489688) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 1026943867054456890) (lf 1400875) (lf 1400875)) (node (lf 1531272257522401300) (lf 972878684514615316) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3547567)) (node (node (lf 1812127763) (lf 864776896133988380) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1053958868151484500) (lf 1482805) (lf 1482805)) (node (lf 999920078253801626) (lf 999900283486847014) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178833)) (node (node (lf 18143619751945) (lf 8043645206227906461748) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953567408) (lf 134703329247300) (lf 12953567408) (lf 12953567408)) (lf 61029808136231) (lf 1026904286984699928)) (node (node (lf 53330676293661) (lf 8265006136212335362102) (lf 53330676293661) (lf 53330676293661)) (node (lf 129206375243971) (lf 7453232278088559411208) (lf 129206375243971) (lf 129206375243971)) (lf 974947) (lf 125353654517846))) (node (node (node (lf 1400971) (lf 8412724187497681911832) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 8486421113790339317824) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 7969741119849947774998) (lf 47834326425623) (lf 47834326425623)) (lf 3293455)) (node (node (lf 29138736029701) (lf 8634031075386093895708) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437512784544503578646) (lf 1035953265466703958) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909938719) (lf 972886383511928902) (lf 52232909938719) (lf 52232909938719)) (lf 3440993)) (node (node (lf 972861642219094152) (lf 954862082821095476) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8338874188302428700867) (lf 8190984947447971807240) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1974503) (lf 981883683873701940)) (node (node (lf 15235113123) (lf 8855392018564662329398) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 7231979435594699227144) (lf 112713566560397) (lf 112713566560397)) (lf 1108019663920054450) (lf 6715317487938654404632))))) (node (node (node (node (node (lf 286739) (lf 8264843990133075312664) (lf 286739) (lf 286739)) (node (lf 1315079680977813508) (lf 1080963973643943990) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1062962225558880396) (lf 7969876220142187741192) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023543)) (node (node (lf 9887797105876965343236) (lf 8486529178191163850776) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 8043735284817523802176) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 7305793441184017317910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277077)) (node (node (lf 83418980732527781374738436) (lf 1035913683047989276) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 9150666047623862812768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070927) (lf 8191327255104513048646) (lf 14967070927) (lf 14967070927)) (lf 3424613)) (node (node (lf 85231410240267290920763402) (lf 8855392017465150701620) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5704884293) (lf 6124985639985762959368) (lf 5704884293) (lf 5704884293)) (lf 136355549855972) (lf 1053941275965161483))) (node (node (node (lf 1597587) (lf 9150395792063801491480) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 1035933474257109050) (lf 15369412773) (lf 15369412773)) (node (lf 16040714439) (lf 891789696731185164) (lf 16040714439) (lf 16040714439)) (lf 206716307161176)) (node (node (lf 1302667) (lf 8486313007608072929308) (lf 1302667) (lf 1302667)) (node (lf 11216124835161333678096) (lf 9150566950839874437184) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332377) (lf 8191246166121964421146) (lf 53332287332377) (lf 53332287332377)) (lf 3162407)) (node (node (lf 117110136283269) (lf 8634112140179386712092) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614280857) (lf 1103512759717183496) (lf 136901614280857) (lf 136901614280857)) (lf 7181475939) (lf 3506547)) (node (node (lf 18143888187405) (lf 8634085131775761973300) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839556) (lf 7305586267904576503816) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1941739) (lf 119855827861562))) (node (node (node (lf 10000375941) (lf 7822284261949826400280) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 1080980466318344250) (lf 1515687) (lf 1515687)) (node (lf 5839151171) (lf 882786895388737556) (lf 5839151171) (lf 5839151171)) (lf 15973728446)) (node (node (lf 139273) (lf 954848888547131420) (lf 139273) (lf 139273)) (node (lf 3959857203) (lf 954875276960628812) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007576) (lf 972878685588357156) (lf 136354476007576) (lf 136354476007576)) (lf 3350935)) (node (node (lf 711652314142883974) (lf 98961818337332) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575599) (lf 1103500666968145956) (lf 12953575599) (lf 12953575599)) (lf 1603336999258325028) (lf 9060401163)) (node (node (lf 4228112407) (lf 100061329965110) (lf 4228112407) (lf 4228112407)) (node (lf 729157) (lf 6125057697579801018376) (lf 729157) (lf 729157)) (lf 16175194287) (lf 1116998269764829248))) (node (node (node (lf 1677860873) (lf 8412670144302153367576) (lf 1677860873) (lf 1677860873)) (node (lf 1053937981793255562) (lf 1053967664244621370) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510599237781) (lf 8191246162823429537812) (lf 121510599237781) (lf 121510599237781)) (lf 3293449)) (node (node (lf 12013707411) (lf 8855301932278463594524) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 9150593983432754987092) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853197) (lf 972878685991010346) (lf 14832853197) (lf 14832853197)) (lf 3473749)) (node (node (lf 10330573011789929414664) (lf 8855301945472603127860) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5570617411) (lf 1103500669115629636) (lf 5570617411) (lf 5570617411)) (lf 16040911075) (lf 85771235573788)) (node (node (lf 2617548835) (lf 9150449851752004452406) (lf 2617548835) (lf 2617548835)) (node (lf 8634004080183119200394) (lf 7305676339897124077576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1666396739890462770) (lf 1026943869403299936)))) (node (node (node (node (lf 1138821) (lf 8855139800492854706200) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 8855446061760190873654) (lf 1351843) (lf 1351843)) (node (lf 647243) (lf 7969885227341442498568) (lf 647243) (lf 647243)) (lf 7986798679)) (node (node (lf 13758505101) (lf 8634112137980363456536) (lf 13758505101) (lf 13758505101)) (node (lf 12819243183) (lf 8634031095177303195712) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 101165404782618) (lf 53332287348821) (lf 53332287348821)) (lf 3293463)) (node (node (lf 117108257235091) (lf 8412697168098940895260) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719541) (lf 1103464381204840456) (lf 106115288719541) (lf 106115288719541)) (lf 6510338137) (lf 3359083)) (node (node (lf 120407194820755) (lf 1035926877187522612) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747289283) (lf 7231790284410349322248) (lf 117111747289283) (lf 117111747289283)) (lf 1630363545429098538) (lf 1116991671687872523))) (node (node (node (lf 1409359877) (lf 8633895965198249279512) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199971) (lf 954875276826345530) (lf 30239724199971) (lf 30239724199971)) (node (lf 794701) (lf 909828289194442764) (lf 794701) (lf 794701)) (lf 1121531563521802424)) (node (node (lf 1695879) (lf 819740897981153308) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 8855446067257749012544) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967257) (lf 891803990382395424) (lf 8120967257) (lf 8120967257)) (lf 3326247)) (node (node (lf 7822230218758660702340) (lf 7084369478396991160372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9150449853405433594008) (lf 1103490769752735756) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 7181459491) (lf 3424633)) (node (node (lf 120956816408724) (lf 8634103146174271488052) (lf 120956816408724) (lf 120956816408724)) (node (lf 6912925767) (lf 828747002958528520) (lf 6912925767) (lf 6912925767)) (lf 15906676941) (lf 136347495383051))) (node (node (node (lf 13221666949) (lf 8412580072309605793816) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 128649974693946) (lf 12416491657) (lf 12416491657)) (node (lf 14295916691) (lf 7969732111551181389844) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 9731940489) (lf 1026906483658801180) (lf 9731940489) (lf 9731940489)) (node (lf 3691405331) (lf 9150593979034708475980) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224275530) (lf 828755801064947750) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457353)) (node (node (lf 1253401) (lf 1035926877187293236) (lf 1253401) (lf 1253401)) (node (lf 864796144030826654) (lf 1103489671985922086) (lf 864796144030826654) (lf 864796144030826654)) (lf 15906676933) (lf 136348502523915)) (node (node (lf 14966579355) (lf 1035927976698921014) (lf 14966579355) (lf 14966579355)) (node (lf 1477229060987322376) (lf 7305649318299359805448) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 16040911055) (lf 1008918476045942860))) (node (node (node (lf 684626317392527492) (lf 9150539907251877609496) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15906152589) (lf 1080992560946430010) (lf 15906152589) (lf 15906152589)) (node (lf 9003002018649834406036) (lf 891795194289324054) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260685)) (node (node (lf 12013756563) (lf 8486421093999130017820) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 8634112170965712289876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101304989) (lf 7969885249331675054128) (lf 15101304989) (lf 15101304989)) (lf 3473751)) (node (node (lf 119307280507029) (lf 8043699249423435006004) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161584323) (lf 5534653800828964536328) (lf 14161584323) (lf 14161584323)) (lf 16577781959) (lf 819754097556504628)) (node (node (lf 3422871587) (lf 8633995060882726027318) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 7969786148149640167432) (lf 1679437) (lf 1679437)) (lf 2007219) (lf 1080987064931844192)))) (node (node (node (node (lf 1138823) (lf 7527082313574408159256) (lf 1138823) (lf 1138823)) (node (lf 15369281699) (lf 8855464076158700388406) (lf 15369281699) (lf 15369281699)) (node (lf 5302214727) (lf 8781623031379431981064) (lf 5302214727) (lf 5302214727)) (lf 16712130791)) (node (node (lf 7526974222789667537028) (lf 810733698726395932) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 1008911876090413120) (lf 16040452267) (lf 16040452267)) (node (lf 6510288983) (lf 828753601236353050) (lf 6510288983) (lf 6510288983)) (lf 3211553)) (node (node (lf 99516339658901) (lf 8412724189696705167388) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 1103478674856214536) (lf 12953526455) (lf 12953526455)) (lf 123710025212121) (lf 3285391)) (node (node (lf 981870491076804746) (lf 8265123228703135580212) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747289221) (lf 8191020976244990836744) (lf 117111747289221) (lf 117111747289221)) (lf 131407411765419) (lf 100064618528822))) (node (node (node (lf 4630618117) (lf 954846689523875864) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1053954470104891450) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 925793) (lf 828744804740546580) (lf 925793) (lf 925793)) (lf 16376496348)) (node (node (lf 7600842271574581133446) (lf 819740899860201500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 8855464081656258527296) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930389) (lf 108863999754272) (lf 136904298930389) (lf 136904298930389)) (lf 3211569)) (node (node (lf 30238247673875) (lf 8264961099116549947444) (lf 30238247673875) (lf 30238247673875)) (node (lf 483381) (lf 1103472078725873686) (lf 483381) (lf 483381)) (lf 15369789603) (lf 3539321)) (node (node (lf 1302559) (lf 8855473082258443518004) (lf 1302559) (lf 1302559)) (node (lf 126457663250566) (lf 747672307484590088) (lf 126457663250566) (lf 126457663250566)) (lf 62129856929895) (lf 981890277923356679))) (node (node (node (lf 188423) (lf 9150449835259330035736) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 1026940568519524410) (lf 1450121) (lf 1450121)) (node (lf 1744981) (lf 7305703368091958116372) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 1543675923) (lf 1116978477548388380) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1008922871206690900) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 891813892429758502) (lf 122610245001371) (lf 122610245001371)) (lf 3244363)) (node (node (lf 18143619768329) (lf 7527136372163099492404) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362477601) (lf 1103489672657010736) (lf 4362477601) (lf 4362477601)) (lf 1892455) (lf 981868290710913048)) (node (node (lf 53328528793625) (lf 7527136373262611120182) (lf 53328528793625) (lf 53328528793625)) (node (lf 99740291179273090748661770) (lf 7010510420318724866056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 202317723713584) (lf 1080980467862077524))) (node (node (node (lf 614411) (lf 1080947480969527320) (lf 614411) (lf 614411)) (node (lf 129753781928076) (lf 918839882871832640) (lf 129753781928076) (lf 129753781928076)) (node (lf 52232775720983) (lf 7969732112650693017622) (lf 52232775720983) (lf 52232775720983)) (lf 3211535)) (node (node (lf 46730922074131) (lf 8265096193911231774748) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638307581975) (lf 1117012562409111638) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265136760400524181660) (lf 972885284000301124) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3318163)) (node (node (lf 119309428007061) (lf 8633995059783214399540) (lf 119309428007061) (lf 119309428007061)) (node (lf 15235342531) (lf 6493884492663606050824) (lf 15235342531) (lf 15235342531)) (lf 16711999717) (lf 918833285130780683)) (node (node (lf 15235063971) (lf 8412670160794827784246) (lf 15235063971) (lf 15235063971)) (node (lf 1495237412451287052) (lf 909828288926007304) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859795) (lf 1080992562489983082)))) (node (node (node (node (lf 1204363) (lf 8412526029114077249560) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 105558888153146) (lf 12148056197) (lf 12148056197)) (node (lf 13893198023) (lf 828747003226963980) (lf 13893198023) (lf 13893198023)) (lf 16577781943)) (node (node (lf 1187975) (lf 810733700605444124) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1080969471202082880) (lf 1450033) (lf 1450033)) (node (lf 5973401625) (lf 891813891624452122) (lf 5973401625) (lf 5973401625)) (lf 3178789)) (node (node (lf 117110136316053) (lf 9150593952646429409308) (lf 117110136316053) (lf 117110136316053)) (node (lf 136901614297241) (lf 1103490769484300296) (lf 136901614297241) (lf 136901614297241)) (lf 15101313240) (lf 3457393)) (node (node (lf 18143888236557) (lf 8855419039062914973748) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 6124994647185017716744) (lf 954875284410613892) (lf 954875284410613892)) (lf 1062978719843958954) (lf 1053942377691824182))) (node (node (node (lf 9463472261) (lf 1053925882802421784) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 981901273039798330) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 828747003763834900) (lf 1728595) (lf 1728595)) (lf 16040845503)) (node (node (lf 3288473613) (lf 8633895967397272535068) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 9150620994035402981440) (lf 16174817457) (lf 16174817457)) (node (lf 136354476007636) (lf 999906875724562464) (lf 136354476007636) (lf 136354476007636)) (lf 3391797)) (node (node (lf 84023517438318590189256710) (lf 8855256909476329340980) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434205) (lf 1103473179177041956) (lf 434205) (lf 434205)) (lf 8634112179769926238370) (lf 3383707)) (node (node (lf 6375612447) (lf 9150666023434607001652) (lf 6375612447) (lf 6375612447)) (node (lf 4765294601) (lf 891787497707929608) (lf 4765294601) (lf 4765294601)) (lf 13503521126143398363182) (lf 1026926277485690944))) (node (node (node (lf 1237127) (lf 8855355973274968883224) (lf 1237127) (lf 1237127)) (node (lf 10994520702000933650442) (lf 1053965465221333050) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311307530437) (lf 7305766418486741418004) (lf 119311307530437) (lf 119311307530437)) (lf 3178761)) (node (node (lf 3422740499) (lf 8265006121918684200988) (lf 3422740499) (lf 3422740499)) (node (lf 3557187621) (lf 1080980466318360660) (lf 3557187621) (lf 3557187621)) (node (lf 990912328639266970) (lf 1071957877524906022) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244369)) (node (node (lf 48930482233365) (lf 8265006135112823734324) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953518256) (lf 134703463465030) (lf 12953518256) (lf 12953518256)) (lf 65427854647335) (lf 1035911486239457304)) (node (node (lf 53330676293657) (lf 8412580088802280210486) (lf 53330676293657) (lf 53330676293657)) (node (lf 129207314784459) (lf 7969741112153366380552) (lf 129207314784459) (lf 129207314784459)) (lf 974931) (lf 126452897726550))) (node (node (node (lf 1663115) (lf 8486511163792654336024) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 8633995066380284166208) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 7305703369191469744150) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 46730922074117) (lf 8855392004271011168284) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512780695877238806) (lf 1053967664244621398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913153249393488019486) (lf 999907981276201030) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3490145)) (node (node (lf 972878684850667668) (lf 8265096207105371308084) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1613893) (lf 5534689829625983565832) (lf 1613893) (lf 1613893)) (lf 2040039) (lf 1008905281637974068)) (node (node (lf 8338730055520019054755) (lf 9150539923744552026166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793800333) (lf 7305766411889671651336) (lf 121509793800333) (lf 121509793800333)) (lf 2040053) (lf 702645108646051864))))) (node (node (node (node (node (lf 548883) (lf 8412417942723020161048) (lf 548883) (lf 548883)) (node (lf 1315106070263537698) (lf 8855419040162426601526) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1062970472097464460) (lf 8191237149027105013768) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121147495)) (node (node (lf 9887797112474035109892) (lf 8634103130781108699160) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4228243495) (lf 8265096213702441074752) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 7453367393773962166294) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162391)) (node (node (lf 83418980840616371454885892) (lf 1053928081825906716) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 8855491123045232099428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070879) (lf 8781623065464292442182) (lf 14967070879) (lf 14967070879)) (lf 3457381)) (node (node (lf 85232590831888008332066826) (lf 9150539922645040398388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6778626117) (lf 6493920521460625080328) (lf 6778626117) (lf 6778626117)) (lf 1925227) (lf 1053941278180196404))) (node (node (node (lf 1597603) (lf 8264961083723387158552) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 1053947873035026490) (lf 15369281669) (lf 15369281669)) (node (lf 16040845519) (lf 972854491231813644) (lf 16040845519) (lf 16040845519)) (lf 25233924184)) (node (node (lf 1695883) (lf 8633886960198017777692) (lf 1695883) (lf 1695883)) (node (lf 1450159) (lf 8412724209487914467392) (lf 1450159) (lf 1450159)) (node (lf 8120901717) (lf 891802890870751264) (lf 8120901717) (lf 8120901717)) (lf 3211559)) (node (node (lf 6641530511650192507012) (lf 8855473069064303984668) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 1103472078054785036) (lf 12953526425) (lf 12953526425)) (lf 6778806339) (lf 3252619)) (node (node (lf 2214830101) (lf 8855446060660679245876) (lf 2214830101) (lf 2214830101)) (node (lf 5839052867) (lf 7969669054559328321544) (lf 5839052867) (lf 5839052867)) (lf 16175177957) (lf 123154631229498))) (node (node (node (lf 11074117765) (lf 864774697110732824) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 1117009263874179130) (lf 1368201) (lf 1368201)) (node (lf 5839151123) (lf 891794094777696276) (lf 5839151123) (lf 5839151123)) (lf 3162371)) (node (node (lf 3288604689) (lf 85767678803996) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 8412670172889455689804) (lf 3557187619) (lf 3557187619)) (node (lf 1117015867454554264) (lf 7305793448880598712356) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3547567)) (node (node (lf 819738705199775878) (lf 981883680853540916) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953575583) (lf 1103503965503078436) (lf 12953575583) (lf 12953575583)) (lf 1603336999258325028) (lf 123154362793995)) (node (node (lf 6375596055) (lf 981884780365168694) (lf 6375596055) (lf 6375596055)) (node (lf 565257) (lf 6493992579054663139336) (lf 565257) (lf 565257)) (lf 16040943847) (lf 1116998270033264704))) (node (node (node (lf 9739988966106397196292) (lf 8486457120597125791768) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879669901) (lf 1080989262411497530) (lf 11879669901) (lf 11879669901)) (node (lf 119311307415701) (lf 8781541973183208931348) (lf 119311307415701) (lf 119311307415701)) (lf 3178765)) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 8634103163766457532500) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853149) (lf 891813893100847152) (lf 14832853149) (lf 14832853149)) (lf 3490133)) (node (node (lf 10330573015638421454856) (lf 9150449850652492824628) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 6644359235) (lf 1103492972668338246) (lf 6644359235) (lf 6644359235)) (lf 15504007367) (lf 1008892087498440732)) (node (node (lf 2885984291) (lf 7822338321638029361206) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478226456714) (lf 828759097586614280) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023669) (lf 1035951068658057312)))) (node (node (node (node (lf 1204357) (lf 9150287705672744402968) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 9150593966940080570422) (lf 12148056227) (lf 12148056227)) (node (lf 647239) (lf 8191246156226359771144) (lf 647239) (lf 647239)) (lf 7986798647)) (node (node (lf 10537246853) (lf 9150620972045170425880) (lf 10537246853) (lf 10537246853)) (node (lf 16040468655) (lf 8855392024062220468288) (lf 16040468655) (lf 16040468655)) (node (lf 5973401685) (lf 891797393312579610) (lf 5973401685) (lf 5973401685)) (lf 3490073)) (node (node (lf 99516339626131) (lf 8486484144393913319452) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 134699301470216) (lf 12416639157) (lf 12416639157)) (lf 6510338081) (lf 3391851)) (node (node (lf 711654513434574986) (lf 1053941275965440052) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 7305577260705321746440) (lf 125907840311491) (lf 125907840311491)) (lf 1630361895557480490) (lf 1116991672963498036))) (node (node (node (lf 2483101701) (lf 9150404799263056248856) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 112155958018106) (lf 56628540137507) (lf 56628540137507)) (node (lf 925773) (lf 972878683977744396) (lf 925773) (lf 925773)) (lf 2007277)) (node (node (lf 1433759) (lf 7084369465202851627036) (lf 1433759) (lf 1433759)) (node (lf 1581233) (lf 9150593972437638709312) (lf 1581233) (lf 1581233)) (node (lf 6510288921) (lf 972868784883023904) (lf 6510288921) (lf 6510288921)) (lf 3162411)) (node (node (lf 7822230220957683957892) (lf 7527091336166825705524) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 1103500665357533196) (lf 34638576050203) (lf 34638576050203)) (lf 15504023779) (lf 3449251)) (node (node (lf 120956816408716) (lf 8855464075059188760628) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217821735768159698950) (lf 7231817306008113594376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941733) (lf 136348770959418))) (node (node (node (lf 13221798021) (lf 8486367048604578218008) (lf 13221798021) (lf 13221798021)) (node (lf 1515685) (lf 131948912230458) (lf 1515685) (lf 1515685)) (node (lf 14698569923) (lf 828753600833699860) (lf 14698569923) (lf 14698569923)) (lf 3293443)) (node (node (lf 11879456909) (lf 1035913683047759900) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 8634103159368411021388) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275482) (lf 828759099599880230) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490121)) (node (node (lf 18143619768341) (lf 1053941275965210676) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 1103490771497566246) (lf 1581121) (lf 1581121)) (lf 15369543845) (lf 83572212318232)) (node (node (lf 12819095703) (lf 1053942375476838454) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 7969732104954111623176) (lf 1663051) (lf 1663051)) (lf 8855513644349823500462) (lf 1080976069815566412))) (node (node (node (lf 106507) (lf 1008889885857857560) (lf 106507) (lf 106507)) (node (lf 96768433094796) (lf 1117021358502264890) (lf 96768433094796) (lf 96768433094796)) (node (lf 9002984002601856041108) (lf 972859988789952534) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293453)) (node (node (lf 14161240211) (lf 8855355975473992138780) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296204436) (lf 9150621005030519259220) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804045) (lf 8191246178216592326704) (lf 14832804045) (lf 14832804045)) (lf 3490135)) (node (node (lf 119307280507017) (lf 8265060178308352278580) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235326147) (lf 5682227753418909384712) (lf 15235326147) (lf 15235326147)) (lf 15503777959) (lf 98959939239947)) (node (node (lf 6644097059) (lf 8855355989767643299894) (lf 6644097059) (lf 6644097059)) (node (lf 5167996997) (lf 855785093397463048) (lf 5167996997) (lf 5167996997)) (lf 2023651) (lf 1117015861950873696)))) (node (node (node (node (lf 1204359) (lf 7822230218754297856024) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 8855491097756464660534) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989323) (lf 828743704692031500) (lf 6375989323) (lf 6375989323)) (lf 16712130743)) (node (node (lf 385055) (lf 7084360458003596869660) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 1026926274868330560) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 7305658335394219212826) (lf 66526963769431) (lf 66526963769431)) (lf 3244321)) (node (node (lf 117108525703317) (lf 8486511165991677591580) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719513) (lf 134702523547656) (lf 106115288719513) (lf 106115288719513)) (lf 123709958095064) (lf 3309935)) (node (node (lf 981871590588432522) (lf 8412697181293080428596) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311429) (lf 8781316786604770230280) (lf 125907840311429) (lf 125907840311429)) (lf 1071986469458690250) (lf 1008906381149601846))) (node (node (node (lf 2483200005) (lf 83568655548440) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 1080976068271767610) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 794641) (lf 7231799298206673846292) (lf 794641) (lf 794641)) (lf 16577847519)) (node (node (lf 1187857) (lf 8264961085922410414108) (lf 1187857) (lf 1187857)) (node (lf 16174817457) (lf 9150611986836148224064) (lf 16174817457) (lf 16174817457)) (node (lf 123709622493337) (lf 118759604551712) (lf 123709622493337) (lf 123709622493337)) (lf 3244337)) (node (node (lf 30238650343447) (lf 8412535051706494795828) (lf 30238650343447) (lf 30238650343447)) (node (lf 483357) (lf 134702523662358) (lf 483357) (lf 483357)) (lf 15772475619) (lf 3187075)) (node (node (lf 2214846491) (lf 9150620987438333214772) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 792708304429383688) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856929839) (lf 1008911878707740736))) (node (node (node (lf 319495) (lf 7822338305145354944536) (lf 319495) (lf 319495)) (node (lf 1515657) (lf 1080983764853276730) (lf 1515657) (lf 1515657)) (node (lf 1531272257522516036) (lf 7969786154746709934100) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3482023)) (node (node (lf 1812111379) (lf 7527136358968959959068) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1026937269984608340) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867210) (lf 909828290939273254) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375437)) (node (node (lf 48930482233367) (lf 7822284277342989189172) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115624272048) (lf 1103490772168654896) (lf 106115624272048) (lf 106115624272048)) (lf 61029808365607) (lf 1008889888475185176)) (node (node (lf 35736342732825) (lf 7822284278442500816950) (lf 35736342732825) (lf 35736342732825)) (node (lf 120410416455883) (lf 7231871349203642138632) (lf 120410416455883) (lf 120410416455883)) (lf 16175194349) (lf 123154362794070))) (node (node (node (lf 1155211) (lf 1116976278525362200) (lf 1155211) (lf 1155211)) (node (lf 129754184581260) (lf 8265060184905422045248) (lf 129754184581260) (lf 129754184581260)) (node (lf 48934106488855) (lf 828753600967917590) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 29139004497941) (lf 8412670146501176623132) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 1026943867054456918) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 999906881764573252) (lf 1826911) (lf 1826911)) (lf 3342687)) (node (node (lf 119309428007049) (lf 8855355988668131672116) (lf 119309428007049) (lf 119309428007049)) (node (lf 14161633475) (lf 7231754255613330292744) (lf 14161633475) (lf 14161633475)) (lf 1892581) (lf 98961818288135)) (node (node (lf 11476983971) (lf 8486457137089800208438) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849541) (lf 972878683709308936) (lf 121509793849541) (lf 121509793849541)) (lf 1859763) (lf 1117024658043895920)))) (node (node (node (node (lf 1335435) (lf 8486313005409049673752) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 981890277923356730) (lf 15369412773) (lf 15369412773)) (node (lf 14966972619) (lf 7305604284502109274124) (lf 14966972619) (lf 14966972619)) (lf 2039929)) (node (node (lf 1302673) (lf 8043591149838238384156) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 1116998268757917760) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426882073) (lf 972878684917268506) (lf 66526426882073) (lf 66526426882073)) (lf 3195173)) (node (node (lf 99516339626117) (lf 8486529180390187106332) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 1103492968507588616) (lf 12953526453) (lf 12953526453)) (lf 15101296856) (lf 3482023)) (node (node (lf 15944730714125) (lf 9150566944242804670516) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 6493929528659879837704) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175177963) (lf 1116992772206690358))) (node (node (node (lf 10000343173) (lf 1080947480969297944) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1008922871206674490) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 7305604288900155785236) (lf 5839167571) (lf 5839167571)) (lf 16510730462)) (node (node (lf 139277) (lf 8855256896282189807644) (lf 139277) (lf 139277)) (node (lf 132504104607889) (lf 8855491103254022799424) (lf 132504104607889) (lf 132504104607889)) (node (lf 123159866671256) (lf 972886377069330464) (lf 123159866671256) (lf 123159866671256)) (lf 3522869)) (node (node (lf 84023517546408279781031942) (lf 864790088797077556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 134702523777060) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 83571943604235)) (node (node (lf 2080595991) (lf 864791188308705334) (lf 2080595991) (lf 2080595991)) (node (lf 729159) (lf 909801896485847048) (lf 729159) (lf 729159)) (lf 16175194347) (lf 1053947873035026439))) (node (node (node (lf 1368199) (lf 9150503878454858579992) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 1080987063388209210) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330785989) (lf 7305793440084505690132) (lf 121510330785989) (lf 121510330785989)) (lf 3211529)) (node (node (lf 5570224147) (lf 8412580074508629049372) (lf 5570224147) (lf 5570224147)) (node (lf 3557072917) (lf 1117009263874195540) (lf 3557072917) (lf 3557072917)) (node (lf 999919527894007962) (lf 7305793449980110340134) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342673)) (node (node (lf 48929945329673) (lf 8412580087702768582708) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730115) (lf 134704671424600) (lf 5033730115) (lf 5033730115)) (lf 13208400242012121219142) (lf 1080947482513244184)) (node (node (lf 87045020344130017658339344) (lf 8486367065097252634678) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129207314800843) (lf 8191102041038283653128) (lf 129207314800843) (lf 129207314800843)) (lf 811091) (lf 131950455947350))) (node (node (node (lf 1155085) (lf 8634085116382599184408) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 8855355995265201438784) (lf 4228259887) (lf 4228259887)) (node (lf 65427317907479) (lf 7969786155846221561878) (lf 65427317907479) (lf 65427317907479)) (lf 3178773)) (node (node (lf 46732801155093) (lf 9150539909450900865052) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 1080989262411497558) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321435) (lf 7969885257028256448574) (lf 15101321435) (lf 15101321435)) (lf 3514795)) (node (node (lf 972878684850667656) (lf 8412670159695316156468) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 5704818755) (lf 5682263782215928414216) (lf 5704818755) (lf 5704818755)) (lf 1974501) (lf 1026919677798285323)) (node (node (lf 1351717) (lf 1026920777310191670) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 7969849198544423469064) (lf 130305886822541) (lf 130305886822541)) (lf 2007269) (lf 7084252369413516525592))))))
set_option maxRecDepth 524288 in
private def p22123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x376626485089baf13bc6eac6010c69374e278863486eb0dd41b985fa9ba30b3c1744dcf8b4616726e6c5c90c7d372e34e82049b93074c1a64dc78c56131a6e2c1d31a65370e094813101ca0ba26e0c0e1029536fe0f080831b7b19a434a4dbb86de0e82699c29b1a6536e621183b49b6f14c42ce4db58d0619aa6bfcd7f03c136ce1b48423076136c61f980829b5f13bc2364dad86d20ec26ccc027073d365e31584c29b2717f431a4d618ce635826bacd7506991936342864c9af7073c0a4426d84da18d2020c04100d935d614d863e9ae702cc1a64d718b4a09c26b4c5a30c691cf62a783a08e771bbc2f246618cc2019a39cc54f0e6f0da41d0436f86de0db42fd472f89e206ba393c0bd00661c9a185c6a904650c0e18185f306151c9e0378d708e4b01bc6cb472180ae35ca38fc0bb1af51c6601f806c8e2f06e46b446ab84fe1aaa38ac2871b251c160dc8d988dff0a0c6ba406780a6019a0c2c071030908ce02b8232810b01bc042408780de021a12fc07304bd061e0388186810301bc04043d580ea0f521d7c059075d08de02b82368473015c11c413d80aa04f209dc05502750f4e03a83d2810701bc04146d98e5e1c12368c73b0db1192e393864a8d431c9c35046838e4e1a0a339c7370ce5191e39b86468d8f1cdc36846bf8d8e1afa37ec6ff0df91bbe37f86ee8dcf1bfc37346cf8dfe1b3a389c71f0e251c2e38f870a8d9b1c7c36647078e3e1c1a329c73d0ca51c3639e870c8d8b1b1438c46f78d8a1bda36fc6c50dbd1bd637a87168d471bd435146998e2a1a62324c7390c911a7e39c869e8bcb1c942f246538e421792004c6530011193e32780088c9b1934004464b8c960022324c6490011191e32380089b570a4c2df82649acb036c02a8d6487c701f41f142ed8c060bb21f2c07d07c90fa603e83e8847f017c11f426580f60992236c60108d9050e02e8142829701740a5409580ee02520a2c05d0289154e2ff855288e71804239446f8c0211ba235c60108d511c6300847085d7180c17542ef8c060bba174c60305d118b62fe862c832301e40c8418f80f2063a0cac07903290ece03083b2876b01841da441d86e210720fbc05f03ed077e34b81de9b5316b431a4da7829a368a6d2c5390051368e070814780ba051a6bec0c31af9052602e81489adb16c413846b19ada1ac26d0c5b10801354e01e805b1aa50ede03083b69b3f18ac2624d9d8cce1a4639b86909aaf355c11c4d9b80de02f401980809b3303540a7813a8cf3009400783a0846b015c11a406d80b601b204cc6790131365e6bc808485570aac05a46858e2a1a12369c7390da50f9e03e83e69ad702646b5813c87d701f41f54d93838201c46c94d95840a0ce4150400385ea000a6c9c0db05ea04fa33ec67d013136461a081de8ce719cc04c4d8f857a0d6a6b9cd5704691c8e39d87230bc9357e029802f00cd1aae1a982a48007014c6b986f50d5608cc00280031abd35ce02986650d1a35ca6b1c0090132358c3244d8d80ba07440a24d8b83e209ca365c6c50d9535e66bc80988ceb19d404c4d898cc219aa12ec07304b9361e19c8d858666253a6c1c6df0d8a19c232ac6550dbd23ee47d8821130603e445348fb9b0603dc07f88fa9b0721a4080880a9aa311042558d508cb319643734d818df6144a379c73b0de51cb6397872c8cf719ec04c46e38e761b8a357c7370d5d1aa639386a89aff1a5c330c7270cc135f602b8d7c827f015404c8d6b027d35f601680668cd31ce43344d559aaa0a8a6adc5e51ab61c026bac07300ae07ac6ba825f0d4e1ce43584d7b836e067404c80831af319cc39b86669aef02f415146558132195433e46778cee0262364c7270d9135d60f582349ae7019c000813a9ae302041508d6f8cd235b639c86b48d771aec04c46898e4e1a226b5c6890e4e19da35dc6790ada04ea328c6510d751a1e39b86869ad3015401780c102aa359e033871d81321c7432e4d65837e04ea352c7370d49358e39c86749ac31a4c0f0419380f2064a6afc13b00ce1a1c39b865c9abb1a54340c7390d01356e39e87209ab31944355470f8e761c3a6abc6ab0132194433d4d5581321acc38ec7370ce5195e32b871c9aa70334036419780f2065a361c5c10c81196e32d86c29aa311646a7c6e70c4a196632c87329a9b07642894d4b8c0e188235ec73b0d79351e3018d469a9318341d684829a8f0b3c17546c18e7a1b026a2c4e50c69350e09c82fa8de3184c320468f8cb21a3a370c6e10e7a1bc26a0c6e10dd31cf437442ad857e0ab405a4d3f8046009429e408b89e6022c0d74d3d8c22126409c84849a7717a468f46fb8e5a1cbc37d4d39891e34de21f84569a6b003c012839c9a4b0dc4692468b8846074428443b180c20ec22b6c7150d1507d62b3856d0bf507ce0f981f50bf51076030841d076134ce21380b49a6313ac2034d2f881a10ea696c0e1025134ae275840a9a5316c431a4d278bfa184c3164d2580fa10741f14d238c1612c43124d218b6217ac68fc4f30c69347631185431a371cac381c73b0e0534662f58d178b6234562758634860f17e42f881c903960c1a689c3d109a13446304849f0c49343e30586249a1b3434199833b11a53436472833714510a46225844d005107de0fb8291047d342e27c84430999342624d84ad15292b3621784351599) (ReplayFast.packedGroup 6 0xd8c1e94c158152005c68f81908f33006c00587990afe0e823cccecf077e02b405486011da23aec76985088c6f017c02d8bdd00ba2e9c30d86370c3218ec60a879917fd3b4e27186349da33b3c2318dd496df2dbc5b8819f17512dbe0d2819b16dd3ad61dc83c10c02016c5f884631d6a18d4767c01b001616a42a6839e9d6b0f041dc805b17e2119c02e8ba11712122c21a85790fee189c39986fd1da63b0c758c14f0a2536d60418db502091e4e2d4859f07c915e602d87930c563ac425c8eb507820ee45f8846718863b0c2bc875c9d6b12e43158eb51da13ac6030805b0036002c7678bf31d623b1a767c05b0036002c1e083b91d9d1f0e7638bf28f6f1edc21a87c28feb16a42d187f49dab148c2a04ed380b601740bc4ed18b063b0a767ceb117e13b362728e109d971d5c761842d0b521d42764c0611d920f041e38c5e9d93018402d8b8d971e0ee45c64c4380ba016c6214d6382461e9a09ac137026a358a763c3c1078e33c2760c01b001615341d0479985ea1e6275fc0ff08b51e4e75f8ec11d76349c194831b0f253aee030805b18260f04682479380ba016c2be85831d863aec7628ba717821e4c09c82f517fe18f460a87dc9d8b018402e83c11912055465f4ec38eae10d43af4ec19d723afe1958d269d7b018402f805b077e0f2c5ec4c1580c2016c60a855b18193aee02f805d00b62f7463d8155195d3ae675c849d095e1f5a75cc757092a1d4a621cc3518862e2402e805b18d7053c5d04c4380ba30d402d8bb8986b310c0aa815b1869310e621815118d51e5e2d083e48f271e5c0ee87929d6f139c31a4eb580c2017402d8c8117e6055465a475d8eba0eb43a94eb38b5e089471182e89d6316041d0473b8c1a1cec6a44eaf84fa1c82756c1c91d4705bc0a24d9d817e070c0cf84cb1b6236747514eab89e211aa754c01300360084013829108dd3a9e21283b69d4b0fec1b583e29d47035c0cf81869d43186c3204e9f89a6065a1bcc3790bf51bfe026839e8b13156c2c486fe9d3b180c6944e9b835e378407181968b2310842c8837907c93a66304860b1d322a741998a4e9d33281474bc343062a0d6274ace951d2e201c07f88f69d2f03dc08088649d2b207445180f912fd3a4e39587030a813a462e08e8f8c3218fa746c46d08e63a2e225839e9d13185c18d862c9d0f0e24742c5250a813a0e276851a86230c446a34e818c360d0c3214e7f870e150273ec3891c3939ee1ee84089ce70b4c08982ec9cdb16d4294858a9cbb16c404982729a4712dc7104c3d97a6334c1de8cd4982f01dc03d85af044a09d23d3c21905dd1afe35f8e0a8f2303e473b46c38c321b0a3b8c4e50ee11e3e03e807909ce136a3b8c07d00ee008400687710742100a3b8c07d00ee16b4203476d8b6619122f2c5e50ecb1b9c22b474f89e6101a37acc43187a067460b46bf86521e3c35f82af00ee01ec139826f0b4a16bc0ff831f0dea188c3958703066a1e1c73387808deb182c3b646bf86521e3c3c886bf0dea1d9239ac07700f60adc73646f5863e397235fce611ce61e9c0ff86f501e20b9c3b882c305c21afc39a8d23064e1d3a37ac07700f206aa20cc4190b7a1bd433d44cd87a2133273cc44108b139d603e807909c639d26a1c6111a8539de21f849308b11e3e3d7831f0f1d39d622484dc9ce701dc03d807904ea39c631981ae9cdf15942fd4e6d8b5609ca735c7070a8139a6319865b80f601dc73442fb85f6196c3114e69855e09ca733c5250a85399610c82749cc7182c17d86250cb7196c39a476d866a1db2730c07700f213b40d7478f866a1e3a72fc5bf0bb1397619e8770984f067c61341fb8bb6177c24141f983f207ec2fd46f98de61be42894e5b80ae07943234e5980ea105c339420583ca081272bc11905dd39560e5818e9ca70f1c67a4e51884a0ed2727c5491c9b346c3114e4b8e5a1632724c5d50cae1cc2723c93b06722782722c02b07e2020a721c04b02593626330866a810336240404e4180f60a4c05a4e3f8c92197a6b5c0551ad538f602780288d630ad42d8808d04e5097613d82a10d62097212fc27b03ce097a71dc1c901d2052a71cc1cb05260d3270ac4f31c2938de274851e9c6b231419d8a1a9c6710fc24684589c6313b428c4e2f89da147a716c2af06b938ae10c82e88daf13a431a413181c6063a095c131001e04aa1d2c6d707e90e6e1cd8013074938a619182ee9c4f0fec1d24e2580920fec1b5839c9c4717dc2a94e2189c611242364e1f8c3e161270ec6e30e0615042ef84569c3717fc31a4e19889211c270bc22505d9385604981b29c270e4c2a94e118c0618d2707c5310b2d1c3627283dd09ad1b5e38686d68df71bec3124e0d8b4a18d2705c2bd06b9382639586249c0f17fc6d44e058a6a14cc0144e038946116407881b29c03112426b45c58b8a02d26ffc5ab0c6937f609182ec9bf7045c2364df9843e0ba26fbc32706b937d615b85d89be701d40398dee8e5b1cb43884df1855e0d5a6f7c5250b1d134622084d09bdb01d420c86729bd701dc0d74de989ca13726f3c049012937960d280809bc714dc2cb4de189da06ca6efc4e109d606440078094807b00f404a4ddd80f2140427f80b5002e06426edc5b1081136f60408dbd03c103b6076818e8277071417a813a9b6f16846db4da5839e051229dc53b1b49)) (q (ReplayFast.packedGroup 6 0x30323bec00300c21b5437ec3c71a01000e3438747000e018402e805b0dfa119c2ad86d5181a33ec6828c89049e0314144825319da09f465f8ec503721c5c001841319fe18f468346fd8af21fbc3a3806100ba016c00d800b0fa60e8425384bd0ab6303467d8c89049e0a242bf82530fda33b4215827d0e2e32fa36ac6870af21fbc00384b30eae1b2608b811d0ece0cf43be455b80c2017c75e8ce085130f2c66440078d0e006c0058ec90512001c2a2c7cb073e10bc2ad40078512001c030805b171e017461c86870a8a1d5c0aa8c468a8b1a1c003806100b62e3c62c83cb18c618ac14487ef0e8e0f1c0628ec900be3144028814d0d920e4c3eb85450fc91b26030805b171e0f2c631862b0979156e2bf87ec8513001c030805b171e0f2c63183c7018a3b245998c6500ba30e428a8c4702aa1564144805b00c22e3c02e8c3918c6311c0aa8c590c56017c62887610ab6130a2aec72b0dc6116a2adc73f00a20e4c3a9875b0a8b1824310872b0e521c0c37481fb090615142228447005e079471f8d5e8ab3018402d8b8f0796318c764801b00160e741cf84b70ea210bc2bf875e800f0f040034289896e1f3a003c05b172a1b5402d805f170a01745be8b89015a2e040dc873d17263b2420783b9019218ac00383ad08f61204144836703da01bc03a807116d62e445bf84d51d490d9e02d805f170a09f41b2c253170d0a2602d8b93171218ac02f8b8503ca07bc06e8b830e021ca42a785450c421fca0f6c1b90e4103760f781ed0ca5001e02d805f170a01745be80510e8a1f841448365050e0bd433b813f0d92001c06e80df075e15742ac878886cb016c37e8b968513156c14486770d920ebc003836706ca04fc17b82f30f1318843b4c6530e511cf60ab84770ea51c7e1df8b928dab016c5c0805b172a0174585817b0daa145425b87cf1d911bf631e8b8a8dab122c02e805b16fa06e402f8b85172a2c2c34380ad0152018402885790e8e1f5c28487ef097a0eb423d84810752112427187e708e2186406486210e561c0c36785fb0ae20b0431e8723171607bc14382f51aad1b3e1be85210a9615043f246878a160002330c017001604b409485bd8c06347a2d3c6cf0e651326038871e87a70c8409742498056359a0b4cc8302aa32da09dc01b00161cf2000c57900c2016c0b4800117e60f2c7638cfb027631640c3c467097904ee000805b00ba03c40bc816900b601840008bf307961bf467d400182d2018402e80010f6e322a000c579086a10dc2168169045e1e643b48789097a05341e383cb085202b4054806104923b246328c4708c6142426485a70276001c00080db187e135463083d30cc21b5209dc061188e04ec6af824f189504ee26481b900be018462880510cba1a1c348813b030e317461f863d09aa319c63082891bd9169e300806103321fc460c819d187e13542d383930b7a101a3f8c09d00161a1604a866387fe18d2124c579086a10dc2168169045e1e643b48789097a11540a683c7015202740308017001600b406a87b71982340c22e84630fbe30c412481990336025465283fb09ae0642124c05f00c2338c01681050d0a198c6af8d7d1996092467747df834a36d23dbc22f0af210d421681690f321e2425e8601078e0f2c05680a90a12112427184710b4e0e4c3db45a78036002c2d3839e8fab1f54647819f18491f560d2819b183d1e261e383cb015a02a40308b691d76340428487891c4213943e7cec10c691e6605680a9045e0f2c3b481751d76142421a842d02d201841e38d010f1213945b485790f321ede2de86348f3302b4054850909ca169a3c4c01b00161f3c2bf839e8ed308bc1e58169085a15e405680a900c213145b48ebb1d8a14243a88ecb1a891d0e0aa8cba8b4f17fc31a85ad0b4e1f3a362c54d0c691aee030805d18da054462345bd8b521fd43fb87f10a4a3a4c31345bb87ba165a117c579045e12b424a87e0845f10d4216816900b60184607874300be2f6402e8ba5085210dc2bc80ad0152014400d8c0d0ed205340ba8b8f177a03540dc8789097a1424264844909c611c43a586bb0cee19d433e82f305ea1b4c3628bfd0c7a30442dd85bd0b0e14a4117873b088a192c1e9803118162de41fd83e48e97017c030805b0e962f623c4c05b00c201745d281b901aa017c5ec8d6b0e970a241438c110c7a2ff23a1c05b00c22c7403a80710e861d2c6058bb10b52135460a476980c205a402d8c0d0dfb15e426241d58b62024c2054169886a15e41df83b90f321fdc313872b0dc605a43ea8d390fbd05a61e083bf00b605a475a8bf682d310d43cc8169064e0c843db83390f1105a62bc84350f321fdc1df86270e661a3c21687cf0e960ee41e08429086e017c02d8ec303aa05a45ee8c0507261614129824f0aaa2fb45e7827d03ca1c840dc8bc082d315e43a587f70c4e1ccc347816903ab017c02e805b173a2e8c0b3839303aa1614129824f0aaa2e7c76e8b9a82d315e43fb86270e661bf46a6876909de1804347874b00be016c758816903723b5c5eb8da917971614129824f0aaa2fa45e58edd83ca3aba76bced71c293b6e2bc84bc9daf05d423384c68f330ee41e083bf0af202b4054805b0f3230145f88c071dae14242bc844909c611c476cc17509891e4e056801b0f253b5e02d83b907820efc25e8c049da3) (q (ReplayFast.packedGroup 6 0x17402d83c116fa11f41b2850f17010d9602d83bb06ce01745be81c707da01441d583c901960d921e4c65508750eae21c83aa877701bc03a8b6b07f62e421d5c05b06ce01745be81c700a219f437b84fc861b0a24003800300c20c341d5850f188d0eae030805b171e0eec315805d1872071c20880c500be3144028801b00160f241d586770cfa1aa436f83d3073e0fb421d85d10b0a1554127823503ca312a1e9c54f18961c5c62343c980c2016c5c783bb0822017461c801b0016311c0aa83c9073e15642a787470e2e312a1e4c06100ba30e402d8b8f02aa0eec0e380c509ee01441f684e5079230641fd8c6109ae3964224865d0276357c62543c980c2017461c805b171e0eec0e38411018a014401587248787079411943bb80be0184628827d04a631521d5c0ad00c201bc03a8c191d4a3182186c289000e006c005877c8513001c030805b0512119c5c483c118b10a2614486d485cf04fc31a4289827e001c00180610036002c3198463073a13ac27283f7182a0a241e08cf9193a132c3f1850f19690a2602d86330036002c231839d027e139460a83f709d62fd45d684cb0fc6143c5dc426984d22fcc1e48cf084d30f0c1dd8bf082d3182431240198cb2115a003c169000613dc030801b002e002c17382690a3a006400383cb197e0f1c762850f1a021d5c234839d09e60f4a00cc4f70a3a0efc1e0801882d3000c27b816905120c341d5851700310eae1df830d80c2016c27b805d181a2e9428684750a2e1f5a144c2e707820f2c030855b09ee01746768c89082209f412782890a2e32fc28787470e2d09a6030826907820f2c631426980c2016c38f8b8e82d3000c030805d00b6094c134806100ba016c0b48cfb190211d40ac817f0ea505a602e805b0786320c23e817f02d21d4a173c06105ce0f041e58cfa8033017402d8bc1174e143c23e87d6800f018402e805b177a30342888ba508ea1f5a001c3ab0782001c001801907560f2c03083c7061a34021d5c0190006001c030805b075630341e2830d18010eae02d83bf07723014186c30d0a3d0cbe2a685b1073d0c3600d800b08d20bd6275839c85cf018402d8bf3077e2fda134cbf317422fdc5dc817f0e7908e615181fb8d3e1ad20c3c27d03ca1c9404283ab0cd61aa411a413f8036002c30085ff074100660c3800700b6006c0058019027e2fe41dc81750cc2301a09fc0070006061c00c805b0a2a0ee409f8175096e2c5c3e78bf0827f016c00d800b03f604fc3308bf083f7017c02d801b001619845eb413f80ba016c09f81fb17462eec0dc80c90c56103c02d823917c601cc2d78bcb0bae1e4c6048589180508e602d85af0b5609a45e5806f16ed07ee2338ec0827f384400b800b1baa04b209ac62b02ea130a00cc0190c6e061c02d806117e618ac0018bbd000e05d424584c308ce300409a813f0f160cd43d5413f8c12188439486e90906110c3bd83350f4904d602d8061181e02a43a580c900ba2e940dc805f17b22fcc055809d00a2048c1738ddd179a2ec401d81e500e2036c09a86090c421cc4394870b0dd2120c22284430c96193c3aa86771ab204e4209823903f6157a09ac7610ed604e40eb879f061a1f1200cc18700b601845f9862b0fc218dc0c3805b00c22fcc6078bbd0192001c0ba805f17b201745d2848b00a2006417b82f305ea18845fe872b0e621b341e687450ea61d2c31e863b1822104c09f872306c20cbc1738bcd0076079409a432f8ef20cd43d1413f80c2017c29085570ae21f7200cc05b00c22ef4064805d174a06e400c8bfd00b6018402e8ba50152005c3a5863d0e8a30442098197027e036c5d8401980b601845de80c900be2f6402e8ba5015602a400b8019067e1e5475087a3032e2ec438a832f081a2f94605859504c918de0c3805b00c2000c27f8c0e830f0f1c00180070d0e018400d800b0e8614540c38175096e3b1c1d08ec11c35061e00380610036002c0c386611d8d061e00380030d0e1d0c3db8515030e122c31b8601096a1d4c31a87610c120f04310872b0e521c0c37481fb0a8216bc3ad46378182018402e8017001604b4094860305ce066431a8ec10782321466381b90c6d1ede030801b00161e643be83c119691e661e08cba8e87006c0058743197a1e64330c467074219841ce479982ea32e23bec46707420e740ba86618b5a19823a1c18700c2017400b800b01820f046818cfd1916119c0ba81b9025a04a417381990c6e332a36ac01b00160e84703839c8c6f35fc6af41878036005c005814d030e119c1d0839d025215762ff85ad1a3d061e030805d07821d0a001c55d0af2001c0c380030782016c31b86c987722fc231bc55d0af23b64003455d80060f042ae80030d0e15e43f7800700ba016c36a8c13174e1b24230877d0fce1f5c23d84810c6e1884367c60100c2017c39587030d9e15c42fd85c10b8e0b043f687e90e4610bc29287cb07261f923bec3ad0fad1b2602d877c8abb000c34385790fde016c3e984a70d9215743bec3b91809157634385790fde1f4c253837d0ab91b2634385790fde1f4c2538003077a1f4c2aec55d0c4d000e34385790fde018402d80030d921f4c2538edb0dfb1bf460646c98efa001c00186870d921d5c030805d078e1d0e3a18c848efb001c3be857900c2016c76c8bf28efb018402d877d0daa) (ReplayFast.packedGroup 6 0xc17b87cb01e2069c70a82828757356411a40a980e207bc00d800b01520e741cf84b7000a0eac3e587c908fa00021d5c42d085e06463eb87ed075a15cc3f340a9875601c41fd81ef0182001402d801b001602a40378b7105ee1d1c25b83a10e8a0eb42bb8748815301c41fd83f707da0304002800301e202a402d801708522edc5b8840f019611d40e381bf17862ea426a81b3032111d6018805b00be2ed413e80510e4910a603883fb07da03040a6800301aa0014054805f00b6014400b81b907c62dcc5ba840f01920bdc13e8073075211f40f08b7b03322dbc26a819087c706e40a68003006202ec17b83cc80e706e40638d6a80e3001406083d300b60eac2ac827d0132156c06381b9029a000c06a805100e20bdc0f183a9064e1d02038c05b01820eac00285590ab60d4c1a783d304fa031c0dc814d000602a400b83b905ee2fec03881e10332066c0c78bae80e306e406a805b00a21a5c1d4868900e601c43828be3175e0bc471c43a98d2e1a4c3448673075204f21e9c05f00b60f4a00cc627088200621ddc3ad04690dfe0d2819b184107be00283c100060dfc002815308ee03c402e805b03dd0dfe1bf805b000603c402e817b178200141dc82f7180a1d5c17a851e8757094c04c437f80b6000c0a78bc08133000c0788c430131092e362839e845b0fdc31a40ab896e1d4a04cc0c100b60014207800300ba2e8406a80f1015602a404e805102f22ee439f81b901920bdc3ab837f0d121c1409e83a708fa2fe411680990d3207840cc819b1bba2eb2116c73f00b601745d080d500be2f4c028827d045a2f9c325803704962f221bfc05b00ba2e840dc805f17a6014400b86970cee07841438199033613f45f742338036002c1fe83e281830f040024009838e11f409e400580c2001465a800904a632c2016c455073900260018009000a018401680f10d76017c6568d7d0cca194413e80c306760a82016c06100ba31b406a80f10d76017c6568d7d0cbe1a7c340802d020a115402f8061195a006c00583c70f3204ec1d083ab194d00160018009005a018402f805d02b60eec1bf80c1012e06e40dd8c8118f231f41e383cb05ee35f46428c890cba197c31586a50d021a7c2148455020a001406c82331cc61fbc25b876088530174030805f18f2006c005813b074231cc1d5c53f03ca0822060c0090006056c060802d05ee0eaa1bfc3bb00120304001802d00c2017417b825306fe320217bc50b05ed0eee00b81990152000c00483c7031e0eea208c01b001613941f1c46307390eee0cd819902b60304030809d00be0174028800b0faa325c64e8c69194202540dc83fb1946094c03a840d193235f413e871c86ff06e41dd428385ee1d9a004c06100b6000c0048bbd0506142c02d806100ba2e940dc80d5029e04f43448697163a02a404e800b019207840cc81a503362de45d880951bbe34a2141c05b00c201745d2800300122ef40dc80d5029e04f4344869701920bdc0f08199034a0a0c5bc42f78a1e0002141c0c900b6018402e8ba5037203540a7813d0d1a19442b6805f17b201441418be505ee099c21a842b17d61d1c13e80988507032402d806100ba2e940dc80d5029e04f4344869700be2f64054801700e60a0c6b5842903c2063c0cd8bb085ef017c030805b17b2099c5f5827d018e0a8a0f7c17b0ea50026001805b00c200240f78c0d078a300417a806100b62c74078800b0c6a3b042a6846d1a323a3217ac01b001613a417a41ef80b60184001805d174a07bc0a78bbc83df07bc02d806100122fcc6cb84e900b6018458e86350b621d44217875f1d9e1e4c60083ef181507be245805b00c2002400180ad0152027400d8017001612dc25d81ef0a2a138427584ed181e06441ce83e3012a2ec46008c0b16f200e46ce41ef8006016c0308009177a2c7404e800b0a3618d427b8ec1180207bc0cc81a516f216c404a41ef800600e402d8061019201745d281b90012142c06a805f17b201440f086970d061a240828705087e0dfc17982f709061bac37787230e6607bc313874d0c950f360d28dbe86cf00c405d87de826b17d4238400980b601840018bf3026a0cac02d806100062fcc02e8ba506ce30345de84750a1e1d1c208847908fe03240dc80d500be2f6407884bd0fde0f341be80390c421ca406e80090fda10bc3e584ef08e217d428685850aaa094c7578bea8a1b16b4127855280131d1c02885d1001215fc3f24009870e0e0421d86df001111d6030805b00ba2e941b38c0d000603c405680a9181e15e40008509097a1fbc22484e30c1211c41be83cd8c42169c1e6436788ea125424d85790fdd04d602d806100ba2e9475c8c0d098a15e45de814f0a1e1d5a001c367026a018402d850d026a000a2adc06100b6001e5dd83b91779000e764800702ea000c6cf455987722fa22abc253176d000e1b3813500c2016c001850d8d922fca27ece551759000e003800309ee04d428d8017001613a42768ec902ea04a221cc05d00b60ee45d1441b97b20f4e1dc8bd6877705541d5cd7f00cd0d9e1e383c1026a001c001806119e2317c1b3806119e218ac62f817509ee130c232851a86cf18ac76c430d88fa1d4a09ac00b003604d41cf854d000e0e74144c46305cd04d61448007061a119c09a436580be016c0648bb4861b000c186841b0512)))) (q (q (ReplayFast.packedGroup 6 0x9c23a1c1db03ae21ea2bcc57911bd1c4625684b310f51bee0ed880a8a271bec28946d98e221b64742474181c6049a39fc33514b905fe19a817e8e7b0094009812c8e3f0ccc4a3471d81261c5e25186cd0c4d1c56199894c8cab2524199895c8c6f18dc19a86548e0b0ce437bc335143d1bbe3898dee8dc30ce454746d585860b82367c0ff1aa11b36279872b0dc6380a362c337113d000e294860700051aee37387088323181c0c88e6c8d6b229419d89608d570df42a9468d8d1a16222adc72b0c4d11d623a855a8d2718ac5dc468d867a0ce447244d18882134437084568d0f38743954685809e0e82340c33d115d19f67298bf68ccb10842ec46639a9e116a0bfc339145504fe09f817e8cc336144b1465f856a09da32ac339143518de4a1833312ad175e1d6855e8b830e2469c442988f210a22d3c2af04ed1626454833b12c9089e1cb82270aa510e623b84388af30764426457392be0cec451456d8ada0cf419c88d88adb226c19d89568ab7229c19d89628ab307743fc455792a20cdc454454d8142027c1328023031d151630986428a730cd43fe450d856209da27ec483067a0cd4465448392920cdc450447f866a0cf4462447d91360cdc4a14479867a0cd4468447786720cf419a88c088eb0ce419e88e288c7252c19b88a28873104421bc33b06662252214c94f066e229a208c897066e24fa1fbc4ed1d350f8e05d8dbc87a7031c6f24051817601421e6ce750ee102b630480ac80b701dc02d43a9806602121d3c4e51cf508160178204874b02fc6d8437f806237921b2c0c70d550cbe27981d4862303a4756430d8b42383a040c1cd01010c2e08a831085ef0f9c1f2844906d611c217ac427052a02d2173c33f06b50a2619c83350f410a0e117824b8cb23442119c2af06b508be07f8e76845b12d431641ef80ea01bc2d785a50b621dfc3c28775070e0e946f941ed86863a820c8c72d0c49061e2fc8308827f05246e081808277108414a85950b9d04de19a8333102503be71a8333066e2362060c333066e236a056c491087e121a055c801094e203a04cc37f184e3242030c4e908d900ae0158060810303bc74f405b80b60334699403d819a00f203fc44909b1019e2b58ea680c302e4040806680bf168c29c83db0b2d01762768dfe806f1a7c353401b8926126424f8ae48017010c03640058c0e148c749862280071da43114001800a000400183c100ba016c1df8ba68007017402d8001000a000c1e08b98800700141e0805f0002001400180f100ba016c00d800b00c22db40d2807f006e0e741418463036501fe001800100ba016c0308b6d034a017c078828309e606ca030c00100be001401b82f700c2006c005854480c3016c000805d161a001401b82330cc5017e00080050036002c01b832f000200141738037878210e2000c0050782000200bc4ef08e1000600180170002053c2ad4001800207bc002805f006e131202fc00103de026402f862b0ec1017e28580010e7e005c0f7848b000a000c078806100be016c30f87530eba130c24084e908e218842f885f50e6215c432b85b30b821d7c2ea83b907a601fc5dd40a98b5a17fc68a409d8882115a01bc30d0af1005e00080050006006c0058017029e00dc1cf87510eba10bc2b9875e806f000c00b814f05ee03240dc83ed00a200da03fc14f04fa0fda038c1a703c1014601883cc806f07bc04c862b000200dc1c984c2806f000c00b814f000207bc04c862b0ec20bdc3ab873f0192001420783c10916035400d800b0742115405583ad074e120423d86210e52093c028803700e201fc72d867f034e041203fc05f00b60272038c2f5037204fc02f805b1dba198c5b9405180be016c5e2825301ba2f1c13e81ec802f00040f780991b3e005c00282f5027e006c005824b00b60f045b883ff05cd005e00283c1000207bc001809900b601fc01880bf002e367c5df83f100a216c4698405180b6017c5da80510036002c1cf87510a9e2ecc0388556802f02a40f7809900020a2400b40a9815a006c00583f90f2e0e7a038c1e504fa02140c3866b026e0c2a00bc13f1d82006c03f8017001608b41ce40179d82006c005839d1a62371a000c1ef00060354002805f00b6006c00580c100e204fc054800100de01fc01880bf002e18cc17a846308220e7409d8c1507da13cc5b7828301062ed45df8bb30cce0d8c72d4017800600140f78099018202a40388001017e01fc207805b04a608bc25b819107c62edc00b81c708e908be00d800b073a3b042034017813207bc06084b7045e10a2000c005000602640f780c100e202a4207805f00b600041b28bb517b62dcc17b8075002e02761298bd0802f016c02f8bb50372053406a8017013a04f46b5868904fe1a5c5ea81e10332066c72a8baa813b08cc02d805f176a053423e8bdf013a09fc1408bd50c7a2f8204ec1b9027e035404e805100160ea40f081990d09000603881ef000212dc76082e785ea0b9a1fbc0c90372035402883a906aa078a000c0050006026406080a9081e053406a805b07ee2efc03a8429000210dc0e3847d1ad609f42ab442983de01c404c80050c5612f422e848b0fae1fbc1d6848108f618843f386190d9d064600d800b07da10b42178191073d0fde00280710036002c17b87d7075a1f9c1fb83ed085e0e7c2b987ec87ef) (q (ReplayFast.packedGroup 6 0x11aa266c4430999067e620819f18391a7e35386a90d3e1adc6ca4c8d89e211c2624c30f1ba131060d28c1c987f173c2138642852b0a541324c23983e190a60dc4ef08e5178e2f184869833308c60c419d983631040ce8c489847311c0ce8c3e983b308c0cd8c1c833f067c64646a38d4619ba35cc6990d71322e30086d6991300841cf4c87978e049a642c18f18e7003c6394c7d839a063a63cc1d1029131ce012839e98df009c01282d906dd072648b880903ba2382074c0e9039131b601f812c98d705240a3809f18d3003c0364c6798ce07740ed880298cf211c0ec88da8c9b0dac3264c5d8b423172632cd5304b1318e2d5827098c3138427f84d8845f1b8c1174c5f823a0bba1accbdd0052042c175434386860d62400c4e71b251c4e2d18d928e0f0f8426b45438a4a1c1c38988010a853176298859880ff138c03f4c5986320c0a62ac0d5088e1212118c2310ac131462788dfa986316541f245138946144a60ac5f70bde0c22162c2c50ca52efe1608652900320040ff825b04e11e6e04a827683f307e413243d380620f4a09ec14f027910de0498bbe844f16c411344198b5a384a02dc1d300b50ea619c8436874f02f41d4437f8b460e9a05dc0bb06fd062e273818a863b185c18e8c30880b01d420c4403880a18cc201413d837204f2155c2b505550fde3ce89cf066e0ccc19a88bd13c224ec2768e831c22140c28083f70f3609ac1a2835a8f3b138460a479b8f3a1e6c4e78337176622f2625c04d1a6a04a214dc6130c7e0a6c2a24c438c02130c5af4c3b939e0cd449d4c358c2630c625d862c984f140c28d4c25896e01822e2c5c30b89308645e833b13c10f5e1eb84d6983f0d1c1a280b4982b13fc28d465f8112197a609c049009a06aa608c0791bd5102603b807d0811303e0a083088fa71f2c19c8bca8f931f243e94bd787322f5a606c449089a065a605c1b3035e038c7214bb9809a04b24cac97d013a2652154c27504ee0aa41324bb1836606bc0878bb0972f129c5cb4b89986a2ee46358b8898070e442258470976301e401443a580fa300a0c5c18b176107260e48144806b00d41d24c09839203a40a14c078396065a601c36b00512ff625684a7147d2fc65f88c491726055461d413d81aa04f25fdc2b704ed2fc65f78ba702b631ba5f7c14f02a22f025f6c2b704e22f9e1ad8be5852609925f1c3091b4a0c123e4c4ad0f912f860c484d88f2f12b43cb40eb861203ac2fd4bdf821e00a25eec2d105a600a25ebc39117ad2f6e16a82d700512f662ee845697af048c5eace7305da0b440144bd182460bba5d0c18903592e565ca8ba08e9f024c3a749fd822a0bba3e9c7d313f92f3625189c297971f3c54884a1155d1f3e25387ce9793139c0c484dc978f039407385fa978b13c40d94bc385ae0c125dfc4f31bb52eee27384d6976f0b1416189c8976b02240d74bb3816a02241fb4bb188a213625d7c5a5175713b431a427381120ad41394ba197422a425cacb9509222e5425588469753113c1f24ba3893e21aa5caca83093e21125c8cb9509522e425d0ca9f092621525cfc49b131d2e762538b9c90c3129c259886096eb00745ba4b9d95b6127c4344b9b894e126c56d4b9789362a0a5cacadf093a21b25c8c48f10ed2e3e5d183c119092e2e4f0885102722a6a5c3c4430ecd2e162928e7e8b1f096c2c74b838ba60f222c7c3cf0b1d2dfe1b483b295e7110421f8af296f704e46414b79941e0ba25bbc441087e2a4a4a7c38b129d2dd6006812d0361175e2da85d696e7360c21d4b71901e0ba25b7c5010c892db609c8c8696d713c42364b0b892e2b5a3c2c37d0f092bd627b864495cb0e342384ad5898a11b2507c20f043a00a24f9c6090c1627fa4c3c339126d258e72d81e51b951b6636c88008ecf182c3b3494f8c221792494c6211a36399a44ac7030dc6399c44a84588feb15143fa8508913f04e424e83ad19111be60c181ac891b12343a3449989321be4685489581e207fc176480f84820c222a3c37d0a8d2006292858c8fef0a5437847f58de2109c2a247f3883e14221f5c42106ee0faa229c02708a51fc6078845a8fdf0dbc1cf47c58c121f123f6c4f709091fa605982950a1219123f3c6190c811f9622184f91a791f8e1e88e6c8c9b107c1f242cd870a34e2165c2cd0596193408147e1870a02723efc011004e0e723eec38f0aa51f5e72586228fa7128450747cf895a2a1a3e5c7cb135212844c347cb895a129c4be47c9894e27ca3e2c5290b6a1d723dbc7c5094212b43db401b8f8a1284256886d00362b7a3e2c7c9094e1f123e4cad509362b923e2c48f15f11ede24a8ade8f5714d410885528f4b107c21087548f4714a42da858c8f3f182c30489328f2f12cc24d886e836301e403b81b08f2b182c30489d88ef713c43bd846a8f27109c320478b816614223c4c1051aba07823c2c43d08d50fa61b583e88efb24a419d8ac08ef711c408b84c48ef3346c31047758b5637d23b8ce4d1d091dae1c48e870ecb1d943844769888210fc57a44d1871613423b3c2c30f111d861c58e1c8ebf0ce4553474d8e9a1c223aec3ad09361894398870b0abd1d6e30e83088eaf0ce445147558c2618fa1bcc5b30bb10dde1bb83788ea710fc46d4751867222823a6c6e708b51d2e19c88e08e93226419d89548e8f0e2c69b47458436) (ReplayFast.packedGroup 6 0x16ac15448218c121d72400c4b71c6d1fa61a287e882a7054c5f747f390c22e423c3c4e717411e0e20e84068e8b13543f9467b89d6147a0e2c055038a19ea39dc04906d60fec1cf46fd817a355237dcc0701c623e20c3c5f1030d1bae37586ed877e218a375c6fd078a0f2c60046cd8d9a07640ee88e28d9b1bec42846bb8716128c65146878d0e189a330c43f0d9900e601c8660891b148c24686bb1a9919962d583048a270d0445341a18272058a01cc1a1134a00e421a89b884e718040e8c4ef1a5105a66c08168807310a42d582b70f061e1c0e8899b09ce18d42f585e7007213dc5dd8665184618fc32f827303bf07c414a4039834216ac40089bb1aca260c0cc898f069e00e44d241d1931e06842d5834f134a13e46d881990342269401c8305130500e621f860909461894289872b0e521b8c37484591a6e121462a80390372053c08180c90d06077a0d0c98f034226ec3a284f703a236dc27f899b088636f44d9860d075a16044d68523113e208424e86eb0e76352449d82c10dda0c6c38583090456158a44fc32b18691bae4d9860d088606844dd874509ee04e424e889f090a12d43758e7d130536f60d0857d137536de0d086131375227e4d98745131e07446dc889e914f0b246a141d1885213b43a281d11b6e229c0d08e89137536de27681a113761d1425d80e91b1a03840d648a79c7637040d646f9896e31420d0c4290e8a13dc27f899b131e110c30486230e561bcc26781830342260c27485010a061e0c3c3866105560d6c0d78089183d06863a284ff1336263c221860909ee1244312872b0dc61bcc73c84cf0342229c27686f89b6b16c41824b9f9c92188a37cc4411cf2133c07886f892eb0ee46cf47f186fa1fc23f0c4a70fc11d163a28b9f12e91d163a2842f13712dee24f8b7a9b63160c4dd474588521d14741424b81f2092c22c4b9f89d6146a3a2c7450b062e7c4dd47458b0626ec3a2872b0e0615fc2bd89ad1366148c2a083891306263c71b848b0b0626ec3a287290dd213dc6b2899b088635242bd89b29b3f148c2af474582d2263a124c5af055e1d1205cc06f00a602e4124469f83ca02f4019869e9b3b366405a8507184536662828dcc9b2f186c5f14861893621826cac4ef08d5364e2338374999701346654d919b1a15126c2ccab18ee05545e94d8384b20a5e14b823e86270c4c6e84d018b4234026bfc2c90e4535f60dc81e08e7b34e429e8d3f0022049a0cac6190a02173431f418f831e06540e684d686eb013439e83a0830b0dd41d840f7830a03dc07c8101103d03de43380f7130135d630c86429ad735d43214d67864638aa6b2c5ab191d357670282250aa5356e1128bd49a8f0c4c6a34d1f844a18cc68f8e2305d9328665089888b77168c2dd49fd864227f26abc5bf0c8135465ee82ec9a9b0e2c2a04017872a005a0b1c62702c61a3c3994c49843231226a2c5b104ed34f619d8333119134e60128013024d22a669c80f901fe22a269cc8fd01ee261224cc4f909311fce0e687f29a6701bc13d8d549a3f0e441cc846917a9346e169810f1c2d154e2d785529a330e7c02481b29a17179c31a4d0787ba373a111c223024a0bb23a7c5b10e9d34160d287269a0715ac7284d018a62154a678c171028933be1b4806699db169413b45938c72164c2fd4ce381620ed21afc40d06be0f52619c1fb041130160dd827f0ce52f861b78e3c950b15a473748f9811206ca452c5c50bb1218e1dc83c118091bd625384b3095a218a0cfc5ab056632c20afc19f0de905660ac815f02c230ca402c4e717c11a665428a73099a2a0a09bc13710620ce44084691809217fc3008e26825f0134097466d809220120c2c80911f203fc45240db81b619ac333866d0d121a4434c8d651b2206120d8c12309e206c222cc43f0922116200ec5ad00392ec61878d46833b01dc03d8e64813302640ce472f80ee01e4397401d89de0e4c20440159cea005403b8021003a003400f8129025a139c5d84ce18b62347a60cc3271c591f5605380a51cea12d428447c78faa30623d7c7af0f8d026e04d800d00d91ebe19987ae9997119c1d04cc9804e009416c4547887a177c2a38c8c998f08644fe413589de0e4c09a8418998318243bc4c7d804a113c6f48c7d09ad1de63bc8e84997b045c70a4cbb8b5e386a65cc07b00fa36da067c275019e0252658c21904e132b61c58e8496870f045a14ca7847a1612652c5710b09328621a8990992f0f045b449b79ab615024c9c1e510f309f411a485b849e2c5a3afc75f134120e62fe86010f6d05ee0bd825702f9209e19a8bfc900b17fc30087368faf264c07f88768eb3223c07f89b68687169429b8598839f14a42da87d68387070c0e7884b063e3282182c6011ba5070e0e1857d1105070e64b834310fe171c30c87590002073c425863f0c82070c60f82bb85760d720e7c333107103ae1828309039e03ac0a243438aee21ec2928c9710720cdc19a8333100a206c4258603068618d42de882709e2139c42d860b0592218c43c838b0882356c7424c978b62325a651ce1d1c113286638881a993300446cc4c978af6324642d842f110131c619a883883db171c0f6442789de0e4c23541c3884e107c6f141bf837e06dc0e18c708e4f0d4c13f8726991f1804769478981aa06e43c44c419d0e129c3bc4c1d809a))) (q (ReplayFast.packedGroup 6 0x21d2141cae911120a0c57f4e43941a128c4fd4af381e236fa47bc8f708b2240a3a5caf308ad1ad635a833d0e9538c67218a989c3338c44114e0f9c1e2a7238ac71512c1289619a833914491e6e3058607142113e652a84f914911d5e70c8756841b0044106879a928b04ac74a8c5a8d332564199894488a31a64546418d88a2141c0c684de95c3129c57042ad8c7a0ab2749c6071d2503b607681cb02620baa5efce9b043a083c5ef4e9b85d20bbc08f8bdc97bf2f7c5ee82ea9d2718243058a008b2313842f78590842f085c1484e8d89fe03b432149fd843e27f273dc39105a2044a4e8c93d066a2742737cded031213fc6b54e6b89ee1472732c09d1339376e270818e930f261c4ee45918bea13fc2c88dda9cb72f1c0944047808e012c0d94e59889a08426e5c6f90ef508860df84d684230884108802891eb16bc6e5487d894e23d20edc1c903ae076c43e4e5597ee316c0ad8cb69c9b34fc5e34e139c36384a725c33711bd392619c898c9c870cec4824e4189c218d203fc07f083e38fa39ec73d190d32166df8c8500fd38fe22484e3031e038c26e4e3d8676231a71cc601089217ea238c03f08e12c2e1be8d3695c32c2c5704e37869202d2089c12502250436277844b052204341ca8472983b30742364e35866a28720e9c1d3016938c619c88529c4f0ccc522483f866a20fa370c6e1130928a6514833912a30ccc4a84a2994520cd44b24e0f86722642089c1130051233670788a3066a2332711ce1911bd303e16b8c0e9c43207419c884c9c370ce4199894a9c27384c51147578eae237a70cc33b067a257a709c33512bd383e19b833d12953826070830898630cd453349239862248a3c4c14f0f11381e1f085969c0b06c463e4e03824606c463e80608b5316a42de4d19823a348a5e2cd1901262f12700c48b1c5d37f62758e9c9bc7168c2de480d901a378a192c4b9064a349a361ce910f161b0a6fdc5091ad512661e88498987f30fc320431f863e38b26dec63304ed1fd63c587f50de11e2e0e9878b06991fd6309863d187e02bc3fa4a0f88e236f4226844b141d37d615382b101690fae27786010bf60fac22e8400985b00043204c2b985a0fc41f78c2a985b33cc1f98c2c9bdb301c0cb85030c853466278846d08e6112c68c4c55980e06ba604c7651c620d6c280850317670d145d942bf8c261d5414d82bf1ad52dbe60481ac830b33240c242f58bea17e462a42bf8162173a040c4f10df2045c25b8519010206b2156c50306b60afc15685c516dd000600082f4837f00040df4c7d800231f2086c001021902ce00080b29b3b00046ce4d5b8002356a68fc0011a3d35460008d509abb00046ae4be180022f82452c001114937ae0008e049847000461142ab80020aaa60fc001183d0d6600083588b8b00042e243a580020e925eec00117b92f5e0008bd697ab00045ea4bdb80022f6a5d9c0011765283e0008a0e9bd300047204dc580023712156c001055902d600080b480530004014429180020a425d4c4ff18c22ea426d4dd184b60a7472e476589c2374235dc1151c29176e1c586bb0bb617743b285408e8f1d84704471386fa0cba2adc4ab0ab507c667085e70566368472e81f10e260a4e132829505261902389c2b30b52397a377c4f30e251b960ff89fc89a316c40498274866314941e88441071613443a385e50dca0cc437744538046114a2adc7610ab537961948e2c9bbf13dc7414ddd8b921d524dbc523136d1c1e00081bf0e0e00a229dc0010a75376e27f863e96f300045bc4dd589ca35a26e8c4ff0a31373e2e38e8e9a5716a46954dcd871a36525efc001023e2f7a2ebc5290bad068624f81a085cf0b9c6a14dcb844a09da6decdbd05d9371e0918dfd0bf232326e0c2ed0bf201826dfc4e31c3136f62fc84709b6f16bc1824db1843237f25cfc6070b6a2e7a0b4c49702d136860498d449b031b942918e6a890b110c24246598cb211626bbc123191a17e41754d6f8b5638426a5c3270575352614988d2998f10b421a8a36992731e46bd8544960713c4239458b8b6a162a07cc0f908b12b8e01e84eb1b4121fe581809d15c513461e884d0837f11442278028826704cc0dc81bf038e324a0e7c607039d1d263a4833910fd22ae19b83351155328e259849b10e930c619e89ae8173054405c4ba389222e8a210c42118610bd603d82f481db072c076458b87de162a396cd4b0e5a1e8a406c41d0ae10406454880d0202208a0d5c1ab0366139c6034c8984a20bba63ec5f9089611345078dfc8e9b0e2c3a68d4c98c7148c73f4c5d84c607f262ac1850ae1109e21385f5083130061d38d6f1aed2fee2e38de296fb0034644415782ae2df25f7c07704dd1ce602787388d73031c15086b903c52fb669a812e974307740eb88ca9233072c6b5487f867a235a366c6cd155624640eb887e9103220442981db10192e4601e825895cb07dc11f829918b916462c884d69377288c19d88cc91a717cc2f685f903f1155e2ab8335067a234a0c7c18f09b9267e4cf89b9928a0cdc44e499f867a0cd4463411b866a267a059c0b10166029c5ed834c821b043408d802887b30f6463e47e9815e1fa24d9c4151da10d7e1f7835e935b16c476649a582e61c624cdc4ef15c9263e1908cc693070adc631493b8b562fea44fc4e31c01218e2d58bec8553) (q (ReplayFast.packedGroup 6 0x17cc63042178362085a0c9c1cb03250bf627283d8850f112c4cd41c184fa1a7a05ec0bd1a65036e0e080da8507305c6ad40c7818e3012101c49b1981080660b8d1e83d3305c6ae41bb8c1a175a079c6270e5603cc0c441a18c4e1cac38787030072058c141843513410596397875700ca187c261857702ca189c3958555034203cc19c8a89109a08bc54b40f381e6189a0d0c6270e56062619c8a8d10a208bc54d41658c16189c395870f0e06187c196803902c620744c58b7b18f23a0a0b1c5251d0a399c5c28c4106fa07fc083896881f703ec70c88150862206a07dc13901b326444b58431131101962bd857700ca1cbc31387570aaa036470980f386721e54395870f0e061ca42928e851cce2e146f9820306fa07fc16e81070e4627544218a750f62111a06cc62709e21e7c07980d91c2503ce3cf86270e661a3c39486e90d8203cc49b881d1316257c09c81a106a205941e085e281e7189c395870f0e0614947428e67170a0df40ff80fb020e25ac4aa80f3102a06840ee896e820f13442c7843681b303c439486e90e561c3c3818455033214947428e671be60e041be803b191a10f432981e901b2041c33f864700aa0164243877681f70cbc49740f38c4e1ca437488150f3e25ac0c48e83027225b427b848480cb15dc39780390c4e1ca4360872b0e061d5c2aa83390f2a2afc5c58ab310a227843e0838105860bf403280f105be03ec2a380dd01e501961618e63050e189c399868f0e561af436a816302ca08040dd806508561c82079c6270e521b043ca8b8b10a227843e087bf1cc60bf4079864f050e0eaa1c0c3810a4e15023abc72f0eae04ac30f832d0986316c2bb8e9511f6189c39587031d0e15b23ddc8df100e077448a47b5916e07743fd45598ab2225c40981d912b9156619d855911411d5e39785550aee11d43da86270e561c0c2bb860109d21d5c5c28d290e911ee643e84a3092e23ca3d9c04d1b851cbe18f845181ea11441908219131e317c389c4a701dd03060608e3d11c5114607a83210aee08644c78c5f11a203bc2228359988217743b5416790620cec19987fc81fb1cbc0918c7d16d503d62288797189226ec10c857708a2155430f86210e561ca437186e91182130446b81670e262a9c54b884d13ba1eec3dc852b15662a2451181390fca03c407e80f505922a841ac84e716de31d2389c16708a215542bb8c49118226ec310872b0e1e1c0c394871311ba3a147338df30a4a211c01d8a1b13ae21143d98b7891bb26ec310872b1cfa2ba2389cc49137618843958e7d1505059e46b855508a215dc62488c11376188439486e90e561b8c1998167148220ec4e58a491a6e10fc09c83b9090d059e19989bb0c421ccc34787290e561c0c46e87131d0a211c51f88351386077409c83c702cd211e29288468e270ccc52e8ae90bb638743898a3491bb0ccc3818a4d14763a143b0837d065e28ba46bc55508a215dc62488c11376188439584451cfa03ba460c61f0f6a048c2628bc48f6b26ec31087290dd21cac3878703088a23447428e671be614941be803b11ae238c46e8831138a1f944608af30f6927164df8337115d20c63ff83371061230631087330d1e1ca43958139034205940ec805316f2230246ec8dd066e2882471c0c11439235e19d8333119622b446387fd0fca2e8469e8af3034122560d88bd6908f10fc5df8894906f12cc42344518c0620dc68b8450906f187c2458e9b1c062e5419988d7092212ac41b48d7906a127c51d47ed8ffa127c4634451989226ec2bb88e31bda188439587290de61ba446b844509da11440c489c50fda0ccc53c49c59376188439586e3070a0b3404e8af091af26ec29288d69377182430587950666271246bc6210e561ca437986e911ae13b40c484510e8e1fb419989d516ee35fa3f6c9c110661fb4517445189da06244dd83331bbe11424ddc9bb1385235e46b874701dd3a3675085dd0c12182c3b589f09bdb0fdc30586210e562ba43718e7d1d3e2b3a574ca4306662a32471c2190af618646248e7315d237b474684e911c53a36686842f11af3a3450c833711ad238e09181ac91a32344513833711c53a9e6428ea584a63682750c6210e561c0c3bc8e7d170a2a4c1998a729d3f0b3457e42f58be20bd274dc4b30936030441b48d186760ccc46848738966126c4394e8d86760ccc4614e4b8b56322a286c5b1011a1432642c5b104321e9c71582d1190a370c0488e2184ee212413a4c8589a23684424c2a704c904c62fc82e3109101fe71f83e5016204c403f4c618bf23a3463043a386de01341d14ba3816232123f7c60304461fba549c389070e28b2423c49b108d287e45a88bd11620e1c66046fd80de1bf2424c99b14791ed63058a93143e21243da8b79859235fc223c44706b12ba622484ff18c224643214a3d85a2044c00b8bdc838712b425981c28fdb10fc3f649bb947628f441a84430fdb04e43f68e828bc704e42f18d4290f72b6c09c886884530c845ee822885070a0c4d74445888a26ea324ce210962187c19681dd196d14ae54b845915110fd61fa8af6888b0ccc72543f590f62a9c2898a5a86b31b0409c8d4305fa079414382350d4e192429584450ca506260ca861909fe2ea40c48d6a84530d640118b78842f048c6e38c8d0452085a0d1c1a307e921d65d18add0956) (ReplayFast.packedGroup 6 0x99211acc7518fe31ec5d381e504fa0814061869d0d421a9435b8235039e0a8a1fac0f3006e0864159857f01de16ac2238da11a1e1ca43608e8d158e10b41fa40f39a1e1cc4385860b006e187c261832d0b16175c079812b0eae316c2c28283850603da079c03700ca187c196858b1a1e1cc4385860b01e615dc10d858e8baf187c261886b03ce2b722c7c6e1067208ac4c040f38b1600dc30f832d1a1e1cac38787030c1616142c7855501e6058a2c5c03700ca15fc2b6861f065a163c687872b0e1e182c2af860b0c3e0cb42c7858b0ef1163e30f84c310ca079c56b458b86662a4a2b1c33b1165157e49485250ef215660ff837d020d121e19c893085e72b7456c8529039e2e7c12d829d043235b46588ac50b5e162c7428ad68263219c4358529039e2e7c12d829d043235b465888570b5e162c742886480cb1e5401b86210e561c0c03289d71d0e27742bb89d90f2a1884398870b0ab2277a032c0370c3e1e54310872b09861c0c0328451065a15dc09881e703f72a0c7438a9682632114743884c80cb00dc30f87950c421cac26187310e161c0c0fd8a8315323a1c2948a9702620b6c10f857f153a16d4032855f198a0f0412b8bce82631e54310872b0e063a1c54b861f065a04c42bf858e83f700dc3ca86210e521ba4398870b03f62114427843f054314a400183ad0ac60bcc05641fb806e1e5431087290e56187c26186e90e621c2c371813903ce094c12781fb040e03e405683ad11c20b346d08a7a840f2a2c0dd8a8e83f715fc09c86210e521ba4360872b0e0607ec05683ad1d0e2ac20fdc13915122a2c29283ad04061d720f3c48718d62dea032c065039e2e7c0f380cb054207ec10344898e521cac54788471569121e5bd8da31ca9111e3018baa88571ca43958a8b1562211c54c423186760ccc45641f186720cec449413192b20cf446d40658a5216e41184037826200dc0328e930c421cc4385842b090e12240f8844713b215660dd857f13c5111e09884870912019474986210e621c2c01b842b03e20ce449981bb0afe24f20f8c5291d261884398870b0e561c3c38184470ab20ce44ee8b8503e227522acc70f0e0624dc7338e85170a07fc1be8107125d111e74984551cce3a145c281ff06fa041c2234489826210ac7234487826210ac03289390672277a215c03709e2019474986210e621c2c39587030c3e38140918217191a11b41be84c507ee3a142eb8454842f087c10b4283843608aa098c0370cca187c0328e930c4200dc098828308560cb439486e90e621c2c2ac82c3090e000c21e858f03760eb42218853154604e424484f7177620140c5841d028a32022c7ca9d0d1a19fa243c0651d261884398870b006e04c4141861f085628942ac442b89e21cc4385872b0e0606c409182190bae283c10b837d1d0a10aa141ce930c421ca437486c110a22e2c54d8283157104c601b86650c3e019474986210e561c0c398870b0e521b0437480370b1e04c432785e30672121a2f1c64f0c3e019474986210e561c0c398870b0e521b0437480370b1e04c419685e31c1e1a3434745e38a521ca437486c1075a208409c82038bc612242d982028d1f19fc707468d839e37445cf467f8a521884398870b0b6a08ac2af842f03fe086c1dc8e4f1595193e30f80651d26188439587030e621c2c39486c10dd200dc2c781310c9e0ce440f464f8c9e019430f8e930c421cac38187310e161ca436086e9006e163c098851306722532327c61f00ca3a4c310872b0e061cc438587290d821ba401b858f1c9204c60d88e05024636c410c85d7191a1e9c10b837d02623a14323864f03760eb453388890682178a327caff085e2b2a323c88515f6144c531458f806e187c2c785d71b0d176e138827703ee31922ebc4f11c0a048c7258ad48b1f00dc0328e930c42361c39486c100ca06c470281231b62086464687a7042e0df4098858f000a2b3c2178b068b1f2c04446851314d515664ac896103762592243c82303762062242c6e90d82202c492890702720a0e1d68489090e178c27b85df067e1db44104239917e22d40dd88ba84070cfc57a4037850615fc0328e930c421cac381861f006e0cb410184c5196e1b3421b85590a4a3a141be8239067a1ed445742398ece10f42378da3067a0ce464188db02721ffa101ce4b050500de14182b30b56019474986210e561c3c381861f05b608640cf825b03ee09dc6a982391c9613142428203006e10dc5c28dd70676275201bcca9196632bc5e0827d040a00dc1e14203916a22e41018def143e0df41e784ef0801121614182190566187c72582db00ca067c0fb823904b63a4c31084850a5216ac310872b0e1e15e61bc858c8a8f2fc40b344858b561ca4374872b0e06375c647848506762ac45c28a7a890b245c48288090fca243a11cc5ab04ee354c2e88e4b098a1b346548cb3195e2f0413e8205018608e223ac8e503ba246a141c61f05060cb424280651d2611d4346821b0c421cc438586b5045714a40e785b5173e096c2b0829d04de08ac6324283890a086c111839107320a0c2348cba844739cc0f485530bee088a293c5af191512160328e1e88ab28545088a13037627fa223c9ef07b227aa21bc7bb0e8615e4553442b95622ad40dd8a9687b316d44ba43ab8bf228f21c0c4a30bb5085e44a821686a3))))) (q (q (q (ReplayFast.packedGroup 6 0x8062fb8e1683f7000c0f4c11d0377080460b82250446385c601839917b905a630582031a1208ac310872b0e0607ec398870b02d212240dd8451085505a601b822b0406182c68482050c421ca437487310e161cac371822f154e14ac54481a7010e05a40f48ab0845f1884394872b108e03ba115c2030417000c104c11d040f0c843d342058c461ca439588db11be211c46c4203806e11dc20841e989ee3a420d0c2c3067a1c8c3a9856c83071cac38182df1ccd05961c78bdc815b13b40d9808f1c2a1be425b8e8b160500de0b280030c16188c395803702f6060c5cb81a113fa15fc0bd8b970c1616bc70a821b015a2a742178a74815b1b8c21f8d370d56148405687228343182c311872b0dc603c422c866306fa0e141978a74830705ec30586230e621c2c541857f0aee081a0bdc4ed022e12dc0d68e3b02f500de30586230e561bcc38181650006060c01b81a11c2a079e5cb81e68343182c311872b0e1e1b8c38180f10a5611642928e851cce0e2c2ac8a74806f000c0b2860b0c461cac38186f303061c3c5448b970abe00da0c1c4ed0df2045c25b8d23087a06b4581818306fa3a145508e6b099d05960b287cf0c16188439586e303422a1c54a82cd14ee11640788e14834306840b281e9040615fc0498717087e10d454e4203800606844fe81650f9e06840f482031c6a2562101c60b0c421ca437487310e161cac37182cd010e15dc53d41e98afe10d454741d593fa000a0d0c60b02ca1f3c0ea81a10c421cac0f3c6e303ce2a2454b82cd14f1079e3818359006d075630587cf0c421cac5438a95154e10fc2928d7f144106863e786210e561c3c2af809315122a5c21f871682cb34240b2418987560baa0b2c003031205940d0857f03a9068627881a083ab2ab42178a7682cb0594553418989e218040ea857f1b5206220eac003022e38540b2842d14f106861c981d4831310b421a8a7e82cb182c310872b0e0613c430f852512521dc45c281ff06fa372c6e3843d0ece07544aa41318ac6275a080c33b1169000e0c481010262000c19d8164831320dc0014167893621620b2c49b1005052619d87508263187c001848b026203f43f94131826e04062598002815b0b0c05640fb83ae11d207cc5ab01420ae4469827081eb07c4340892c81e7393409440dd820222a443540ad859224fa032c4c30ec901763058c40806f2e145394005856616ac2ed4003806e000c02e800513f220b45018d1104961cac45e86e300ca087c4fc82cd1d4e27b2032c0050006280c01b89f9105a092c45e8d110e5610fc509876113da024c38b83f714150016001800515360ccc5264005806e000c02e80f51d26188439486c1000a087c2d780650c3e130c0568851066620f2056c43f0c421ca437482db027202b40f3825304ae09146588149174e31d463f8c7b04fa0374102869d0d4a0eea032c869151a2b6c2898a42800b017407a8003006e03ec0328b0115fa0e240024065806e000c02e80f501f63a4c310872b0dc601942e0888680cb00dc001805d01ea03ec30f84c31d26188403287290d821cac371851301f204e4079848481f73a4c31087290dd21b04398870b15ce21a456d8aed10f60eb41018d9e81e7086407984d11b4205241298c8281e729943b08a3480cb1cac7498a8d15722a6c5598523087e35fc513405d8006189c3958039006e0622001c0fb00ca03d474986210e621c2c395870f0dc6017401b85af0afe03cc0b28003140a04c45004003843e0b34001882b13d603e4752823880070b3421f85af0c0606ec00189ef0582385c68a80f11c662832098cb9f0f460a7412d8cb081f7019407a8e930c421cc4385872b00ba00dc07d8e9308aa310407940fb84321b8c38182b301f63a1c41489ff01f20b3445c8da113d103ee2d589f506f2150a032c05d006e187c19680650aee3a4c2bf853f0c4e1cc4385821b0b5e03ec502822b140103ee30f84c3198a176c12a824317ee336401781e504121a743528237078614a42dc882081e727c44fb87c513f5019603286270e561c0c01b805d090e3a1c49b8829045e27fa043c43f0c160a8202ec065067600dc079805d010e03d407d81311a1e1cac37181650b5e087c30f84c304ae094c1228271046a096c0b38909039e38c20b3c13902cd04c63058d0f0e561b8c199870f0261059610f82ef0fe23aca098c21f0262094c68d85af11ea09c4047825b03d20df469b84570bbe163452585b5149d04c61778eb301e20df433140fb810e03d402e8e1e810f01740798d0f0e621c2c30580370c3e130c19681310aee021c0958c5b05060402043c0370c3e130c032832d026214fc02e80f3043616bc66281990c3e0cb468787290dd2130c19c80fb07da024c6178033010e1a8c10540fb8c3e130c1968b5f1756187c19684c301f6320c650814718d602b469a86ec8263017401b806501e6182c30f84c3065a04c42c281650672068202ec05d056616ac07a857f033e096c07980651a1e1ca4360872b0e1e182c62086470a5215e202ec0f30c1600dc30f84c3065a15fc02e81319882251202ec0370c3e130c032832d0afe2d7c079805d0c16187c2618c410c921d7a079cd0f0e561c3c38180370c3e130c07980f507ea0bcc098813903ce093c12b8253048a161411ac2db0b5e32c412d82350293051c0a48023015e) (q (ReplayFast.packedGroup 6 0x27b207ac0f9012a0aa2056c10701ea05ec0568037026204340808609040904363ca810d02d22762083c0f503aa02b207ac0ad020e00dc0a480f482f702b40838037000605ec0f441e785321902086c9d709222762056c0ad021a00dc00186bb046102b601b80ad13ba0ccc4e540ad821a02b401b800303ce07c430481010f2907c631187710e561c0c0f881fb06760e2c45841e7821a000c11c85250dca3472086c037015a079c4c380f5021a1e5419c879e83e3275465689d683cf261c0f384a7090e275a0f3c62706b21cac4f38703170902b60018209000600dc08380ad01e905960f38c17044a3acc174811902c9041e0838227006e000c0f881e7022a08c20f8c107044e00dc001820b03e207ec251824a83e307c4125c9db0676263c45b41fb93ae0cec4c788b283e3189c394872b03e207ec125833b117222d43048846849727743ca884713b107ee049871d0cc2177408689fe83e3275c4fa89f10676182408688b2820f041c1418227006e092c0f8829513b107c60f883390afe07ea14ac92d13ae0cf421f871d115d0a0e0018037044e041c1c9832f03d1041e0838037095a092a083c227006e189c395870f0e06261c2928e851cce0df40ff810701e9089e01b8231046e0754113424b93b60ce449a4237806e08dc4968335137d07a60f480f4846308c44e2423988a23a4a113c239006e089c125833b116e22c445c83811165092e4ed89d513ba0e044eb42278416089a11cc003131e089e1138037046f0ce4199892a844f00dc4ea89dd13b627643ca8497070e1de2040c4bd19b100de01b808111a1081624881699a9e05a2040c003131e020401b8d86810300dc30580031536020470a80f1022e188c32c8a8c810300dc54d80811556052401b8a7d15360204555860b00062acc0568a8d09221d1a040c03701022afc30584970c4210c453e80930cc22a3465e8002810300dc0018a9b040a15fc0408ab3151a2e6c1098a7d012634ac70a867b0e9e0dac66542138c161d1a102c0370c16000c55584970c42081453e8093197a19845464205806e2aac3328a8d070215fc559420380f601dc13a41e7844a16c417681e70bee1f720f3c225182e0bb46a885f7044d068e168822a821b188c395870f0e0614943b885591ccd03be5478a7f0fc22a8a06cc3351431030637b895a810f16bc030c5ff1d6d00de00180d90182021c01b848b0346263c3894037800600dc06c80c1010e018435d833b066603bc24888c680c30434245860b023a306c1be87710916018422685f90be2306c3018dc104262f8424d87da821b122c30f810d0f6e068e08e839318350436305810d15c2149468e81ff0ee20df4311872b0e1e041c19d87b8821b122c305811d0346306a043c003006e036406081e7131e07a41998451021a0cec04341e781b2030430580370c461cac38180030406079c102833b0666231424888e9195a240a101c0c101b200dc00181e7067608243dc40c1840603640f380c10c1608da0b4c22502d1021e30586230e521ba4398870b118e021c46740c1888a182c31187290e5603bc42380c0846f188c39586e3044a03bc060816982d234da11aca331492295427c84cc845717cc14a8d490c81081608e8c250bf217c427484b70fde11ca101c20b01b1080608e8e1483cf000c4c780d882c7129c1004135895a126c4c4410d893628ea06cc10d01b202a409a860b006e188c39586e302c6079c101874906760b3444e42038676226a0b1c10d01b205262768cba81b300dc0b180d903ce052206cc0d902c604d408681e703f707ec3468577086a268a0fdc9a71322261421f871c81b3058c09a810d03ce15dc30582030c461cac37180d9059a07ea101c97d12d210c44c241fb8c16188c39486e90e621c2c4b4896b010e25ca09ac037026a000c0bd83a8826b079c08680370006058c09a8149829210d42c4413583f60e4c00e861f022e1dec09a82871cb107ee1998cc71291058e2bf810d806e000c0868163067207ec4c5849112fd07ee30586230e561c3c381814d0a4a1dc468e8df306fa00ec0ff8201092235344b5810703f5080624d897a82c7043401b8003029a058c0f385730c16188c395870f0a4a1de44948df3007607ee30586230e561b8c394833b0ada1d8c0fd889c82c7058c70941fb887e0e0c22c82cb0ca5058e086860b006e188c39583390e1e1c0c0b141a386fa1dc40d140ad822e02b20f3c339006d068e24d84ad15ed043608683a9006d043601b810d0005068608b8bc4821b182c311872b0666045c70a87030672386c5c28940806f00dc086820303f6000c30586230e562e5c1908204830718641a885fa82d311641be80f10402154a086c60b0c461cac08681830c0605a468b81e6821b060c0b48037000612dc08e84e908da11cc68c860b06fa112c21e811d0c461dc439587bd11be2a840d08395021a084c6a841a18de61b4453c83d10346344a0c1c22b006e182c311872b0e06388c29281a103063a1c4ab41838c16060c31141a18dc6182c0d0895908b2255a115c169006e08aa117c5250a821e14329422b8c16188c39587031c462e143a485b11915081637182251d660bbc1be80f108b603ba0b4c037018205a410180370c1607ec1128d090c421cac37182051c2e17dc0778b0b0aa5081668486210e561b8c078845901dd) (ReplayFast.packedGroup 6 0x4c2103c4e91ade067c10385850253067c2938168808b085c167819f04460b94169824b025200fc0228ced05620a9c2d282750542180c2fb85f305e60c7c15980b1076e07c214bc4bf1a4d092e0cf860305d2349c11184651c1908fe04f80a31bf5088e0cf87a6842f067c7154207896a349a100c487156e21544f28abd15022a445158aa5155e0e2c291860f0592110425285e483cf092c2284131890e04c20d4c23f052e079a0cfc19f0402093c12982071ade16ac0d48276840f0c8c2c2819f0402094c10388f484030c8c10b819f04ae0c842618200842f067c12b8253049e04941118d6f0b5611a42328277042e0252125c24b15822a0454f8455155e1264552424b893a1df419d891311e2242c24c891c8487140c1a64223833e093c19185850b5e125411142178146092a100c2a1189606ee1d986ea834710bc540419f8402093c0dd819f03460bb20ddc31f01da0c3c1918321049e0bb42f982d303760d041b882570486085c20d4243863e03b418783230642080412782ed0be60b4c0dd834106e2095c260801b0bee094c2d7855319622dfc6a4821704850dc627682999cde06b20ddc3230376161210bc14700360a62100c253049e1694676834107c2094c2d28e5f061e169412782ed0682180c5d5832305a6085c12b832101da131c00d814717e208044484243888e090c42a434186460ba6076831f09110ace1a68c2d1ad5085e10b858482632adc5ca8abd150204c4548429989822fc2121c841068220ba076c31f189200dc2d280ed0a6e18642e382990486203214cc219063e312401b85a501da15dc0ce829905d21e9c2e38bfb0a6e186413b873b008a2f741b88571048e07c210fc5c70a6e18642d2821e85330c7c62480370b4a03b429b86190b8e087e122880c81db312418f80370b4a03b42df82b30bb1050e2838804822717242cb40ef9b9218fa076c61f0b0a0c7c62480370b4a067410f80ed071e0e5c5ee8e2b04a623d41fe8cba81db086418f8c49006e169410f837d0afe06740a1804d02260ba421e85f90be60b441698ae5074a0c342d985c9053227f4242829d1bea03b430f8e93099e03ba076c5070c8603b426f44cf89161edc281851c81df188439587310dc6195c077448584322e4447a4299863e312401b821f0432050c08982e905a2013416983a5061a17242d985f90b4a067421e837d0afe187c30185db05320a746fa8bab00363a4c310872b0e621b8c32b8bc901df17540774113863e312401b821f0b4a0674190825311ea121413181131896081e0d48cba82870c7c62480370b4a087c2bf86030f4e081c0dd825304ae34d40a18bab028e187c0dd84c700362fc41c640ef81de1d2c7134143837634d447a8de7013e050c0dd861f09861fcc2a344cd80da07c2089c391022512de30d8d971a7e03aa145c1bf0515102601083a108110cbe197807b0a76381c01444af979a272224ec1dd03ae247222ac85508aa239a003c007078e1e6224ac60308d218d2248cac1066629ba246ca6906662ada244c48906660cdc473448991aa0cec515448786660cec46a44858b4a32c21f4ca910666291a07ec4c501f90bde1f4864d17460bda23bca3906662a0222dc57b08b5082e2fc820a88b708644c78004843f087c680445984ea0f860d48e10827f02c409f428b87c20dea0b2c45b043205942d780cf1c560b442f985f910920a2a154c39b0b4a38ac2fb85f91c2213d41f082a90b2d033e0678270870b11641c28aea88b7087472b4385870a0e245684459870e0e24564445583b2075c557445190aa0ccc420444797fe0f0467f443d9cf637e2201c6030806354c06880a107e910ae0ed884e883721dc441886d1116223c246885e882339e44884403808201b401f82ee87eb09bc13b85a503f10eae03b807d080505562338c4a82a305441d440ab815612a425988fe82a30544003814f171905460a8815507550eee1e383c119d50eae62283bd188d05560ad8155186e0ef461c4189836206246bb4227844e0d5a1c6c38d19210d461a88bd287532e3c1e383b9174900766ca801d05210e36216843510b908c63cb823084d301f41ed822882f709a40bd43838b4a169a1bcc3c119f50d665668ad3085a2c121abccfb07822fda1a8c3c119a90cbe2cc859b00fa14ea179c04d1cb50b6e02683a085970e6c37542b9873607c2154ce5106f50a0e141841a851716bc14542a1804a004c09442999b860bba14ac3b10dd50a2e17781190c06059447a8271012a02840fc4283878e0f0466f424b876a1baa11ccbe907722faa11bcd8306ad07c60f887c28313119c1c68188846308c4257849510ed08c6441849d15f1089e1e583bf17e508960f281c110f1082e2fb837a841336e47288754840b35ec63c8642840310bc42f417b82f633d20fdc87715f2076448541f19d8e1b220f4c2e905d6012c69641d5851e173a0bdcbf7077a33ea0b4ceb3044a1ecc17741318a461d32086c6931781041e259849b10e103e66d084d1051607e2056ca7707162a1a01bc0ad006e3084001c0ad006e0fdc01b80ad140600dc0568a0b092e182431080f913da000c11b8093040219844fc40f9806e02b407c8a170862282a080c335007103e605680371406182450584970c421cac37180f913f20b344f685a9187503e605680371416000c08b842d1c2a))) (q (ReplayFast.packedGroup 6 0x5400180170afe149c4e880f7066a270421889c8802f000c00d8015003205942bf808713a215dc06e8335002e273207bc92f086224d2030c25b039d006600180150c3e34041be812900c215fc00c87c9013b189c07b8335013900664fd8e430032281a091c3351391000e00d85ff0b5e374c098801b0246000c2d7816504921fa413287df0f55048e2d7801b060a34041be81650c16005430f81310afe188c39586e302460cd45fe809d0249048e3e580f78e561b8c4ca80f70862048a030c01b0b4201820b2c149003504c6043801a8253168400d85ff1755027639586e3025210c4518809d145904a6529809d147d049652b809d1489048e7328984823f0cf419a88ac81ef25a404e896c81bb24d449e8431125d02ae068827680ff181c3058a08805f34e403f401b82320d3c00a853f0c3e16bc2d382490aee0abc01e81f704b20c9c2bf811f025602ac00d84c701ee048c06e8b9318a6315c62680c5005e079413e8c33054903de2ff8d0104c601247128d35073a0c3416c836d0b260d6a055c11f023216bc2d3803d055e15dc12481f70afe096419380150bfe390405580dd10ea3a64310872b0dc603dc19e841111f903de4c28e79133902ae00a81190b5e169c1248577055e00f40fb811f02520964193825b0c3e03dc5ce81cf024a0cf40554125894e260207bc0150aee0464124825b055e16bc2d3803d03ee0964193811f0bfe390409486270e561b8c0928039039e03dc4c08e79133104a62ff8d01009238941ce835b061a18e4637411f823e15fc00a85568247096c091825b024b0cd419e8479039e233a091c039039e268c2188972823f0054293843509f9047613f83530d71046600a8438822b28b469b8a2e821f129c04e40fd869638da07cc537101903ce2e585c90169005e4e389c1095e005c4e740ed8b3e397a067c60b05920bea045ca5f146e299c1c08a4480bf11242c88182802f0f440c84015802a15f400a861900be005c04580ed0c06033c17484e718222f7c01380250026113c2bd8219131e03cc07c813081e7171c2d2832e819f03cc08e808b0f4d017e02f898f05d1017e62480f3002e022c00a80ed063e1b0c17487af17be017c2bb8c85019e123202fc01501da171c02f835881e7005c07e82e8802f31246fe831f002a022c07682191c5615dc160810f05d2005c4c78bd1091a03cc2288491066614945288a471472274c21f8493129d043e2e383431b9e1f9c1308242802f065430c801681170ba404582191d49033e1f484770716006c3b484571a82033a045c08b002a03b42bd8358819f1144079833314a2296453087e513a5022e1748015061e186418f84ed01160b4c1718298811703b410c808b05d20c3c2768cbb063e00540ca861906420bb46d8810f1cde2ea424680cf01e727945408a9f14562a945608b951522184419840cf863e03b41908451063e03b41908015061e0ba430184ed197608640458db105da186408783a309da065430c8e6f175213b465d848d032a0f9c30c820509220ccc5288a4714b228e44e983d107162db2045c21f0029005e27f84e1175224646ba4015802e0c8c0678015059e185c1858bb10626043c0944015802a033c279801706460c7c6938613041206242de80f3022a047c08784bf1cde022c0d7806d07fe07c2079c31f002e160c3018015019e13cc6b483231a4e062430982ef05d609441698299097e05943c3814b02f1033e06780f3002e0c8c08c8617059e349c0918125097e05b45b84125802e0c8c16785810c060c9425b82410625048e6a38016819f005c19181191d1212d418e80ce823303cc00b8323002a0c7c2c18d270c26048c09284bf02ca0bf41e6819d02d20464114419d802e1604301820f043a06fc29e8bdd0bf505a6714801682cb1fd415f41259bfa0052091c01509de3a72079cc4901e5042e1dd823881e700542d180170646160418f85831a4e184c104848b0432359c0ce8273135a1e9c6fe82d105a612fc08c8173035209a4014825904160a741be844501e616cc68684350baa1c6c38186e31daa21fa00bc01705d200540858219131e3a9a085c2e91bc6005200bc01505d206c40918e05002e0a1c10c8bd4802b042c00a819f063e312410c8e2b0f4e263c09285f90be60b44201822b0352096422c826b054e30fc1a681cb1ce1042e00a819f02160496624845a821704940858015033e03b44c78131852e0d62094c24117c5049600a8603175d042e00a819f1ac503d656f83ad15dd03be17b8c731bb5033e1898617059e07a44074015802a088c0cf80cf1a4e05cc1048581023a0ae2067c0cf002a088c08c819f043238ac0b282d101ea1612067c0150446042c08e8119033e0c7c62482191c5616942f982d1033a033c014826101de04942c08c35055103be2df80ef1aad0496076831f090e068c56140f38eaa1e2c3784045851600a200acc4901e601140cf860304460ba42c18d270c261e7425f8015089201fc71f80270f4a0ddc0d482e5080609646fa81d50a0e18fa079cc4901e6067c092829701da0c7c100819f02d10496111831f01e601140cf81250252349c309820908ce08fc2664129863e03b40f340f38262184c0cf8129040e0e6c02282090c06085c079803f03e1085e098819f0252081c1cd8209191207c2098c0ed040e04a418f822301e2) (q (ReplayFast.packedGroup 6 0x33c58b40df96be2cbc12b802b1641033e0b98e14811b05d470a408b802a004202ec4e7031606a201dc50507ad004601d802f1b6a00bc01d801109e616c469d8d21012638540d780e300ba301c2dd863d0e19004627985b1012638540d780e31832004203fc5050b9a3a3a02ecd0b0c8607340cb84d5080d0046605812d0022388201dc03b00ba00bc1578df7091638bc04583050b4a12b403f86230e56122c046873e80ff070c03f408d976e00bc27887030246182c311822f0e51022e01782af1bee122c71786f480cf0abc7308c0880bb00bc01d848b1c5e04d201dc03b0c4e1ca4360805d055e30641ad833f066a20cc4e082c31a8628ba02ec03b00ce022c01783050b4a189c39587030e521b043b0805d011a10c419a872b0e062e1452e408d8e060cd45c28a6c8117019c01d86270e561c0c39486c10ec201740458335086228fa045c53f066a022a02ec2af18320d6c19f833500ba049473f8b850bc220f41fb8d43149901764e188350586350c51d403b8c4e1cac381802f00ba0c1415785a5007214947338e85011a24bc305803b060a07bc39486c10e5625041648d7f06c20d6c19f80cf05f2037c4b1408d8c4e1cac381802f00ba0c142d2816680bb189c39587290d820abc60c835b067e023402e892e811b1d844988943102e229c4bd4067805e1afc6c785ab057a019c15d824f0cbd019e1a388a480bb250440a88a712d500be00a8439002a019c139808d005e047c02e847e811b00bc085805d08f900be03385b11bae00bc214808d0c16042a046c0670c461cac371808d067a0cd407c408d8e561c0c27283dd011a37541be85eb0bd215240c7870d0b76341c0ff818d0a1a0002046c5b107ba37541bf865b0bce17a4046859d04c2367207cc8c901f22312085c11f0215019e00a806681f30e240874067822a03e40334115828203e608a833d000a07fc3cf80f8822b00140ff8115023e182c07c41159126182c00281ff01f3188c3958703070e1522002c015000a10e2003c61b0b8e08f407c40058006019474b80070af6001408a410b92560cdc44940078006187c0858d4b064e0abc6f88585000e0d142d58983041a0992085c015000a042c27e84b102fa0592085c0050216045600a84fd0aae060c19a833d0862230a085c2af002a03b431384290e5614943818e7f0282019e19a812880cb0054466405f886225c2017c9b90c12058c310872b1cfa11f2002cc19005e0014001861f062a0abc6f882bb00be329c12c405f855e00f4036838304de00445f2402f800a0c547054005805e2004001800513e60abc31187290d82017c19e88071172240c16182e680bf0054231400580ca0cf419a8005005e1804092805f08f2047c46487ed118e14945c34065805e00543cf86230e561c0c0928039170a0502017cc19002a000c466802f066a0cf408f806708fe084c461402f802a05040b2855b08f9001e15785a50706083401e8236800b001c60c8015000600140328125005e3a4c311872b0e1e045419e810b1242247c47587e31219042e19e8e930c461cac381872909d2122c0b4810b1ccd045600280651d26188c395870f0006005460c8125005e00e408a89ab12e21f8c4cb411580ca001474986230e621c2c3958703022901960038c19002a0194033c47f095605f2032c165095611f2002c015000a000c74c86230e5601944914007802a00141a78003000e0494033879b0c421cc4385892302a20cd419e891f11d624842da813282a31884398870b135625c445180390b6a0cdc099c5290e5a2e7c219856103d60972033c005000e049400a86270e561cc4381870b00ca3a4c08a833d0852019c3b841159d26049400a80390ee20f645c2897282170b74117406787b22e1447640658e06019419e892718c623ba032c9b518c625da003cc19002a000c313872b0dc6001c74a8065067a23da032ce95103a25fc73b898a800f005460c86270e561b8c003833d066a11fc08a88c2800f1b8c23e8115102a1b8c08a88990f2225aa002c57b057a0054032850b069e000c2d58735130624ec60c81f7000a354c645812b07361dd42df82ad10c60d6c28e8023004e0d1c0c98cf100ce05441d482830216001c099827d0d71019660c8d650c3e019200ec393003906fe2258dcc836738e41f541b1869e076a0d4c0870e0d068e37d8192833f06bc0d980e3180d06762f88bba831339d45ba418388620502077ca5b14ce10c451940dd866a28fa017c4e9089200bc07780dc82fb0cf429c41258c0204920b4c80b093e241a0b3cb85007105963fc83371021050644c8337128104962d286d6822b0e2c5ec874682130a045c140f799920dda043c07900fa136a001c5770005007e1d28220800703dc6db861f002e059c00a87d301ee16bc04381670006187c08a85530f5614cc00f8e2102ca12f41d981091aa61baa084c319021205040be41158afe005c00a837d0c4e1cac3718114810f000c30d85ff19723404298808707320e445ed85fb024a0a4204ec61f0fa5021e00b861f02ce03dc2bf80151a020df43db8087013a28a20b3c14901ed00662178018803f007c03b8e2082cb16bc2a985351bd6023c7104115945210bc08a833502630ccc4aa4129867a230a092c23b18b903de00b811881bb00bc6df401b9786363418140198966059a00bce970007) (ReplayFast.packedGroup 6 0x38466c810b19aa049463b805500660f141e58cd317a61184234825519de059c6678cdd022e32ac06584130502174c28881b90dfa30a46f383ed07f60f2403a8cd6824b038466c8033078a0f2c6698bd308c211a40b5816682170384074c3bf19b1038623380d199a600cc4d280bb878e2f4a020c0411955018e0fa83b280830534019806317a6010463b814f017501060a680e9008102ee38c8c4e8083018c5e9814d006602ec02040cd806601066348c4f006632540cd80411aa6330c6148255199e1c9c6d28cd08177018c5e9814d00661c62031c14d00c6056c6c28c4f01c202ec0668147028a042c67140cd80c6058466c815b189e36140a6801501c2018c0928c3c8177018c0b08cd902b6313c6c2814d01760b3c0708125078e334a05dc06302b6313c6d38d84816f340c66e4033814600cc66c83c5077e334c6d68cd4806700cc68180330146337405b8dad19a502de09d8cdb082602dc1e38bd301a203346678c291956174c1f980bb0a1e2dca09dc413006602dc051809f1b6610746698cd707620f1c03a83ef004a2f4c06880cd1d4632ac6678c2918ee02ec1408055037235e2019c0b706a2335406880cd00b2103c1dc8ccf185232ac669806f027619a40198cdd050219d40aac1b70372021664a831118ed00ce0688ccf00b2103c65580cd185201bc09d8667018e334404280d1199e03346148043195604ec33386af02aa19c436f840f016e143c0de843b0ba200ca0aac0a307da0fc466b836b08420f941cf8ccd0b0e153c12f8cc28277010c05d83ed07e2335c1b583d3073a119c62740bb874e09446614033819a30a40378cab01a2333c207805902b2335c019814d02e605bc6278c7701aa0f4c33586670d12031c0048cd1010b18f466d403380860334614806f1956034466780b704a2330c019813b0cce021405d8d9b07da313c0cc815482770dac05b8b4b018e19cc668827b199a10842ca813b07f235242b485650aee06cc6dd415980860334614806f19560344667840f00b202dc05180a116960fc41b18251198600cc1d386670e4a1b1c063827b07aa334466685870b9e352431c8577150a0dbc090415799de33520a8ccd31b66335207dc6130eaa372432040e38436000a047c5a504ee35c404780e281eb36840ef8e5c815303d4440409181f610aa00dc0a90122157400d85810911024629a8531055e2f9c124401b84e616042ff8091003612f2048c577015214cc1d9854b01220954129817a8123086c2d78277043601ec2bb80a90a6214cc1d9854b0bde02446f586eb04ae354c1238c0f183200da054c21b0b5e17fc2a980a902a1054e6f48c2c82a318d41fe82768153086c2a980a9083215dc5bf825304aa160425e8226824f153c1cd412588ce2ee2090c45d07410446157821b02c5043e02c8075082a19da07dc14d039206c40ec8aa881eb11d40ec80fb155903ae0458036817b2fd45fc84cb1759015e0c283b0808b114c0f9402397e20564011815302ba2e62011c15902ae2e0200fcc6710dd006e2d68d14801f0a3437840079d2e05f400d861f0f2e131466c8b5f01d6007c5fb8023000e189c3958703008a015c00783751ca5003e262877b001e04841cf836906f1015e72a8136808b2fdc65b86cd086e0f1c74240238c3613140c6401f85e2354c12a8251185e33a4662827d02e9006e74b801b0af615f4262823106b210e4007801f021e0dd4636867c803f38541ac401b8c36008c0be8e97003e03d400d84c50462161466c85d100ae062c67d818f1aa600fc03680d1185e32dc67480ed081e05a414980bd19c9006e30d802302fa349c104801b097e364c232811103e2354c12a825118aa0114149826e81eb186c0c18127041200fc02681f0803f186c0be8e97003e349c1188b5f18b603ac0c58cfb02fe2dac07a401f82fa131409284bf03423234278801b06920d2c30d802302a231cc0d48c070356012400f850511f202d20d4c4f10359006e30d801b0a89068674b8438824f34e40938bdb1c11065e319819384aa094413b417d82fa160c11e8247031f1314118861b031b0d5c0c5cdb91ca218fa0c1c231098a05fc69c83b319f503d607a8759075a1f5a0bfc231098a32dc22a81fb075a06c20bec23d0b0a349c1048247030607c46398d9302fa05fa0c1c23d0b0a3a5c0a8843882ff2e241c6417d860236420bac1c1078503ae2f880ea82d306e40db8c8301d2327a0b3c06d001611c20b2cd391d51058e6d080028247048c0bf895282a317f467041418c2e08b2099c1d7120104b61d28406821718740854129860e3032091c333066a259a007c61d004608f427784c5037e003c1488029021e048a092c6170bfa03ae2fa85f901d501166df8121022214ec02240078b4a001a091cdaf073e11ba087c2d701c2043a007c00f183a17e45f1411f887e123c3b541159156254c19e88d4821f08f43ad410b8eb603845f140f9893e2562071c26300b9037e1c4838714e50276006840880f701ec5f7402380460b5411d8be2811b00bc04580370b460c14017808d011600dc29f80930b4613cc698840b1bc20f6c16d408d802a0234045809d096604da04ec08d005e022c01b85a30c3e0c1404e40cf944a1c5204ec32d098e2d7c670408d805e14fc046848b0342022c04e408d829a00bc0cc809319c2037c0468b2b0056)))) (q (q (ReplayFast.packedGroup 6 0xce0028015022e007627e8497133d006600a813506723422002c861000a00cc00288610916019c00180c90096085400e801901750326245800309d2180423985510c69019e00281068067122c388821b000500164398015000a0ce4064400590c21e5c00a80050c12267c3cb848b00ce20da002c273002a13a4292848b0c463474395872903fe1c0c117800505ba019c07c8032819312cc01940bf802a020205dcca30afe041a007c28f001d02de19c8016812f10d402a4095907e00d2001c427000502162f582f481070db4090403b89ca00ea040c011137901d610d801b0005018619a8054802f01844d48655002e269c2bf89a100e33a5c0454061802e160c4d340178caa01844d480710116268403a821b002d01d60308655135201c4045801b1341018603a806100721bbc241406180c201c674b865480c3195403889a1010226a42bb824900c2268a040c0710b022682038c655011626a42fe807103a201d6217896e80e3262408f800a80df197c31981a31ce1018e09481ac80ab01bc5308055002a252419e88cb00c604445104055802a252402a801514b601bc5308e9700e101be6f2806e80e703fc3a640719292022c02a406f9442018e00a83391291015619c8a2080a30ce400a8034808331bc37f40358066207400d8815006a10bc41140358afe207401a8583104900ce01a8033104900d601a808b026d00d674b8136806700cc2fe8035086a206a01ac42f1a2e2052019c583104500c62ae80e2802300c407180108063155c2ae8011935e004474b8a2880230044514402d8b4a044a005c01501ba25f2004ccab00c6313c0208033006206f401680c90a1e30a40378cd300120fb46f3819903c21a5c344800b19aa0144068400b805a30a40378cd3006600241f68de70092002c66b8369017636dc1cf4009805a30a40378cd30062143c27b800900aa014c02c8c7717a633546a9816f0a3a09546778ccf19ba174c3f5857b16fd0026018850f0192002c66b8417037a01d40318c4f008200240d38d60801301bc669800918ee01446778cdd050200d46674051805a30a466a8351077e01446a940098062143c06481bd00c6313c0208073199e00d466e80090d121a5c038400980c6313c06a806f19a600c40208008806b00b46148285006901ce0318c4f01aa01bc66980310a1e03240058cd7082e06f403a804102123374039843b0dba1a24004c00902ad01ce0318c4f01aa01bc66980310a1e03240de8041053e078c677869719aa1a24004406f805a30a4018850f0192002c66b8417037a01d41f783c717a6354c1e283b919b233540b7825518ee333c02a8109016d01460b78cd8806300c466d8cd9078a0efc0a8403199b6002c66b807500c6313c020803119aa016420a802d06a2032461481551aa609540b78ccf18ee03540288cd100b6337414085d300e60eb420240518016335c03a80cd086a0d9406386b2806b099c6664031810236e42be803108460ec41b980130066018c6d984bd098a36fc646868b0a1202540bc81cd1852057c04240319b72108c1d88063050e02042be84bc8017002c66983b90105002e0318c4f0062002c6144031809200cc1fd809506d60e746db873a8017002c655402d80c6313c005c1a5001500ae274839a801700ac128802b1986018c627802d01ae325403c80d518ee00d405f8031008200cc12a800b199e05bc6cd8cd9195619bc28883e31a0a194404b81bd19a20a8c66d8dc500a100ae5e98041005500b60168cd900de0efc041c41d19a901be0168cd9006a02fc0318c4f0062010466b83f1010619ac33886830dbe04141e58bd3077e128466a8d2f04aa33bc66780518ba63372016c0bf00c6313c0188041005a2f4c0288cd71b123912028c02d083a0d42016c48b006a0df405f8063189e01040198043001632ac0b78c77010a3354207806f19ae0dac06d81b9006201443c483ed0059036e03e80bf0a16143c66d841f0e8a3254216805500c6313c01880410066020c26480db04f2074c668406f881e015405f803100de0fc41b1808306ce19ac33386830d12192c3638103027a0b1c1ea847b090214b42f24085806a32ac019800b02de31dc0dc8063189e01046d98cdb083a143c66b83f100a100d60318c4f0062010466983c7006a2f4c3358683078a3364042825102060b7c661408580c6313c06a80d70109034663b80d500110336020811c810302041b48b7f032a0ec205dc3ed07e20e740248c288103334c04080bb036a334c2858063189e010420e8cd707de32ac0288c2915c613b461340818102334c65580bb00c610740688c77062205bc06640d199a6335c1f7840d00ea03242858063189e0104019805503720144614807715c606646be8d610d2a1a6c13c86d30dbe02d41af843b084a16dc66e408181a2334a031c08119a6018c068c3c519b1020604080e109d611a4068801517d90386031851f0101018e01980d1134a2f4c07083c719a6119c031812481c300cc4d2835081a30204276851f01a2042c1a8810b19aa00cc07080e88103039404080d081cb336404083c519a502060728cd901020efc66a40e580660384040835081c305cc0054081809a03845a58737021604945bf852f178e18543db808080c7039c07283691696018a092c015025d042e070804d0e6e0da42ae839c81c3) (q (ReplayFast.packedGroup 6 0x2c746778b1a8003014c0448b1d00020ee458d40018bfe18041cd805301122c7402c8075162a018c317801d0d221764043885b01162c7c2068075162a01bc03185d100ea18bc286827101b606d4000401d8bfe18041cd80750c6218bc203836b0039014e029808980c601d43178d030bb1014e02983c70bfe18041cd809280a7014c1e3809280a70f045b486010bfa12f403180750c5e176430085ff0c6202740378b3b00a62d9c1b5869105b61a140698b2d16662d0c6e281a50111014e0378b3b0a16018c03a862f0bb22d5c06183ed00a617442068d2f0db6031c31e8b60813f12f45af406f80de018c03a862f0bb2340c0518c970c6217f4300809e814701bc31885fd0c022c8404fc51b0979024e5b183c11635022e13e808b1625021e03a80c501962c52037c6310916145c41c4063812601bc03a85ff0bce17f4300809f1626032c13e808716360e6c1f680a304b22c442c281e50aaa21e411286a70d5a1aa46ac8b090da61b2c3368691163a038458f840f077e0d8c08789b3075e2c8427d8b23098618f40b88b1900c62c32051c09f10b5021e04f885b013e0ee458e85ff0bfa16142b58b25082615541e28b210126032c0378b1300ea0964588808701be2c340dc8b0e813f024c03785ff0c020f1c1e0809f169a2d3c1cd866d0e7233bc1f68b29167a2d4414085d31801027e1e083c7013e093c5ad86010e722d7204fc09304fa0f2c1e3806f00ea17fc2fe860104b2161404f8b4316822d141b4866d19de36cc04382db164e2d245a38b351662104c0e380b8813f15541e083cb078e03142fe860113261a9432e8d5f029a027c2618b64813f05342fe86010102130c5b440818c0217fc1cd86310c5e0202049c075162a01d41e38b550c6217fc300862f07820e6c5ab80818cda1e0a037c0810ade022c122806e8117091458b408980ea2d5c5b08b3b0e4e2cb2043c5fd0c0205c426140818bfe17f42c2407580ea0204317841d0c62021c3c1866d0801021e2ff86010736094c1e38b5a8103094c037407f8bfa310a03ac25304aa2c5a037c3c116b901b60018065802a384a030c01501ca0ce406c405f80060462025c4eb0139011e6c08d368077020421a8016807325e419a8a38800701d40238002805b36e41654003800608ca008c7930c85000e0258e97011600ec01c801500ca0184051806d012601bc02f802d13e6000c312872b0de6004419a8055046a2992016c0a31c1a03cc2f385e90c7e107c016405f8076019403080a300de01b404982af1bee00ec278804b1d2e022c01c805e80df17143ba405f802a017c19a80118022005a02fc9cb12962954520883b0c161b3a008c05f002101b601d8039033e18cc716824f0b4d019603c80771cd206ba030c03b00720aac60f835d0112034c126806e809700ec01c8e61008e3a0c28082ab17660d6a023c34704650076342801c807300e403a803b802a3a5c02540398072005460c803b0a0a0abc273835b06ba0d1431d8c1f01122ed426980470cbe18bc1fa404781120934069403b89ce062201cc03900760194036809f0f1e1694155808900c2011a036c0650f1e307c61186450be2050c079406587be06746cc403b9d02022c03a8064807300e403a8e810116005401d85f10bce181430c80030c421cac466870f09ce2eec6ff83cf066a03a201dc03900763a040458075002a190c31f88cd00fe1e3c036407f8f3a170c19a80ee80db139c04580750f3a307c04488f901e20cd402a89cb1466182c16186230e561af4170843103fe24ec533403b89ca34a4043803a80733a040458075002a1e0401c84e51a5200ee2f585e700761364321863f183e0ad435880f50a9900e6740808b002a01d449b860b0f3a005c01c897f094618844c5872b0dc600544bf82cd12e100e600a80391d02022c03a86011aca227c00883cf000606444d5861900fe01b2074ca6714c639b453240e78636050400340e582622502071c6270006188c303860901c60cd419c8a1d03da292a071c623002a189c00186070c1226340f680150d3103862f485ff1949018e03181c4818f018c06340df80c63b7206ec0630e41036e0318d5481af14040a940d5839607342a240d18c5607c2066c1f908a60992064c0150e3d02fe52c8015023502ee4cb833514a902ae00a80c0811f02fc538406d81ee0f92031c06d002a023c031406d8672018e031806d0176022c00a80ab00ea1dfa055c06300da02ec04580ab00ea018a05fc335017d02ee74b806c815b04ac3008c8681570cd43d4406380c600541448773011f0ccc3b7406d8f420cd400a877280c7379400a878d066a1eb2005c02f01d6002c30084f11c19002e031808d0116187c5e5800b00da10b4539406d811a022c06f86868017022c30f8bcb011a02b4343800a80cf287419a801512b1018e00a83330672023400b894101160e0431b405d802a18da023c4e7011e011c02e40619b1609da025c08b119900ce6a980ab00d900761cd83a10092351200cc5370ad634942cb400584a607c2001c0050032200400140198936006425388f3003a0c7c23f897a803b0cec5cb40199c02000e00180150c3e209c3e54003802a000c24b8061002d000e00c80eb002a001424584ad002e2bdc3ec833d12023144226844b0422000a00cc015000a122c00c831700660074278806318a1) (ReplayFast.packedGroup 6 0x10d4031402b8112122c015403f8002011c01f801b086a0112023c019000204e400d80a319020eb4023843500e100be00b8435136900b604c83bf0f8d000e02c83cb0782000a013c04d004d00460168010800700bc001405980b2000a000c001000501fe03f8002816b039c0014091805a0242059c02d023102ae06a8002815300b407d8002803f00b400f40a38412000a050c02d0871027e0168e12813b00b421b40979926000a049c02d0151023e01680b2811b1f54001408b805a319a044cd270005021e3d28002810b1bc400140818c2e000a03dc613000501c60168aa880cf00b4033406d805a29fa032c02d11c9018e0168ab480c300b4553405f805a214a02ec02d1095013e0168964808f00b455d4045805a278a021c62b000500fe01689da807b12e4001403b8656000a01cc02d019d00de0018209075a00ba019c31b000500c602e802d9bca000a015c389008d00a62c08002800b001405e83bd008900466b580111ae63762009c00300521604009402980060cac001862d0be200ac23484f109de18cc0c0803d032500662be80028027004c001802b0be218b4225802c802713bc22f8b7d18e63264009802906d200640188251044d00c600c84ef18e62df422f8013193200a41b486330066089a00cc45f002613c4001803708d20df400a832b0636160412b857d0032008c01a833d00e900ae001846b1d5611bc6ca801500560cac0b2802d8006095c2be81ba8057000c00a862d0afa185c015803d032d00ae37583b3076a04fc69c40138006004c016846f007e00ac2be83b2805b000c60e804f009236f4021802d04a618b2016c0030c2a18a45bf8226805701343754019800613bc1cf8c73028e005430b803905fe18b2001c019005600b40018015066a00ea016c003012e00c2005c00b005900460088dd880b304341df8bbc80a702f41e0804599fa32742658cf880130114004403980a60592015c02b1bca005401c402d806e00b202bc00b006e11b2004c4dd0011012e26f8008808b0f74004403789c60022007c36d001d00be65a862b197d009e00a805b0741006e2c180150006011200cc0150089000e01380190afe012c01b82b706ba006c15b85ab0bb216cc2bf800304b61b64076802e8097392c013cc19056e16ac705801b009624ec6a985d90b7e0adc2d585d90b66096c6c7857f000600bc36c837d00ae36ac01384c50529015e15b85ab0b861762025c24f1c15006e12789828007000c00d40458006048a01cc003022900de00183848063000c538402f800629bc00a81008007000c02f400b88920022001c031000601940058e9701c61cac3818015005e318c067842f0af628a2017c071005d002e29f800a805f018400a802f003a10e2017ce97011900b626b80088057052471683291d2e005400e84ed001601b401c842f011d006e5348335002a26c200cc5b109d600da007c46105b5001667b8cf30996326a000c001000a093c69340058002094403f8001000a016427584b50002049c068400580021e7430984b5008a0014068839b009e19e427585b10259001610d800180020ac4000800504a6349a002c001001e14543aa84b509d6184c3218005084a160400c4005802a18cc101861301fa015c2c0839b04aa0012007c00f014e1404015400f896a12ec007800d0042026c1d8801b073a034200dc5b10036012a007c00f016a140c015c29b006e16c465d802b184e02d2015c755084a006612a84b507360342000c79d0c2600641378dbd005600b428c829b096a00bc6ee8000805f01ec00c8dbd04de00ac613802e805b140c06b402b805612d43ce80191b7a02841378613006e1694000402b9a4e095c015857d003236f428c8db90dd50066031863309d613b42748271007a020400c8581005a1472017c0b51bd21fda00cc575073606543ce86130dd615ac00c85670ade1bc40428d49005d020603185150eaa13b4275803d09d216041cd80d10ad60822031c51f00c612d425d85811aa60e6c068807f8afa082203ac803088601d2015c581005501d63fd8803100e20241618611136d00ae33d802b0a3d000600080cc80df000439e404180020102022c0010089015e000805680db00046ff4063800234a202dc00118dd0166000826c80a700041b74037800218d2017c0010bf5002e000800300da002c0178baf006d00760008ce08013002400e80aa80133794004401d86720322004c015003a1c7c0048704803b00540608009802a002405d8071017d002605f8111002a002419a86c48013232419e89468003007400083bf078a2d740408b5a80030004004825700a605bc03f400980a6016402d8009000201d431885ff0bd2179c2f685fd0c0218bc6d9841d0b2e1004261817706ba091c1848037070a2d6a02dc0090bce18fa02cc00900ea18bc2ec80010bce17f412380e080a7000412b8b5e8013002400ec25700010026004801d1a062d7200ec5fd0c020efc04f400980ea2d4c065801d000217fc2fe8585048e09442aa856b00122cfc5ae827d044a079420783bf165603745af8d5302de2ce40dc8b36803b18c400e8b5d0ad636e428d401d80ea00045a980cb0ba2142c31885ff0c0218bc02c840f07722d6c1cd804307420fb428d8b3906d610ec20386db00b6031c5ac400180020f2c000806300ea18bc2ec83bf078a))) (q (ReplayFast.packedGroup 4 0x28c00080150dd60df4020805b073e015c02480110156008c0168c1300e9001612b8004804f093c002402580860012010c253000900361228004801700ec0024007806600160148007000a0e6c00e80b2800f001c0128089002a00f405a4007800a00040448079001a008403e80a70052020c1d0803d011a009c1d8803e800b000400d800500ee01f41d58c2b0f9a10d43e8400580fe07c40038005011205bc012808100d201ac12380fd182a061c184808706f6023a003c089000a00940428d0303e205bc0154005800e00bc0448079004201f4053808d0136002c1d88004800f000401280150052001a017c001006d007e033801f011604ca015c24718b1009e01280150136001a012c089004e00bc0b680150052009470a80a0804b009c044802f0032009401e802b057100fe029804a805f025c013402b804e00ac044402587660ed401280b1029500ae0b78c6a804f00a40008027003600ac00a802e806f12fc044402f86723282013c02f075a00640518089091600dc01f802b004e09541aa8ce6804f022401e807b02f2009c0f8403f807e0144015403f803200bc01580010112122c00a803703ba02da017c02b0032000400d8339002a00ba015c067007e006400a803900360004044802b007a017421a805e8057006c018802b00c2) (q (ReplayFast.packedGroup 3 0x10d40004005800e001425484a10003002c0008c708013002c04a4007800e006c004843512a1002600d804f086a001e0008016800b00c4001c029000a0054005807f000e000400b80350036000c0ee8435009d001e00c80a3004a0014375837d0046009c0108da1004a00340138023000e001400580130146005403d86eb072a003c0378741001201ec012801b001a009c0118007002a002c00280a30dd60e5405685210002000c04e801f0122024c2a0860d088610d438082c500a9001e00980070036000403d805708e611b400883950bea17e405280af01620a440fe80a904c6173a011c00700f6002c1028005004a) (ReplayFast.packedGroup 2 0x2a006401c80010036001c0018339067a00740324003800e000400d80291862000c0048001000a006c0038523001600c4039806c8013000400d80088003001400380010052027a005c339000d0006001803107123b5438486e71d7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22123 : (runProg 6 (evenMask 217) (s22123,get4 s22123 0) p22123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h80 h84 h86 h93 h100 h104 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22123 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R Z5476 u107 107),Z873,Z873⟩,⟨(R Z1971 u104 104),Z6856,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z268 u22 22),Z4886,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1139 7),Z5606,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2209,(R Z7250 u28 28),Z2209,Z2209⟩,Z3413⟩,⟨⟨Z459,(R Z5022 u107 107),Z459,Z459⟩,⟨Z1384,(R Z5807 u107 107),Z1384,Z1384⟩,⟨(R u127 Z2435 127),Z7799,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3775⟩,⟨⟨(R Z598 u80 80),Z5377,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u36 Z1715 36),(R Z6733 u80 80),(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R u116 (R u84 Z2707 84) 116),Z4292⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4795,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R Z5514 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2019 71),Z6928,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4945,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5626,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u36 Z2253 36),Z7370,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3491⟩,⟨⟨Z484,Z5043,Z484,Z484⟩,⟨(R u84 Z1434 84),Z6014,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2507,Z3833⟩,⟨⟨(R u30 Z658 30),Z5397,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1762 u100 100),(R Z6754 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2803 126),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4824 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5545 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u57 Z2089 57),Z7064,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z4966 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5648,Z1235,Z1235⟩,⟨(R Z2291 u107 107),(R Z7471 u80 80),(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3572⟩,⟨⟨Z522,(R Z5329 u93 93),Z522,Z522⟩,⟨Z1554,Z6370,Z1554,Z1554⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3923⟩,⟨⟨(R u7 Z719 7),(R Z5420 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z6789 u80 80),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R u127 Z2856 127),Z4455⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4859 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 Z1053 86),(R Z5570 u93 93),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2171,Z7152,Z2171,Z2171⟩,Z3353⟩,⟨⟨(R u65 Z415 65),Z4986,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5768,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2377 126),Z7614,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3707⟩,⟨⟨Z564,Z5347,Z564,Z564⟩,⟨(R u1 Z1668 1),Z6574,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2635 u52 52),Z4042⟩,⟨⟨Z780,Z5439,Z780,Z780⟩,⟨Z1914,Z6817,Z1914,Z1914⟩,(R u57 Z2946 57),(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4746,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z5489,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1975,Z6862,Z1975,Z1975⟩,(R u57 Z3021 57)⟩,⟨⟨(R u86 Z287 86),Z4891,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u7 Z1148 7),Z5611,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2214,Z7274,Z2214,Z2214⟩,Z3425⟩,⟨⟨Z467,(R Z5026 u107 107),Z467,Z467⟩,⟨Z1391,Z5954,Z1391,Z1391⟩,(R Z2449 u107 107),Z3782⟩,⟨⟨Z629,(R Z5383 u107 107),Z629,Z629⟩,⟨(R u36 Z1726 36),(R Z6738 u28 28),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2735,Z4302⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4807,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z910,(R Z5518 u93 93),Z910,Z910⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6961 u28 28),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z327 71),Z4949,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u86 Z1212 86),Z5633,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u36 Z2257 36),(R Z7407 u80 80),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3501⟩,⟨⟨Z488,Z5052,Z488,Z488⟩,⟨(R u84 Z1438 84),Z6050,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u57 Z2518 57),Z3858⟩,⟨⟨Z696,Z5401,Z696,Z696⟩,⟨(R u36 Z1770 36),(R Z6764 u80 80),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u126 Z2812 126),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R (R Z5553 u93 93) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2115 121),(R Z7078 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4971 u93 93),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u57 Z1248 57),Z5715,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z7548,Z2295,Z2295⟩,Z3645⟩,⟨⟨(R Z544 u107 107),(R Z5333 u93 93),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u127 Z1597 127),Z6398,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3955⟩,⟨⟨(R u71 Z742 71),(R Z5424 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1833 36),(R Z6796 u28 28),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u127 Z2865 127),(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4864,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u86 Z1112 86),(R Z5575 u93 93),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2180,Z7181,Z2180,Z2180⟩,Z3373⟩,⟨⟨(R u65 Z424 65),(R Z5003 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u94 94),Z5776,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2386 126),(R Z7693 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3716⟩,⟨⟨(R Z572 u28 28),Z5363,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1689 65),Z6638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2644 116),Z4110⟩,⟨⟨(R u1 Z819 1),Z5458,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1922,Z6831,Z1922,Z1922⟩,(R u121 Z2951 121),Z4658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4785 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z5494,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6868,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u86 Z292 86),Z4901,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u71 Z1167 71),Z5615,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,(R Z7303 u80 80),Z2245,Z2245⟩,Z3441⟩,⟨⟨Z473,Z5033,Z473,Z473⟩,⟨Z1423,Z5974,Z1423,Z1423⟩,(R u40 Z2472 40),Z3805⟩,⟨⟨Z647,(R Z5387 u107 107),Z647,Z647⟩,⟨Z1746,Z6742,Z1746,Z1746⟩,Z2757,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4813 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R Z5534 u93 93),Z935,Z935⟩,⟨(R u40 Z2044 40),Z7019,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z331 71),Z4955,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u86 (R u84 Z1220 84) 86),Z5638,(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨Z2261,(R Z7437 u80 80),Z2261,Z2261⟩,Z3519⟩,⟨⟨Z492,Z5317,Z492,Z492⟩,⟨Z1464,Z6114,Z1464,Z1464⟩,(R u121 Z2538 121),Z3862⟩,⟨⟨(R Z703 u94 94),Z5406,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6772,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u126 (R u86 Z2818 86) 126),Z4425⟩⟩,⟨⟨⟨Z88,Z4834,Z88,Z88⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5557 u93 93) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z2128 121),Z7100,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326⟩,⟨⟨(R u71 Z366 71),(R Z4975 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5741,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7588 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3661⟩,⟨⟨Z548,(R Z5337 u93 93),Z548,Z548⟩,⟨(R u30 Z1609 30),Z6446,(R u30 Z1609 30),(R u30 Z1609 30)⟩,Z2605,Z4006⟩,⟨⟨(R u71 Z749 71),(R Z5428 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,Z6807,Z1879,Z1879⟩,Z2878,Z4544⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4870 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5584 u93 93),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2187,(R Z7199 u80 80),Z2187,Z2187⟩,Z3380⟩,⟨⟨Z440,Z5010,Z440,Z440⟩,⟨Z1341,(R Z5790 u107 107),Z1341,Z1341⟩,⟨(R u126 Z2393 126),(R Z7741 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3733⟩,⟨⟨Z582,Z5367,Z582,Z582⟩,⟨(R u65 Z1698 65),(R Z6716 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2665,(R Z4260 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5464 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1928 40),(R Z6840 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u121 Z2956 121),Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4790 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 (R u84 Z901 84) 86),(R Z5510 u93 93),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨(R u7 Z1993 7),Z6894,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z317 7),Z4941,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5620 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,Z7346,Z2249,Z2249⟩,Z3472⟩,⟨⟨Z480,Z5038,Z480,Z480⟩,⟨(R u84 Z1428 84),Z5994,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2503 u80 80) u128 128),Z3825⟩,⟨⟨Z652,Z5392,Z652,Z652⟩,⟨Z1758,(R Z6749 u80 80),Z1758,Z1758⟩,(R Z2767 u125 125),Z4350⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4819 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5540 u93 93),Z943,Z943⟩,⟨(R u40 (R u36 Z2049 36) 40),Z7046,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u7 Z335 7),Z4960,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u86 Z1224 86),Z5643,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2284,(R (R Z7450 u28 28) u80 80),Z2284,Z2284⟩,Z3548⟩,⟨⟨Z503,Z5322,Z503,Z503⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z6310 u28 28) u80 80),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u121 Z2550 121),Z3868⟩,⟨⟨(R u7 Z710 7),Z5412,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z6783 u28 28) u80 80),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,Z2838,Z4445⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4850 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5564 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7130 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3337⟩,⟨⟨(R u1 Z395 1),Z4981,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1282 u93 93),(R Z5756 u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2344 u125 125),(R Z7593 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3672⟩,⟨⟨Z555,(R Z5343 u107 107),Z555,Z555⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z6534 u28 28),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z2629,Z4024⟩,⟨⟨Z771,(R Z5434 u107 107),Z771,Z771⟩,⟨Z1902,Z6811,Z1902,Z1902⟩,(R (R Z2928 u104 104) u128 128),(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4876,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5602,Z1129,Z1129⟩,⟨Z2202,Z7220,Z2202,Z2202⟩,Z3386⟩,⟨⟨Z453,Z5016,Z453,Z453⟩,⟨(R Z1363 u28 28),(R Z5800 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,(R Z7748 u28 28),Z2402,Z2402⟩,Z3759⟩,⟨⟨(R Z593 u80 80),Z5371,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1704 65),Z6724,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2697 116),(R Z4278 u107 107)⟩,⟨⟨(R u65 Z854 65),Z5469,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,(R Z6845 u28 28),Z1956,Z1956⟩,(R u121 Z2963 121),Z4735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4742 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R Z5477 u107 107),Z884,Z884⟩,⟨(R Z1972 u104 104),Z6857,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z269,Z4887,Z269,Z269⟩,⟨(R u7 Z1141 7),(R Z5608 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,(R Z7253 u28 28),Z2210,Z2210⟩,Z3415⟩,⟨⟨Z461,(R Z5023 u107 107),Z461,Z461⟩,⟨Z1388,Z5818,Z1388,Z1388⟩,⟨(R u127 Z2437 127),Z7800,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3776⟩,⟨⟨Z599,Z5378,Z599,Z599⟩,⟨Z1720,Z6734,Z1720,Z1720⟩,(R u116 (R u84 Z2710 84) 116),Z4298⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4796,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z907 86),(R Z5515 u93 93),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u71 Z2021 71),(R (R Z6936 u28 28) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4946,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5629,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2254,Z7377,Z2254,Z2254⟩,Z3495⟩,⟨⟨Z485,Z5044,Z485,Z485⟩,⟨(R u84 Z1435 84),Z6018,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z2509 57),Z3835⟩,⟨⟨(R u30 Z660 30),Z5398,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1763,Z6756,Z1763,Z1763⟩,(R u126 Z2806 126),(R (R Z4386 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5547 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u57 Z2095 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z4968 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5650,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z7491 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3579⟩,⟨⟨Z540,(R Z5330 u93 93),Z540,Z540⟩,⟨(R u127 Z1586 127),Z6374,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3931⟩,⟨⟨(R u7 Z720 7),(R Z5421 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1827 36),(R Z6790 u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u127 Z2859 127),Z4458⟩⟩,⟨⟨⟨Z141,Z4861,Z141,Z141⟩,⟨(R u86 Z1056 86),(R Z5572 u93 93),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z2173,Z7154,Z2173,Z2173⟩,Z3355⟩,⟨⟨(R u65 Z418 65),Z4987,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z5769,Z1317,Z1317⟩,⟨(R u126 Z2380 126),Z7615,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3708⟩,⟨⟨(R Z569 u28 28),Z5348,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1672 1),Z6602,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2637 u52 52),Z4057⟩,⟨⟨Z783,Z5440,Z783,Z783⟩,⟨Z1919,Z6821,Z1919,Z1919⟩,(R u57 Z2947 57),Z4622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z890 u20 20) u22 22),Z5490,(R (R Z890 u20 20) u22 22),(R (R Z890 u20 20) u22 22)⟩,⟨(R Z1976 u104 104),Z6863,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z3022 57)⟩,⟨⟨Z288,Z4892,Z288,Z288⟩,⟨(R u71 Z1158 71),Z5612,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z7275,Z2242,Z2242⟩,Z3427⟩,⟨⟨Z469,(R Z5027 u107 107),Z469,Z469⟩,⟨Z1392,Z5958,Z1392,Z1392⟩,Z2454,Z3789⟩,⟨⟨Z632,(R Z5384 u107 107),Z632,Z632⟩,⟨Z1729,Z6739,Z1729,Z1729⟩,(R (R Z2740 u54 54) u61 61),Z4306⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4808,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5519 u93 93),Z917,Z917⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z6993 u28 28),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z328 71),Z4950,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1213 84),Z5634,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2258,(R (R Z7413 u28 28) u80 80),Z2258,Z2258⟩,Z3505⟩,⟨⟨Z489,(R Z5313 u93 93),Z489,Z489⟩,⟨(R u84 Z1440 84),(R Z6062 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u57 Z2524 57),Z3859⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5403,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1771 36),Z6766,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u126 (R u86 Z2813 86) 126),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5554 u93 93) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u121 Z2117 121),Z7088,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4972 u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1250 57),(R Z5719 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,Z7549,Z2310,Z2310⟩,Z3651⟩,⟨⟨(R Z545 u107 107),(R Z5334 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u127 Z1598 127),(R Z6410 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u116 Z2589 116),Z3963⟩,⟨⟨(R u71 Z745 71),(R Z5425 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6798,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,(R u127 Z2866 127),Z4526⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4865,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u86 Z1118 86),(R Z5577 u93 93),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2183,(R (R Z7192 u28 28) u80 80),Z2183,Z2183⟩,Z3375⟩,⟨⟨(R u65 Z428 65),Z5006,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u94 94),Z5777,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2388 126),Z7705,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3718⟩,⟨⟨Z574,(R Z5364 u107 107),Z574,Z574⟩,⟨(R u65 Z1692 65),Z6713,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2645 116),Z4114⟩,⟨⟨(R u1 Z823 1),Z5459,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,Z6832,Z1923,Z1923⟩,(R u121 Z2952 121),Z4661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z895 86),Z5495,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6878,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u86 Z293 86),Z4937,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u71 Z1169 71),(R Z5617 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2246,(R Z7304 u80 80),Z2246,Z2246⟩,Z3469⟩,⟨⟨Z476,Z5034,Z476,Z476⟩,⟨Z1424,Z5978,Z1424,Z1424⟩,(R (R Z2477 u46 46) u64 64),Z3806⟩,⟨⟨(R Z649 u93 93),(R Z5388 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1755,Z6744,Z1755,Z1755⟩,Z2758,Z4318⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4815 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z5536 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z2046 40),(R Z7038 u80 80),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z332 71),Z4956,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u86 (R u84 Z1221 84) 86),Z5639,(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨(R u36 Z2262 36),(R Z7440 u80 80),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3545⟩,⟨⟨Z493,(R Z5318 u107 107),Z493,Z493⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6142,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u121 Z2541 121),Z3863⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5408,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6779 u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2825,Z4429⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5559 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z2131 u107 107),Z7103,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3327⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4976 u93 93),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1271 121),Z5750,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,(R Z7589 u28 28),Z2334,Z2334⟩,Z3663⟩,⟨⟨Z550,(R Z5338 u93 93),Z550,Z550⟩,⟨Z1614,(R Z6494 u28 28),Z1614,Z1614⟩,Z2611,(R Z4014 u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z5429 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,(R Z6808 u28 28),Z1893,Z1893⟩,(R u40 Z2888 40),Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4872 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5598,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2188,Z7208,Z2188,Z2188⟩,Z3382⟩,⟨⟨Z443,(R Z5012 u107 107),Z443,Z443⟩,⟨Z1355,(R Z5793 u107 107),Z1355,Z1355⟩,⟨(R u126 Z2394 126),(R Z7742 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3735⟩,⟨⟨Z587,Z5368,Z587,Z587⟩,⟨(R u65 Z1700 65),Z6718,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2693 116),Z4263⟩,⟨⟨(R u65 Z845 65),Z5466,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1937 40),(R Z6841 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u121 Z2957 121),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4792,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z5511 u93 93),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u7 Z1995 7),Z6897,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z318 71),Z4942,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5621 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2250 36),(R Z7354 u28 28),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3475⟩,⟨⟨Z481,Z5039,Z481,Z481⟩,⟨(R u84 Z1429 84),Z5998,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3827⟩,⟨⟨Z653,Z5393,Z653,Z653⟩,⟨(R Z1759 u100 100),Z6750,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2769 u125 125),Z4354⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4820 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R (R Z5542 u93 93) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u40 Z2054 40),Z7049,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z336 7),Z4961,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),Z5644,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2287,(R Z7461 u80 80),Z2287,Z2287⟩,Z3550⟩,⟨⟨Z514,Z5323,Z514,Z514⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6322 u80 80),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u121 Z2551 121),Z3875⟩,⟨⟨(R u7 Z713 7),Z5413,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1820 36),(R Z6785 u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2849 u63 63),Z4447⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4852,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5566 u93 93),Z1023,Z1023⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7133 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3339⟩,⟨⟨(R u1 Z398 1),(R Z4982 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z5757 u107 107),Z1288,Z1288⟩,⟨(R Z2345 u125 125),(R Z7594 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3689⟩,⟨⟨Z557,Z5344,Z557,Z557⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6538 u28 28),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2632,Z4026⟩,⟨⟨Z774,Z5436,Z774,Z774⟩,⟨Z1903,Z6812,Z1903,Z1903⟩,(R u57 Z2939 57),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4883,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5603,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z7223,Z2204,Z2204⟩,Z3388⟩,⟨⟨Z454,Z5017,Z454,Z454⟩,⟨(R Z1364 u28 28),(R Z5802 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2414,(R Z7750 u28 28),Z2414,Z2414⟩,Z3760⟩,⟨⟨(R Z594 u80 80),(R Z5373 u107 107),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1706,Z6728,Z1706,Z1706⟩,(R u116 (R u84 Z2699 84) 116),Z4282⟩,⟨⟨(R u65 Z856 65),Z5470,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z6848,Z1957,Z1957⟩,(R (R u121 Z2964 121) u125 125),Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4744,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5478 u107 107),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1973 u104 104),Z6859,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3018⟩,⟨⟨(R Z270 u22 22),Z4889,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1145 7),Z5609,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z7265,Z2212,Z2212⟩,Z3417⟩,⟨⟨Z462,(R Z5024 u107 107),Z462,Z462⟩,⟨Z1389,Z5850,Z1389,Z1389⟩,⟨(R u127 Z2441 127),Z7827,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3778⟩,⟨⟨Z620,Z5379,Z620,Z620⟩,⟨(R u36 Z1723 36),Z6735,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u116 (R Z2713 u100 100) 116),Z4299⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4797,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z908 86),(R Z5516 u93 93),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u71 Z2022 71),(R Z6939 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z324 71),Z4947,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1207 u20 20),Z5630,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2255,Z7380,Z2255,Z2255⟩,Z3498⟩,⟨⟨Z486,Z5047,Z486,Z486⟩,⟨Z1436,Z6026,Z1436,Z1436⟩,(R u57 Z2512 57),Z3840⟩,⟨⟨Z663,Z5399,Z663,Z663⟩,⟨(R Z1764 u100 100),Z6757,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 (R u86 Z2807 86) 126),(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5548 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u57 Z2097 57),(R Z7074 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4969 u93 93),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u57 Z1242 57),(R Z5708 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z7527 u28 28),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3613⟩,⟨⟨(R Z541 u107 107),(R (R Z5331 u93 93) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u127 Z1588 127),Z6386,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2584 u52 52) u58 58),(R Z3939 u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R Z5422 u93 93) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6793,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,(R u127 Z2860 127),Z4462⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4862,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1075 u93 93),(R Z5573 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2175,Z7155,Z2175,Z2175⟩,Z3357⟩,⟨⟨(R u65 Z421 65),Z4988,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z5772,Z1322,Z1322⟩,⟨(R u126 Z2382 126),(R Z7648 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3712⟩,⟨⟨(R Z570 u28 28),Z5349,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1674 1),Z6614,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u116 Z2640 116),(R Z4068 u93 93)⟩,⟨⟨(R u1 Z814 1),Z5441,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1920,Z6822,Z1920,Z1920⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4748,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 (R u84 Z891 84) 86),Z5491,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6865,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u86 Z289 86),Z4894,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u71 Z1163 71),Z5613,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,(R (R Z7297 u28 28) u80 80),Z2243,Z2243⟩,Z3428⟩,⟨⟨Z470,Z5030,Z470,Z470⟩,⟨Z1421,Z5962,Z1421,Z1421⟩,(R u40 Z2459 40),Z3801⟩,⟨⟨Z638,(R Z5385 u107 107),Z638,Z638⟩,⟨Z1743,Z6740,Z1743,Z1743⟩,(R (R Z2741 u54 54) u61 61),Z4307⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4809,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z5532 u93 93),Z928,Z928⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z6995 u28 28),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z4952 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,Z5635,Z1217,Z1217⟩,⟨(R u36 Z2259 36),(R Z7416 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3506⟩,⟨⟨Z490,Z5314,Z490,Z490⟩,⟨Z1443,Z6074,Z1443,Z1443⟩,(R u57 Z2525 57),Z3860⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5404,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1773 36),(R Z6769 u28 28),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u126 Z2815 126),(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4832,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R (R Z5555 u93 93) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2119 121),Z7091,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323⟩,⟨⟨(R u71 Z361 71),(R Z4973 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1251 57),Z5736,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7568 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3656⟩,⟨⟨Z546,(R Z5335 u93 93),Z546,Z546⟩,⟨(R Z1600 u93 93),Z6418,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u116 Z2598 116),Z3967⟩,⟨⟨(R u71 Z746 71),(R Z5426 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6799,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R u127 Z2868 127),Z4528⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4866,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u86 Z1121 86),(R Z5581 u93 93),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2185,(R Z7195 u80 80),Z2185,Z2185⟩,Z3376⟩,⟨⟨(R u65 Z430 65),Z5007,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u94 94),Z5779,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2390 126),Z7714,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3721⟩,⟨⟨Z576,Z5365,Z576,Z576⟩,⟨(R u65 Z1694 65),Z6714,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2647 116),Z4256⟩,⟨⟨(R u1 Z825 1),Z5460,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,Z6835,Z1924,Z1924⟩,(R u121 Z2953 121),Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4788,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z897 86),Z5496,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u7 Z1990 7),Z6880,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z295,(R Z4938 u93 93),Z295,Z295⟩,⟨(R u71 Z1171 71),(R Z5618 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2247 36),(R Z7322 u28 28),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3470⟩,⟨⟨Z478,Z5036,Z478,Z478⟩,⟨(R u84 Z1425 84),Z5986,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2481,Z3823⟩,⟨⟨(R Z650 u93 93),Z5390,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1756,Z6745,Z1756,Z1756⟩,Z2761,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4816 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z5538 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z7043 u28 28),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z333 71),(R Z4957 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u86 Z1222 86),Z5640,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2280,(R (R Z7446 u28 28) u80 80),Z2280,Z2280⟩,Z3546⟩,⟨⟨Z496,Z5320,Z496,Z496⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6178,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u121 Z2542 121),Z3864⟩,⟨⟨Z705,Z5409,Z705,Z705⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6780 u80 80),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2826,Z4437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4836,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5560 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2136,Z7121,Z2136,Z2136⟩,Z3328⟩,⟨⟨(R u1 Z389 1),(R Z4977 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5754 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R Z7590 u28 28),Z2336,Z2336⟩,Z3665⟩,⟨⟨Z551,Z5341,Z551,Z551⟩,⟨(R u30 Z1620 30),Z6502,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2613,Z4018⟩,⟨⟨Z765,Z5432,Z765,Z765⟩,⟨Z1894,Z6809,Z1894,Z1894⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4578⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4873 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5599 u107 107),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2196,Z7211,Z2196,Z2196⟩,Z3384⟩,⟨⟨Z444,Z5014,Z444,Z444⟩,⟨Z1358,(R Z5794 u107 107),Z1358,Z1358⟩,⟨Z2396,(R Z7744 u28 28),Z2396,Z2396⟩,Z3756⟩,⟨⟨Z588,Z5369,Z588,Z588⟩,⟨(R u65 Z1701 65),Z6720,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2694 116),Z4271⟩,⟨⟨(R u65 Z847 65),Z5467,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6842 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2961 121),Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R (R Z5512 u93 93) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2016 71),(R Z6922 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z319 71),(R Z4943 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z5622 u107 107),Z1182,Z1182⟩,⟨(R u36 Z2251 36),(R Z7355 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3488⟩,⟨⟨Z482,Z5040,Z482,Z482⟩,⟨Z1430,Z6002,Z1430,Z1430⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3829⟩,⟨⟨Z654,Z5394,Z654,Z654⟩,⟨(R Z1760 u100 100),Z6751,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2770 u125 125),Z4356⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4822 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z5543 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,(R Z7058 u28 28),Z2083,Z2083⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z337 7),Z4962,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),Z5645,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7465 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3564⟩,⟨⟨Z515,Z5324,Z515,Z515⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6350,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2556,Z3881⟩,⟨⟨(R u7 Z714 7),Z5415,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1822 36),(R Z6786 u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2850 u63 63),Z4448⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4856,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u22 22),(R Z5568 u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2164,Z7138,Z2164,Z2164⟩,Z3351⟩,⟨⟨(R u1 Z401 1),Z4984,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u30 Z1293 30),(R Z5758 u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2346 u125 125),(R Z7596 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3691⟩,⟨⟨Z559,Z5345,Z559,Z559⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6542 u28 28),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,Z2633,Z4030⟩,⟨⟨Z777,Z5437,Z777,Z777⟩,⟨Z1905,Z6814,Z1905,Z1905⟩,(R u57 Z2940 57),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4884,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5604,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z7241,Z2207,Z2207⟩,Z3390⟩,⟨⟨Z455,Z5018,Z455,Z455⟩,⟨(R Z1365 u28 28),(R Z5803 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2426 u63 63),(R Z7751 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3762⟩,⟨⟨(R Z595 u80 80),Z5375,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1712,Z6731,Z1712,Z1712⟩,(R u116 (R u84 Z2701 84) 116),Z4286⟩,⟨⟨Z859,Z5471,Z859,Z859⟩,⟨Z1968,Z6849,Z1968,Z1968⟩,(R u126 (R u121 Z2992 121) 126),(R Z4737 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4745,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z5485,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1974 u104 104),Z6860,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z272 u22 22),Z4890,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u7 Z1146 7),Z5610,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,Z7266,Z2213,Z2213⟩,Z3422⟩,⟨⟨Z465,(R Z5025 u107 107),Z465,Z465⟩,⟨Z1390,Z5857,Z1390,Z1390⟩,⟨(R u127 Z2443 127),Z7829,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3780⟩,⟨⟨Z621,Z5380,Z621,Z621⟩,⟨(R u36 Z1724 36),Z6737,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2719,Z4300⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z909 86),(R Z5517 u93 93),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u71 Z2023 71),(R Z6942 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z326 71),Z4948,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u86 (R u84 Z1209 84) 86),Z5632,(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨(R u36 Z2256 36),(R Z7404 u80 80),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3500⟩,⟨⟨Z487,Z5048,Z487,Z487⟩,⟨(R u84 Z1437 84),Z6046,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u57 Z2515 57),Z3854⟩,⟨⟨(R u30 Z664 30),Z5400,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1767 36),Z6760,(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R u126 Z2809 126),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4829 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5549 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u57 Z2099 57),(R Z7075 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3317⟩,⟨⟨(R u7 Z342 7),(R (R Z4970 u93 93) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),Z5711,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2294 u100 100),Z7539,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3620⟩,⟨⟨(R Z543 u107 107),(R Z5332 u93 93),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u127 Z1589 127),Z6390,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R (R Z2585 u54 54) u58 58),Z3947⟩,⟨⟨(R u7 Z723 7),(R Z5423 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6795,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R u127 Z2862 127),Z4464⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4863,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u86 Z1105 86),(R Z5574 u93 93),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2177,Z7157,Z2177,Z2177⟩,Z3372⟩,⟨⟨(R u65 Z422 65),Z4989,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,Z5775,Z1328,Z1328⟩,⟨(R u126 Z2384 126),(R Z7690 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3713⟩,⟨⟨(R Z571 u28 28),Z5350,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u1 Z1675 1),Z6630,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u116 Z2642 116),Z4094⟩,⟨⟨(R u1 Z817 1),Z5454,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1921,(R Z6829 u28 28),Z1921,Z1921⟩,(R u121 Z2949 121),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),Z5492,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6866,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u86 Z290 86),Z4896,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u71 Z1165 71),Z5614,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2244 36),(R Z7300 u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3437⟩,⟨⟨Z472,Z5031,Z472,Z472⟩,⟨(R u84 Z1422 84),(R Z5970 u80 80),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u40 Z2463 40),Z3803⟩,⟨⟨(R Z646 u93 93),(R Z5386 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1744,Z6741,Z1744,Z1744⟩,(R (R Z2744 u54 54) u61 61),Z4308⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R (R Z5533 u93 93) u107 107),Z932,Z932⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z6997 u28 28),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z330 71),Z4953,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u86 (R u84 Z1219 84) 86),Z5636,(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,⟨(R u36 Z2260 36),(R Z7419 u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3517⟩,⟨⟨Z491,Z5316,Z491,Z491⟩,⟨Z1461,Z6086,Z1461,Z1461⟩,(R u121 Z2535 121),Z3861⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5405,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1791,Z6771,Z1791,Z1791⟩,(R u126 (R u86 Z2816 86) 126),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4833,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5556 u93 93) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u121 Z2126 121),(R Z7097 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3325⟩,⟨⟨(R u71 Z363 71),(R Z4974 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z5739,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7578 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3658⟩,⟨⟨Z547,(R Z5336 u93 93),Z547,Z547⟩,⟨Z1606,Z6422,Z1606,Z1606⟩,(R u116 Z2602 116),(R Z3996 u93 93)⟩,⟨⟨(R u71 Z748 71),(R Z5427 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z6802,Z1871,Z1871⟩,Z2874,Z4542⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4869 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5582 u93 93),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2186,(R Z7198 u80 80),Z2186,Z2186⟩,Z3378⟩,⟨⟨(R u65 Z431 65),Z5009,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1340 u94 94),Z5781,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2391 126),Z7715,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3722⟩,⟨⟨Z581,Z5366,Z581,Z581⟩,⟨(R u65 Z1695 65),Z6715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2649 116),(R Z4259 u93 93)⟩,⟨⟨(R u1 Z827 1),Z5461,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1925 40),(R Z6839 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u121 Z2955 121),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z5503,Z899,Z899⟩,⟨(R u7 Z1992 7),(R Z6891 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z314 7),Z4939,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5619 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z7325,Z2248,Z2248⟩,Z3471⟩,⟨⟨Z479,Z5037,Z479,Z479⟩,⟨Z1426,(R Z5990 u28 28),Z1426,Z1426⟩,(R (R Z2501 u104 104) u128 128),Z3824⟩,⟨⟨(R Z651 u93 93),Z5391,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1757,Z6747,Z1757,Z1757⟩,(R Z2766 u125 125),Z4342⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4817 u93 93) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R Z5539 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z7045,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,(R u127 Z3254 127)⟩,⟨⟨Z334,Z4959,Z334,Z334⟩,⟨(R u86 Z1223 86),Z5641,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2281,(R (R Z7449 u28 28) u80 80),Z2281,Z2281⟩,Z3547⟩,⟨⟨Z499,Z5321,Z499,Z499⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6194 u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u121 Z2544 121),Z3866⟩,⟨⟨(R u7 Z707 7),Z5410,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u107 107),(R Z6782 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2829,Z4442⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4849,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5563 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7124,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3335⟩,⟨⟨(R u1 Z392 1),Z4980,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5755 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u125 125),(R Z7591 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3671⟩,⟨⟨Z553,Z5342,Z553,Z553⟩,⟨(R (R Z1654 u94 94) u128 128),Z6506,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2626,Z4022⟩,⟨⟨Z770,Z5433,Z770,Z770⟩,⟨Z1899,Z6810,Z1899,Z1899⟩,(R u116 Z2905 116),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4874 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5601,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2198,(R Z7217 u28 28),Z2198,Z2198⟩,Z3385⟩,⟨⟨Z452,Z5015,Z452,Z452⟩,⟨Z1361,(R Z5796 u107 107),Z1361,Z1361⟩,⟨Z2401,(R Z7745 u28 28),Z2401,Z2401⟩,Z3757⟩,⟨⟨Z592,Z5370,Z592,Z592⟩,⟨(R u65 Z1703 65),Z6723,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4277 u107 107)⟩,⟨⟨(R u65 Z849 65),Z5468,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1955,(R Z6844 u28 28),Z1955,Z1955⟩,(R u121 Z2962 121),Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z5513 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2018 71),Z6925,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3071⟩,⟨⟨(R u71 Z320 71),Z4944,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1191,(R Z5623 u107 107),Z1191,Z1191⟩,⟨Z2252,(R Z7358 u28 28),Z2252,Z2252⟩,Z3489⟩,⟨⟨Z483,Z5042,Z483,Z483⟩,⟨(R u84 Z1431 84),Z6006,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3830⟩,⟨⟨Z657,Z5395,Z657,Z657⟩,⟨(R Z1761 u100 100),Z6753,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 Z2800 126),Z4362⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4823 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5544 u93 93),Z969,Z969⟩,⟨(R u57 Z2086 57),Z7061,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4963,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1228,Z5647,Z1228,Z1228⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z7470 u80 80),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3570⟩,⟨⟨Z519,(R Z5327 u93 93),Z519,Z519⟩,⟨Z1553,(R Z6362 u28 28),Z1553,Z1553⟩,Z2560,Z3895⟩,⟨⟨(R u7 Z716 7),(R Z5418 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z6787 u80 80),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,(R u127 Z2853 127),Z4453⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4857,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u22 22),(R Z5569 u93 93),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2167,Z7145,Z2167,Z2167⟩,Z3352⟩,⟨⟨(R u1 Z402 1),Z4985,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u30 Z1305 30),(R Z5759 u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2347 u125 125),Z7605,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3696⟩,⟨⟨Z561,Z5346,Z561,Z561⟩,⟨(R u1 Z1666 1),(R Z6554 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2634 u52 52),Z4038⟩,⟨⟨Z779,Z5438,Z779,Z779⟩,⟨Z1911,Z6815,Z1911,Z1911⟩,(R u57 Z2945 57),(R Z4610 u107 107)⟩⟩,⟨⟨⟨Z247,Z4885,Z247,Z247⟩,⟨(R u7 Z1137 7),Z5605,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2208,Z7244,Z2208,Z2208⟩,Z3412⟩,⟨⟨Z456,Z5019,Z456,Z456⟩,⟨Z1370,(R Z5804 u107 107),Z1370,Z1370⟩,⟨(R u127 Z2430 127),Z7778,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3763⟩,⟨⟨(R Z597 u80 80),Z5376,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u36 Z1714 36),Z6732,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R u116 (R u84 Z2705 84) 116),Z4291⟩,⟨⟨Z864,(R Z5475 u107 107),Z864,Z864⟩,⟨Z1969,Z6852,Z1969,Z1969⟩,(R u126 (R u121 Z2996 121) 126),Z4738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22123 ok22123)
