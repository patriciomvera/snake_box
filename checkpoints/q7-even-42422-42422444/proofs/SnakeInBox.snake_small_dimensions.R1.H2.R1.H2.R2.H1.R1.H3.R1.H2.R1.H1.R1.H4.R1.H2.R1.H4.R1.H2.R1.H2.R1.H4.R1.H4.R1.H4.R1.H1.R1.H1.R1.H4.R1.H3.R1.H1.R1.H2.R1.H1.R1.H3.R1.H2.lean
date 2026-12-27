import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 119860995244116) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132620) (lf 16443179096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 104465953521726) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221195) (lf 1008918473160097803) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 1080963974583681078) (lf 11745468587) (lf 11745468587)) (node (lf 48933972254741) (lf 6272568601973985820684) (lf 48933972254741) (lf 48933972254741)) (lf 16577781943)) (node (node (lf 12013723795) (lf 100065759117336) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 1026938369899003990) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305037) (lf 999880487445512212) (lf 15101305037) (lf 15101305037)) (lf 3227927)) (node (node (lf 1269787) (lf 16107536496) (lf 1269787) (lf 1269787)) (node (lf 15369543875) (lf 134699570495500) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 101165808025632) (lf 15504007331) (lf 15504007331)) (lf 3539285))) (node (node (node (lf 1204359) (lf 83571944275992) (lf 1204359) (lf 1204359)) (node (lf 160531180961796) (lf 123159932829786) (lf 160531180961796) (lf 160531180961796)) (node (lf 14966972619) (lf 1103503968053215306) (lf 14966972619) (lf 14966972619)) (node (lf 132507192107217) (lf 999913478834339920) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253963) (lf 116556688949259) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 9150593979034708475980) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 8191102043237306908684) (lf 48934106488855) (lf 48934106488855)) (lf 2007261)) (node (node (lf 1237015) (lf 8265060162915189489688) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8855464095949909688410) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 747680007421476886) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227941)) (node (node (lf 14832328853) (lf 981902378054402134) (lf 14832328853) (lf 14832328853)) (node (lf 12027664488512300269574) (lf 134700241305622) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616135) (lf 828753601907441700) (lf 61029942616135) (lf 61029942616135)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 13690830859) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 136354743648356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15101206735) (lf 6124994647185017716744) (lf 15101206735) (lf 15101206735)) (node (lf 811059) (lf 936853183077679166) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 1080983766396960858) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 8412697198885266473044) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 7453367388276404027404) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 7896026202252887867526) (lf 8486466127796380549144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 1117018059967381604) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 8191210135125922136086) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 2080595991) (lf 1117018063457157220) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 1103478676735262756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 855775193363628070) (lf 66527500755045) (lf 66527500755045)) (lf 3309929))) (node (node (node (lf 581639) (lf 1106026) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 8486457137089800208438) (lf 12416508041) (lf 12416508041)) (node (lf 6107603027) (lf 792708308187611144) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 1071967769371279434) (lf 2007253) (lf 2007253))) (node (node (lf 14026940553) (lf 125352782102539) (lf 14026940553) (lf 14026940553)) (node (lf 16174686353) (lf 1035944470984310868) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224275482) (lf 7010483405318030360596) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260685)) (node (node (lf 88520954929301) (lf 1026904286380720152) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624713411) (lf 1103478674856214536) (lf 13624713411) (lf 13624713411)) (node (lf 141302345375905) (lf 828753601236353050) (lf 141302345375905) (lf 141302345375905)) (lf 3342663)) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1495239061920104516) (lf 134701315194918) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080994217999302828) (lf 936849888971980842) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3424627)))) (node (node (node (node (lf 548869) (lf 136348502523915) (lf 548869) (lf 548869)) (node (lf 3422904355) (lf 14227947604) (lf 3422904355) (lf 3422904355)) (node (lf 5436465227) (lf 134702925660222) (lf 5436465227) (lf 5436465227)) (node (lf 131957436039342) (lf 107764488273988) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1206973497100812292) (lf 1080976068271767563) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390292645) (lf 8412670172889455689804) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 7010456379322219577356) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 206716307161192)) (node (node (lf 7748434236364146507923) (lf 119856968712216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1035945570495938646) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810637) (lf 936830093333495828) (lf 1810637) (lf 1810637)) (lf 3522841)) (node (node (lf 1302683) (lf 100067101720630) (lf 1302683) (lf 1302683)) (node (lf 14295867589) (lf 1103472078591655956) (lf 14295867589) (lf 14295867589)) (node (lf 1603338648727339076) (lf 8191210140623480274976) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178841))) (node (node (node (lf 1597587) (lf 83571339624459) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 131956025983066) (lf 11611185315) (lf 11611185315)) (node (lf 1712209) (lf 134705073340504) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 12348883032) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187975) (lf 1026938371845161046) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 9150621000632472748108) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 7674611223571009454092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1720444884563640414)) (node (node (lf 84022336846697872777953286) (lf 918817895323631640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 9150666044325327929434) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025195727) (lf 792716003695263766) (lf 123710025195727) (lf 123710025195727)) (lf 3260711)) (node (node (lf 14832377997) (lf 1080981569856733270) (lf 14832377997) (lf 14832377997)) (node (lf 98531217821735768159698950) (lf 134702523695130) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 8781650068370359042084) (lf 61029808136231) (lf 61029808136231)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 14362001415) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 136354877866086) (lf 15503515811) (lf 15503515811)) (node (lf 16174948557) (lf 8191029983444245594120) (lf 16174948557) (lf 16174948557)) (node (lf 2007267) (lf 1071961172301643838) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 119855223881739) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 8486511196778003169364) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 909804096448970764) (lf 66526426882073) (lf 66526426882073)) (lf 3482023)) (node (node (lf 18143619768341) (lf 963853891597418520) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292319) (lf 126452293779558) (lf 12819292319) (lf 12819292319)) (node (lf 53332287299617) (lf 999881586957139990) (lf 53332287299617) (lf 53332287299617)) (lf 3506497)) (node (node (lf 6375596055) (lf 1117019162968784998) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 134701180829732) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076801067) (lf 855775195645329446) (lf 61030076801067) (lf 61030076801067)) (lf 3441003))) (node (node (node (lf 1122313) (lf 16643981319) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 8265105215404137693238) (lf 12416589961) (lf 12416589961)) (node (lf 6107586579) (lf 999900281473581064) (lf 6107586579) (lf 6107586579)) (node (lf 8121147479) (lf 1071971067906162768) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 131950455947370) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 1080980467258097748) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066955) (lf 720657311219318804) (lf 122610245066955) (lf 122610245066955)) (lf 3211535)) (node (node (lf 101715631349911) (lf 83571340296216) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235375299) (lf 134699301781512) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005126304) (lf 101165405241370) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391821)) (node (node (lf 6509830161) (lf 12214845494) (lf 6509830161) (lf 6509830161)) (node (lf 114912724082885) (lf 134701583761450) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 936849889374634032) (lf 62129856929839) (lf 62129856929839)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 10200743947) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 119861129461846) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 134703328591940) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913489) (lf 122058139484230) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758505101) (lf 1008922873824018516) (lf 13758505101) (lf 13758505101)) (node (lf 97318390243469) (lf 954875279644983372) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653364932) (lf 7674539165976971395084) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140754200477940)) (node (node (lf 10268876947) (lf 10201415704) (lf 10268876947) (lf 10268876947)) (node (lf 135802505339063) (lf 1117010363788755030) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701915) (lf 828750302432985110) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 1794203) (lf 963886880033259604) (lf 1794203) (lf 1794203)) (node (lf 14295801989) (lf 1103489670777962516) (lf 14295801989) (lf 14295801989)) (node (lf 125909316706469) (lf 909815091565248544) (lf 125909316706469) (lf 125909316706469)) (lf 3359067))) (node (node (node (lf 872488965) (lf 116559776374868) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 126458870415456) (lf 15369347237) (lf 15369347237)) (node (lf 62127843418129) (lf 134706147213416) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919390896) (lf 130854232637544) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1302663) (lf 1080981567373705302) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 1117004866230616140) (lf 4228243495) (lf 4228243495)) (node (lf 135804653068439) (lf 828759097855049740) (lf 135804653068439) (lf 135804653068439)) (lf 17249018097)) (node (node (lf 118207768879251) (lf 8486457120597125791768) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819259547) (lf 1026943868799320160) (lf 12819259547) (lf 12819259547)) (node (lf 122610245099727) (lf 936849887629803542) (lf 122610245099727) (lf 122610245099727)) (lf 3195179)) (node (node (lf 120957017735308) (lf 1026940573351444570) (lf 120957017735308) (lf 120957017735308)) (node (lf 13960249480) (lf 134702523744288) (lf 13960249480) (lf 13960249480)) (node (lf 135805726941351) (lf 882806693175001126) (lf 135805726941351) (lf 135805726941351)) (lf 3375461))) (node (node (node (lf 11074183301) (lf 14630469643) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 1032298) (lf 127005875298467) (lf 127005875298467)) (node (lf 132505178579089) (lf 720650713075810312) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 111057654333510) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 123154363039840) (lf 5436088337) (lf 5436088337)) (node (lf 7583703057) (lf 8486529211176512684116) (lf 7583703057) (lf 7583703057)) (node (lf 66526963769369) (lf 8781650055176219508748) (lf 66526963769369) (lf 66526963769369)) (lf 3211529)) (node (node (lf 48930482233367) (lf 8412724187497681911832) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228259873) (lf 136347898544234) (lf 4228259873) (lf 4228259873)) (node (lf 12986944728738332016672) (lf 936831192845123606) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195205)) (node (node (lf 12819112095) (lf 1117024660526923888) (lf 12819112095) (lf 12819112095)) (node (lf 119860593524939) (lf 134701181108260) (lf 119860593524939) (lf 119860593524939)) (node (lf 1630363545428901930) (lf 909818391173873702) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3309935))) (node (node (node (lf 1188963496369373188) (lf 1032203) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101166882275464) (lf 963870384271835190) (lf 101166882275464) (lf 101166882275464)) (node (lf 14295916691) (lf 8781505937789120135176) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 1071978764487606360) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 131949851967499) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 8486484176279750525014) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253801626) (lf 7674593213570546450452) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326223)) (node (node (lf 101715094446217) (lf 13691617356) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042021443) (lf 134699302060040) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 747685506053357600) (lf 6913040483) (lf 6913040483)) (lf 3211601)) (node (node (lf 123705863954585) (lf 123158993305676) (lf 123705863954585) (lf 123705863954585)) (node (lf 112713566560397) (lf 134701986283568) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 936845485422542896) (lf 69826572574799) (lf 69826572574799)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 981868290710913048) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 14362165334) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 134705073340486) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662138960) (lf 111063023157322) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13758734477) (lf 1080980466318344203) (lf 13758734477) (lf 13758734477)) (node (lf 1062946280693907620) (lf 8855401037858544992332) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098999269653250196) (lf 7453205258689818394636) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2105589)) (node (node (lf 14295441557) (lf 8412535036313332006936) (lf 14295441557) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 8855446081551400173658) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001951) (lf 720658410730946582) (lf 53332690001951) (lf 53332690001951)) (lf 3244321)) (node (node (lf 10805797013) (lf 116559776137300) (lf 10805797013) (lf 10805797013)) (node (lf 125907840311429) (lf 1103469879702585366) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 1071944679627096096) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 136350985674872) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 15033417824) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078771728) (lf 828743704423596040) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974947) (lf 104460584534078) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 117656200593419) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 963886875604074580) (lf 11879702695) (lf 11879702695)) (node (lf 135254360342678) (lf 936849886958714892) (lf 135254360342678) (lf 135254360342678)) (lf 3162371)) (node (node (lf 118209782145171) (lf 954846692342661144) (lf 118209782145171) (lf 118209782145171)) (node (lf 12752142490) (lf 1117015861346893920) (lf 12752142490) (lf 12752142490)) (node (lf 1008928926708973726) (lf 1071957876451164182) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211569)) (node (node (lf 2214846491) (lf 1117012565899018330) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 134700912541728) (lf 1663051) (lf 1663051)) (node (lf 135255434215590) (lf 101166210547750) (lf 135255434215590) (lf 135255434215590)) (lf 3506533))) (node (node (node (lf 1105927) (lf 15301640203) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 7822338321638029361206) (lf 12416508069) (lf 12416508069)) (node (lf 132506252353681) (lf 828753600028393480) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 6980042822) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1080989263955099748) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 1026937271729553492) (lf 16174686383) (lf 16174686383)) (node (lf 12691900407449987498008) (lf 7674521155976508391444) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3326217)) (node (node (lf 48929945329673) (lf 1008889887871205400) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 1103464381204840456) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 1071939182068957206) (lf 141302345490641) (lf 141302345490641)) (lf 3211591)) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 1103489671985922086) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 999890383050309670) (lf 16175177901) (lf 16175177901)) (lf 3457393))) (node (node (node (lf 10268844169) (lf 100062672109579) (lf 10268844169) (lf 10268844169)) (node (lf 10994736874783047434250) (lf 8486511180285328752694) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569923) (lf 999873890375893000) (lf 14698569923) (lf 14698569923)) (lf 16712130791)) (node (node (lf 10403094675) (lf 963864888458526744) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 8486511197877514797142) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853205) (lf 101165002588180) (lf 14832853205) (lf 14832853205)) (lf 3277077)) (node (node (lf 828750302635278484) (lf 15033794656) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11953940561512599404548) (lf 134702523580428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504023779) (lf 855785095008075808) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 123705863905425) (lf 131955086458956) (lf 123705863905425) (lf 123705863905425)) (node (lf 130306155323533) (lf 134703329247300) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 909831590682116158) (lf 69826438291503) (lf 69826438291503)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (node (lf 8707854107422429315212) (lf 134705074077790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436235982) (lf 1071961177267748926) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 352267) (lf 1026932871938015243) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 1116992771602710582) (lf 11611234467) (lf 11611234467)) (node (lf 1531272257522516036) (lf 7453160222693544607756) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16577650871)) (node (node (lf 14161207443) (lf 112160387203096) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 9150611998930776129622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843421) (lf 7674755343157132083220) (lf 1843421) (lf 1843421)) (lf 3277079)) (node (node (lf 1270031589404983306) (lf 16644407416) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 117111747289283) (lf 1103512759985618956) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 1071957877122252832) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359063))) (node (node (node (lf 1335431) (lf 1080947482513244184) (lf 1335431) (lf 1335431)) (node (lf 160535408844834) (lf 125358956118106) (lf 160535408844834) (lf 160535408844834)) (node (lf 16040714443) (lf 134703731245130) (lf 16040714443) (lf 16040714443)) (node (lf 141303419363537) (lf 114361558171728) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 647199) (lf 981902375571374166) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 8486529206778466173004) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 828755799320117260) (lf 47834326425623) (lf 47834326425623)) (lf 1941725)) (node (node (lf 30238650343447) (lf 8412634115505134338072) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 9150612001129799385178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664121374) (lf 8191102048734865047574) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162407)) (node (node (lf 14832328845) (lf 1008923975818674262) (lf 14832328845) (lf 14832328845)) (node (lf 12027736546106338197510) (lf 134700241453078) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 936849888569327652) (lf 61029942616103) (lf 61029942616103)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 14227767303) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 15301853284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174948559) (lf 828744803935240200) (lf 16174948559) (lf 16174948559)) (node (lf 679987) (lf 999903577189843006) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1080983764853276683) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 8486484175180238897236) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 909804095509413900) (lf 48934106603545) (lf 48934106603545)) (lf 3318163)) (node (node (lf 7896026205551489900678) (lf 963853890255241240) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8523341879) (lf 9150666049822886068324) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018385) (lf 855766399552307222) (lf 53332690018385) (lf 53332690018385)) (lf 3424567)) (node (node (lf 4228112411) (lf 125355869323364) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 134702523777060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 7674701309857208188966) (lf 66528037642343) (lf 66528037642343)) (lf 3342697))) (node (node (node (lf 1122439) (lf 868363) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 954863183674900534) (lf 12416589989) (lf 12416589989)) (node (lf 5704933443) (lf 855785093397463048) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 8781650089261079969866) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 1080990363466727526) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328720) (lf 1080980466318524500) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224209946) (lf 7453205263087864905748) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293453)) (node (node (lf 84122774184073) (lf 8855473066865280729112) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161584323) (lf 134702523547656) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942032) (lf 7453250302382673575962) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162443)) (node (node (lf 1318945) (lf 12214681654) (lf 1318945) (lf 1318945)) (node (lf 1495239061920104460) (lf 1103503965637296166) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 8191264189316566958122) (lf 1957999) (lf 1957999)) (lf 3506547)))) (node (node (node (node (lf 155655) (lf 94568201642008) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 131955623329876) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 134702925807678) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317645164718) (lf 999906881764573252) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9887797105876965343236) (lf 112158642372619) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292621) (lf 954875278302806092) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 7231817308207136849932) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 206716307161176)) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1117010363385987158) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 8781587009179482718228) (lf 1826911) (lf 1826911)) (lf 3162395)) (node (node (lf 14698143899) (lf 981896880496263244) (lf 14698143899) (lf 14698143899)) (node (lf 15369609413) (lf 1103473178103300116) (lf 15369609413) (lf 15369609413)) (node (lf 1603338648727339044) (lf 8781505950983259668512) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3227993))) (node (node (node (lf 1597603) (lf 1409031) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 136354072559706) (lf 15369281699) (lf 15369281699)) (node (lf 62127843434573) (lf 16442523736) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419117745) (lf 130854232637528) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1302673) (lf 1026938369496236043) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1035940072937799756) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 765688908372852748) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1720444884563640382)) (node (node (lf 84023517438318590189256710) (lf 7896161310237346398232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622809) (lf 1080983765792981082) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 792716004769005590) (lf 123710025195679) (lf 123710025195679)) (lf 3309863)) (node (node (lf 14832279693) (lf 1117010366875762774) (lf 14832279693) (lf 14832279693)) (node (lf 14027366537) (lf 1103503964831989786) (lf 14027366537) (lf 14027366537)) (node (lf 108203214782563847118798918) (lf 828755801064947750) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 14362402902) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 15436071014) (lf 12282355879) (lf 12282355879)) (node (lf 14027432081) (lf 675614717875765256) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 8781650085962545086532) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 123152416636939) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 8855446078252865290324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769429) (lf 8191264172823892541452) (lf 66526963769429) (lf 66526963769429)) (lf 3514795)) (node (node (lf 13745439023113) (lf 8265123213309972791320) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015575691422) (lf 9150666050922397696102) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457315920) (lf 82470351978518) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522881)) (node (node (lf 6375858207) (lf 126455380951142) (lf 6375858207) (lf 6375858207)) (node (lf 120410416439491) (lf 1103492970386636836) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 8781505954281794551846) (lf 61030076604459) (lf 61030076604459)) (lf 3457387))) (node (node (node (lf 9739988966106397196292) (lf 16644104312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882275492) (lf 8412679167994082541622) (lf 101166882275492) (lf 101166882275492)) (node (lf 14430150867) (lf 855758701897170952) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 999913473465630800) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 131948912394251) (lf 1543675923) (lf 1543675923)) (node (lf 1378131176212152338) (lf 1117009264277127252) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 122610245001371) (lf 8781370836397368541204) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 101715094462601) (lf 9150666008041444212760) (lf 101715094462601) (lf 101715094462601)) (node (lf 1017928978064244931) (lf 1103492968507588616) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1153045214564843680) (lf 738678306798600224) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457357)) (node (node (lf 10625756950164884619280) (lf 116561923440716) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121510062301387) (lf 134702523875376) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826572574823) (lf 101166881636400) (lf 69826572574823) (lf 69826572574823)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 819738704125280280) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 123159664394326) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 134703730999366) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 12348883014) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11610988677) (lf 1026937269984591883) (lf 11610988677) (lf 11610988677)) (node (lf 130304007577741) (lf 8265105227498765598796) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 8191048000041778364428) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153058410315284664)) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 8412724223781565628506) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034719) (lf 7010483406417541988374) (lf 53332690034719) (lf 53332690034719)) (lf 3293467)) (node (node (lf 10671579283) (lf 981901278542774356) (lf 10671579283) (lf 10671579283)) (node (lf 15369543813) (lf 134700107087892) (lf 15369543813) (lf 15369543813)) (node (lf 130307497435301) (lf 936836690403262496) (lf 130307497435301) (lf 130307497435301)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 119858310889479) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 15033253984) (lf 15369281669) (lf 15369281669)) (node (lf 62128917192721) (lf 7453115184498247565320) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107209818288) (lf 936853181466984510) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1433735) (lf 1080981565829988363) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8265105231896812109908) (lf 7449468967) (lf 7449468967)) (node (lf 135254830145746) (lf 7453277316283856453644) (lf 135254830145746) (lf 135254830145746)) (lf 17249018081)) (node (node (lf 100615985504407) (lf 954846691000483864) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819194011) (lf 1035951068054077536) (lf 12819194011) (lf 12819194011)) (node (lf 122610245099679) (lf 101165136805910) (lf 122610245099679) (lf 122610245099679)) (lf 3244331)) (node (node (lf 120956615032972) (lf 1035947772606201946) (lf 120956615032972) (lf 120956615032972)) (node (lf 1605768) (lf 1103489671583268896) (lf 1605768) (lf 1605768)) (node (lf 135255904018658) (lf 101166210400294) (lf 135255904018658) (lf 135255904018658)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 136355548954736) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079633) (lf 8191075019440519381000) (lf 16175079633) (lf 16175079633)) (node (lf 2023603) (lf 1071967769371164742) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 123153758814219) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660497424) (lf 1026937270387376212) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12691900407449987498068) (lf 5903633724897170210836) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3227913)) (node (node (lf 48929945346057) (lf 8486511163792654336024) (lf 48929945346057) (lf 48929945346057)) (node (lf 401441) (lf 1117024657439916144) (lf 401441) (lf 401441)) (node (lf 1585320401054597152) (lf 8781587010278994346006) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227973)) (node (node (lf 14966595743) (lf 136350985601144) (lf 14966595743) (lf 14966595743)) (node (lf 119860459299010) (lf 1103512761596231716) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630361895557480490) (lf 8781559997477323096102) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375473))) (node (node (node (lf 1188963496839159814) (lf 918834384642424843) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 101166882259080) (lf 8412697182392592056374) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698602707) (lf 74772696842248) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 130849266532440) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 136348502573176) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 8855419057754612645974) (lf 1466531) (lf 1466531)) (node (lf 990912328639266970) (lf 7674611227969055965204) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178773)) (node (node (lf 101715631349897) (lf 14228488276) (lf 101715631349897) (lf 101715631349897)) (node (lf 55531042086981) (lf 1103512759717183496) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 828759099197227040) (lf 7181475939) (lf 7181475939)) (lf 3244369)) (node (node (lf 10805780625) (lf 125358016593996) (lf 10805780625) (lf 10805780625)) (node (lf 130305886871693) (lf 1103503966308384816) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 96764003287088) (lf 69826572574767) (lf 69826572574767)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 1008889888475185176) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 131955757547606) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 16442523718) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662138928) (lf 999910180299456586) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 918828891648401540) (lf 1117009264881107028) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062946280693907596) (lf 9150548943038434689100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 720652913172807692) (lf 1761367) (lf 1761367)) (lf 2105581)) (node (node (lf 117108257235077) (lf 8486322012608304431128) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 9150593986731289870426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701855) (lf 738672809240461334) (lf 69825498701855) (lf 69825498701855)) (lf 3277089)) (node (node (lf 10805797005) (lf 1080980470345105492) (lf 10805797005) (lf 10805797005)) (node (lf 125908377182341) (lf 1103478675795738646) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 999887085186564128) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162463))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 126459138850916) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448525) (lf 7010429355525432049672) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 1071961172301365310) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1008926169741606923) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 8855401042256591503444) (lf 12819243183) (lf 12819243183)) (node (lf 135254830145686) (lf 101164465717260) (lf 135254830145686) (lf 135254830145686)) (lf 3187075)) (node (node (lf 118209782210711) (lf 8043744270026546003992) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752076954) (lf 1035953265735155812) (lf 12752076954) (lf 12752076954)) (node (lf 1008928926708908190) (lf 855766397270605846) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244337)) (node (node (lf 2214846487) (lf 119858311184474) (lf 2214846487) (lf 2214846487)) (node (lf 58829174317131) (lf 1103503965234642976) (lf 58829174317131) (lf 58829174317131)) (node (lf 135255904018598) (lf 999900283486847014) (lf 135255904018598) (lf 135255904018598)) (lf 3408231))) (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (node (lf 11208532105) (lf 7896161326730020814902) (lf 11208532105) (lf 11208532105)) (node (lf 8855446076609906966672) (lf 747672310840082440) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1108019663920054450) (lf 122052770775110) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940557) (lf 1080989262411497483) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 1035944469642133588) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 675621313871790100) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 48930482233353) (lf 8486529178191163850776) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 1103469878763061256) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 999881587628425238) (lf 123710025113761) (lf 123710025113761)) (lf 3227975)) (node (node (lf 12819095703) (lf 119858981978166) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921869) (lf 134701315047462) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 91266445148198) (lf 15906676941) (lf 15906676941)) (lf 3482023))) (node (node (node (lf 1187977) (lf 1080963973643681803) (lf 1187977) (lf 1187977)) (node (lf 1342130966160039946) (lf 8486529194683838267446) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14698569875) (lf 74773770731528) (lf 14698569875) (lf 14698569875)) (lf 16712130775)) (node (node (lf 12013707411) (lf 1008900884732313624) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 8855446079352376918102) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853197) (lf 855765298966937620) (lf 14832853197) (lf 14832853197)) (lf 3326229)) (node (node (lf 828746454143238280) (lf 15302230116) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11953940565910645915652) (lf 1103489670241091596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369789635) (lf 936849888300892192) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 1008894837821472912) (lf 136353133035596) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 130305886822541) (lf 16443179078) (lf 130305886822541) (lf 130305886822541)) (node (lf 110620845065368920025317422) (lf 936853188446388286) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 125358553464916) (lf 3422871587) (lf 3422871587)) (node (lf 8707854109071898083468) (lf 16443179112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436235950) (lf 909834889216999492) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 614411) (lf 112157300195339) (lf 614411) (lf 614411)) (node (lf 11745452195) (lf 7896161338824648720460) (lf 11745452195) (lf 11745452195)) (node (lf 1531272257522515988) (lf 6272586616372495335436) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2039929)) (node (node (lf 12013756563) (lf 116558433779736) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 1026938371241181270) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804045) (lf 936830092259754004) (lf 14832804045) (lf 14832804045)) (lf 3293463)) (node (node (lf 1270064574753816586) (lf 1409150) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 125907840311491) (lf 1103464382010146836) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 7674701306558673305632) (lf 1876069) (lf 1876069)) (lf 3424599))) (node (node (node (lf 1597575) (lf 1116976279532273688) (lf 1597575) (lf 1597575)) (node (lf 1315106069256880132) (lf 126458467762266) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040845519) (lf 1103512764146368586) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363505) (lf 1071971072872398928) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 647215) (lf 1008923973335646294) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 9150611993433217990732) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 7010528436916257636364) (lf 52232641372183) (lf 52232641372183)) (lf 140753864851676)) (node (node (lf 47832447000599) (lf 8486421091800106762264) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 1026940570264436826) (lf 12416639129) (lf 12416639129)) (node (lf 105785658228184424395685918) (lf 747680008495218710) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211559)) (node (node (lf 10805747853) (lf 1026938374328189014) (lf 10805747853) (lf 10805747853)) (node (lf 12027736550504384708614) (lf 1103503964563554326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731273252903) (lf 101166076330020) (lf 57731273252903) (lf 57731273252903)) (lf 3342687))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 10000343173) (lf 10000343173)) (node (lf 11745419427) (lf 15435907174) (lf 11745419427) (lf 11745419427)) (node (lf 132506252353743) (lf 7010438362724686807048) (lf 132506252353743) (lf 132506252353743)) (node (lf 1666396739890462770) (lf 104460584681534) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 1117012563415990362) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 9150566961834990714964) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 999876089399001100) (lf 66526963769431) (lf 66526963769431)) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 8855401009271242670104) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341871) (lf 1117018060370149476) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018337) (lf 8781505945485701529622) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)) (node (node (lf 6375596059) (lf 126455380787302) (lf 6375596059) (lf 6375596059)) (node (lf 113813212455107) (lf 1103486373316771876) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642341) (lf 855775194571587622) (lf 66528037642341) (lf 66528037642341)) (lf 3359083))) (node (node (node (lf 1237127) (lf 16107233392) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 954863185017077814) (lf 11879620745) (lf 11879620745)) (node (lf 6107619411) (lf 936849886690279432) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 1071967769371410506) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027071633) (lf 1117019160485757030) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 116556689129556) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 720657310145576980) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326221)) (node (node (lf 101715094462613) (lf 9150620972045170425880) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235326147) (lf 1103486371437723656) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714698912) (lf 882806692369694746) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195211)) (node (node (lf 6509830175) (lf 131953610063926) (lf 6509830175) (lf 6509830175)) (node (lf 1495237412451287052) (lf 134701315325990) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 909820590197129258) (lf 62129856929895) (lf 62129856929895)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 10200743943) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 136353669906516) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 1103503967247908926) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 114361557975110) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1207006482650996746) (lf 963886877550231636) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 95119232770189) (lf 8855392030659290234956) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 693631313126834188) (lf 117112149942421) (lf 117112149942421)) (lf 206716307046488)) (node (node (lf 1243006692703223812) (lf 125354526933016) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091751) (lf 9150666042126304673878) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 999880487445659668) (lf 53332690034775) (lf 53332690034775)) (lf 3195163)) (node (node (lf 1269907) (lf 1117004869317623884) (lf 1269907) (lf 1269907)) (node (lf 13758931077) (lf 1103478675661520916) (lf 13758931077) (lf 13758931077)) (node (lf 1603336999258325028) (lf 87966836375584) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277145))) (node (node (node (lf 873787397950718084) (lf 1409159) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 14630764634) (lf 125905692565667) (lf 125905692565667)) (node (lf 62128917192783) (lf 134706147213400) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837136) (lf 122058139566174) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1433745) (lf 1035945571099918422) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 9150666036628746534988) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038389123694614) (lf 8191120057635816423436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1720444884563509310)) (node (node (lf 84023517546408279781031942) (lf 8265096191712208519192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136351858475160) (lf 1117012562812010586) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025162959) (lf 855785094336987158) (lf 123710025162959) (lf 123710025162959)) (lf 3326247)) (node (node (lf 87971266199692) (lf 117659287928918) (lf 87971266199692) (lf 87971266199692)) (node (lf 1704132) (lf 1103472079396962336) (lf 1704132) (lf 1704132)) (node (lf 108203214782563847118798886) (lf 828759099599880230) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 14362001419) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 16107044970) (lf 15503581351) (lf 15503581351)) (node (lf 132506252353741) (lf 828750301493461000) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007219) (lf 936859778536783942) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 1080987063388209163) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 9150593983432754987092) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 909804097522712588) (lf 53332287332377) (lf 53332287332377)) (lf 3383707)) (node (node (lf 48929945346069) (lf 8412697165899917639704) (lf 48929945346069) (lf 48929945346069)) (node (lf 516145) (lf 1117019159881777254) (lf 516145) (lf 516145)) (node (lf 1585320401457315872) (lf 1071939182068809750) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3547567)) (node (node (lf 10805829787) (lf 136350985551978) (lf 10805829787) (lf 10805829787)) (node (lf 981897982156300482) (lf 134701180977188) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630363545429098570) (lf 909818389160575014) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506539))) (node (node (node (lf 9739988966106397196292) (lf 16643981323) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 8486466144289054965814) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698586323) (lf 8191210127429340741640) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 8781650092559614853200) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 8456585227) (lf 1812111379) (lf 1812111379)) (node (lf 1499315) (lf 8265123247394833252438) (lf 1499315) (lf 1499315)) (node (lf 999920078253867210) (lf 7674584206371291693076) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260687)) (node (node (lf 88520954912905) (lf 1080947481909264408) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 134699301928968) (lf 1613893) (lf 1613893)) (node (lf 1153045214430625952) (lf 828753601639006240) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3490125)) (node (node (lf 10805829785) (lf 117661435084876) (lf 10805829785) (lf 10805829785)) (node (lf 114912724082829) (lf 134701986136112) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856897103) (lf 855780692129726512) (lf 62129856897103) (lf 62129856897103)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 954846692946640920) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 125358687682646) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 134704133701702) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 130854232637510) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13758472325) (lf 116555346771979) (lf 13758472325) (lf 13758472325)) (node (lf 130303739076749) (lf 8412679180088710447180) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098995421161226388) (lf 8781343810401557757964) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905708437688)) (node (node (lf 14295408787) (lf 136349643374616) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 8486511200076538052698) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001999) (lf 720658409657204758) (lf 53332690001999) (lf 53332690001999)) (lf 3178785)) (node (node (lf 14698143899) (lf 1008922876307046484) (lf 14698143899) (lf 14698143899)) (node (lf 125908377247941) (lf 134700107366420) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260036) (lf 999887084515426336) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440987))) (node (node (node (lf 2483101701) (lf 119858310889483) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 131956428636256) (lf 125905692565637) (lf 125905692565637)) (node (lf 12396644407632502292496) (lf 5534689829625983565832) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153054011731607728) (lf 104459510792254) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1695879) (lf 1117010364392734806) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 8412679184486756958292) (lf 7449600047) (lf 7449600047)) (node (lf 122060220809366) (lf 882806691430170636) (lf 122060220809366) (lf 122060220809366)) (lf 17248952545)) (node (node (lf 118208171548823) (lf 8855392002071987912728) (lf 118208171548823) (lf 118208171548823)) (node (lf 12013887643) (lf 9150666047623862812768) (lf 12013887643) (lf 12013887643)) (node (lf 1008928926708973774) (lf 999900282413105174) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309867)) (node (node (lf 120957017686156) (lf 119858311020634) (lf 120957017686156) (lf 120957017686156)) (node (lf 1704072) (lf 134700912394272) (lf 1704072) (lf 1704072)) (node (lf 1108016365720846502) (lf 909828290939273254) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424613))) (node (node (node (lf 13221798021) (lf 15033171979) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 16107159664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206673) (lf 720650714149552136) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 114355115524166) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 1035953267681312868) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 8855464092651374805076) (lf 11879702701) (lf 11879702701)) (node (lf 12691792317210438565912) (lf 828744804740546580) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3260681)) (node (node (lf 18143619751945) (lf 8855446045267516456984) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926021586976) (lf 1103458883646619656) (lf 175926021586976) (lf 175926021586976)) (node (lf 123710025212113) (lf 999881586957287446) (lf 123710025212113) (lf 123710025212113)) (lf 3342661)) (node (node (lf 10671579287) (lf 112162400469046) (lf 10671579287) (lf 10671579287)) (node (lf 119860593516738) (lf 1103478676869480486) (lf 119860593516738) (lf 119860593516738)) (node (lf 16175177957) (lf 936839987864404006) (lf 16175177957) (lf 16175177957)) (lf 3408241))) (node (node (node (lf 10268778629) (lf 963870384875814966) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 8486484158687564480566) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 999873890375745544) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 1071978764487688286) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 11543969816) (lf 3422773267) (lf 3422773267)) (node (lf 1466515) (lf 9150566962934502342742) (lf 1466515) (lf 1466515)) (node (lf 999919527894007962) (lf 7674638249566820237332) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195157)) (node (node (lf 6789122479188201341064) (lf 14362706006) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55531042021381) (lf 1103472078054785036) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778806307) (lf 792721501253402656) (lf 6778806307) (lf 6778806307)) (lf 3342673)) (node (node (lf 15100813465) (lf 126457528238156) (lf 15100813465) (lf 15100813465)) (node (lf 130306155323589) (lf 134701986414640) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324327) (lf 1071953475720118320) (lf 69826438324327) (lf 69826438324327)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 1026904286984699928) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 136353804124246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966989007) (lf 134706147213382) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792661942320) (lf 1071967774337515594) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 139275) (lf 116556688949255) (lf 139275) (lf 139275)) (node (lf 1062944631225090188) (lf 1008918473831350348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 828753600296828940) (lf 52232775721031) (lf 52232775721031)) (lf 2105565)) (node (node (lf 14295408773) (lf 7822338305145354944536) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 8486529214475047567450) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 828753600967917590) (lf 69825364451415) (lf 69825364451415)) (lf 3326241)) (node (node (lf 14832378011) (lf 1117009267364134996) (lf 14832378011) (lf 14832378011)) (node (lf 8412670172895966150788) (lf 134702523662358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820014244) (lf 8781650066171335786528) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211615))) (node (node (node (lf 4630618117) (lf 13690830855) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 15301689444) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123709085573325) (lf 666607517547266056) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 936853182003937342) (lf 974899) (lf 974899))) (node (node (lf 927837191354318982) (lf 1026940568519524363) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040468655) (lf 9150548947436481200212) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 999900281742016524) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 8265105198911463276568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11946770586) (lf 8855473108646722584676) (lf 11946770586) (lf 11946770586)) (node (lf 1008928926440472734) (lf 7674701301061115166742) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277107)) (node (node (lf 4228128799) (lf 1035951071141085280) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 134700912672800) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720846502) (lf 101166210678822) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424615))) (node (node (node (lf 188423) (lf 15435874315) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 8043735279319965663286) (lf 12416589991) (lf 12416589991)) (node (lf 1728595) (lf 8191102041038283653128) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 1071978764487606342) (lf 2040053) (lf 2040053))) (node (node (lf 10805715081) (lf 1117018060974129252) (lf 10805715081) (lf 10805715081)) (node (lf 16174686381) (lf 8855473099850629562452) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 8191029990041315360788) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 10330573015638421454868) (lf 8855464059666025971736) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033746499) (lf 1103472077786349576) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490593) (lf 8781650060673777647638) (lf 141302345490593) (lf 141302345490593)) (lf 3260743)) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 1103492970520854566) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 999890383721447462) (lf 15906676909) (lf 15906676909)) (lf 3359091))) (node (node (node (lf 1253513) (lf 100064618856502) (lf 1253513) (lf 1253513)) (node (lf 10994736874783047434250) (lf 1026920779055136822) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043744303020015894674) (lf 1071931485487562760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130743)) (node (node (lf 14161191059) (lf 1116987275789402136) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 9150593984532266614870) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810651) (lf 8781505944386189901844) (lf 1810651) (lf 1810651)) (lf 3162391)) (node (node (lf 828750302635278472) (lf 15436447846) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13758931139) (lf 134699570216972) (lf 13758931139) (lf 13758931139)) (node (lf 15369789603) (lf 101165807894560) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 1335331) (lf 13691240524) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132676) (lf 134703731900490) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332299202606) (lf 104465953390654) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 126458065109076) (lf 6644097059) (lf 6644097059)) (node (lf 1695823) (lf 134706147819630) (lf 1695823) (lf 1695823)) (node (lf 1080995317645164718) (lf 936856486981271620) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155085) (lf 1080976069815566412) (lf 1155085) (lf 1155085)) (node (lf 95669055742114) (lf 8265096220299510841420) (lf 95669055742114) (lf 95669055742114)) (node (lf 12544182333624451366932) (lf 828747003226963980) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1693419988264484952)) (node (node (lf 14161240211) (lf 117657945423896) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 9150621006130030886998) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810645) (lf 8191291198819703324692) (lf 1810645) (lf 1810645)) (lf 3326231)) (node (node (lf 10404368998033136959498) (lf 954863188104085558) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182403) (lf 1103469879568367636) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 855771896036704288) (lf 57731139018789) (lf 57731139018789)) (lf 3490135))) (node (node (node (lf 1335443) (lf 83571944439832) (lf 1335443) (lf 1335443)) (node (lf 160535408844804) (lf 14630600794) (lf 160535408844804) (lf 160535408844804)) (node (lf 1071978771065200842) (lf 134704133898320) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507191877809) (lf 122058139484248) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044590002182) (lf 1008923970718318603) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 8855473095452583051340) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 7453250294686092181516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 69826438225983)) (node (node (lf 47832446984211) (lf 9150503878454858579992) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622839) (lf 1035947769519194202) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195735) (lf 7674638250666331865110) (lf 123710025195735) (lf 123710025195735)) (lf 3227943)) (node (node (lf 14832378005) (lf 117659287765078) (lf 14832378005) (lf 14832378005)) (node (lf 12027736550504854511622) (lf 134700241584150) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 65428391780423) (lf 8781505953182282924068) (lf 65428391780423) (lf 65428391780423)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 14227767307) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 131956831289446) (lf 12282290339) (lf 12282290339)) (node (lf 15101206733) (lf 675614716802023432) (lf 15101206733) (lf 15101206733)) (node (lf 2023669) (lf 1071961172301512766) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 119855828156506) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 8412724220483030745172) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 7674755338759085572108) (lf 53332287348761) (lf 53332287348761)) (lf 3449251)) (node (node (lf 1253401) (lf 9150548914451132366872) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 1117019159479009382) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 82469278236694) (lf 53332689952801) (lf 53332689952801)) (lf 3440961)) (node (node (lf 4228112407) (lf 1080990365949755494) (lf 4228112407) (lf 4228112407)) (node (lf 120410416455883) (lf 1103489671851704356) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098150) (lf 8191210143922015158310) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3391851))) (node (node (node (lf 1368199) (lf 16107044875) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 8043744286519220420662) (lf 12416491657) (lf 12416491657)) (node (lf 5839151123) (lf 101164197281800) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 114356189331536) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 126452897923174) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 9150666041026793046100) (lf 3691405347) (lf 3691405347)) (node (lf 12765570287405265141786) (lf 8191075026037589147668) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162383)) (node (node (lf 88520954929289) (lf 1035911485635477528) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161633475) (lf 1103489669972656136) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564941984) (lf 936849887898239002) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375437)) (node (node (lf 6509830169) (lf 136351656640566) (lf 6509830169) (lf 6509830169)) (node (lf 1495239061920055308) (lf 1103512761730449446) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574827) (lf 93465468403754) (lf 69826572574827) (lf 69826572574827)) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 10201653272) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 14228111444) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 134702925938750) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 12348751942) (lf 1974385) (lf 1974385))) (node (node (lf 11611021453) (lf 981901273039798283) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125901) (lf 9150539935839179931724) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 7453178237092054122508) (lf 121510330671253) (lf 121510330671253)) (lf 141303956299961)) (node (node (lf 10182981044251920580612) (lf 126454038577176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 1080981566769725526) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034767) (lf 81370840498196) (lf 53332690034767) (lf 53332690034767)) (lf 3244315)) (node (node (lf 14698111123) (lf 112161729790028) (lf 14698111123) (lf 14698111123)) (node (lf 15369674949) (lf 134702523645972) (lf 15369674949) (lf 15369674949)) (node (lf 1603338648727093284) (lf 87967910117408) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342681))) (node (node (node (lf 1089541) (lf 1409035) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 125359358771296) (lf 11611185285) (lf 11611185285)) (node (lf 62128917192781) (lf 134705073422430) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837104) (lf 1071978769453793374) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695889) (lf 117654858416139) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1080976069211586636) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631447) (lf 8781415867995595816972) (lf 122609976631447) (lf 122609976631447)) (lf 1720444884026638398)) (node (node (lf 100615582834835) (lf 8412670144302153367576) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819259563) (lf 9150612004428334268512) (lf 12819259563) (lf 12819259563)) (node (lf 123710025162911) (lf 909828289865531414) (lf 123710025162911) (lf 123710025162911)) (lf 3162411)) (node (node (lf 120957017735316) (lf 1008926174841929818) (lf 120957017735316) (lf 120957017735316)) (node (lf 13960249480) (lf 1103478676466827296) (lf 13960249480) (lf 13960249480)) (node (lf 131407143526567) (lf 855785095410728998) (lf 131407143526567) (lf 131407143526567)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 14630838362) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 16643981418) (lf 15503646887) (lf 15503646887)) (node (lf 123709085556881) (lf 7010483398720960593928) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 999910174259494982) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1117015861950873696) (lf 3288604689) (lf 3288604689)) (node (lf 7583703087) (lf 1008922873220038740) (lf 7583703087) (lf 7583703087)) (node (lf 66526426865689) (lf 8781559983183671934988) (lf 66526426865689) (lf 66526426865689)) (lf 3178761)) (node (node (lf 18143619768329) (lf 981868290106933272) (lf 18143619768329) (lf 18143619768329)) (node (lf 516129) (lf 1117024657037197418) (lf 516129) (lf 516129)) (node (lf 1585320401457250336) (lf 8191291199919214952470) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178821)) (node (node (lf 10805829783) (lf 11543756906) (lf 10805829783) (lf 10805829783)) (node (lf 113263389532354) (lf 1103503965503078436) (lf 113263389532354) (lf 113263389532354)) (node (lf 1630363545429098538) (lf 999890383050162214) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3285391))) (node (node (node (lf 1188959098322862084) (lf 1106046) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166211170440) (lf 9150548930943806783542) (lf 101166211170440) (lf 101166211170440)) (node (lf 14295916739) (lf 855758702970912776) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 122052770775128) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422724115) (lf 1117024658043895920) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 8412697199984778100822) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867162) (lf 828753600833699860) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293455)) (node (node (lf 101715631349909) (lf 12215222326) (lf 101715631349909) (lf 101715631349909)) (node (lf 55530505150531) (lf 1103503963624030216) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 747685504979615776) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 15100813471) (lf 119860458373196) (lf 15100813471) (lf 15100813471)) (node (lf 130305886871749) (lf 1103492971191943216) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897071) (lf 8781505959779352690736) (lf 62129856897071) (lf 62129856897071)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963853892201398296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 126458199326806) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 16442392646) (lf 7449731143) (lf 7449731143)) (node (lf 62129454063665) (lf 936859785516154954) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552835717) (lf 1080980467862077524) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 963882477557563468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002017000365523092) (lf 6272613637970259607564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140754200461496)) (node (node (lf 10268876933) (lf 10201579544) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322647) (lf 1008926170412744794) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 8191075027137100775446) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 14698111123) (lf 1035944474071318612) (lf 14698111123) (lf 14698111123)) (node (lf 117111747289221) (lf 1103512760522489876) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820260004) (lf 87967910264864) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 11543592971) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 136354475212896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396716465226540220432) (lf 5903624711100845686792) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1153054011597390000) (lf 999903577189695550) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1433759) (lf 117656804900950) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 8486466160781729382484) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 909828289194442764) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303889133792)) (node (node (lf 118209782161559) (lf 9150539907251877609496) (lf 118209782161559) (lf 118209782161559)) (node (lf 12752142506) (lf 1080987064327864416) (lf 12752142506) (lf 12752142506)) (node (lf 8265145767599913156766) (lf 101165136936982) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178801)) (node (node (lf 1302559) (lf 1080983768879988826) (lf 1302559) (lf 1302559)) (node (lf 13960249480) (lf 1103492970118201376) (lf 13960249480) (lf 13960249480)) (node (lf 130857387704486) (lf 936849888703545382) (lf 130857387704486) (lf 130857387704486)) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 15301927012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 16644030584) (lf 11879637157) (lf 11879637157)) (node (lf 16174948497) (lf 738665112659066888) (lf 16174948497) (lf 16174948497)) (node (lf 1859763) (lf 122052099637318) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 125351439925259) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 9150611997831264501844) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900403601495457816) (lf 7010438369321756573716) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3293449)) (node (node (lf 48930482233365) (lf 9150593950447406153752) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 1103463281693196296) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 82470352125974) (lf 123710025212065) (lf 123710025212065)) (lf 3162439)) (node (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 134702523793446) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 8781587019075087368230) (lf 16175177933) (lf 16175177933)) (lf 3441009))) (node (node (node (lf 1122437) (lf 1008906378532012043) (lf 1122437) (lf 1122437)) (node (lf 1342097980609806346) (lf 8412724203990356328502) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14430134419) (lf 74773770584072) (lf 14430134419) (lf 14430134419)) (lf 7986667575)) (node (node (lf 10134659219) (lf 954857689203769368) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8412724221582542372950) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 936849887495585812) (lf 15101305051) (lf 15101305051)) (lf 3227925)) (node (node (lf 720660063086346376) (lf 14631141466) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953868503918561476612) (lf 1103478675124649996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181492323) (lf 8191147090228696973344) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 15100813457) (lf 13691076684) (lf 15100813457) (lf 15100813457)) (node (lf 114912724033677) (lf 1103512762401538096) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833839) (lf 104465953243198) (lf 61030076833839) (lf 61030076833839)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 1035911486239457304) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 14362329174) (lf 1351717) (lf 1351717)) (node (lf 16040730831) (lf 134703731114058) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792259289136) (lf 114361558040656) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 647185) (lf 116557293273172) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 8855446073854818779212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 7453232280287582666764) (lf 52232775720983) (lf 52232775720983)) (lf 2007277)) (node (node (lf 954846693886673028) (lf 7896125281440327368728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076626847213796245654) (lf 1026940568922259546) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424664186958) (lf 747680006213517334) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3195173)) (node (node (lf 10403094669) (lf 116559776301140) (lf 10403094669) (lf 10403094669)) (node (lf 56630687883331) (lf 1103489670912180246) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 1071944679627227168) (lf 1892455) (lf 1892455)) (lf 3244383))) (node (node (node (lf 4630683653) (lf 13691314252) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 131956697071716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132505178595533) (lf 5903633718300100444168) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 8191291221909447508030) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 119853881704459) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 963886876946251860) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 7453340366678639755276) (lf 53332287348821) (lf 53332287348821)) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 8412679151501408124952) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 1035953267077333092) (lf 1564735) (lf 1564735)) (node (lf 1004422578034032798) (lf 855766398478565398) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309875)) (node (node (lf 6375612447) (lf 1117015864433901664) (lf 6375612447) (lf 6375612447)) (node (lf 58829979639883) (lf 1103473179177041956) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 1071957877524906022) (lf 62129454243941) (lf 62129454243941)) (lf 3457383))) (node (node (node (lf 319495) (lf 868359) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 8412670160794827784246) (lf 11879637129) (lf 11879637129)) (node (lf 5839167571) (lf 7010555456314998652936) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 8191291228506517274698) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 125353386295396) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 9150621005030519259220) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275530) (lf 828750302298767380) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244301)) (node (node (lf 10330573011789929414664) (lf 9150611964845915668504) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5570617411) (lf 1103473177297993736) (lf 5570617411) (lf 5570617411)) (node (lf 123709890896033) (lf 1071939182069088278) (lf 123709890896033) (lf 123709890896033)) (lf 3293511)) (node (node (lf 14966841503) (lf 125356540198966) (lf 14966841503) (lf 14966841503)) (node (lf 44535388872717) (lf 1103496269055787046) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 8781650069469870669862) (lf 15906480301) (lf 15906480301)) (lf 3391859))) (node (node (node (lf 106507) (lf 981896874993221643) (lf 106507) (lf 106507)) (node (lf 96218878664867) (lf 1035927978309894198) (lf 96218878664867) (lf 96218878664867)) (node (lf 1744981) (lf 5682272791614206427148) (lf 1744981) (lf 1744981)) (lf 16577781975)) (node (node (lf 10403111059) (lf 94568201568280) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579116744491030) (lf 1008923972731666518) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305045) (lf 936830091722801172) (lf 15101305045) (lf 15101305045)) (lf 3211543)) (node (node (lf 828750302635262088) (lf 1409130) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14295802051) (lf 1103492968776024076) (lf 14295802051) (lf 14295802051)) (node (lf 15504007363) (lf 999900283084193824) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 2617548835) (lf 117661971955796) (lf 2617548835) (lf 2617548835)) (node (lf 8117504253868195217548) (lf 134704134553680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192058063) (lf 999903583229689918) (lf 132507192058063) (lf 132507192058063)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p35034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5160328144828301940a0413f80ca04fa2cac65f0b29167632f859c8b33197c2cc459b8cbe166a24cc6610931125633084948923198424844978cc2125a34ac65d0d291a4e32e86929fa319e47864e7980ce39e27e7c2c91ea13f3603281cf02d204f2394c1cf00ca05843944fa181023e827e5c6b70d493f261fc85589f8f01940e7816702793f162ef82988d2319ec3484f678386017c17e8f669a03156c6804073819601ca7e1c1d30a7d3f0629d853d08e613ca7dfcdb505fa34ba7dec51713413eee22483fc9f731b6c385c7f50e153ea603f80c51f513ede075814902513ed6014839c9f6703e40164fb180ce073c189813c9f5f073c05e4fad80560e727d5c12f02113ea601d80889f4f04d425c4fa585861832376c617087108fe02f823e814f1bb40534fa38ede10d27d0c0ed03053e7e0738f9d883a02f27cdc2d901793e6606f80bc9f2f043437cc7cf0df13e5630a843685b70b6c05e4f938eae1b3a7c8c70d0eb13e3e192831a9e470aac7914f3f82b607aa3b2c7f70ec91d6e15b80bc85bf0b7c05e46eb814e3cfc09546e7814e1b9c37587f50fca1b3c3ad806d00120e827bcc0a70dce1bac3fa87e50d9e1d6c7bc83a09f1b019c15c80bc9f173a8c0d8470585fa1c127c4c44b01793e1e04c84049f0b029c37387f50ede10da7c1c05b001201b2378c6f1014d3dee02d8f7a9f03016c0a7812a9d4b151c7524f7f9e9a1dca369c6d30fca1cec1694f7d8dce029a7bdc0a70dce1fd4367806e9e4b3c9411f4f79801201ba3efc7f90fbe1912035c05b00d53dde0a78f7581923dce02d80729e87111c2b6406b806a01aa798c05b006e01b2395c54708711c1602d87050f461cac11e8011000e3cc2382c05b0dae1c147a14f718e021c3a39ac7a30e693dbe15e860c8ea71f943a94f6d841a0a6a3b0c7450ec11ba637480a69d4b029c21c8ea50dcd3dae15e862c9ed33d3436f4f6781e204a258ec4650a1a1382551cb1d077a2a8a13bc08304ed3d9638087189ec71dd43a286e48dc71cd43d186e29ec31fac3a34f5f88c2133c78b4f5d9daa15327adc6650d113d663ff87938ff21e4a3f5c7ed0fd51bbe37780a68f0f1e1c3d788048ef31fe43bc4f578cde145c3564f558b823a527a9c3f701351fee3fe87fb1e211bd637a87f70da13d4620f80bc9e6b109429d473180ca076c187813c84f309e40538f350e611cbe3fa872e9e9f00c404547278fca1c9a7a6c7e50da51b763fb86dc8e6f1cdc1694f3b9d0a1ec24e3c7f70e611c8e027809a8d87272c2f389c68d771c8c39586bb0d861b3c3af8f3a9e971bac0534f3b9e7601ba7a4c7e50eb53d1e210853e9e8b0d7425283a89e7b03c479e4f4380d6001409447398dba1fdc39c4f41883602f279ecf3d014d1c063f287009e7f1c043f286ea9e7b1bb476181289e7700241d14f398bea25f237ec7f50df91f6605387d90d9d1c463e787109e5b3cb43914f378fea1c8a386c7f70e191d5e3fa87569e6b1fdc3744f338e2a07aa394c0f702791c0e38187cf0e513cc6094806b1e5f1bf4796c7f50d9d3cae3fb86f49e530fb41e84f278ffe1f1e3fc87c69e4b1cac05386c30ddd3c8e101823c8e6f029c39b87d98fea1b9a364c6c90fb13c8633286ab1e3f3a1c3434e8b8cca3a2a78ec661071214142484f1b8cc21a4a78cc215042e196a78bc4850d971dfc34586cb0fe11b3636687fa9e2b04dc18f4f1381221012788c6650d591b3636687e70d153c3e05d853c9e1b197435886909e1719943454f098cba0ca434a4f079d7a00b2782c54d08be1eac781c77b09093c0633886ac8e831ff43a04eff8a963bf63bc87f90f513bee0f98ef69df3078c77bc119035d3bd623284e09de7198423585070232124a778c07d07690c0e09283028fc31f84322477b8fda1dea777c7770f231ff43c84eed8f221ff43f34eeb8cba1a42363c6c70e860c0a774c7770f071ff43c14ee786720cec17982868b07009c01485829dcb142404881f703613b8e33b84c71dc304942544edf857e0a1a76ec64f0c921acc3484edb8d52186476cc7fb0ffa1f4a76bc54b1dab1fac3f687aa9da7197c2ca86a309213b46338834306013b3e22f8482841f083c106833c9d9b0ce419e820d1d970b041434ea78816185c75346978d661a5a000c00700020a9411f82d30e461fd439b4ec9815602bc29d4ec780120014000840b09420e840958ec58eba3b0e3e787029d83074c29d4ebf816a00b275ec20f0422196a75dc42107a93ae633d85349d6f18b431b82bd1d6b109405e4d0d8c9e195425b4d01883a3ad266ecd0d19ba12846804eb583a614da753c00900020e8475384369d6719e434a4eb18a22153a3cdc7f50f353abe28084049d5b197434b4eab81c60b8a754c4351d4f1d5c752c7f50edd3a7e15e860a897712ec32884b48ab315842af86a48aab15642aa86a48a730d8474f45358a7202e429a4ea383a6156c750c41d0a753a7e1f48e9d88360f3274dc66b09a21a2a74cc5090d493a5e1de85d09d2b1a242c58e938fd21ece3fc87b29d2314043524e8f877a1392083c0fd020e06ba746c44108aa02f2745c6891d131aac743c7e71d0b1ff43fd4e838cd213243454e818ca2192c35983290d2539fe73f8acb09822bea73fc4c509962aea73ec66b0d1539ee2378471005939e610982bf04a939de286846509bd) (ReplayFast.packedGroup 6 0x1b288fc6bd0da144760e880bca23700cc03646eb80ba1baa88cc67b222f1acc77551158afe444e340865aa223105c2d083a28e731ce4169510f83aa03fc0a2510d8b9e442e19f910984ea0cda883c799100a1e5c3e185e70b9a18e435442938526441606c809aa207142404c81b4a20343e428b90ff8eee43f674286a89e0b12fc78250fb8ae2162a87cc45f097e1212878c45f21e143de25f90f58a2e3d5c879c54d0f5a2012878c4bf1eae12143bd8800a1df0d0c78050ed8332159a875c4ff0d4943a62838492a1cf13fc2484f5f8cca3d7a872c47309dd438e2f386aaa1c30e2c2ca50df8712126286ec6b30cba1a9286dc4910caa165286cc46d1e39435e160834aa1ab14a41e750d388da1242868c4250c15433e06d845aa19b1624865c7af0f91432604c829ea18f1ac435250c58baa18da861c0db01354306775864f0b2d42fe3cb876b07c942f6288854ca17713e42368492a1730db41f250b78ef21ecc2c4863f090542d61b983e4a167147427350b188be1de424150af88da125a836c09920d942b627d8099215706440d950a98d0612f2853c683063942368469090a14b0e3c2358494a1470e3c24c50a181c6158c0e98eb6a13f1ad4352509d8d6a114c2b6509b8ef6120a84cc7c30ba5425e2358492a12b0e542cd50938d0604dc18e4f1789823c5a848c5e70ba1423e27e9088a11b1e943b3508b8d0604dc25b5089832213ba843c553210b3b543455083871e3b4a840c507092141fe28884e2a0fb01f41db4f039e061e5283dc73f0ee11eae3d487ab0ef21fac242863b0d1541e60f38552a0ef0db42c45075823a125a839c57d0af600b2838c4290a9541be26584850906042c1b6906d836a1014835c1e320d310a42a95067810a020c2e842df85ae0b7a832c1f703de02f2831c119092541863b58796a0bf0834143505d810a01fc82b505b810a020c82650598fd61f2282bc42f07c5415658e90538f2a41463f5868aa09f107422cc459017941362b985d2a0971184272504981ae02f2823c4fb09e541161e883d506c23aba821c6dd0eb141061ae903f874640f67c9806e9f3b074c0728f9ca077032c03750398a0606d281bc037074640d67c9806c9987333c2d48cc2a067107c30350318bbe100a2b5c0af015a18222b2c56b0d3a15927fcc0891ff207aa817c1d502ca04f2816c1c705fa04a2815c47309ee149c2765029818e00f47fa5027839e07ea72fc1d103f5393e31382e29c9b393c20684151c99393e72f840b1c9d3efe28386a49e470aec171470385fa03ac7918703025137e67df8df8a04b11ac2484fd585263f52811c7bd0f2a137a796c1ff00d63cb411e5021881a1d8a80fc06503b602f280ec55b03f5406e01883df203301b480bcf690115405636c87750871404e0ee813c9f5f01947d75011818200c4036900f8da21b7404446298c5618a4352500d818200c4036500b8bae1a92804c34b05da0cf2803c5d90539401615d81df1f3d400e0ef8eb4a00311ac78e4fff8a9210d27fec35907413fee07b81449f9f076c0328fce9ff31b7438b4ff7884a3f6275ac2c91d693fd61ef808a9fe715240f542438e06090a7f8c12b1fdf3b0c3604fed815a02ac1a54feb852a1a927f4c5491ee63f9e36a871b03d53d962a2849f03d63d940954f3381a23cca112c58704493f96240810e9e6715243b18f329fc7077c3fc4fe18df21b02385c6cf0e16060a7efc4db030d3f7601a806e9fb719741964fd98592182a7ebc35907453f561fc809a9f6f076c7d8c0f702793e5622986369f0307ec28181b29efb00e40444f53889218da7a7c79109bd3d163678f729e4b036c7a9436586ca00b2753c36506c6196a3fec1c50ec51fe6164834a8fef1ac475647f58f5a152a3f6c13f06431a0c18d43198632194c19047e59e9a01ba039c05b00e51f8e02f8f248fc3034c7ca46bb80c21aea395c40d0e551f762098f448fb7034c75347d183763eda3e7c1bb1f011f2e03f8f4e80df016c037407180b601c2036c05b00d9060e0408182847b017c11e41878102061a1d2c06107490e8e03083a2811301fc04443c3810a0f0a1d0c06107410ea603083a8874f01841d3424380be090a120c05f048104b602e812c82570174095412980ba04a21e0c0850781022e03f808a811b01fc046427d810609f213dc08304f5061604081848d23197434847c582d23ec23dec7ed0fc11ed63f687bc8f0b1fb43c247438fda1d0a3d7c7ed0f691da63fc87688d7f1f9435f478b8fca1e2a390c7e50e411bde3f286f68ec71fd47be46b98fea1ae23a6c7f50ec51d2e3a6874a8e131d3438447ad8f5e1eb23ccc7af0f311dfe3d7877e8edb1ebc3b647c38fb61f2a3dfc7db0f7d1dae3ed876a8f6f1f6c3db473d8ffa1cf23d2c7fd0f891d163a287c28f471d143d2478f8e8a1e3a3bac7450ee91d563a287548d8b1e8c36247c18f461f423d0c7a30f810bae3e782ea8f1b1f3c3d047518f9e1e3238dc7cf0e351af63fb86bc8e7f1fdc3a8471f8fee1c7a322c7e30c891cf63ee864485d71cf417546c58e7e0baa00bc6c5002d1b0636080168d7f1afc00b46bd8d7a005a35cc6b9002d3c8e02f8f229df7141c77d4fa183723e827e9c6791dd53c6e33d8f1a8d2f197434b4eb38cba3aca2cbc65f0b2d0956033825489271984249413d80ca04f20a1c0650285)) (q (ReplayFast.packedGroup 6 0x3ad603180d51d6948a62a48438a44f11b427752258cb63a9c911c58100593c7e3328f1f0d5148861ad83d90781487e0fa90650a5a04fa76fc2131dbd487621084eb0a751cc607f8730a437140c90cc6b523b9475e00f83610fc9181610582548c07180c05d8604a36f1c7c392507b87be00f4063840b06b241ec7fe87591e921cfc3b98377099a10d283dc3df007a031c26184c706ee41ec21a4acd8986131c2648acc914b199c2b891b70d1122464528891098a2232452c4cb0982229240dc81b00ca12fc2658817104a475c25d51c18b52470290bc5090369485632586470979484e2308482a41b48343f8521188ba120a366c6cd0d51483e26d8536a41b1eb42a947498f5a1d22905c1c9094a04aa904c4fb080147c60dd80c923e1481e061808aa40b1a0c1915203a26e22d2900c507212d47fe01c810ea3fb043c8fdc6f70e1d47e61ee808aa3ef195424b51f580ce47ce33f85b8a3e3053c7f3cfe700d947be0ff823ca3db17ac2d551eb80ca34328f4c5eb0686450a8f3c65923cb194c25e51e38cd21a2a8f0c2030fc5477e3fd8f5aa3bb176435251db867e081e0c891c2840b081c102873ca3b31cf43f351d58eba3d247618f4b001a04aa8e7c5790b2d452e32a864f09711c1615887048b7722d444d867f18b916de2dd864f0b6d410e3148270a07f19943544f878bbe3e1a81bc1c12295396e3d6854c9ab702c4054814703f6356a6efc327239d005600a8007207d05d60f181749b9f17542ca4dc78ae216226adc06500c6396a6a7c6cf0eae0e826a4d04301151b5e36b84291a47018c1da4c7d86b240da639c06318fa16a463946d7a3ae1b5a68bc0b50162019429e91d50a7531e619f832298eb019c032806318b634840a78d6e98bb0194629c46b09711e8605a80b10cf614f236bc0670dae37640328d5518a631248ec80b3016202a462e81fb1b2a053c193881305fa0d2c72146d798a647640328c751a9e0cac6248065016202a40fd8d170192056c40d84bf102a01946a480671a461a1405a80a900c63dcc1d98d5b0dae0e242d287a108b6183c2e34c7598a61284624815323b2317419380b100ce373c059881305fa0d2c71b4c5d86564762624c06500c631e462484a118e9314e03284bb23b202cc05888a518ba371c629881706520d2c6ef887498a702c40548063028e079c0fd8c529b8f019425d88b7114a476405980b11b8e476c40b8329069621d41a18d40a3b702c40548065028e079c0fd8d169b8f019425d91d9114a02c4054832b03f6205c0f381531b29317603284bb116e02cc058806700c6376462e8d2302a6205c194834b10ea0d0c6e351d9a3ae019425d80671c4e384469a8dbb09421a5433c88ad0b4a38b28ebc0b50162019429e853b0cf6475623984b8a3a7319c0a88c429cb7337c72d8c3900ca018c72ec1491885396e0328cdf00c6313266fccdf029e055466a4cdf99be052c6884ddf80ca018c62482fd18d9377672d8ddd1b9e16846ef4e5ba3a6396c2d18e5ca3a716942d48e74a1fb43f43d351d18d5a1fd63fa8804a39f019c032867d05da0c7a8e6c4fd032206ba1a0c3410601472e03391c98af216e28e3c7830f4d3e0e36a875d1f060e8235dc6bb047d471632a86590439470e1768338a3830acc11f47e5a102047a39ac4350fca1dca388c3f10dc70d841e646e18dc2060c00280110dc51b8638987110e6a1b8413b8007011146fe26e81868dc70a8c371412d838203c409651bd86d2196a8ddc0a906c2014c016463582c204fa318c6310d3618d28dcc563226e3a3248dc7c30f2d246648d85c1123146de3f487b30b1146d63338686a36711ac8d8c6830cb546be33e91ad864e1a4a8d5c5730b1146a62818568a34f074489251a38a22468c31f863b234b173479386a8a34714448839192a3431994343519f8d4606c40d7804b013546762bc8594a3371db43dc51998d0612ca8cbc5e7232b15cc86685cca327144426f51918bca15dc2e6518f8bbe026414d518d87020e4c0164fb580363ed28c5cdab1b6a172c6df47d78f5e1f5a8c4c38f0765461e3c184a8a1370db484d518580fa05f28c1ce850d55191632291818efe120a8bfc3bd1ced45f62848400a2f701f41d947ab8f5615328bcc6a3053545de08581b2a2eb19fc25c46ef89fe425a2fec5fd0f821bba8b9c5730b1545c61de85cca2df0ef426f516d88c21212181c677060545ae22f84c3090945a61de85d2a2cf11b42795165900a1eb42a751638062410620890408d8f1b1c40051618efe1fc473e515f8a2213828aec0312031456e33d8692a2b31ef44004f2f9e623cbc09451578d32455610c821b0cb5454e34c82f322a3196c10d833ca29f14f4055845aa29b039c22d514b81e21baa8a4c08508261d8a8a3c04b228b0364145809aa28719b4355514181c644721f7c50107de1a9289fc0e3227b074c05e47fb8ff61f9a72cce731bb616a472c513b88c213822c7c5c50b1e44e67498688a26f019425d513588e64222899c5730b1944c673c826ca25f186c81ac6c90fdd35363bd87c89a9740d41d04d1f9eb2138231ecd4b1a9a168c68f4307881640f41d342ff85fe18f4183512d80620f6c045512b89ba0f02894c051023d1b8e04486e304ed449e0e080f103053f9601f8fe4a24b0b0405e5123819a01b237ac48100da1bd40875121a02a) (q (ReplayFast.packedGroup 6 0x41bc5028a01141e28342b985d30f9a1f0c3cc88032132280c22686b50c594266288907f1e2243bc0c0833f2386275a837c50920de113435a8562a0df1424863809907724c74230909920de19949618a2f0ae6174c3e487cd0f7a1e64172904b09be060428e81b303620ce4509810b03a23d7c1a592f5121541be2848a43147215cc2e987c90f9a1dec83750999482295c84c8a36a63b142486383b9144628ac5108a2d0ae6132c2e987c90fd6468473e85c113b64c6e5129319849e16da984c0990a12108c1ea802506c23e1c2288623017a1a940c4864d0362074419c506d944e2824984906ca62f07cc08f53139e064b6c96943858a12197c35280990d6a4c4c1c2930f262b02d41ea53139f0e106c2ca931186d20f52781ca271e062822986c50926194c3e284838507320f5401680af017206340d981b1022207ea986c7e90fe21de4837c7ad20dd4b0e230850925821e543c9877b0f5241ba95bc36d1f0d41b628483b9218e3c0c22686b525853c0e5278a510a1228cc95b84cb25823c0c1b6879302161ea4836530b831202f2984c4230c120f541b084491f0d4c1e33f84b2a60b1224981c77f0f714c0648d84e4a5ff0da41b08594a5fb086c1068596a59328049648a08a5f71994265905325814be69778a4aa5034a0440052f788ee00b297ac13709754bce2e191b4a5e3195432784b2a5df0e2c8ce52ed8686278a975c36d23394ba621186089e074b0423084cb1e054b269648a0ea5cf288c8d18a42a5cb28ac8d18a56a133426496052e38fd21a326a6cd4d09094b862658e7ca5bf0cfc96ec18106714b6e2bc92caa5b3060419f87bd05ca0ce296bc7c725ab1f5430c52d3946629345288a09144e291428892c11eb24b4633685eb0d514b2650591a314052b8e9648ae2a59f19ec25952cd86920c72144c271051209ba965c6790b654b262f58adaa58f179c2fa8adca58b179c2fa8a46a5870b7431952c188c2464a95fc02d257b0bd495dc4770cb53bbe2308eef20954ae67428f56a56f289c5198a4f14a2118426591931ddf3bbc24152b58a3a2be2959c477256304e485452af9d0a43ba863c65d218d15a635a8568a55b412c7768688a5571e4482550998ae642643cb4f1788be3c5a954c4cb091548de91b817ca54f026427d83c707920a040c88283215a44d40d884ef01fa18d4328865906720744953801900ce4a7c08f52a7805a4504028829ea54b02dc0fd52a38aa64a8676a868ca53f0d2c0b7831ea53b1794570529b8ff61a2a94cc5170a994a5e106859aa52b468434392938cd2287a948c4470ac54a3e742927ea51b179c7904f178cd23c5a945c44b071a1012944c8031ead4a1e84885e7250b1f0c40186aaa50708d42cd52818fd63d6a93fc5eb228549f60e680bca4f7169478f52798462167293bc6651d2949d63f48686a0b341648485273858618ba938c07d02ed49be262892aa4db291c2fa8a54a4d70b0c3045269899612fc50e5267a34239f44f452658996133448a4735819a1cd2370c2a70dc13fe60618ff89ecb06fc7b24fe9819a3fa2931c0cd245122962e088a4a3db19b48f64f83819a3e0a79fc0c91e7d44063379100a29f10748a74307819a0c1a381c1c70e051f8620787e0a4c3195c19c525f81c6409a8ffc0ed23fd497601d808aa347179c8d151bf838a46fa8d9c66123653fd60638ff4a2830aec8a050b388ca42ca7cac6b51f293d4e2eb8f52a037031c80d472b81a21caa3eec0610fb9493e27e924e90ab13e442a52218812488290ec1d92439481e01c92069f0f14247c34635839e18d292dc5bf21f544d627e9134a05f03fc8174fd581b63f523e8c05d0fa11f2e06087caa4b31acc8ad5247a48e495404d508987a20f3c1b39088a4af09a43185255803a007c929c28701760f3a928c5a90029493e0c884f0a49b1a8c925c191249313bc32c833ca48f02b4057828700560f3a922c425058602f26a5c42f0a9522be04288af1cee22fa42ac191244d2146176831a90830cac75644e789ce491442044e789ce491c42c808500fe0f8c3b387a52495139e923885909ce4924433808500fe4914420842f10aa21443b583e506da0dcc6a58846a48b177c41748519006491492488670c2a10a427386a30d36158c285852710e2213433786a889cf49244339245010a01fc041885109ce210492687970ed60f8c30a87c324a14936428924f10aa493442386a30d36020404284e509c61174232850b245e21342b384b5896a466439444e7a49e2154428924d108e1a8c34d8081010a176c78e844710b2218c22e856320b6142c3e6879909cd4936040808520961e5c3e1924d0102021482587970f861dac9248867248a01fc04183e30c2a494674b8862a49f21440408085249e1e5c83f8870a49f4924433876b0f864174926c8410bb62164925d05b10c549169228867249317644175245810a020c4319245212221c2922d24510c61f1c3ea861b0bce21c2922d24510b2491e2ee882ea48b1a6c2df85c510ba3f4c4365243892249063288eea9a9711b487346e78dce000c0078d4aa47f195c2dc523d8c3e40d4346523b8196005291cc659063d0e961ac83a4a46f050c7fd817e8d770b0c3034015802a1aea91ac42503be14ea919c2d5046d48c61b99132a45f13fc24946738ce619a43378b4ca45b1a04915c5790b65) (ReplayFast.packedGroup 6 0x4e1e33f865aa70b0bb41a38336a70721541c25381884618c29b4c5110f2a200483f92dfa5be3c421c2d369070a28229bfc5f524a63c9c8a1537d8cba0bb433e865aa52f4a5c143537b86960cda9bbcf27207d44e631885b704be0ed26ffd06d096515a689c91aa870b15a49bb9369140615a45008a0f0a220ee49bc8a071bfe25cc2ec83849bff15a49b48a01141e14441e883d3017602e420d842306d20d846ff86810b6537fe50789d706960d0c6ff925707614de69298f2726dd46068d587b9a3021ee29b5c45f15e93c4e1b384b28f831424789475f8f821d7a9b4c56926d6175c9b452978afa4a5a9a4c6a92692152a9b5d36b0ad24de49bd83eb218d4dee358862d0c6e3dac211860d07aa19e41b4869304ba16e29bcd33d07a14dae2b4936b26ef4dd49b1c41b26c54dd635a93738a06158a9b8c97712f24b0428892fb0f322924402936f8bea19b4354536d86e642da9a0c24f26814dae9b58569077226144bb897925f6260a9b5c569070a4da61e883d308360d841d64385870a4d9e16e918ea6cb1e449605363889a0f429aec27526b94d8633d865aa6bf191c32485b2a69b14049a6535d83024d6e172833c9b3b14446ce524d88a618c22b4c5690bb2175c926535984ea41323bfc77f0f714bf61a49124a573145c354524d8d464224926529f8d461a6c94f4f558ae2199c7aa528985c218da924c4cb146115a697e924926ae4bf427d92b9077215a497e84fb1412283c5028a03032244d492584ef13fe09d432c904d06721f0c19f92889ed73dac31b4f6f9ede18da2b4d24925fa15a49abc4fb26660f1c0c8924b09de195432c8ecd0672166c16083f107320a1c0d880910046469a9aac6571d994d4e1768681063d4d462399198a62f15e4970c681267115a697e84fb0ad24ae635a93428ad315a497e84fb24924ae486389cca57315a497e84fb07724ae40c891352496431c27782750cb2413419c87c3067e200c51b8a1d1eae295a95cd0c7148115a6924897f25fa0f1c92483b9262e4ae427d844d0ad21ad4416924b20ca0adc7a952b9930a25bc9708979226a0d0c3f392b912e94c5e98b82ed105a26140c8913524960ce44ba827505820cfc1a4904d017a1f0c77288031eae25e298bc2ed09f64ccc42b819124960ce41608349050e02f400e8091812206c498b81b2a69f1ac48d7534d889a158a9a5c70902b93e6e1708f9aa5c325bc9708978a33711243164f399e7226122c6c3e5233616329a4c4290bc618b29a3c3e5233646aa997c667265d4bf697e924b89fa492a8dec36723794a7e2298562a4ab13042658af6a4a715dc2fa85cca113494c92a92471dbe42240c89135036202ec05c83cb1d7e13bc0d98ee70432194408f8635253d4d1632586a4a5fb492492992fd24aa491c27e9089032206c41e5841b03660e7408f816d075d4d0e0c886a50c9613ba9a0c68110a14cfe0fa811ea67b1ac420d931f884618b2929c0270052494a97ed25525fe0f3c97e8ebea4934c7c924533b85ba0a6299cc24f0b714cde16e931ca66b162474991a08eff1dfc24546338836108c319533388f6065c277533188360f3a997c5c10d114cb616e8636a6572cbc25f8b02a6530dcc76753278cfe16ca992c2ed22294bb69768a50a647196419c5321875a01241da524989fa064427792490c9611ec1b382830d4a0f3c35a80af01723afc04981b30362045c0fd531f89f60e14925531d84620a6298dc1cd03a20cea98ac2ed06920cda989ce7b0922124c1b0811500594be614190d921324be4282801f072e025c987c3d508361012985c505003e0e5c04b83d5087e1012984c0b906953b562a68ed50d0d4be673d8f1c9ddb3bb42724fb38922124c1b08fb295df145c57750cba19644ca974c36109214b9e282839720e941463329050a5b71f243d791aaa5a702ec1ea52c98052007c08f52c388c24a9e04c84cb261a1a321c2d2a707094ab61c58f86a133009498a506d8caa16ca7afc47500593c0e16e829e870b0a0c140827507723c0c1c292e920da3d7c95690991416283c50690910bce19943e487c30fd6200c8c989d70d12170c9168a06a1330ee484c85d30aee4b0c84892f8a5874bbc52352ad945628a451690910bce19943e487c30fd6200c8c989db0d12170c9168a249ebf4ba404c85090772289c4308a0914a24c4c527838b1f0e3d7c20d844f261541b61c292e90a12197c35283b925b61acc96492d320da42642e885d3258a15dc525506d8a12197c35286b30132213c98792789e070a0413a83b920da3c0c96192e726121f1c84c87d5140a282c5078a0d0b8a4ab2984c5d30ae6290c8488a3ea5cf288c5158a29145a171484892ad0f4a1f4a961d2e90a120ee432e86a50d664b2496190990ba615cc51792e7147d426623080990a120ee43e487cd0ef61e6482581810366042c244836d1f0e106c1ea80250052007c84c52c3944628a451685e721221f0c3e388030faa464c4ed92ad0b7e4c6a956c5e7232e18641b684291f0d464e33883430d553c0e04c8509077228f45138a09149a29448c98a4f1e0619942e28f5f03024ab27afc1b30362042c0fa8f5f1221464e5138a0908c2294497483b90cba1a9435992d3146614448c98799100a43bc2db824f13c542660d981b1023e0394837c1ed017941b6140850904ea0ee4863906d2612)))) (q (q (ReplayFast.packedGroup 6 0x176c8705165856e0cda7ddc98312f220fc9b881911f764ff427e865f2706142c35b86a5248e078c4c2897f12e2260421791652761491e9d181b1233e02b40578ee72012491c7e054038bce19c4354540186963b9a9fec19109fa4ff29ffc421079d4ff69e985d51b9e4f741c983810cb20bcc17a8ebf079e13ca9c1c19109fa4e0c27853fb8a1644d29b8c97726e2260a9fcc579264d3f8617482e71fc204329b8cfbb107e25e44bf897309964dc432b898526ca0db46e793f8a6cb484c4b88777077a4d929b8c83f1f7625cc9b893f993024f9e4c2914312e14dc62ea93dd03024f9c3ca877b242626144b8836d077a4e249b853f7849216e29fac3251e291cce10086bf0e6609da9f9c6b90e9e0de29f8c5790b314d6e13a935aa7df1a042dc53ed8baa473a9f5c5d50b391b2e33586cb24253b5e76b868aa7d34f4c7668ecb0b36007435193e4a7cf457c82589fd077a29429f2c1af0366035c04d53e3826e48129f0c4611d1d4f7e21785e70c314f769e98ecd0b2d444e32f857922254bee1de92faa7b7142c9b7515f88c2457a9ecc2330b3938fe2be857b1c7d3eee2ed8fbb21c34f4c8704fbb8bb63eec0c8839923d643821ccc5090bb6007c04a8399261d4f5e56784d112714f562f38e8aa3d706340c481910afa15ec75f91eb1c7d4f4e32b857d1d954f4632d8d1727754f3e08f93c6a6af199c5254fbb9f76064441f9357274614242ed853d071610741e383fca6af176c9ab924ea79b108429e4fbb87163eea9e5c5351c4d4f267338d970a8e39ba9d0d3bb066d3eee9d085090bb620fc29a86b7070a3eea9e1c6650cd6199c53f539f831a3b3241fc38f107d4e662bb85e50b9d4cf6335866913b120fe28390d3107d490e2dc85b3049a182241fc83f0a0e124432a92430d361652979d2f3145a143450f52f38a2e1444508483f8a0e409441f51eb8a7647aa94bc3bd273d20fe731883f2732047408a92970cb2195c179933d00c602a405a92f2a67b00b497f836aa52f420432a92970b32060476652e5a786242c2648a12a52f398c22e883f02324e6499e92e5252e4f0e26884c5120d4a5e9cc8e63107e117499e92e527821fa408c86550ca24a5c2cc533d9442284c4f88a33147228d499e83bd0a3a441a99eca2113e23a3c51952f388b60ec294bd297239608ac9e15297a67a4bcc94b8a4aa78f4edc19c93c583a206ba972ca53149e28ac4fd83bd25c94f0e1198e7aa67b08cc432933ca733141c2ed8e630b2a167432b857b1d9a067c9874e638a0e126241fc5350a0e17549c493990b2a19542be857b092e0f4c08a811d005a3afc059884f10de20fc430885310b6183428885f5077a398a9e0c79312fe25c47478976a7334be49cc53bfa7760ce271fd3bb005a36260c68eca9b0b361471f85491b1136162a285431b094ef66c38e3d0a8e390a9ddc2f305ea00b29dcc1f3036a03540bb53b7835e06cc06b81fa9df7046428381b31d963bec00e809aa61f4c3c20153b5856e0a1a9d9c361079d4ec62f3903ea75f11ac8405143877a468a79ec05d1e7944362bb85f5221a450a9d6c517098a1fd481f53ab8a0e4ba29ccc5d50a0e100c2ca859d0caa195c9cc8ecca753060474753558b2a4d542ce53a7a25e3d6a9d2c5eb0b861862884c2ed22114e8e05b81df1dcd4bbe2ed92eea743197c2ed8e98a73f119428e910709bd4e760c084e490a319f4176833706723b7c0c4818d10a1024604880bca2ef021c8bb539b8216078c0d753978d4e18721f1c76d07c54e0e27e924b2112176c9ab536786c20f4a967c46b259d4cf61158e7aa5f34be49c19396a64b04f425e52f9a0160e142eb897f25f2402c9b3897ea5d3046424c50998bae431a805d0990d620e14805932507a2106c21192e90d4618b2974d00b070a426499292e907a52bbe2888aeea64b175c282933d07aa4ba61b392e8a0170e1423684f92132402c97483cf0836108c3588ead24ae0ed2805c38509f242643588661201521461918851065204fa866c3431ead42661c29383213213fc35a93630ac542669c1909907a60d841b4836707a2108c86683850cc20ee45158a3714ae14449bc8a4927124c942d98a4113ce194c33f8a1d1cee1e5c3cc87c3100a41348858f00a617097c2db5099a19a4e0c5158a37070a14142eb90990cc20ee452b851127364c2c35292f90132463c14e86252626082c9bc85b714914e6e8668982a7231a042c0865aa5a714742888afca52f19945188a25121e14440f3938ea19b4e0c9cb939b25a64e0c9cd802b07aa108c21f80b901760bcc00e83850bae426433083b9252e26149ce836d219a4e444be539d85e626143308e9900560f5421180b901761414202939d2742194432a939f12f94e8624b819f1dce454c1a5868112f94a5e94b897aa7234e4476f85b6a19b15cc92985c121994e7e2de93931dbe4dea9cec3b926fe0cfc24c819f1dcd4e4e32a865127254a5e01583d5087e0bcc28285d7072a4a5c202833d033e12629cdc385270614142eb909908924c4c2828095072e10129ccc19f092d3b2e19e8ecb06714e5e1e9801f005642641c292ff8a0e4c4a969c28326cd4a5e97f92d3252d4e5617691b2a72316049c883370ca20d2c9c9c2510b794e4601382f3244a0cdc340834aa71f3d74345538d9d261a1a9c5c57d0456165a9c4c5d52339) (ReplayFast.packedGroup 6 0x3b8e283897512de14342328e7d20aa1f9c3f881810f061eb4771854d1df223d237cc09109b6512c1f9c98512e61be41a1896e870b3d5c828880081230e141f9809108d61a0c3309151032225da048c3f3070a25dc6c4819108e644d427e83391d9613cc2998531068e0074011802b01220f3a1f9d45b07e543d68c387e687e726144bb944b032213f419c833f12ea25cc26290f527364f721c2c38512ee0e660c8945d22690e16a2d89770732064427e943106720cf486b864b27460744278908903620e141f98fcaa8b7516c4bb545d8a66435aa2dc46d286141562629054a8b344cc1de87b10f22138aa2bc36d27555156340824f28a715fc2dc545188520ec2a27c34b289b0b2416285b6a8970e644c1528b89fa064432c865305da0bd4a18908f09e614c42999401016602b4a1c9433079e007c9f2809b251606c29fac68327e93d661b9877f24613c9e288915f1eb23c02415c5e728063c9c2e747f39ec610d237cc4cb12ee25fc417882b12de11842b9866b1cfa1fa43f887f30ef21f7c3d6874b2426121417382e906e60dc41ba86bf0d821dcc37c810d03ce0d542a685530a26143c0698437059e3d2aa24c37324624c0c9095053a0a644ea96dd2db1b5147668ec8e7c9d271a1c7499172a88f133c260893ca88b175c74c5413a82644caa21d06107c13d3e7a787b0a307460c3e95441867e50fa3c6c0a70f1a14821ccc39912f150fe33784650a3a347c356543d8ffe1de48b54d89804e3622a1dc51d21dd50ce27e8191079250cc9dd543983f64d92a03c46905d21f7a879d0f30d594f9e8878141004e0bd47655047897e4ca2357c509213111f66d48f270d5d0e661cc847d208e25c44c2851112fe26041de93791fa225f29adcf57069e153287ec1e71e1313342a64d4d8cf63c3223ec399208e4f9c4bf4399873225ec23e85092132260223ec97f130a411c284847d0cf619749ad89890bce15cc28890fd11ea25bc0f384cd05da15346a687a903023c229add00112e5411e8238976a1fb118423f85110ce2500c3ff87930fbe457c1728181280d3c263c9913a9a9b39d419e9151021609d422e8d4d1b512626195869488fb11f40c085092132411c4c289811e1225dc4ba866f163a1e6440290ef1eae1aa419f85e710a226227dec66f0bce43f42a64ee78a22145c579447da84a411c23e8ee713093c262888fbc9dcf3c24979850921323b9c4bf52858cde19c44ec4ee78ae625dc4b7898112ea19c487785e708ca1ffc3e387df26b636a223ed04708fa196432982f51dcd24ee288851712753b9e2848e750a123c7408f801f012a0e34987869b1dd539d60d793b7016e0744773447d8a1211f478e94069c974a146d4c5730b9d11f676580270ca20cf476f847d0172435c09f8327063d11f628493c7208e3b2c015802708fa1944786848d067a086c76f8ecd073249ac2da897b12fe3c3429a92f3130a4b147258da90b0e39d2a1bd2c5286b1794525528b82c212e28a8d1511d95411e27e8191208e4a2c33d913508e614c427983cf097200a400f836127ca1f940b18161075e430c0d8528b89fa06441cc94310ca2196423684791d960cf419c928b003a008c76f82c127ca0e7484493a3107e435c194831f02c60eba844c4fd03224224278543189fa064484784f327464f32945c4fd0322501a823d28b208e3c2633e8f08a08f064427e928b286650c433d913508e614cc68b904721ae0f249dd5433822e02540d95431a51613f40c894330cb2435c0f693a3036213c41f883ed07594f764c290f112e94f4627e819121ae07b49d19430a51713f40c8865d286a1a6c9ee8f1d208e423ca19940707924e8c33d865705ea4edc9e8936500964a2c0fd54358d2250cc9eec46d27b950ce0c89047211e0f1c9d1853ca86313c41f981b0a85f05940b481aea85b0e249d55407a80e3b2aa15c01d004e047a7c4c43b1f1150a6825942792361732a12c39912f5459e283819122cd508e1de83e0a6b306449e34eef877a0dcc9098eef0efa06043e1935906795086286854ca7073b2c19e80272705504e3c887b0a7d318dc13283b0a70700ac23e9154a3030dcc8c0537186da373a9b7c01d004e504a9b2c1af21c306c47ddc04b023d20fe8618f9d03611a4e057853c87330e640c890e107323eec0c884fd107e4e0c9d1869321ae196432982f509e610841e7853d003e4f9408f84b902ca1a52744ce890d1541563349054a6ab453407380bb05c514de2128536a69303940fd91eb8172116a1ccc97f073225da71fc7a90ffe4d221ccc97926ca0e2c1cc85db26e24d542ca91eb1c7e4bcc36b5365930a4dc441f897326ca194c9f38f0d13014d969b284bf27ce2604358869112e94d96288936527d20db43ff936f27ce25f49c48980a83f10841e8541d88ea196aa0dc41b07a150662f393a6a82f0db41fe54159e561d629f4c4610ef21e4c241848522be0db4085818127d1504e08f93e4a8231e543bd9212a69319bc28b9348a7fb145c96853dd832213f49fe53d3a7ca4f3e02781b2a48f11942868ee28d2706447dd84fd107e4e0c87093d305da19f49be8ecb27ba11ec00e869b248e4f3c9f2816f0d25503e2f39192a81b0c9c34a540b877a4642a04d0d7015607448cf50d7867a435c19c5407803a009c9e75405872616629fec65908f63b2c00e93cea1c3)) (q (ReplayFast.packedGroup 6 0x3aec2b243ff8a0615b42b181a51d760ffa4c6c45d278120e613a8f4287df00bc33080910a060fbc35a94452112196432982f305da124c08c811d1dd60cb441c898d2626386484c89cd077a26e284cc19109e53bbe7779150a1130fbc8448d4d130542264c1809107de00bc35a9089248248ba844c66101221ad4a228efb1f7246bc1fc4fb981221ad428185670ada29bc222853e87df0fbc4c14efb812211b40c88ecb00563ee21fcc1ef0332435a1fac0910a06046477d8499036a443c9dc872287df00bc33080910a06437435985e107f2196432982f305ea0bb4249849125ce0e0c1f783f51d7e158c2b68a6f0e52066425c84f30a7d0fe604886b3235e0fe2770c0910c8b1acc8d743f98122140c86e85e10d6600bc33083f90c8a1bbc812819907ea15b2322c091005e1acc28190dd0bc219841fc86450322062429f843d1dc215b27fad4131d1d3ee6281885521aa13ca7a1c3b90ba50fe6048850321ae4e8c0f783f89e4307d42b64eef83324272322c50321da1912770c19921bd31e61b593ba88b3111422c4af38ae617324d3c66f18f1266622983b4907f0ef454d464589320fd42b145298a3a269a077c46108be2bca017c97f12e620fc176864d05ca03bc048802f0d6a5114294857312e20dcc4bb896f08c219ac32245298122140c32686b50d4a51144cc402f92e620fc17682e501de00bc2b9897712de118433591d8805f20fc32680ef0122140c294809108fa1a1401749b5824a34ca294c5e10a521a9241fc97f136a03bc4b9883f12ee3bbc4b88091107e25dc281844d130a199434585d708c21fa438987790a16484c80594169d030db4704c4530759347e1b683b2907f024435a89a1107d274e15d834a936b260407789b512fd26ee8858da8936b17144da89848df3179c2e28f2123420cfc3f486f9066d26d62f3928d069a4e9a4d3c4651dc1263e1b688a487f30fe40d840ef81de263c4c1452981220bb432c85030322423c279852b0a5215741e781b12802007c056809a87f3140c35283f9235100be17682f50c9a196404885030322423c279852b07920514a0080b328664eec1969365005e02542ae855b19760fbc70f8d331ad238247fa8fb9224d266617682f50cb202442818191211e13cc295852928020f3c056801f233e4cfc9f2498f8122261e329911688fb149c89a40ef81de11f44c148518f664b5223ed119012103be0778851133a11f44dc898d1dde273223ec09108fa1ad441fc0910a060644765801d06720cf4160802326de42240fa883f0ad911f64e68191067a3b7c13a8ecb043600ac19c833f0122140c844850b0a520f3c279865113a611f42f185f51375214668f8181032221444da899914a2269c230851d09c21e543bd921306e625c2428cd1f032225dc42889871321214668f8181131e21444c3ceef12e121464c3944110a1261e28e846509c21e6440290ef130d263e4cf8eef131d347e048850321ba0ce4765833d2812086c9be8e8126dd03be077898294df06249d149cf8cde1e1c35449a18bae024435a81911342008c76549bb8bce16d45a549b78cde19c453749a18a0606449a18339067a3b94294852b224920ce33c911681df03bc4198091133226ec4cc84db0cba4e0c0c08091139e26dc428833f287e269a419c09101de20cc4d089bb8cfa26de23084db0d66140c223929105d6142c0e990d70a7e06040cd842109c20ffc84d87949343445c04848338122140c84c899b1066198c4cf85e71322147436086a903021ffc37c833c906b09d46d4483389b619749c18181133e179c4c886c18cde14742328d1f0d510bae3598f42841302bc29f40ef8122140c84c93d128ca0bdc428833f068e0d24a3189b50ae620cc41a89bb134226dc2f3866f08be1aac3ff87790f8e1f7c24184851b520dd41b880ef04120bac36054658122140c86e8d8912ed4f46048850321ba4f4442883470692264ca31c09103223b2c7728023017a0f1c294924ea7a3264c6c4cd890122140c0c893d121ae07bc9b2546188c2119455e544b92a2132457b542592363a3a945c4c5251502460489424a8631344497528b89a224fa771c343287d39d692a83f3898a2ad2048c9791dc602441f982f505e6194c32c850718ba124c248811d06fe00b21f9c0911dc639d41f9944a9ceb39d49454ee381220bb4a25943128c225dc4ba84c51dc55186a18944b01220fce17683f2a863024432c9430a8bf173448d84e29ceb3bcc28382ed05ea0bcc32c8855032213cc2998e752802047405980ad005a07ec1e4809b0361517633f865b244715fc91153f78b024fdaa2dc4c115fd0246048897898f31e0c74284650a3a12a4356812118f14f760c88338a76311849cdc51d0e254b7e2648958a53719bc09290ef0f0f1e1c25452258b8a4a049d851878cfe4892829c6650e261a2a828cef314113e1623087138fd21f9c3c98e8525be138237cc2750f8e36a207ac0d11f090246a258091098a1344265897512e63bcc47a409192fe0244a2580f50df23bcc47a81e7130a1994288938e8df30244a2589850cca14444b986c5067e0ce40c090528d8b199494d40f58122512c37c82f70ae6136c97989850cca25d48288465287e3d5c0c087ff10023b2c3ef878503fa03d425486c50e26449a37cc09128963b8c37c5051867e0ce477cc18120a9) (q (ReplayFast.packedGroup 6 0x3ac24248a9914a22a293dc45f094d43d62d4927a918f1b1417e90f523c5228e42988c70a2e144445154a5904e145c40b54a390ea145c43e54a186da0e3c4528856a93f132c9c75035a06a1a22a4ec06700ca526e32b864f063d51461b69450a93302c405481faa92f0194031811902f552566d4821f04ea0a62a49d0b10fd1524603385b6a3ef17748fb859a919f126c448889b097e233a9b1c3d10bae4d8c82252918a024a427c1c40b1f0539362858e4c9b1302646c4509989fa4262831c50720c5523e2ee92789ea71ac47a950958bb6425275ac1df1d694976062925c9efb030c7be4e5d89ee3972a46c4fd266515f62ee857ca1a713e4869463581ee18d28ebc36723ad487e032921ea3ab01748ea5037810240daa45c0471e0d522684f8090a90f09342da54858b2a4e2c8c6548381ca3d428d0c2bd227d3dbe7b7862c99f301f409b817a98cf33e4633814b1a651fee3fd91a0a9031444780547f816e02e4304547d8272452aa3dc139063d4a7e94a929ea8f304bc18f547785b21804318541da77600b4088818d08ee5072a3ac0d501351b8606286e0a8e7319c65d8e191c1e03048b15471848e0872a37c70d0da151b609a817c8afb15f41168596a8d703f40d95469815a4a92a33c1b5036203e4894528180a6047a58dd2d325022c6aa32c9ad0059518e2be9416a88b00b40c693bea83b04c408451a985da46a27d5c683283926a60888faa8ce719cc4d44f619ec20d52a08c1d121ad4b06a0892c0a1cb13445434e5d8a4e439266fccdf189a397461c518788d6461aa20c11921754aee33f92baa82f17542cb5413822e015aa04c53b243a50060ef8338a70310fc9c053e7a52a46c29eac41d0a7946c623991b0a7a3075409f4b0b80aa165257ac1d501fe04f241fcaf5107e2c2a842c79120fd33961b0802c8c670d8431983cc99b719948424c4787a615ec1b0859a987b311c6728c3d029e336a9e0c0eb0255311e9dc8c4702aa34529dcc14902963142726c4131c9909f62e5827ca74f0d9c1e653a3863e0c6c0ed813e98f3196432b8c78841302ac1045383a79a13ca9b7c2c90c191fb63f68318935b13f423d818f135a4dae9ff84f2935b13f44d684ef079e063c75f4ac5a8c24dac5625357831613ba8e5c65323964eea4a5c94b19f54d0e0b48108a67f1a0494a865aa6270ae42da52fd88da26b2973c31f25ab040c32d529f8d064aea94ac2ef25293c960278f24a52b0bc40164e898cca3a22366c6650d993b8677093b69fd3056c7f4528d9bf615246bc52818a2e2bd2468ce250d4e37ea463c8d1118e143445b52678b4a3762920c68308ee0bc432d52058a0e39ec01681150925427e281909ea3b348d429d853503ba48128d6c13302ed46a63418f14a2fb02648be5185a3321a0c876c6590635437e0fa8564929734fc0a58c6a927724ec4a5851d1279253e4a790d58a1a2522373c0610dcd426e09d90a8a0df1d0c4004fb98a0643727a1c0fb01fa196a4dbc665136d3c4605780b903f53bbe0e9853c9dcb07cc8374ee183a606ba6c4c509206126ee34e81ae935b13f427649ab868627524d4c667161126863448f5b26ad266e1a18f2690574a0481f43c5a11e493c23c83ce85d700640128063073a0eca0fbc0910a060bac176843d10561ad42eb844d0ada158c0fb81ef078a066c76580231d6d20ae04883fd1055250e4dd90e2905725fc4158981128626124c8c1f5026e0c948c249438bce17149d3834d1d1520ae175882b0d0602444c186b3235920ae4bf802f012220ac47c844703ea15942858943098226b491289a89287266c912899e90570bac77089828df320ac26084cf128510f6176809103221be4772833d1d960ce421e802325f9263626489348df3064419e8ecb0df20a14a31498795ce25ac2618b0c85d7024428182eb0d6a175c22694450ada158c32681ef1342435c0cd83c5880241141e28eba9267287c779891685d70bac4bf8985130225bc1a185c527a923e649984c1099e23e2499c991099223da415cab9099224ca175c2eb13051be604893a303de1592175c09107fa25fc04891190df215cc04886b30a06445c17592910ca607bc285853f01760d2c19b8275130225bc41589848df3024428190dd130e36221fed0d907f90fbe13383b485f726744d584c311f900be17d83ef005d116625c901309650fbe04885030cb21244249811d06fe20b49dd42fb805e198404886f90d6a511477d83ef05f63bbc7dc8f43252a1fa43f38e8508b206040cc898d245d11660488fb903de1ad428183391d960cfc1a3802308b2158c2858f1113093d0e2e08f429ddf198404885030dde11ac3418eee9e87198404886b5288a3bec28186a51f7207bc94f84530a7e109431883b504be16dc4be42fb8d0a0bec7a18ef321130cb47144f4385f6499c3f487b30cc2024435a94451df6140c7dc83f909320fd64bf836d23550bee048850305f61bbc1fc909c85f7170433080910d6a51143428efb0a061a947dc933d07ea4a7c22981ef07f20cb49f3853f084a18c49178d330d1625fc1da825f08ba194432a87e90ae616f46dc87df05f627821fac09103ea0fd2540c6650cd22c3a4e6c6650cd62a024dcd10f035d0ffe2e085c5148d0ff62818389088e3c7424c846f07fe1a6c20283fd034a26e237cc97f07de261437c89809373) (ReplayFast.packedGroup 6 0x17fc77254fb81b603541da41f98d421a6422a81f90ad91b5e01f86d6929f128424f8c18927724ec4a78958a603517c1de8e970c7e4c02a2fc3bd28bd433e2f290cf232153e6047829e9f7f19847df54f786ce13a41ea54f58cc20c6c18f81db25ce46cc09f54f3a16e49d2a78c283067953be3518490a9db08c4a75c5dd0b2d53a6282839509214a7e94f802ca34310948d054e784d609b403e832ca8030764a0054e588e64e9aa71c65f118e0fec2ee8722a9c3016c06582a3014d537e0158023003a4e82a6ec683026e12e2a6dc511207d1e1e33787870d59536622f866f1eae145c25f8786a033141c80c5475808651d2a6bc04d21851b2e26586caa9ab19942b44f4f88c215cc1b98589077a3d3aa69c6ef09fe014c24854d188ca45baa67c4252995533638f8220a8a7176c2ce50ed81f203f42774edb8b7e17ac3368eda9ccb0b0ca414df78d4206ba583cdf70b4a36ba4b2cb0712ca130c56f4e538ca243b2728c67f27ee514c0164dd3818201ba378c1bd01a21bc26e8c505093112ae32184aa9b9b37346e88e510b5239926e6ce531b9a16846e94e538b4a168c7295035a06a187aa65c2c90c11474e8e9815b029e34caa64c0f10255531e0788186a98b1c647a4881aa987108427586e2802b169400a54c186ba10441d1410382060512a5fc41b276552f60ee8142a9770eac2b654b98eaa1b92a06c67d281952de48589070a2e245aa5ac0dd204d52ce359856ca77b07747504ff381a23fca6c2cd85277952c69db94af839e06ba9e8c0ff27a152ae022811ea95303740fd475f86c24ffa2fdc75f0bf5529620c840f0a95528e34d8298a943176414c549982ca525607b8140a927076c0a1546f806a1b4e06586d300dd514602a8fad046d4e3e2048436a5af12cc25c81dd017a48ee22b922780f60ed2901c67b0d290e162628384a2b3114c77849bf88a60eda4cec65509de13cc1b493fe932b456435648fb89fa431a47cc421079923de47c88fb099623da47ec99d137e133447e48f989a2133c4ca42fb91f20bea3cec521030e1c343ce47d78c321f5c2c450f58bce15a457990cf87b2186280cce7b09213fbe3df88029ecf11dc25c4f3da4fe3cec92d47b78ae61edc3e194950b153be696b85cc9bb301546724dc587da433a6cac4c129263c2a6adc5a90b46384a6aac2a5247534567ce84b299bb0a040484c49839a03947a048c783521a9200bc761002d231601980ed0192061ca37806c9147072424f93c0913f10547fe487d881612847fe484f857e02f240dc41106ba0e82404c3dd20311c162a281bf1e7d1bd601986f48daf0d6424083768d8f13e491344a382164732121cdb905fa37f2102c1e70a9904a633786c71ead016605a80b10a7a214c03280630e0a01640bd8129040a090c41294a50dad090e2638c66840b0194031817b1ab6205a094c06500c605ec094881709a2319a094c06500c605ec2628c67294a389a02cc705016a02c429e885300ce019442780590cca202478587e71d0a212c28b8f571892395c6ec8d5519ba52a415884a321ea03ac0e3814b02520814121480980b2214c262884a80b3214c42780590a2e345202cc05910a61c1445a86d7114642ec44684cd0656206a02cc84f0e0a02d4058853d00ca018c02c88b50656205ca4c8c3c80b3214c033806500c6016428b866f0dae312472b8dd91aaa337440480330946052c075882502ee078c43e889b217623142a687a90f4e1e4c74282051cee2c747ab835d1fde3d9a43ec4a30cde145c2a687a90f4e1de474282051d9e3d5c1ac8fef2059213e382806500c6213c0bb81e310fa0cac479487d916e214c03184c523c61fa43f887790f5a153445190bb1e7a227a427c8b710a602c4054806500c6209c26381fb18791c16382886e903306449914705821602d4058853d10a6019c03280210032206408f81471096145c62486d7119e37646aa8e2702de365406481bb0e0a145c36290f111352066425884f114602d4058853d103202d4058853d18921b5c42980a900ca046441284c71aaa053c0fd8d94903319bc42984c500ce37640328d551cae128c4638c49023221f40a780c903762064262866f0d8a0ac477c487d90a61314337938e909f214c05a80b10a7a11b427c84ef109e1b5c4258c4910d613140328d5520c60664407814f1b29213e429851710951e86427867b0dae228c32887a1211d213e427886b0ca221f442984d1098a2244831881690fb214c427886b09a2132c33f885b108a203ca5093aa909f213c43e8d158dae21aa43ec84f10a602cc05880670a1621f4901867d0cf219ec1a594a3115a22dc1a18e351b8a1694722487d90fa213c435487d90a6145c033867911ce21f41958e291c1e16946dc487d8cfa214c28b887d093602c4054806503f652940f381251a293cf676794510aa5213e427886f0a16214c03285170976212a427c853016a02c4a55849b0a7a213a77cc68b0fe21eb43f387830fd21e4c23290551cee152c254808108123cf2427c6530ca221bc362833f211e0ce477c884e88cf03ac23384a8a95752ac058884b0ca602d403284bb073214eaa56c6c510dd52ae05a80b10d0652b429e94aa90eb0d0c43a54ad8d0622da9acc4fd26b152ae0338dd91cae43d4456868110ea1b14a54c06700ca376417e8d54a94f477404840f381e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d34aad423d85fa08f2aafc3d5079e13ec2774ea5837e3a929c9c2ef27264e42aaec40f056a3d2a7ccc2bd1f313d4615e8f50aab703240ad806caab3178c2db427d855e09f28ead1d50741555e066840d1ef555563838761074d554e25283a6aaa303347bd554f83b60512aa6c40906b60f0a96ac10125a909de15182769d4b10347524f9980c63e62aa5c1dd027d552601a9544aa8f004411e5545819a01ba376c0d30dd908fe2d2823ea9ef1084a7b51e181064782a5fc3e9297d3dc61488f24825b04b47b89126aa87023c0da554180ee0eda688c4cf09a22b1a302c60504e531366be8c4d02a63442669c53326ad23f60a9815902b6334a47bc8f711f954fe2848404a6af13f49ab553d88ca509aa9dc02b042e505c1ce5539818e0f6c2048f639ec60222a9bc359222148a62059228aa6b30c460d85a917c953fe02a839ca2bb03048ae538f809e197c330836129fd44861ec938e9f5b197c330801d1f592e860669120929f2e8460b8b93129e1c0aa99d5330b46169460e553397ce16845ed4f639ec610daa98d40125f11bae37591d52a5f004c1d0552d867a075c19b41f183e2159a9c3c46b270d54ae1278270aa53140c84e5527885e154aa92c45f09821212a91c38f2049548627f90a2a84f0ef4a1384deaa3f0b743174e998bbe3a62a8ec6530cae16ca91fc2610b7146fe329923e9f2313dc2794c638686318a3eec7dd1f2246fa2edc5db0b29431e2ec90c6a71b4e348d55197880a10041b683b9232d546e78e838908de4c3a0cbc19705064e820cbc02d032e4efa941c5dd07364a0aa8cc6a10d3215b2a8ac37323554b5e96b8a0ca67319243239338aa231a6434f8636aa0f0ffca7dca3b0b8628fa96bc37313f53e367c685b493731d5c3c4470393721c0ca83848125ad521e0388f939f26206a96bc65f0c8e1974325926525ae21ac50e8a41146e4284a438a531492295c2b885890f623a14a7d52d78cbe133c48392d71219541e38189b90cba1984a83890513fe28342688a032142521c5078a0b2a22281aa83c6612a0e2232a88cf5b0fce3a14323864b29f74b4428584b2a5af197448a9487114a243a5fbc2b3054a2fda381c70329f64b5aa86c54108b55426754881aa9ff0fc41ce54fb828e26e403e8b71006601c436a871b0d9e1d5c08594fb29fe542c60d83b3076a206c1fb9515184553fe0859508a9f730bc3828bbca5af1c0c08594fa8e0701f438181470216191c32581f525ae53fc25c816917f62d8c01980710d9e1d5c40d8bfd2a2210846e2950d075d3526063881b07b63522a88c6a12a21543636787571036042ca868bfd2a2b1a8432f866106c21b8c1ce84eb279d5436350950d07e2544690e81b2aa1b1d5c40d8bfcaa03071c9e054ffaa1a4b5e33092d713fd53f6071829ea5af07d432e926914253cc60668f309a2b0f6c39a4703a2b21c0a45ac52f0acd2246a8386470c963452381c9b92512051c03e948316e200cc03886cf0dfa4b5c38194fd0cba198405e9501112222d2a7ec1b7039e4f045d34703828e1a6434f82d90c5e0b0c16382c917d22f941388c0f0e0605a45d352d7937201f4a41928902161a6434f8177177a019496b80bd05b22fd431783510592303a96bc10b02ee04d4a844eb78d321a7ca8386470c9653fa67cc0b90d321a7c20e8eb695ab10942d949b99372541c32f865d15aa521ca188cf92a2a53f256fc65f0cba198456f4cf999f24b5aa86c6470c9612ca96bd507290e50c4a86951125125404a8386470c9602e496b55178c8e192c0e981cf096d5406a83950101795436a8386a10d32543483281ef0a5a46e2a86d5070d421a642b3856d0a5e3a32a18c65f2862133ca8b90a12a1a256c4aec5c312b9545e26784cb2a2617044a854318cbe198456890a115921704a188ac695932b242688930aa2b29042df8a52aa27132c2678952aa23197c32e866115be19749328a36aa1b2b442e285c12a19543e26584cf12a92b7e56b8ae70b7e2b7aa86c4cf12c5521ea83865f0c92191c330864b0b6616e425c84b3049e0b1c0ee8425027a006c01480bd00f60ed41d98f8907392b563248647290e2b5412685b895ab521c32e8ad51492197c67c83ff147533e632686990d3e543256ac9b915aa521c67c85bf0c9a1a6432e869f14a6543616c862f05860b2419b4cf98cba197c5204add864a33e256ad5070b82170c56e84cb15a92b7632f866114092b5632f8a2f214228fa568c65f0cc22b542e185c515a12b5632f866115aa170456e52898d321a7c22b9288aa17191c32584b3083a0ed2a43c9b900fa541c08586470c9612e425983b5026a1074a4355078c8e192c03284b8a9f71a840da54879dca1a840da94fb017926e632e89b91439520e22183b49ed70b6412582709373042ca8384cf0d42197c7b5948300fa521c0bf8177064a26e2a43c65f2a0e133ca4184cb290e17140fa9254a90f07d457d5483927e17144a24f6baa0e133c265950b1ed624f440b90a09ed707d432f86490c8e2bdc42985c103da07cc57c8f6b0886520ca4380bcaa17132c08586a1213a511c03e95099bee05fc0bb8325221d541e33089fea1431a8434c869f214154168d0862ca143114c7ca90a12139540e267893eaa03191c34c869f0c9602bc22194ff9d6e12caa7ec65d1491520e30094829ed71a6434f8f6b0c5a) (ReplayFast.packedGroup 6 0xc8c19c833701fe0d949e845bd8b7a0d348c18b51149a25fcad689f714a21acc5278713239e28f42e2874713c6566c74591df0fd2178c3bc8d77143248ae33f8dfe9aef1474ab98a2710aa28223a3d1830d66293c5a88a4d12fe294438991cf147a17149cb8e8a8e272934522939b0bd63a2a2dec713230629443598a4f0cca2d442de83550e8e1facacc86888b7b078c3898b51149a460c52886b3149e19946bb82e50ca6195c17689e32b361f9c74287410d5649fc76885e3148a08e42de4d77a3061a74ad686b3149e1c4c5a88a4d12fe35dc5138a510cca1594214861d0bc617ac52293e313c6566c3f78b170d92286430f867f0b8a48ac51e53e396a229348c18a510d66293c33287130aca10a430e85eb148a4e5e2f193189aef4ccc927924b0322423c1e2828328760d9c75f4713869e460c528833f25da0bb419c8181066e2d4452695ad13ee1acc527869d10c206440c68a271aee3c2c3f487ef162e1de43c986c914320d9450484612426412c38983d9272d35de8c18a51067e4bb417683390322289c0c4818d066e1acc527869d10c256c448890df03ea35dc50484c114321154220884f27c535de7798119093228640da851d1e4a0a2c6bb55b1867e4bb417683370d66293c34e8861099e13245048365143156be89a8a26ab5b111c4bf8f8723061a6cad58a3d06da0e2450491830d66293c5a88a4d0b8a294433295ad21be2442ad6c4cf29e556ae1c59278ab534bbc4fb55a7a8ce0a7a76cc5df12fd18763558ed90c39567633f846b0965460e5a88a4d230656645278eeb235f193c33c8a450b7e28f4a76897ea30746bc5278a5116a2293433286892b3a1fbc36491830c32178c28185630ace21840f78e8d049a16da8d7cfd3230756745288a45235e460c52751af96a2293433686890fde1b249d2518396a2293452885eb0cda460c8d792ecab4b17ac3369182ab470cac34b55a189fe158aacfc5df0d4956762149372ab33566452649b5899226d2acdca4d0cd61a24accc5c5273625fc8e78a3ca6073c2c5284f2986e64ca4981858896a3114c5a8937496a719847944b5188a6140c35a856d0d6a2184a8285d912fd2d2eac28e79066d2d1e5a38b4b0bea2d3a5a3c5e70bd62d1a5a6cb4d16a617945a847ed8fda04f2acbc5770bea16b2acac4fd03224f92ac9cabf099e25227f7c57125a23fbc8f648518bce21448d55183a3061862ac8c5eb0fad5416a828636ab1f14142484279810609e21b2c6610d0611ac9ca94d3092245541b2528da51a37f2ac6c0e303f5562e25c80f708b1562633d8988ab0f35b468e814f18b156161628254a51f4a3c3d85425877a50942e655838ae23352a5cc03d06ee52e4045558189a23c2aabfc3b925f955f626291e2a09f077cabe81b1084a3f8c0c8818d036a14fc341904f00320194629811f2afa077c0d88191084a14fc8278fe30d0601941768067064a0c7a827d57d0362064491a9003209e1a6c22a856caa3306ec0f5504f8592077cabe81b1032248d421294cb213e413ca8c557d89fa140c91a557982ae3fcaabbc1571fc923160aa88c4aadb195c17882ef231a373aab0c6b12a3d514e1c59452aa27179c6d4548589aa1e243c587570e320e84051809f03d526e620a8545093a0e844dc84d4a887558438246f581da1bd2895c4132255353eaa2840b1a9d50ee0d8804b035d5016028804d036540f681e881a9ebf03f47af53d99f4a4dbc19b4f158cfe093c78a8137259b196425c526f88461c42880cb1b1671210635888409cb719bc95c89cf220220140a48e5aa27b10bc30c50eb86d20f4a748c5d70d6a3a42794c6b521d53c0e2ec822f1e053abea42938b20e646349ec413382660bb49664cd586e61622633c5792809101634e84048aff15fc2d94c4385ba2b362ec8f94957b19945164ab3959a2af426784d1156530e620d8f289593544c5644b2b884244f255ecacd157a2bf258cc4471d5d2af656684cd15792c3e2868b0e962b2bc428b8b1492af2c647738b2a924324844ab8937097e251a496cc67125a33540ac8c42925b054c0a68c3892432484a23892c9243132c937491d923a248426589268e6f01fc151873689c70ef488384e28faf16fc2b887d6a7630ef4a2194d0a73729142e18a4ca1070aac8f04c4da3a63132829c2ed279937461c48dd08b3717742cd4b138c9e194484142f985f219fc3288b1320c64b92589cb1314721944329867f279a288428e846520a52c5e232939a962719fc50949af8ca2418a17cc67f0ca619449e6957705f228e433f8653135e2b1c92a8b131e1526beabb8b1714723c2c3f38e852aee55b48e7943b135d2c4e56393b1162555de33f82f915ee473c4d142f98cfe0be43f48a130cc61a2c58bc4c114050be633f8a03142655e4ab68a392aee130478587e70f06117c33186530d8a12a417c87df0ae61c4c58b557b86da0ee46c455798cfe55d2abbc51d144155d63298651279955ce2609328aae30cfc744556f86da3652ab6c68113b94f36847909928024f32ab5c1df0a7955a62ef8090a2fb177c8be431b8cae193c18d51cf8bba08c48e75567881a072c3b1511d85924472ab2c0632409558e1f893669c9f0af4727502181a2408213bc20104ed14962a38524a02b4054aa24f9988463e627ebc40b1fad45260df91489ea3039c7a855618e32)) (q (ReplayFast.packedGroup 6 0x105404c85ab0c7e4c323d3c0a7149e39c42de8a3308ce282426591b50fe21eb43f4952713ee1e9c1b6838b216e28f2231c85f10c63d2c7a4846306da029c5278e710b7a28cc2338a09099646d43f786c90f4e187c4fb897f06a615447c3461fa36a1fbc364842f0c3d118e0538a4f1ce216f451984671412132c8da87ef0f7e1fa43bc8ecf090618fc23183a123da29423d3c5bd1466029c52784671412132c73891b50fe21eb4a9389f70aa610a43d34e77859e17bc30d4e718c1e029cacc8a4e935f178c91644678c1e029c527886108ce4e6c2e28a3d0af20e3c9f8822b046639ec7694467935e28642338ad59de62442233c9af1432029c52785bd1466079c268868d0fe21eb4a938466935f029c52785bd1466131433486870fde1fc436487ad135e27dc21785530c3f0d4c30f49af814e293c33485bd146613140538a4f0d0e1fc43d685bd146626bc2a9897f03c6079c8818119122126be2148ad48c8b0b342a8c4290c3d029e2a88a45135e16f45198a510cda191450c8d4d149a180c2f580a70a16373e28895ae814f029c73846458aa22914528866d135e16f45198517014e191452686030bd639c2322c5bd1466145c2a88a450cda25fc4d786b10d5e176447d8e3f13ee3efc51387790f26282476790471cee2c741b683d9147a06048e88dcf0cae19122a8c6790aa23c3452645518aa23aca849c4fd294d3ac62ec8fbe9d433c743288f0c935f26bc50c8d4d149a26bc50c867b0d2a15461938550935f16f451984bf141226bc2639441122126be2de8a33098e244425f8a09144e424c4fb8ea1135e3c32750ca510b7a28cc526842f1d421ffc40287930f5a2c74758818103c63bde2838ef6a12716f451984c7122212fca168a089ebb3d748f14f978ce23c1628891d08aa329442de8a330aa2142c378c5170a221ae6ad78a188aa3294430789e321de200440287eb0f5a1544488832b2b36293a2a8c5bd1466079c87e8a090a9a153c263842f1432119e80089f686830cac759423b9412286422f86690b7a28cc265885f10c61a2ca4f87e90fce1fc40f381e903ca1de43a087830f5a549476784a9094e119c2a5803f06b2043420586f30eae1bf435c87631fae1f4411d82e7068103d62858a510cca029e05385bd0aa2126c29a8a51146621847828a4d0de2293c07a8a0908da13e485d90d321b2014c1c7837f13ee28f49ff842f09e63b6c0ec80f9148a14f4911842525953c162a885bd093614d405389111e0a293caba8f0c9e0b16f45198d95898e081674187f10f5a081256ac3890f4f3e1c4bf40f58b7a28cc48884c701ea152c3d487a70ef23a1487c93fd2572042c52285e32a3a4d6207ac5bd146610bc4fb897f03ce3c1408590ac814f16f42a8849b0a6a29440538a4d01ea293c378c5bd146613148f187f10f5a152c2de8a33098a478c3f387830d9a17cc2f585f1070a217c431842f13ee4364504845f1b2a527c25386f10ec23f5a07ac0a7149a16f42a8849b0a6a28cc75087ff100a1de43d680f5085e2b544fb4ea194a216f451993fd1eae291497683291d652b562de8a332882282425f90f90a9a042c0f1910312fd03d62de849b0a6a28cca208a09097e152a053c1470b7a154424d85351466294442f886301ea3c3452784c5070a478c36687e90fce1fc415a87790f061eb4a208a0908be3654a4f95250a96529425481bd01d600fc0688f97014d03d62a88a510c9e2b5450480f51082293a07ac5bd146612fc307885f10c60e146ca91e30d9a527c1b687e90fe20ad40de8dcf0ef21eb451e95730a96529407a4ad58b7a126c29a84f90ca2434c78e837f27fe13cc0ec853d08863bc22a8c5511222286456a8d4d149e3a842de8a33099641427f7c39109293a86750897e9e3f4bb41928f1e9d432b542de8a3314a20b747504f1f867e0bb48494ea19e161b343f885e30f5a41c4318455192fe16f45198ad51432294416e85511a9a293a2a8c1e709a23c2c36687f10bc61eb431884290aa12b5650c8ad5147a3a845278a4d14a216f451988611e1229149cd85eb1e3e132c2688a0912224294235838f0226046c8398ed29e1319fc5a8c57923922d442d94ea18cf626245268a511d42291496888050f5a244433d85bd14663bac34e81e72a463c245044ea18cf615e48e492cb16a30b1c3894ad5949a28645a88a450cfe3a842e28a4f281a480c56a832b0cae452c0ee8af521ad3a865268b51148a286433f8ad50cae15bc2de897f21923fbc2c482d506da1c4c98c930b07320ec4a008ea0a1932d445228a510f623a1435686a90bc64c649764ad595aa490a7f7c5bd0b12162c1b6821f1fde11ac86983ad277a12e27f7c97f141233544fb8f8f8bbe43225a8c5bd146629442df92d10bd615c476d8fef0ffe200421687b30f6a43ec2c485ad00823ff40ff94cd0eb116f61b28a4f222e2d445268365149e294433c8a450bd6180c33d85bd143219f44f18f8f1abe1a5c092832b12213e3e1b28a4f16a229348d78365222e293a322c33f067116f628185bd03ba3e3c1b28645149d3e3e8878ffb028607d40d74d7782063fec249436586ca29423a3d12f0d110d965a8959906c91c4e212860886cb2d4452685bd0a1620ac2f58a451eb61fa43c991df067e218497682ed0672140c0c0819106ca289c89d8a0886cb1a0412782ed1f1e) (q (ReplayFast.packedGroup 6 0xe9a71bc6830972452c32c8d4286f31bfc39f83789c6b13fc24c44979cf6125a6a1cfab253d24865598920968b2d14252849f1c692d1671b84a11c852d0e5978b4516862d048d18b229a5734646a183511a554ade24089b886f7120401f837aa547196c91ec47b24794a868ba847525ed4a460fa8503035d48f623c802ca03b195480e52398bbe2c62914c51d2761363e2078615087135c66cf8d8f0b5235c259ac56d03a6158a586c5770bca509a573ce7f166a2c3425f8ae6a43f13447ae51d9851a539a4c6c4c11319474621183ce8ffb02043fe423f83fe08fa8a4c49f0a313e8e20480d122923e8a000c2a50196000436951c19472147450951b587b21732743ce7d1d0e464a6c9d1b51b26150c9e451b58a8a4f228d7c1110359466e024839c9cd311cc25b4df1943e130450749d19cd2184c6f849c9a776435a4e0c9c913a216fc4e051879d8a1462110ce2b1b4a383c1108db8969b1a8c34d8f20968f2d1c5a651838ca64b32851c5dd214615f48c6477f86e61dfc66a4d3b893a127c69d515b8ca6195c2da512f8132177c98750e588461b8a84ad4e90caa4252864c66d0a221ab285bc4cb22d9353e1ac8d4ea14b473c5254cd78a5e426a61dcc3b02a6335a61ac1511869428e2ca9073046a1672209c08109ba104c3c6508b845208bc016505188d6439a816c77922d9407608492229f97133c8724f65966a13345734f1f864e456a783c44d0c6d3b6613083229dab0ac41568daa85b70b5416d4c5d8f423172769c23127d539de3d08d169ce30404aa74e4f88ca14742534a83936e19dc54147fb8ff60d3c76a411b96362cb2089c113023600b22a5c1b90a95374e3369596918b06e44624dcf806e510a11ec2b10479371620a955299b703449144c9b8cde4ae263dc661270d2b7e04194e095ab074c80e471f804e1c7a0fbc58503ed00be2c2802e8dc3070c3704ad187b25532528c5df2b5529362058ffc8aff19fc2bf4a4581ce393a51ecad115bd28ce0188dd2944f059ca5a4a19883637124fbc42324d5228e0a688a2913f127444f484f80ce213a339c6850ce516f62eb85bc93c71acc94849ad88d6534a488c661230d218e031948a90c31084a04485f85e24b9a3d3c42523b11ce60e9921e8e3f006c4d645298cde14a2378c0cb20811ae60a693b88ce71994339461f8996511a2fec5dd266d17b617793908b7b1ac48cd45ab8c0a09c2028c0511e0d152e06181ea8a330704a6443a38e021c9caa3902c844307fc8e0872d0ec21c9438f85a9082e0e8c00482208a2b13ac75d451382a23d92287c0c50e720222233c6512471118e0e586a70bf910b627f86b30ac508ee08e8115244507a635a934c81eb0dcc26594f2814f029c52785bd1466294407a86f1014e293c2de8a3303d2131426584d114322b5450441e994a207a42de8a330a9a029c66d8a4e83d3029c52785bd1466079c488842d14a208ec0f484631e3e1fea231ca51014e293c11d80f50b7a373c519423b94a2118c0538a4f0b7a28cc50c8517047507a62de8a3303ce24440f48a3d014e293c03e85c1148a03d42318a09260e0ecc97a847306da278c3658a2688c7029c52785bd1466079c4888ef3143210b45288517069e1b120f4c5bd1466079c48881e914120b3e2838119214507a61678a1903d229342ea85bd1466029c527886108fe08ec285850d144e523475742cf885a119c52282cf0fce3a142de8a3303ce24447798a0908c61de40f48a4d014e293c52880f50a1e422c4f192ed290256ba287c45d0caa4dc424144678b7a28cc0f389111de628242318779085a07a452680a7149e4e2433f80f506da120c22e84b288c710b40538a4f0fd24c0a216c5bd1466079c48880a7149e1314265905114310b3e0538a4f0cce1a2a0f4c1e9085a144c231850f03c60b3c2d544639ce2029c52785bd1466119c50484cb25c616f45198463085e27dc21487a68a27029c52785bd1466119c50484cb03ca143c2318429085e27dc289854d12fe187c3d445138b7a28cc28585130a321ae2287c5ed18f510b60538a4f0b7a28cc2338a09099610b42f6854b0a16145428786b888c739c40538a4f0b7a28cc2338a09099625fc42f843386a64a8a0f4c0a7149e16f451984671412132c21981e90bda154a167c2cf08c625fc42fce71014e293c2de8a3308ce2824265868d247a1fa4214842f0c3e27da231c0a70b7a119c504860f0cbe25fc2ee846308c2289c27e8fca88c7029c52785bd1466119c50484cb1ce2118c522868d0fd21de42ee92eb090517b673880a7149e16f451984671412132c95045ab9ce2029c52785bd1466119c50484cb10be218c7a585ab0bda4a8463dc463148a029c52785bd1466119c50484cb2a4e56a22f6c86310be3d2c37486dd0b5639c40538a4f0b7a28cc2338a09099628f42f68429085e27dc34687e90f4f25fc30fca3d1ce2029c52785bd1466119c50484cb256e42da2f6ce71014e293c2de8a3308ce2824265855312fe1ea49b6808d13ee026464d45ab8b7a28cc0f389111e9a39c40538a4f0b7a28cc2338a0909963dcc03e8c7a88c716f451987a70b5607942f681e908c517b62de8a33014e293c2338a09099639c48da87ef0d9239da2d5c5bd1466029c52784671412132c73887a70c3e27dc8da87f10f5a1fbc3df8667085a17b476c854b12fe) (ReplayFast.packedGroup 6 0x2c41a5806302a612846378875116d18f6033806500c631dc0a9863c8f5716fc432431980b202cc2cf80b50c16019c03280631bbe1e8418c87ab0c7a056c62585a518811e8605980b10696167c05a860b0032208c41388130b7e17ac1a18e48863305440a7831880b3008402c88dd00c60ed421483b306da202c477846711521e82405d59111e5008602c802110d51eae03380651a42351c2d28d568043202c03183b507660e2c05480b508b6445c3279119071e0064a76884b1062203c261806300ce02a405983b507660e2c05a845b222e193ca7682e304da0e3c00c80212502197c03287ab1879202e03183b3071e016423387470f4302c400c80a903f6214c03388251136079c26688968e8f1e84786458f9c92372c2d28e3a80b3199c3a3858f108a170c34487ef0d92018c1da842900b24e9446f40598e8e199c2c7884500b2170c416806307660e3c2cf80b501660194a7686072296223472c40598b8600640338063103a202c118882104da0b3402c458f8e8e199c00c80630b1e1fa434583b3161a119c42984d1103a0e3c40a458f8ef2163c3a3836d0cce00640318887103a0ed4233838f0852214c40a84cb1d9e3b5c41d8816910f006405880a908ce214c0fd84d103ce221c63a48979ade221e6c685a51b2d211600c80b50152018c41188d907660ed41b6838f0716225c22d84cf0d161fa43bc92131d9e23044588527226d20ee28591368e8f018c4c783b28b1f018c1d9431980ce018c6398c5a80330c64192801888cf018c4cc40598cce0162175c5e5014d01662f2874680472d146a0401985d6211400c84670632018c1d9883b043e0cac17588ad06da008c4379062804721ac3358023110e163c42b402391c6163c46a401980320c64233802305d622b411b8263159a0162456c84500c64622443c8a511b121be32a865100ce16e2233c86f105a0b74233486f85d602d4054806500c6211408c942d02ee07d422d83b488cf019c031826c85d7016423382cd08fe0bac41644878bba3ee2233c83b00c6121c233886f03c607d41da8853085221ac3358b0d210d21be2438467107654a4429806500c605dc1d9810b06da24b443540598f42019402c8d17097515461a190f6890f1544243885306320cac23f88cf08be0194031886b2afa1fa43f887790f5a43e4241810b06da05dc83583ae890f0c64195806500c607d40bb810b10d6117c03184c123c61fa43bc8d1f090d1d263a483548aa3314c41d866b10de22c42a888ad116e0d0c0338063076a16dc21485e30c39154641d866b0b861a243f786c90aa2348a437c66b016a02cc033806500c612ec8a5850b1cee149c4378689076a0ecc8fa84470a72182c42d85c31b9a221c46083bd11d121be3f38e8521de21ba175c06700c60ed4136844704620baa629c46710d524b626591612551119e19583198632119c40748a998ba0162233d497108a3a8c435831908ce203a3d5c063004a00641da83b3088e15642c9839c88cf1eac23388528f570c6445484cb0a8202c405487ab03f635f23d5c54100b2132c03284bb23aa142c08587aa9153078c407806500c605f2233c06500c607d40be431980ca018c0108019028e0c6423f811f12590c66751886b00ca018c4228c4d016602c4033806506320bdc1a584670487090c6994467816602c418c82f706960194031892d033213242338c530ca6435a233c06500c622dc631834302a634b218cc83b016202a40a3806500c607ec496819900ce0c64233949d067e439c9ca935306da0e3c7a784c9115222b27a7c0651c1e34cc6b4812d094a52b2446c4cf09922232784c4a11b713a8e34b920300b139660338e58961b018c26583b508a6214a488cb451a7d18fe2b885bf0b1115fe27f909c8913132478543e180a64f3a0cbc9850a1615fc1f08a2d0a6211cc84c83cf077213f40c8836d10de0e342ef80990716029c9dd81970362290c19e914104ea0a7c826821f21950f8624d898506da136c1f08389141e118448887950ef6484c244810b0e0618fc74c49118132142426d850b09be13841dc81811f1645f231fc0990a12485c0d98ea30aba48748be43e1930a142c1b689fd07c2290c32f85dd071e283c0538461077a137c3ca877b242618fc52a8b0d1e12292a31fcd4d213e295c2658a3887c327f4285857f130a0db443783e108ba18fc2308a0f0a0e124c1c89205022a4eec1418911067a292c0c0819f014e5164a2f821f0bca401a1f0c9fd0a1615fc4c2836d10de0f84507850708d6124c1c89205022a4eec1418911067a292c0c0857109c21e543d780a70b122c342e08a551a9a295a1f0c58513fa26141b6847f073a024c02a80a7077a3d3c2b984df284e1e5c3b587c307c241343088275200f401c52a457f930a0db41b1837f07020df41b08a0f148627f484c80a7145a0ef42b9846109be509c3ca87970bc61ebc3b587c30afe48c41f2904d14aa087c0438275200d15fe0538b0d0afe292a8eac06300ca05ea8e0c38b0bb5436e1c78eeb0d361a7486d51b5a36a18623e5c3db0f95060e8fd81828c5b1a7c34c862c9beb184430b8df49cd74bcc8e08a209b371a6435085629963366c65c80d31961366e06280c71bd11bae6cd85491cd5003e375800f23a9323e03f8085191d13a62748421274d4a7eaaa812a9f47151c7d14fab882e)))) (q (q (ReplayFast.packedGroup 6 0x904340824f25ca242c50184891f163d443f385e3134e3a248ed8a2086370b4c11d8241063e4b944ff8f8b0636178cab8431f8c3e08ee51c8a1f0e760c7c120957d0fe21eb4a2a8681141e245c3308f5103ce5084516846d0bda08ec32d473b934a0c9403e952b05ba2612393c50b2afd187e12784c51e161f9c742955919350c7e18f8aff09a2252218fc4c525bd0906169824106360c2419f861f1cb2187c50f89171472079c78b8f5d02164d64735431b849e1a0446c42d39f362692120c9a51f36187ca2a824f0d02167c30782f71b720c6c6f5952b054a01dc120889b0e4e0c7c39d8a271afa033c169431b849e0b744ba8985063625e27cdc32500fa54ac78ac2dd01213b960ef80bc934b26947cd4e8386fe00b273dc3251e29269677289a51f35394641183b6934b269472885c514353946728824f134a17144898e830fce3a1448984c90cd21a0417688d914aa0cfc4d386ab0d8a28a42f1850b0b6a19548474e519ca239ea7cdc3ff134939ee4d28e7b07fd3d7e123802d06fe0eca18dc68106353d46283865911363d061c8907486374fbc32b831b063e0cfc09094d89cf73d0473d89a50b8a093c3408f5f1f16178c7a84f8b8a0e093c34085b51f1319547b0c23b09253d7e4d285c51e9e3c2c3f887ad141628d450d89130a2e43f27a8cf4f1d120cfc46c4f4f9e9e2bec26489549e9f134426289449e8326942e28a549cf70c9403e824f04de1a0473d945519ca0242783c8231de126964d28a3e9cef04e46a149a59cee2694772c683049e5154970931927ee51f4978802d0e2601dc15e83b300aa09b2757c52726a13a8e1bf90e69c9f14743348e850f0640fc2d08e4e9d1b1324260892e9cf70bc4a3c49a5934a53ea73bc5c31475269651f89a51ca2243412786811486236419f8e771d12179c1b24e7789922852734d0e3014d236617688d90671394619281f5049e01f40bf8117022239424d2c9a5145d23669e8832284a309449f745ed8cc211b42f6849507220e241bf88d8963f0cfc1c249a5934a28fa00cc115003126962e18a3b134a0c9458f84cb09a21314497893f1ccb141c73d92e0963f290c1768f0b0fd21f9c3e38e851cca0cfc103833704ea4b8498c856f0bc6173ca6d8b1e9ccb39a40f38e64934b170c51d89a50d020bb41279341067e39dc26584d1098a24bc49f850729ea39ee11d90969cef39940f38a431cd33a2478586131ec139964b08e59a72e3a224d2d341067e093c8d4868105da0c7c097945500fa09bc67289c3070a2692728cc5d27dd217e42f93a29c9311d462d4e3b8fce3a143f487c721de142c925924f04ea0ee482680a69c6f175c7834e178a4e39a2703c6b5089a14042b64ddf813214240d84129824a04a240cc5091031376601a91f098d734fc635814f1b0d372e75880909b230bd422c4d8d9042124a6bac0cd208135c60e78142996b35c46ba83db07b232d26bace0507be32da6b8ccb91c2e0f7470346458c8a3e1a6b7c2492389357e0ed84bc9aab2bd4a58449783ae4f1200cc019092d353e00c92449a8f006493e4d43803238da6a0c0192545349600c923c9a47006480e4d178032350a67cc0192541014600c805099cb006484542db80320b6a089c019022531e600c90a2939300644e4423b803208ea63bc0192a0931d600c8f9a98e70064ab64b2b80322caa631c0191ebd317600c922298b70064a2e4c5380323d02628c0191bb1312600c8f509883006488e4b4580324cfa586c01920e52b3600c92be9333006467c492d80324062479c0191ca123be00c8e6491d300649d048e780324282472c0192861238e00c8c4891bf00648d048dd80323aba46cc01928c9235600c9444919f0064a0e48c180323b9245bc01918f122c600c8ce4915b00649f348a98032481244dc0192529225e00c9432911b00647c4488780324eea43ac019277d21be00c8fb290d7006497f48658032463242dc019234d1d6e00c875a90af006489f485380324492425c01922810b7e00c82de908b0064824483b80324192418c0191f3920b600c9002904f0064802482580323e7a05ec0190179208e00c8e8c805b00640164821803239ea40fd3d106391ee62868f5c81eb0dcc07a86390c761ee42c4481da6da49d2407c4cf101d206604c8d8903660ee49ce48178bbe026414e48158bb25582409c3bd2329203e9b692e29017206484c47ab8cb242623d0c0d905c51d1e0fe911e8c7b13e44ce45bb831a46ba233c2830a120264233836306ce40c2233c019288a00b4199946a86330064925908f050648f205ac0f7027d02ce96a813e816300dc6a740a985ce1f7a033c4c31d9d019627c90ae80c7445c328922e80b30cfc9ee402188160e8200cc021003202cc03385b7016a1822010c02110b5009632f85dd0ab10066010801900c60c6401288e7104e0ecc1da84672922189ca5f80a8804b119c4298021003202d4033806500c600941da8429089201642db83cf0bc6189c054882510de45d49d68816815302c400c80a903f6214c01081e70c7a134426684c70b7518f60318c7518a236346c88d750822355202cc019103e239426881e7241a5602010c05900420c6623387468043008442b80591bbe1e8418c80590166167c05a860b0f56006405880a900ce01946b88e5903f6446431e880b1a4a16a46af480b8166) (ReplayFast.packedGroup 6 0x52fc1d950a1a142170456ccad9099e2582850cae1099e259a530c20514c2133c48c4a7d840a29f42e08a7ea11729e42e08a769663421c2e08ad909962cc2843cae109962cca83ad249140d254668889509d47435c32c8ea3110d41ce2838ef320d719fc2359065ab16425a669ccd308e6523499242d38122114ca3b82d30bfe44e282ac02f12f54126014903188ea116280ec5b70c620934563501983be076c25d4fa78cfe3e9a231c41908c5401e30085b6a00b19fc8a585b8a0072b1c3184fb38cfe47227cfc44907120eb2532c6690cd629b2531c6650d5529761a190e294b710a486f4a5994ba29645328a632452296a71bc6b51c6d3e6e07b954a9d570e1c4544e61942654945014d43814e350c2e189f5077a28926e6cac90b8624d26cac273061a09b21b2c38f1b2908161b2820518e70e3c2838f6b18e612426cad0e71ed631ce23784711f392b76283952286cb081456e85c306ca4c5c503436595ba170c1b282051b2a373256ecc7314160814639836514aa286c56e89809b9b285c525897d15bb55bca474acb8bea3a22456c8650b31113634d844c86cb31cc10293170c062b744568dcd0b86243c75584cf1f363abc1b28a4b13ea28942f383bd1cc2507c5654eab840a4c5c6e685c3140d37361028c73115a2b7498b860306ca291c5058a5512264b142678f9b1d5e350c9bc8e610a162b2e1e98367233126f6176910c915b08146399317115a08c44c085c312f922b61029317115a26f42e194530af6029c51889f51496450c512897d0bba1c7c46e49bd98e62b7449a8c73040a514c456857b137a17742ce88dd06da282c51a8a550e3e28a46a192c0937b31cc4c048ad840a514c98b865f29da16641c98381115a2b2c2e18971137a272c4d9914313892b2e102865f0b320e4c1c0924110ca091ca2988ad07a631cc98b8603148e350c6e64935aa1e2b2c26889349a8727e405383bd14512b7609b82050cbe2b74119822b1a852b7609b832518e6081432f8685132201f456e8f1504de05f435b824b1d5617740d386a49f3b08cc115802c822720840894f9b8716111c1d64f8981fa4a027b5c5990b3a1954a774f5f815a02ec22d4aff95fe166279cc2530c1131ce10285d518e63a3632f909e8227044c9174c73840a17549c588dd003631cc1c78821022a1252639c2050baa2374014801b271631cc6ca809124f20b741188f151e720eac31b86310d3a178c46a818d278e0cfc08580f705ba08c478a85d524f20db43428e8d0ce6248434587e90fce1de474286ab0916283a79cc26d04e60c3446a4f1580fa0c941394e8da29653b273ac6831c9f11dc09cc13909712a4e26584c11525365698b8204963f2194586859495df24ec7134ac38d02180412985b4957f2b3c2628abe95834ffc97c44518a1a2cca21fc451087e02f2551c577284d26962c18f42840b0814551423b8d9a3ce44bf4205840a269411d85c1188625f255bc4ff0cc21ad408c81f51cc615b48ee8f2503692a8e4d28205188625ea498ce8d2a062ad231ec63d156e1324498463d899e13044a0420795462cea102c63d145e18f452182050c7a26941038ac1142a243428b8d94958319843418ac2840f081431e8ef3040e1e1e2628a14840f081477983250c7a510429a8aef1c4d081631e8a2f0c7a290c31e8f151cea081c50a8517040a2432103c63d148618f478a8e75163e081c55a91e3070a1f9c19f8e4f1581081e1768325163e199c31e8a1500fa05d419f8339040e060482a8a2282eb145c22f878721e243cc085812102e93c5631e8a2f0c7a290c78a8b1f0cce18f44868a0503ce527c2858511226a288a560c20715813c567b589a492a32544265892e963f18f411d8a3a8c7b08ec2e0863d14952b0e2358dcb0a0e1a6c84b90251e8204541bf88a900a202448a991551f1118f62e0823b14623c542e0823b158618f4268890e95e30dfc454463d921e079cac087f10f5a42f431e854d0a16145c42a8af08c7b243c0f395810fe21eb485e9395200228940c8863c95870bb45648f5f121e079cac087f10f5a42f47cd8ac3156e2c7c9ee4f9b8cca527c7c5c517142d3d7e564890f03ce56043f887ad217a281c332949f0a1644d45124f159e2a170411d8a4a9e2b269411d8f6b0b823c5451884c5142d3c5611d8f150b8228c278ac9a51ed60c9403e8f8b2756418c1c884711ebe3c541384f8b8cca170411d8a170a2e281c362834f293d3dae192807d1ed61a0c0998ac71de13e260cf829c99a711cc669418ba59213f438f818b21c11a4e05586929ebb013c0da4f178d6a568272cc66108da196a63bc39118ee0eda6f5c391076e011424c4c77808a125257fc25b07612b1e22184570179269e85887fe927313b4350865a87e70fcc56348d985060a62437c347069202f240fc3d3071a025c98747a79e8221ba39dc53d0c3f076427945ed8a0e3e22244c2ed103e0ce2226c6a30ad907a635a85d7089a07a463b8e0684831a8c34e862e8477269411d824f263209048df8601091214bc91d80bc8a5f14bc29987a689134c6430092e10caa093c12092b3213623cc05e8c7500ee115c136805507610c7e18f8905099227fa18fc4c1099e241a11dc9a5049e090411d845328ee0b4a18dd5930982132449c42d38a0620ec84e42418bfe16da11dc31b142608ec169831b28aa)) (q (ReplayFast.packedGroup 6 0x4412533c141292a11c4917460182fa1804aa74a65850608722bfc57f1041297e1198c6694b311cc2939306931b263455d84cf1289270e4ee84cb13ad1fe69fc8fb3058e081a3eec4cb0982284a1ffc3ff147d1b3650d84c9122504c633f917b27ee0df41c6802d026233e2362c5e7167d18361c7948e8c0305fc07b817c8b6319442d7d3f7104115fe1418d6e840f107c3044193871e4faa09ac20705ba064c09a85d9040a1a144e2830503c113c615286d28597075c3fc4193826a3e7c10382dd059618c42ff85d90c6e1a746218135040a271427890730452064c454882118ba0dfc1d8836b04b60f448df93cc89e304d410389c505ba176414c828305f30be4454430584522084874811519ca0be61bf892c8597081c2218457188604d44e285ed1b96180431182cb050608a412482f304390b2e454882106fe0daca8e9530826b04d410384491f0e0df4102917d0a120b747c79381045233940c9c029003623547f680290036064c0c682f513920cf40e8828d036104d610382050d0a062c91d813483170b742ec91cf0462078209ac207138a310c16e85d9040a1a1409a86310bc6062c0f0821f060a0be416543059de22542165c20527860b2c34542f9863206442128fe31f4a0cea165c7e71d0a0b2c0538e8706090b2e1028a7d1592536c53a85c114e5062e10382dd026a18c42ff9477017a54444e28c43040a1a140c4818b05960ed403e89210cfe40641d6819310ea0d8c22c418b840e0b7431885ff28ee02f40c485d90c6e1a744e2831914b2074c1e78361035e0ec403e818a8597178c10280a70596087c1828e890d9a0cfc7358ef10cfe0be2182ca2d141e27f4a248a428597081434294e70b6216bc77882cb065a39ac9e542f9832613c2165c685040a539c1248ef120922b3209ac207188604d416590750b8228bc2658a0485970b2c1038685040a176416e813503c208a422189c518860be405e8281060a492c27e839903223f0417a94bf22f650e2182c205278610a429d8305067e1b14053857f0b8228c45258511144915fe5218acb14750c1646a833708ea194c25942f9840e1a1410285d905ba078411489c5016e0624306824105f20c140ed81d1092e06c463189c323ca54b2165c207026a110c16584fd0d0a08142ec82dd03c2271462183190a7a0c160ef82f88597081c6218135040a15fc34285d905ba0784214830505960cfc73586c59dae1b1451c42cb8bb20b7422180bd05020a6c29e819306760cdc0a2819f0346066c32686a50c460b2c12c825b02f2337c5774305816e08142bf868b0fd21de434282070bb20b740f084430852310c306824105f2125c0858e6b1dae398217cc189040a1a140c9833b138606cc0d881ed22510786a738e79053104d6221820705ba08140f08305203219fc0c481350fb907860f082070886310c342892100fa428c17c8a5989fa065430042f9840e310c29a81e114c21a14490807d15660fcc22189c50c0207b452c821f14be178c735903f14ca1ffc0ed87b324e205f4088825918ba0ecc2dc836d05f244cc26584c5157129960c4833906764984329828d0b72096465e901118d1297e0f6818905ba09040d8828d2a3a54b252cc20718860fcc16e85d9053209d452c85e314be298655f84cb28b5297e0538e6b26ee36a252cc685040e310c49081ed0312271416e8241035e044462e85b305f2132c26289fe83c3110c10389c5040a18040c481e1026a19fc9fb87dd03b6077c25e864b0caa11d456647dd8672064c32c84588c030b74182c0bd0c0240720f0c205040e4cf462189c505ba06240f0833f03b6077c0e8831925f20c143ee952d04ea0a340d882410bc61a2c74487e90f8e29623eec6590cae221c1b591bf075609640be8c4d15dd0c160f081df25f2081c4e2831903a2076c19f81890b3e0b74102868529ce0c141308d331c1e38647138d6901e21f72182c20705ba176414c8275040a4cf421482730d161fa43e383050bc63a2452cc0a713fa3a5c5164305840e310c3428205267a0cb44e282dd048206bc0888c5d0b660be47358ed683c306241038c430b3e110c21489c505ba1764102833910ea1964172864d0ca6195c2d991bf0c4608e484983d10a6a0dac1b683ab03c20a7c12c947283c34cf446381e102421a2c3f487e70ef21d041828a5924263b3c53349c581263c0a4e1ce7923b113c68188ce4832b06544e184f10cb250024e1c19509e5064e014801b11d221d41408193017904d67d38659026a500425d49978b8224fa48cc13124e10fce92a83f28aff199c53242d3962a144495a4207840e08ee32f85d52911081e4c289970a0e0b4c10286850122114c8ac86b507fa3c5c2bf8deb166a0cb411d8ea303222bd40cc941f0dde3f0c05d8425076a0d2c318825f123237e44e1820706862c1a4e1c5c112f924661028919099229aa11dc09108a6265c78b82d30a1608ea4cbc2d3132e270c59891592141270e4cb802f1385265e16982050d0a42bc04884530d6a140c82a88e50ac642740f48b350a16297c4cb85c1126214b441d8c750c624dbc16182c7066e537ca73832d0cb2194c17a823704e2007c43149978c7a43bc23e87ff13661e4c4b889c5132e11848b74a5f840a246453084cf0b82297a535ca6d0b8229aa564c2052115254656485c112a142be8ac8090a147) (q (ReplayFast.packedGroup 6 0x1fa43e3831f140a11f42b985691d2a2804507836d043e0d0c87790e31072142c50589eb2016486c1de8bfc909b13442678a02909322dc28382e910920e3ca9090e7023a1954496822d0b352126a9192e485d303bc45b85071ce2132433586890fce3a143f487c70f661a1419683fd05d241444d68aef06da0dfc8d588871486443451d42e98cd603bc34487e90f26299c50a89ed109221342b98e610ad23a5432182e905ce0db4020836f21ce434c35f846f14221c3c1e983bd1d1e449c6974e7189a219ac34487e90f664b94235849106da46ac5174e618d121fa42b985690fbe0db473048e9850623a263dc57918f5363e38f819126c91a1e34387e90f8e26046c78a0a9cc311748734d8f903a363c4fc4e199d764be26ffc11d022a2c3200cc507032631e41c7857d046a006224bc18d092e27226fccf87116245f26faca03103a27c26b4cd6913fd19163228f8e9b9b19fcac54da58c0638aa6c7ce930ae64e346bec21f1adf0db441c4d698f8e03bc7498573271a4db410f836d13da20e40174d43958e18da669c143221e5254a574cbb86da46ac4864c8f90420a0c8e24505a1b21412404c0c110112d4633f906c81eb132c07a4a8381a6363a52fc6691505149620685248417082c52f49cd81a227325a6c48d1f112c6627e90aa933302bc4cc4ad581ca2b5238fc0290e3d2c1e0408c8e95ff0c547384acb80c23de239bc02923ad03160628736957f0124ab245058a0a546a404c03d10111e760e2879c957300dc81e46f582b21bd2537c1bf204114960df852494bf0074a9d49658c7a25924e8c0d729c527362058ffe923319ec7894839902e20e46c448b781de1a1484447f9aa5a2d42345c5df01321a2a365c5d916a51a2e1be8b188b87007c04b8053261d16eea96937a8aff3a9c255c0530739128e41d81ae87ff19fc2358458844315b449041e1824a12ac18141359bea2742077c0ef026a08143428221130208c42be94ed239e2944a4785dd0caa195c2bd838f10ca07845a58a0b0e3e0634623833d05160ffc03e81110b764d0c13743ff8d0a0cb4489826f099e0eac6d28e1f1c3232ec01d9538844303bc09a82050b86088416783ff12fa15f4a768a51291e15ec1b6886502221c7c25181f5123205fa251ca07146227843658a2487ff4bbc8e780910a0607d43fc817f0222237434d8b4d0ace11542208a6f233e064429f42218b8603bc09a82050d0a0cb41ff83650a06128c4be82310afa53b42ee86550c9e078416a860304aa088431e914b2b1612cc57a852d10ae06ba251d2ef239e297c25182f52396047c1c09595160e22da251d1cf25de15e42bf93f11d9a128c0c48191160e0dac32885b9049a208c57f457fa39e15e41c084a30afe3b2c0c688648aff0924135826f043a0adc03d82e289474e7c7ce43ff840a1a1419680ef026a0244118857d29da473c528948f0bba15ec1c788651b9a1c7c6238d431c3103be55c813507fe08145658135157227344c08d690afe07d45058abf19a6286c260868b0fd21de43c99525094603ba6b4c135157226041028acb139a35bc6b48a0b131a334c34587e90ef21e4c50d80ef2a4a55cc08590ad13f135a610289e512261a141968d69143535be09a8ab9122608148398a0b0cfe2734267868b0fce3a144f28a551d0e43bc2f1850b1bfd334e09a8a3f157304d4a8385c5159608144bd8cd3142a19a46b7857f03ea2814260868b0fd21de4a92810b157135be10285c513be285448684c9014e2aec5214d6994ce26d2669c2050b8a2b2c09a9073157e243450284cf014e290c55d89de96a3513c19b4a6584922992565c135040a2b2c4f28acb040a17144ef4acb826a541c5658b5119a604d46b4809090330db440c4d698cd615fc51a8a0b09961a2c3f487f10ef21e4c3d68cdf01de352c08595251435352e27e91cd2156078c049854d0a160c62077c0ef090a120c085836d06e627e440c8a2899bf132c34587e90ef201f477883b308520db476b850b24224c1a2bfd3ab20c60e441bf847119ca15fa669cb51026a28fa633d06f21c52d462e28091159628bc58a85c5014e285426291e30fd21fc43bc87930f5a2cfc502845f1d9e54941b6810b16a2288c8e690ad03c6549c4f94b518a1a20646a589f2967f50b4a208b3193e645fc5114b15945e01f47798ef1076610a41b6866b140a132c3658ed727f6288a565c1352a0e19ac09a82050d0a0cb458a8091159624d434587e90fe21de43c987ad147e28d448981e716622cfc50d4b318cfe24d451a8913141643f42858cd3145242dc230921302160db41b9881913f12b2e09a8b15040a19ac8398acb0d161fc43d68a351226286c3dcc1e70a9a1ee4285885514512c5610285c5012228bc58a8b31121a1344342832d03ce285459fcd7d1ae226d2598c5c5121a3a6c102867f0fe21eb426881e7140a549c2a689f30a16177c04c8cd3261a11845114b15921a28bc2689073145e079c50a921f0f72142c42a8a2295973d3c2e28aca960f15e4a0d83d115fe108c2db4aef89fe41aa565d28b28952b262f38c9a957f01f40fa85030cfe3bc409883b308823ed49218c5d00a63d7255dc5e71d0d1fe63fc867f16a2437a55cd271221e4a420bfc07d0a0607d4938817f221e50ba53ec19121ad29d62fa8e8694e723ac82d88da94db49b40534a6b8522) (ReplayFast.packedGroup 6 0x14744ab48d99dce2c3c4ab4897a38e491a40ece151b7e169471847fb968e36923eec4ff08d6425c33d958a8eff16fc2b8877e8e671a0c09b8e1689bf2c3444d91b284131c8c86182090ac9126658284c912c10ba623682e906c213ca0c1d11518ba2d120bfc6670cca421a0bbc6690cca24ca00cc0a702ee25bc24c81830032111c95640198932473c0bb8019030605fc07793c30d121fa43e3847d13ca27544f0940b13b5006600c9159030505fe26f818302ee0064077933d0d121fa43bc817f02162764a9289d6893303bc0bb84df0e66277c4b784990cca27a2399c9df131e275c343c37313a9137e00c81831de623620c1c4df0866060a26fc4df02ee270c34344df89be060a343c18302ee03bc34687e90f8e1ecc4ef80910ae629a48d541838d0e05dc4e1817713ba03bc0bb868d0fe21eb43f487930ef2024434387dd0032051c39989d513ae352c0c189da8e67024408589d722da1ccc4ed46878d0e1f760bb80ef0fba277c4eb89dd01ea27523eec0191de605dc077933d13b227744f484c50a2e1fea335c4fd032226720bbc177014d137ea16801882ef137c0bb866b01de1f7226fc4df14a2207240cd16d2426042c40c481d89be05dc077866b0d1212643f38e85147e503c52141778032137c4d6801909be207426f80ef02ee0064335849913463bcc2eb8897140a28bc9618a2294eb11acac74a6d8ae615a4534cd7d22e5225e2399099112e0e6240ec9a301211f7634487e71d0a2614a07898089bf00643ee84df14ea19ac07789851302207434444df82ee1f7453a84df0cd603bc34487e71d0a11f453b866b01de1a243f38e850fd21f1c5349193281e473c5364a6994aa28b41de91912149137e077801902ee3bcc53a84df0cd61a243f38e8514d229de4fe940f13f129a633586890fce3a143f487b32a2a29a4a078a3e89bf137c4f54a758fba456400c4a698cd61a243f487b32a2a290a52dc275059a4c7240ec7e71d0a1fbc36485e7103a500a421c5e70fde20ac364881d8a16296c30c47dd812219ac3ee801902ee3bcc07786890fd21f1c3c98843103a1ccc8e790750aee29a42658a2108c20ef49f087df26ba174a534ca01077a494c507484393d6132c4f8481d8cd61a243f487b309be132ca8a8a2e89bf19ac34487e90f8e210c50285730ad23a54020836f103a137c500481d9c76283a3eec7dd0121137e1de9407092d060e230916d24264f841de84df007e03b40e2818302191f7640e81770fba006240ec01902ee19ac0778a6914ea207466f89f0903b19ac40e8b1494eb03bc53b89f514ea27f253bc66b103a28ec53a8a4294d33bcc502938d06da45ea41ec2df29f202f23eed48f07260e042be88ce8e671c7c63c44998ae63a5410f856906da1a243f487c71071125e82d8af3209a0abc399418b91aa125c01641778316126400c8a6902ee29a433580ef0d121f9c742883d098245643ee8a1a94d30b3c39e4a5d950e131454249a383ea381a0c5c18b134603bc00c8a5d0cd605fc08586890fd21de44ba952512e5297600c8499031617740bf811111b9062e0c5849908672944048418b812212640c589a30cd603bc34487e90ef2523c1b68a5d1d9e284c4f684331435297650189eb0866282a4d6c38b089241f20c5c4990d0a062c0484433885e10ca4d1c4990d0f0b3c00c4499803203bc24c8687134628542608a04934719ac34487e90f8e1ecc2b985691d2a0db410f89a3098233544f6883912e9268e33586890fce3a1441ec73d22b2282c3eed40f1be11cf63ee89ff098a280a343c4990d0e1cf400c866b01de1a243f48779140a2854a92810b02fd1a1e39e8019093219ac07786890fd235a40bf810b22b219ac3438abb0d121fa43bc9525141d1cf624c866b01de1a243f487790e7a20f451f8a2f142a28142198ecf20aa10a4217836d1f0e27ca41ec73d093228545028a2f0cd603bc34487e90ef25494085845f0fe21eb43c980910bb2352c9538b308e7b126433580ef0d121fa400c81471ad23a4c10f938d00820db43e3905b0ae61f9c742877920aa20e46fa90cd141e117c40e83712a4a1cf441e8fe08933006446c866b01de1a243f487930232141c24c836d0ad2285459f8a2e91b304640bf4433886640d245bc02b05ba33942ec88d8872b13ac0ec8f4682ef140c0fa9063023206d40d78e63221e0e6c1ca8177104215f4a3a42e988da4dac3634019814e0ba400c8900909313fca9142e9916e133c174801913ad0ba645b80190992141c174952313b10ba645b850701de006426484d105d22124828836d131f277ca6a89e8909313244ec42e994ee29a48359025131e29e200cc849116e133c174801912e50ba61748849803223d2174c019116e132426882e9109213fca9188b7003213244ba484995ba268a00cc66b116e03bc342832d0d121f9c742884900320c7c48b90ef2326142c2f185f52456243a496c9050996242a00cc66b01de1a243f38e850a0e24b44d6890d0032244c52e8916935b03bc34487e90f8e1e4c2b985691d2a0db410f8e6320a2439c8698839292a241c237890907a6240ca6883bd093e34ba496c66b0d121fa43d992e508d612441c78cba909324b432f88b70cd603bc34487e71092213428184cf1d0a48645078a5d141524b607788b710921a14196884d099e19ac34487e71d0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c61f4c3591fa30d461b4a7d94fa14fa593cb2718d5008e69d80229877151449e494b929630ec0ac814d18893d3e0da8f4f03653de6a08833898c334ac1a8814f18c1041ea2981069ed713f455d4b438cc201dc6c682470926217e328885e954b009c00d8236840736cc20a8dba80bf017c10142ab954a2d0a13cc4210a75080e10182ab04f112561c784950b293d96422829e9dff144477f916c9dfb3bf485e4f5d8a16509a7a7c1cd2b193bf677e916c9e271a0c7894f479b923e1a1c3c4ff022620841c384909e7713fc2b64401887e1002774cee922d93c8633690f29a2f16542cb80551a2d04e6a16944102713be67c3917d06da0ee4960485190a255ec77c4f178cb20bbc7a082f89e270bc4a3d4f03a37a0f4a773c19b05353b5e17c8eab823a3fba42fc6550cb2217a752d28f0c7d11162ec86b505da18dc317844527b13a8e5298e9b8b7e29224d3c9a719353a5e79d863e9d2b28dc9348a0c95d72ac41b98aea9d1b13e47464e93916e00b2746c46d15752a4e1768b1694bb2a4c52e4e87a58a029a73fc629080139d621286309cd30a0ca6f4e51812e0e3491c4b498cb23d023ddc7bb0ffe2d2202bc093045e01dc1c8811d00ad04e69d581191de60e4409c4e3b8a063c8271ccfed10b5372604c8509220637240d84095812a0e34a9f4e07831a0cf2519cf6914652b7656e93d68897112c3e04dff95ea12da6e4c0f9250124b69649281261d2136426892c9b8303dc9b2491d8d0a3f2c48e4d93847216da6c7c33905ea4d926b5ce390b52372266bc51d2a792d168288b452365311e3f487ef0f8e1b248da4b49a5a212748f64b138cb2439a23ac65d08e92c3e27e8b0e85d313e41744a658b0229921d1c2fd0745297e24d8a5e959f2c4c86d41758cde05d20f0c67703c1128e28184a2903f007c40f4413838a104a231c2b508c52afe0688ea494cb0bcc5324a619cca41ca4fac50b1b250e8e15883a293230dfc55f4835906a029a41ed1ab1b8e2d2239cc4fd1b1d122ea00853c8413179c8da417f93ea0dcc503413983ea082481c410980324c5c083c739020e0e3c71d41078e72523c39c80190212041c09c80ef18f2009c730833f02fe1a243f38e851cea39fc7348a6082131ce4a4787390272006417680ef06da31e4013818d1cc20cf419f827529d619542b78dc1021604241878e2882731ce408380190d0a505c63c86550cae193c245818d135204e4490448b820e1ce463c871f28c60064077868d0fd21de49f5836d282e195c32a8c790bba39840c6833f06920d1c41e8ac713523c4416e90c50c621a742f18f35035e3a2c085848b27922b3a39cc1070121092e0499412820f34340834111862609ca083c24b020e044400c831f0cbe31e41dbd47d2481041e00c8107049738c4088801901de1a1439c899105f60bb432f86830b3219548a88cd7031a2c3403b83b71ca22c6c125826c8e7304443428c4705f60e4c00c82ed0cbe1a0c39c8655161a06348a8473980321a0c623839307020bb4281865f159a490494093d303122374123869b043a0a141998d6b23721ce41914c47803203bc4c8c9910ce61a241768dff1309044600c80ef1d0e523c00c82ed01de38c47438e8d0bba311c32f85030d4a180c63c80271cc20d241a388230222157470341119c62006417680ef1d0e31e40138e61067e063419e827506da140c0d7810b1b8215bca7541078a0607d463c82ed031a0444097810702113a362818191133a0cf42cd82831ce20f846924e89822e3d72743c2ed130a1a346ffc7e71d0a1fa43e3897f221a25f24b0c9610ad9125632a8dff0929137e1278fb287370e6c1c384de9ce33e443af84ee9cc30e4c1c088d49c934a0c7554e3b8a0e166c6ff91f69c63175474643e387c61f3270bc1d901792b762658adc9c0f1594213883a9beb4f6416f86309b831a343f487790f8e122c1b585cf1d162b926d2c0ab23d52c8e591865a968322341da4b23843a2082552caa516460ef45a04a6ba80a4f92026c04d14d535f62ec883c9aeb0ef42c64d238cae348a6b5c8230ad935a66b48aa09a374cac56b4c579ad6346c0a78c569ad312fc54d4d5f888e3a726a5c261076934de284912e9a5f46f42014d0d871e3daa66fc3731fe932ee1b690e6965f2b5c2668b2e989f00b463180f7096d2d162b790768b5b15c42d64b3f86e64c1466a4b3795ea435c0ed83389663178c8d24b27964e056c0a88c44964f313c0a98d12931b0e34aa04987931a261a58dc0e71e4645941714b1585b609b2587cd2509dd2b8e7148d8102a234da53bc0bb261111d623a936086d729dc9638ae2844f168c2d08dc084471944327836a800f088c0038226961300d46ba4b05815a02bc3054a7795d24a7457242d385a629da351ca4504e113d627b933287d713bc27a86a307d64c7caaf496b8b7e25aa57dc0b701560b8a577c6530cb2077c6af4add899e2562362c5e50d892aee9c184ee950f3d944b54a859a1a29a2169c2d3164e14345844a7785a62cca08dcb1b2202046c2868b1094d34aec724802c9387074c79a49ad9b72054c68e49a3aaa23dec0608cb8931f263c2d185a51c29263e6d985a11b7d0fae1f5933092c310742b34135826a39cc6f986151ccd24ce2f385e51611236646c893280cf19bc87187ff0ef2019a4abd4cf040e1592499cafb166e) (ReplayFast.packedGroup 6 0x36b418b86d90eea498c30794cf095f0d446d740519b7203846db80511b6212bc258d07b1b6512be55f800922ba3162028cabf001231648ae8abf015e0c5c05685f91ada215c0048c591b7203846db80ab17ae051c4d6815919de02d407b84b1095e3a9c028879e957f0c5c0708db707ae0f6c1ef8db50ebe36c22fcc00918b200c46dc831701c236dc2a4955b02b61b4436a86dd0e36152c6b08abf1b6231141eb83db0bf12afe0048c591b7200c4aad86d10dba03848148db6801336cc06a8c9d1b720c5c0708db7157e36c400483d707b61d7c6da400981c236dc20580dd1ada035464e8db9015627343b987711e921b749038cef18a200241d0849b094234740b180b498a3035464e8c45817e022a55fc0dd1ada035464e80e11b6e02fc1ef803d139a1dc436e808a8f3f36b46d08ea31ed2497239acd610bf3530c6da431781c236dc6dd83170bef150c6dc43179b7636cc7688c9d062e35b406e85258a4a34546da452581ba316401880e11b6e103439a80e11b6e02bc1eb83df276636c218bc07f00c203846db840d017e06fc18b8abf1e96149462c80df1b5a185c6de4317862e03846db840d0bf2316406f8dad054e0a8c6d78dab0f3e1dc43b286dd0bee36d41ae83db22560ccc6b045f781c236dc05f808d07ae0f7c2fb479f81c237e46db45f9862e03846db840d017e14943b9843507ae0f6c1ef8db50bef36c41b091d08a4b00c47a68dd8862f01840708db7081a02fc6df83171b5a038c06f8d6d18b214946da835d07b610d47d187730ee237143b285f68a4b36fc18b8dad01be31640718d6d00c203846db80ab18a21e7c39587730ede3d346e2879b201a17e429281472b0e055424d8d2a8f3f0c5c6d680e31ada06fc06f8c5901c236dc20680bf015e17bc2f98c451b6237143b9879f086a148c1eb84db0dc537160558f491e9a3eac6e2900d093634740a381551a55314662c80311ada01fc0708db714de1b3c6ec431780fe01840708db7081a02fc05780ab17ae0aa430a8a83157e1dcc3b8876f1ada3d3436e87632ace1ff406e8ea3039236bc6b08c591a2a3474018900d1b6a03fc045814707ae0f7c09e93d11b620c5ca728ebd18a13b4606c80d504e13a8e62c95491b413a1e8e88dbe9bf31bb46de4def8e0a36e26ecd55b1b71369e24f8db89a2b316401880e11b6e103468a4d4b82b636e2070cdb9017e038406d8c9d01ca35b462c8031201e556a695c0b519dd2e565ca86a490a315cc04c919708522142686c2310211226e10291de8643226c1904c718d3a1a6c04794fd2a85315e140829a911b177c44680951bf12446446917c91f312cc25d84771f99008e0118910915b127445647f58a2e1fd464d48ad913e1d743a884d8909f010c7ea8554848b13ac47c420b883a3b92083c90d122e5644489406784ba098412c820b048a041c1958327115a019a0bfca350b7e28ba033c84f1a5639e462b8a3b148e25f44f08343140e3f1414c817f0d36029c0338691142d315e4278e7916920d0c62b82150c063a1c12a95850542369c6f7946f18e1315e73c823923d2200410a874316960b947684b4993be16fc4f248ad820e0c9c12c8e79042a2d2c32b82f51159041e105810718ae1112122c20b020e096468683271cf2141c10a82f916922d2a10ac245042a16ea686cd0d088934ae486890f0b7e244a427ca4b14aa16fc521420b84c2213c358820b076a31be2298dca84170964427826104ba0c9c7a98e792942082a630c4c3097e242a1d8c6b10baa4302105c20b08a60242105c631058e095410583b0909f041c12e82591a96115c22189830bb20a6473c884f061a06248e14c5798ae041c12e825913061774a4782991cc20c3473c4c578afa260a222cea314810c4e48781e71461041e083830b864a0062083c30b149608e434281071486199c12c80ef0d121fbc3df85ad0bc60974130832d122e0c341898c57088a31849268a5498c30bac52544458bc6199c07786890fe21eb422282eb14a9111648b8a3909a241a4318410784b2041a185c0ef0cca0974130825904721a243f787bf00320c94186830b062611146e980a6888b243c62b8445020e28ea222c6650d121fc43d687e90f8e029c6308a31066e09d476f8da9088a4b12630c4d1217a4f745124c5783c631840f38c571a5637646374fa58d0a08141964eb59d6a413a2fbc5f70785176e58685da9f3f1c5c38687190e0203c428c818709363e7626d853495532aa455692d115613e460778e8a9f13042c0f1812102f13aa691680189d2f0c9c9a04c6781de49da180c67118ce0c0272dc0ef283135a624e84a51aad315611a822d005930f66b48a8e8cb7105461e41058cb63af40828c50937f018404284111e95101634d8404849f06d40d880f9295508ee0ed80b4846f006412785ed27dd011e11d8237008e01544df80908f2b05440a98c54846f083411b45899d2e4b42253c5731d1e50943ca87970f5e1dac2c4861128450e7e326833c86f3117c3368517097e326c4d389cf0ffe200440287790f0a1eb487c84a70a9a00fc3e8839f06f134ee25f851708be396a635c4af09623af214ad4d7052a1552622c3df1d523f5a61fd0630ca21a5261ec0cb054a005261bc033208130d637e8757094a1054a97920a91fb3fac535460b9e222c14952860a8d7330f447e8c350d72)) (q (ReplayFast.packedGroup 6 0x26b462c8dbd0166274c6d740b39b661284059805d018e01fc0e3822b1b76237c6df898f2aba3d247d5422b9b66031c03f854304563e646da83db2a1108ae6df898f0c22118a096c0511ada0bdc68e8db9029a33bc0cc8d611b66128409640d581aa051c0288d6d039e4f4431a80031f01035606a804700a235b40e7814715ea04f4014801b10ea070e53b884a81ab126c02380bf1b6232740288d6d028e1a0c78980d519de00e46de82050456212c92f92591b66070c9fb8d49149236d4211898e8457327405f8db1008e035467780391e26126c0288d6d039e051c3f682ef038736f40018db31a9236d4458804918b20c1c4c782bd08463eba07dc0fb18b103fe6a48db281ab02fc6d880531e26011c0288d6d028e2f5c062802b05f24a02062c0531e261a0c0e7802d06420aec0cc8b4d22aa4022023cdad01aa09ac07f8d1d00a235b405f8db11b7205346778db30942102c03081471b7a185c64e8bd7033235840e080c51b5608344c892c9008e466c1eb87db0209011e0d38b4d0b261644a7686a5008e024434b855d096a261a07fc0bf1b620354001814704d601446b6804917ae073c07081c30b26164411594ed163e03fc11d81fa895f24d4543423b8716140c9f241c3993a2f5c0a380511ada02fc6d880d504d636f40708cef0072073c6d9840b1b5a185c08283d7038604fc01389911f69070e64e80bf1b6236b46de86171b66102c6778039020a0f5c135849b1a9236d41b0920129fd04160638f6281c3012431a80f7023e2d3425a8c6b1321035664e80c718b200c48079544817f32742588db88167103c2068dbf11be36ea028c051038502361ef94b880a336f40a3805115ea08149e8868303aa03fc6a58c59000636e4901815719de0114479811f14920684235898f1e2e12cc41687ec80a3014467781571b7101466a58c59028e000c02280f729560144809954b281a4ebc1bf8dbd040a29841908a49105a263a028c1471a96316407b94ab1b66078c6dd86c700a20eac5a68db71b7a36e42b28547093a02348cc84b31f6e194c19c408d82822bb4a06820525a62ce2028c0f7028e352c62c94ab0a0e4ebc11d81411ca61242001c0b300a236ec0018d6d01c236dc2a3840d017e2afc21a87710dba0232001c0030dbe02ac05680af108a327406e8c59006203540708db7017e40a43e5808b1b6236d41eb86e28007000c67780ab015a02bc4228c9d01ba31647a6900d01f705646dc400380a236ec0cc8d61038a000c05580ad015e211464e807f01ba316401880e31b5a03846db80511b7610344d182a7054636bc1978daa81ab136c0708db700a236ec2fb80fb1ada037406a8c9d00a214946dd40fb81c236dc0288dbb081a000c05f80ab0a8e06fc0828daf01f6347425785210f461c740f581511b7112be0288da71b750c561ef87f3205104160288dbb020a0d446d680df1bde3162082c0511b7606fc0708db70a8e103438a871d0f361dd4291872b0d4e183c2b58dbe820301846d940d581c236dc0288dbb081a000c05f80ab01b2035c6d68d6d0a8e035425780fb820206fc57f8315093604f429081470f461c740f540d581c236dc0288dbb01ae35b42a380d5017e3474ac395190e323d3403c406981e23472028c0511b6203846db806918b22e8480d80b39da23272034c0511b621e7c6b680e11b6e037c06a8dad193a0f7c81486e50eea1f846df8eb5095d01466dc80b300d2316406a8c9d000601443cf8d6d020a03846db8ff30e3a1dd43b780fb06c236cc6da83db13991dbe0708db701661e7c6b6800300a204142a4806918b203547fc8c9c820b06f40dd8daf15fe347207dc0d5193a000c329865917ae00ec01c8da119de03ec43140b38f3e35b402880030cae194c0558bd7028e05440598d1c80d31e7c6b680e11b6e01a45d0876f1a3a06ec0828db88edf000c0288aff1b5e1e7c3b78d6c97431e7c02880030cae194c0558bd7028e02ccac3479f80a2000c32b865301562f5c06e8c590f3e02bc05680ab108a327406e8a83a02231623cfc147016626b218bc1991ad902c638d951880a302c40288db2838736e40a88d1c80a301446d880d5193a00f40708db707be126c52687590dba3142058c49b00a236c40708db718b202c46d9405181c236dc0048050820b152418b80799eea3162028cdb900a2000c03c8c59020a056c4d681591ada0c543948cee80f3000c32986590972000c3298659062a040403c8458820b014424d800301c236dc62c81051ada36cc7c1871b1fe606e40e141058936000c05780ab015a211464e900d0d9e1bf40828d1d0a32070e1988d60820b000c18a8fec80a3126c00186570ca619640708db7015e02b45eb8daf00a232745418d6d01ba215c62c8dad054e36e45d081c31ac236cc622900d0d9e1d5c010881b06ae36d4122810507ae1e7a622c159033233ba5d0cc59006201fc05f8f7a950736bc3b78c5901be0d446d6476f837a014464e80e11b6e00c46dc85490bf3556c18bc6d50e363cfa028c0d901ae36b41a88d6c8013102c6d940039b72002462c8051193a035c6b6815b01c236dc2a480d91b5a016c05f8db308160c5c6df82a90c2a2a0c5d0876f000600cc3b18cef0372067c6b0431780a232746dc800918b2035c6b6815b1eea03846db8db30816014464e8db90012316406b8d6d01b2) (q (ReplayFast.packedGroup 6 0x35b46b080c92ab6373c0dc86cf1b761d8c20e81dd038f0a8405e41219b7234740e48d1d1b6a00246d880171b66206c3ac875d0dba3b0c28c8d610332067c6b68c9d007a030c8fc4009800a005c1d58db918b236cc0048d1d094252fc6da80fb103632743ae8ec3033e0502004c005297e011c00281fd1ada36cc1d58c591b72005c6da81c703aa067c0048c9d1b7603ec20e8120838f000c023800503fa35b46b081b91b6636d420883ab18b203246dc8017001236ec20e81dd017a0a843738121893614f2004c49d298a1c12002cdb91b6e00242a48d6d000a36ec0e9800309620ed2058c425017900260588db11b6e011c09081fd1a3a00240e341fd80a603dc0b0811e838f36e40e381c9894236ca0e3c1211b6607240e081c6839336e46db80171d8e04ac36781c9224631620e4c0051b7604840e98003096104860028dbb008e35b40908413079a3472095c7570dfa0e84009812a824331646db8d6d000a36ec0588db10392048464e41c981a2005c018900d0da21b5436e871b011644b42a583d70e69048662c8db91b6e067c6b081b91fd100166dc8db7008e001468e841318b207240908d6c8393000c0028d1d02c2409a090c1bf1fd100166db8db9002e072424f812118b207f437e823b025635b40029442824336e424f81211b6e150c28580171b6612ec115893d02da35b20fec01703f908ee00b86fd2292071a0fec0cd1e8902c66dc8db7008e02c46dd81fd1ada08ec68e84131b9e316211dc0d1081a150c11d8d6101e2144a11dc19f062a32720fec1c7016236ec6dc8db703fa347424f8017047636ca0fec047082607f2058c003016235b40e9848f096305b40fd448f816235b46db81fd83fa3162058c36d008e02c468e83af082703dc0228163023d02c60588c59079b01f40dd8db91b6e011c00b94ab01f23fcc7cf8d60816336dc6dc854901a2005c79880b10da90a4e4168dbe8477461c526422b81a2151c61a87152a3107f600b81a5203632720e3c1991ac1071625081fd02c63472023c119038e07146de8db9008e36dc00b8db303fa247c49e842f128a1fdc077894683fb12742508dbb1f3634720e2c1152406126c02381c7075a0dfc1c780531b7a36e46db847f002e23cc6d981fd045636d41e78dbd084603bc0e28b471b7d08ae00b881b07b61d7464e8751034a13542a48d6c83fb248c49385c11249071e80090d903f906ae0d5895d12bd06ae2e0896a808f04640e380471b6a06ac86981fc835736c41ad847f093640940d58c9d007a0f741bb874f0eae206c6d941fd802e14d449d8dba808f011c20d81c721a60f34015801f10d5071ea5f83ab18b2011c0018db31b72123c246847f1b6a071c6dd841d08b607f424d85350c3e4f520fec01717ae206c3b086d900e618a46d641c786ba005c24e89b901f635b40d28c9c838b36f43fb85b7131e05660778a48828314646b0412d894203ee7c9900c80a340dc68e40478232011c6b683891b72005c5eb8db12b1e434c328865508d603f442f81411a3a014462c80450bb636f434a8db30b7212844a08997128d01466dc83d708fe00dcaad86cf0da21bf439f837700261f3c24f85351b75011e80086351a3a005c6dc90d91a0236ec24f8906802f01446b6801718b236e40ac8cef033204b46d680511ada005c62c89ad039e011c6db81c70882000c0e288531b560a8c2ad8dbb0a8236e40ac8cef0c6a126c07d8c9d0182016c0a38d611cba104c6da87371abd07160238db700a235b40e281c78006051c0288d6d002e316481389ac825b01446b680471b6e04b4220884b008e36dc0288d6d038b156c00b8c59135a36e40ac8cef0c6a4614394412d80a235b400b8c59135a051c92f40179b72011c6db83ab1b62005c6778481025a01446b6855b1b7615046de8db3093a227c3ae875101de134a00bc0471b6e01446b6812d0ab636ec2af8db9028e0eac6d880450332111c6b08db3038a227c00b875929564b2438680e921da3a741158186825b011c6db8147075601446b6812d19de01146d98017295603dc0e38ad52919071e0238db700a235b40e3841d1d81071e6de8db900a235b40a38dbb09762acc75686b11d660b4c305898e802f01446b681991ac236c41ac80611b7203ec64e803d00fe011c6db82f9275e434c0fe8d010c6a36ec68e889f01e2005a096cdb900a235b40a68a271a3903ee07d80511ada066c0d28cef0352051c6dc814d2962347207dc0511ada069467781a90336011c6db8bd70ac23f242ac8db911fa056462c8043052609aa05fc4231b69011e02380511ada069467780fb008e01446b681a519de02fc68e814d1b7102fe02380511ada289c34b8541039e066c6b08db3081610a46dc80bf093639746de83ad025a1d747a487510ee61bb46d681c7099e28ac11d930b08c7263c524423b91be3e646dd822b89ba36d20e3c54101aa134a096cdb310360e9c6da926f131d03560778dbc817f051c0288d6d144e073c0a1813f0052011c0a380511ada06a40d28b431b721a5c6d9842917ae36f41d68205016615746dd849d143902ce0d486a513a20fec8cd404781aa011c4d68c58808f01446b680b303a636ec06a8d1d008e02fc6d88c9d028e09946dc8da1029a127c6d98cef169a00ec05c93571a9236d41b083d48167035468e8047193a01446b6812d1b72) (ReplayFast.packedGroup 6 0xf3c080808a801703442a18017037e07ac38e87750e321e2c37b87150772001467780032aee1cac005800d0116071c537408d98b203340444051807232740288dbb07da106c6dc819b1ada0f3c034c545000a33bc00b835706c236c46d98481093a5212028c4eb187100e60028087007235b40288dbb00d2358481c921c80d300e46b6800519de003c6dc80ed0372038437b9577013e36c438b85390e1a3f7a01cc017150636cc6dc800519de005c00783ab1b6236f424080391a3a059c0348dbb093a227c3ac875d1e561d448ff84d71ac2081457a406982ce2b5201ccdb306b20014677848100c200e403f8017000603ac250808d1b76074c0348ffd074a028c4c793c11fe2353c37f87071b561cfc3c7820106f63d5426b408d91463b1444f4051877202346dc8017018606fc2a2800f03d60eac38c8db11e920142046cc59018202260448db481171e6c3ab840d0a8636d400b84231b6636fc24e86111f56169c2f5802109b217bc344851f06be1ff47764089876a00146778c590066005c03686cf0eae52fc6dc8db100a3227c6d940138552184c287400f801e0014677805101da35840758d1d002636dc063803901121b7c7a4807d1b664f4424d802080a3005c5418db7011a36e407f800519de00e400b8db301160f5c028810f0df61e3c3af8dbb093a150c26a40519b6e031c07f808d06c236cc205808b07ae01446de810d0c223a1a086cdb71b66102c063800519de00e400b84390ee61bdc086405187ae36e400b80030a8215242a184bf1ada36ec59581d3048a0a840fd8d6102ce0142045cdb71b66102c6dc80ff018e00146778039002e000c04581050dbe1b947a486f70eea043c21a89cd0a8612fc6b68dbb074e2cac6de8617131e0af46d640ff9b6e031c0028cef0072005c6da83db01161b7c37b810f000a33bc01c8db71b7236d41ed80c701161b943ba8409086a12fc07f408d9b6e36c400b800519de36e481486df0dee031c2408fe50026023207dc0052402000c02783f106c20e7439180c52ac61774a468c55161a165a062c3f10ebd027e0028cef01da005c6dc80c51fca027c62c40e1800a33bc3878fa0818b001467781b92af236dc06486f51b6214e426d88c4817f001467780ed082a005c24e879d09b614e46d8806b913e01a6a0a8fe48097005c0ee81d31a3a54646b64047806e556a004c4b50ac900166dc80050012327400b80471b62012c6db81a51ada067c6b081b90a8203440f587191e9a3cc462c8f491b66293424d81c48097011c6d88009193a06946b6819f1ac206e40028541002e012c62c803701923f9a025c0051b66111c0238db106b236e40308009193a06946b6819f1ac206e4040804b000a005c0018bd7013601ac7ea8291228a15546d08dab1b760104100889f13721d6423f86bd082601a2035c541002e2f5c6d680cf03d61c647a48721113e36ec14a85551b420a3c0208dab1b7a08041124047801232740d28d6d033e35840dc8005008e01ac03cc3ab18b101ae2a08017019207ac38c871b1e9a01e40358da080f33c941fb8bd71ee20a3414a8dad1b56080c56f4047801232740d28d6d033e35840dc80050a82005c6db80d103d61c647a680791b6e36cc2058009193a06946b6819f1ac206e40028541002e03440f587190f1636e42b281411a3a104c0b181dd08fe02d424d84d480130024007cc59002e4042004c0091b62001400b8bd71b72011c07d8db702da35b40fa81991ac236f46d9840b018a347425081c101e2003c763929f054235244c780bf1075031620987290c6a03841bf80c504d505b607d8db7000a00246d880471b72014c04385030a82005c0f185650ada52cc35a81b101f207646d9840b028234742098163016a3ec41cd8dbd11e608140d58a48828306eca8c84a102561c5207dc009013f0eac6d84047818e00f61d58db6801300142a080170012031c0618db71ada156c6dc8dbb1b7a36cc07788ac801336e41b680050a062f5c0048d1d008e00f462c841302c64144533885f092100f66b0803d000a150400b81a72036202480683d71b6e36d436a841b0e36152c6b6855b0e5218d434194e50965011e0048d1d06da00140cc8d6d1b660d6402383d707be0f746db8db5013e31646e78dbb09d6506a04fc41302c641449e84047807a005c0d394b918b211fc209400983920014023875d001236ca023c0050a82005c761871b0a32546418b8d6080130d6401e8541002e21f444f83a11b6e36ec051855b1ff235b2002c017008e00140048db101f605b41eb83ed193a00f40d38c59082636e46d98d1d0942027c04586df0db61c0461a85191b7648746b0409f800a005c0b683d701f60fb464e80091b6200f40d38c591b6636e402384131a3a128404f80c31ffa35b43ae81991d8605020d3d00d0182405a0b6c00501f6106c023822b1ada069c11d816d25920f3a11dc41b0006116c5eb9042845736e40048047000a03ec20d800308b636cc00b83b30fee104c68e84a1037608ac25d921d1ac2146437f870d298e136ca0f422b808e04820fec73d1d29048603e892081f736e40238121082631640048db11b6a0d6c00280171b6610440fe8c9d201a0f7407d86cf093612743a68dbb078210740ee920e83fb36d40028db3082200246d88003008e04842098c59006e016c04281a5033e)))) (q (q (ReplayFast.packedGroup 6 0x36e473184811ffa24ac3ac8dbd24063cac49b8fe5040a03a47e3403d98b2001467780330006002c6da8db3002e521a007c00b1b6a000c6d9881b0eba1d440078541002e36e406a84d8801f00446b68db7004200f4066800e807b002c6da80031b66206c3b086d9002235b4010800519de005c88d800f944e3162001c04718b2126c0088d6d004236cc6dc849d1b76000c00d954b03ea00446b68021039e36cc00793d5193a36dc027803d1b61000e24d80471b6636e424e8dbb009600446b68021039e002c0018103221e013427e84f2809b36e424e8dbb093614d2001c0111ada00840e780030936011c6d98db9093a36ec02581fb18b200146778033001636d41ae8061010a005c097804d001e32740cd8d6101da4f546db83af019a0d8c03687470059003e0088d6d0042073c007404d9b6636e424e8dbb093600446b68021039e013464e800fa7aa003a026c0111ada36cc6dc849d1b76126c005819b035213cc29a404b802235b401081cf000a2f5c0fa85030ab615740a1813f001e0ebc42f8029193a124c4e888c707f60e72023c49b002235b401081cf1b6600145eb8167028604fc42f8029144e48bc6dc849d1b76157456a8047001e02cc64e40479b72001467780171b62120448240219b66347478480211a3a002c6da8db31036001467780eb001636d41ae8411002e000c3ac875d0eca3b0c1e1920b0a3254046dd8d611b5e20b4199918a807b00446b681d3001636d420880171e62033436786d918fa1d343ba8ad1244244842f284db0a6e36fa010cd1d001636d46d980211b620f7464e800519de03ac0058db5082200446b68017033635846dc81c109423f9409586f2804334740108db71b6600f464e8079001636d400b812d1b7100f668e80211b6e0f5c0058db51b6610440088d6d000a33bc00b8bd7033635840e0803d1b5a0eac62c8033019636e4250806d02561b3a01ec1a9009e3f54314855926920eac0bd402187ae001467780eb001636d46d9835d00c200446b68085002e000c1ed83d9193a36c4391819b1ac2070401080d31b5a0a2c1488db91b5636842508ec704023fc2010c1c1000a33bc0758db3002235b40058db500421bfc380870d137e061c15084dd1b76074c42284251b7e0aa41578dad051636aa010c1c1000a33bc6d980171e124f02008cdb3007a00446db81bf001636d400b835d1b721274010875d0e363fca01ec00b1b6a00f46d8835b0022001467780171b664adc6dc403d9b7200440df800519de151403c80330bf100460058db5002210446d94011802236fc0348daf037a36e46dd800b1b6a02140028cef0006011c62c80330192556c01e86d10daa0a9c76a86dd0e3636b46a7804d0096076464e85491ac20a2c6db86f51e4a36c2023c0111b7e01a46d78db91b76002c6da800519de000c0358101008e0a9c76a8dad1a9e09940ec8da11ac203b404483ab1b7a36c42c3835b2aee0dec3aa86fa811336ec0088dbf000601a46d7806b0202011c76a8d4f03ba34746dc80171b6e15240a08db280d736ec2128db903c60014677801717ae034406180cf1b6e32746d680431892189c7ea81dd1b7a09940bc83ab109e36842ce8db1229a161c6e88481125d011e0348daf1b7206f40058db5010a1ba436e87630e2a013464e8f4b0ea6005c1a88ff31b5a36dc1d58dbd008e36c2026c0051efa33ba01ec05b007900460348daf056a06f46dc800b1b6a02140028cef0022316402d8033019200f63ec955a802300446d880691b5e0ad46dc8db300c200f40de800b1b6a021400b8f32802304046dc80691b5e004406180cf193a36b46de80470e9e1d5ca9b8db2808f002c6da835b000a33bc240803f06f60ddc2c383d7009a3682008c00b1b6a02140de82b5008e31641ad800519de120401f80171e961ba437b8753138e0ddc1eb83dd193a010c1a88fe51b5a00448a2827d1b55011e02d80c90fb2011a034cdbb00060a4c0358dbb03be000c034841d10a6209c6d68dab055e002c6da85cb1b6236f43098db32a6e16842fd406b80d201e40028cef006636ec0348db92ab61b3c39781df000610744298dab001620b4105918b054209ea034cdb91b6e000c6dd882d1b7e36cc0058db506ba36f430891111e921dcc66d40518e7614d201cc40b2416129438387611ff9002e0288dbb1b7236cc24e820300d20014677800b1ac203b401c8c9d002e01ac6d880fb07e20eac6db85430f3a136c6de90e5131e16dc4a090df15f101a60288dbb0016358401c8c9d1b720ee40018bd718b2022404680cb019236dc6d68d6d08360fb46d981a9017e18a4a864051807232746dc800519de022c028848100d1022e01c8c9d000a33bc01f8069818a36c2028c00519de002c6b080ed002e47f402884db000a33bc0058d6101da0612028c4210016358401c8c9d1b72001467780170e2236c401f848100a235b40e98ebb18720f440148db31b6e0f5c36b874f0eaa1d5c36c887d149a3cc468e849b18b2059c09f405181da47f47d0400b807232740058dbb033635b427584210e2236c40288db71b7201a41eb8515000a33bc240803f06ae0ddc6d987530ee62732034c00b1b7613aca0f400b80a236dc01c8c9d1b720ee40028cef002e150c0cd8d6d037e01a406881eb0e321c5438e87010f161dd44518d1d03aa002c6d883f10e56) (ReplayFast.packedGroup 6 0x18fa026c103122e001c03686b3009a10cc486406d8d22040a030c007122e445c0264007922e01840548007007e043c03689148153018448b81030152058c097803e81531ac47188691007d018648b80610206001c4818acf121a04bc003816d030501867508102800f3534003403f920a242c48394b718c2117c01f81030d62018448680a909061de471f85d9012102a6358860f08be19bc408880d06e20dd41b989030bae16f471f85e30ef2326c3fa89cf21f2200440280f30f0a1eb493d854d0816034421b87730e021afc3e885750151018648385d51c7e1de4767836d233a4fac4878061014e10a42fa87f4807f244c0b38905120e3184a5b890b007e043c0268914807f0f5c22f866f1022203448692ef2382243c2b785eb27fa029c4d38379139e1ffc9bc81270ef21f7c1ad90f905ce00fc9f94167920a241c630890b120610bc09587f4809b041c4818167120e242c026833f0686240433e83270911013648290f7009a23d20b3c1071206244c4858691281a1a6c480834311ea01340b38f011006201c402874b0f5a0d542a782cd0c2e18543db80a682cf142c28891351211041e489890b085e16144828373020e243c0b3867907ae19740c186910d3a503482493f711ea061446a8a771fda513480c80bc830b006c03b9321012611641d99349036a19642bf4167867e059a0c1c9071216043c48a8f570ffe1de482389050022244c0bcc6b11b9505b608789151e1a19f41a189008023043c48a890b085e004409694b7067e3b6c487816786863a5c4804163821e353448a412f921a245c48189071066243c09789050282244c62188f482830dcc2b885bf0c7e3ca43d987ba825f24344878571122e240c27f812f122617ac0538cd7121211b486990bb1ce20db40838429033252ca097cb530bb223d2008c0112232242a008c011121211ac2888edb121e43a408a8e6507fd00462c2865d0c1e11ac27c90d31e820db4083890f20d6004478b8182825b241c7ab88050f5a19bc2a094b70a9e0d4c30e812b8bce029a087c68502050436280959e8207245c003c00712290406a6880a681ff21bc00c40fb9616165a076c0a70bea295a074c55726e90356142938481a7035406986b501210386352864d066d035606985d701aa06441cf948881ab035407084eb25f103862eb80d507920f1c27d80e901c214ac63a8e3681c3034c06a84fb0bae0f2407494f701c2086c10c8edf078e03b47b791f328022aea076c0d301aa13ec2eb83c901d203841428219280210fa074d34507d5038614393b524e503562eb84fb01c1034e06a85d709f6034c070c6a50c964262069c69901aa02640694097853e528c04b82830059035606a94f707920f1c27584fb215a377c0e982df1f1e463c10794050502221c016883b087e03dc6fa91751ed5035697c84fb266613b4325847901a6025c74940d389f606542eb92091cfe315c21f40cf8322179ca898af304ea0ee4063c7ab067903162f385090bbe2142061c67f097a48548f3865514d102fe2989134813f131c28b8fbc811b0eac2d5408994a2343203cc98100f20222045ca51087a0062044c08d141628fc0458a1b098219a48f187e90f661de43e39329011227e2045ca3f013e291c99787e9011a282c51f80ef013e291c2b887b319aa27e4333808a813f03bc04f8a35147e023450580bf1226133c7148685065a203c970947d13f23174223898c817f02fc8bd409f81de023450584cb147e1a343f487c70f6603d44fc80a70ae645cc8d5821f06da20e44c0408d9302023451f807980f23432046c08d146a027c50d8ef31226079c26880c30d1a1fc43d6854d0a164ebcace836d114a291a061c58514c2541a04fc08d146a13148f187f10f5a027c3dc8912813f515c33480b2811b13fc046809f147e030c54086cd25d20db405940c3813e28fc82880bf86da295433280b3814e02b60778568813f212404682cf0d9902360468a29013e0064056846d05da444a056c08d1452295478587e90f8e1f9c7428a47015a4bf49ed80a6815b0ee492980a6813f0234514846d013e279473e87e71d0a295487780a38a16423a04fca3f14aa08140468a2908da027c2b78571148e1a041768e58813f32ec99a408d94aa023451f8f0b003208143f487b305da2d1458b8a1a811b01e40848a551e1626041168235070e244c0468a1b20a21644724407980f22952046c7e70f0614a454989e480f303bc7ad87e90f8e1ecc33280a7011a01e451f408d94a22602045c7c70f66022607780a700f329b44c0406d8a02175c86e406b86da0eb2003c8f501de3d6c3f38e850fd21f1c3d98019014e0bb4035800722e624348e7910d121d01ae2b98577121a473c4874007803203bc7ad87e71d0a1fa43e380a7000e178c035400780320bb40778f5b0fde1efc3f487c705ee029c036833f068a0cdc13a9319121e17d46e98da923de46dc003406d814e3e442fa9319121d01ae53185cf00d30cfc88440618baa4fa2026c50903c6372404c85df1b123d1c22595a728ce06c420d829d03121d6a025c4611031011ea838444807b2ad449f84cd15ed00864fa86eb2791005e5a78aad15462ca2008c0271ced003e0018d5b1039002e0b49348800b02b415e8f8c800700446b6800b1b6a001467780171b6610440108003001e00f40b383ab1b62)) (q (ReplayFast.packedGroup 6 0x83c8ef8196842f06ec01642118a0e0c9c12286830cc208ec75391b3212e11ac7a081151e3600b434d821122aa085c1908299053a526c15d819f02764022122c2ef020508ee812869d1e3d04663ca8118847339a404842018cb236420facb8f0d4902c60e980b0830b26dc52f8b1082ef35c4a5e85668233312c0ad8d188227009c00d8583159902b61318630809b01340bb8019021e13fc33080ef047619a434487e90f661e4c09c80ad03ea418c55b944127563bdc176818908ba11bc08c836d1d120604089828301aa0cdc411818521be142c2709393107a2c92056c177015a08c410040ad809a05dc0879063156e51049d5836d0cb2029c07786690d1202b411c8b17164108ee0268177143e1994053823b142a515c056423b809a029c08780ef1c6208e450d417782ee1304504810f02ee130402680ef141e08e48ac8a0a82ef043c02680ef014e05dc35a8a1b047237c20bbc0a702ee2854087804d03ea140c2b3850b143e45649128a1a82ef043c0268e3101de029c6f8823900f1043e087873c823311c42378c550401043e0268119012205dc6e88d0d021d05de02681471cc60db40bb80b2821f1e1c517404da5ca0c7c1b2810f093208ec00c812d142a1324026410f814e09440778245021d09961a68f90821f287c264810e84a34b94342818b063e3a0405682370ce508ee11d868512420c6c05384f701de09144c386b508a6158c00c850b23b6477a122cf5b0fce3a143329419069a438a11dd0d304760644174423b8476436418d86650d0a03bc7ad87e90f661f1c122893114da0bea122c68514a20bea11dd0d90df108e64218f5a846b06ac4b1895b045b1714524422b88d6562a112c6b10bb24cb210dd0c725f213f4a0f40c78322031a10cc0a701de45ca107ca49168e29046e387b11d0a2aa41078813149d083e59485891659080e10286888403425408441eb8a2e12fc9ad41c988da459c847875f215a02420e3c3430aa243c47c494d88023004456041c58b8a18620e0c2f1135106ee2c08250837315e4a7541a7804e22da0cac22914c9062e03c8a52830b0b244ab41839a222cba0bfc12902db190c94d4163a12e1a74348412d840a3d6a093c32b187d040653c8343166502a62bb917080d325e40348a31025e04b405481270cfe4fdc0818101003228dc32e869106821a740c290490316318c6e64101814e04bc51a8a390bce02a4517812d020227c2093c0a7025e28d451c85e7015228bc09689f102c62774080c1270201058e51c8163014e04bc51a80a9145e503c3ff87c7019d058e053812d13e228841de8a39025e28d45098e6b220e5342096c9790bbe0264282812f146a01a45188979239e28bc51c812d13ba05b43ff87c702c6033c053416392f201a4518812f146a058c8e78a2f0b8a28dc51c812d13ba05b43ff87c7140619e451086950656012c6308a132092029c69b95131b9209d498d958d231d05b6a0780a680971de43c9804a825b04b40b141278b8a049a0b3c0c5014d058e51c812f146a25e40538a51018a28ba097c06914623f444bc8069146228e40b18a130cde029c0548a2f0ae604bc51b4163814e02a4517857312f201a45188a391a9a28dc332812f81de3d6c63380b30fd2087c1b687b30f8e04bc41c89f0825f335411b8a02815301a451891cf12f101a603480a9025b0814093d40d146d02a64ee806912f203bc51b80a9024e05fc2ec86b10d2223ec735412781de28dc51c8979020e049c51a87c3100647a2054c06913ba28e487788010f0a1d0c3ff87c701de28dc1a18675024e05fc05486b1000e1a445098303024a190c17f85a50959049e0778a3712f215f4a76948f014e195c0838a35273209d47038864820f08c41d840a9908205fa034c0a9146e00642cf80a9146e26843f487c71472029c2bb85f50b9e01a474540a99472167c0838a35024e47a493f89dd05da029c88687c70faa0d3405441279472041c51a85eb0cda1ffc40088030f661ed43648127025a28bc92d85ad0c36087c11c82cd064e09aa096c8030d921ffc3e38a39020e28d42f5859f12f2177405385770b9e296c05441279472041c51a8127140627740968a2f10061b242f5859f12f215f409783930702219430d83531cc206344438a771fb23de46cf412fa91e25e2096c34310061b243ff87b312f23cf431f9583043e0db432289f0824f28e40838a350bd650344ee91e90ffe200c3d986c9159e28bc31f861906da10a41d641078d6225e44208eb1000e353450989790bb228e4501845f18c223ec735929b269e2772081c46b1dad0406a068a370202199451c41018ae61a2462380b281e70b5c62b40d18c7e1ec474291e8815350dc30d40619456018450e406d85d6294a035c8972841018608089fa809b0bb458b894c807f175424a401181a63862003c103007e001c4898917159e50344868901068601344858011120640041c48f1d025a19442148eeb080a026447a404d807e2b3c3ee806b025d00fe0038917009a240c01f890d021e245408380610cf604ba01fc04d007e2454084823111e900fe47a8917281a24041a1804d120617748e7823129da243c8608657014e1acc9bf803f077a0e64484404d8206245c026803f00d720cc22389e3121e142c035890d28a60e2c1d782670d2d01ae0038913122e4b443ff87b300d6) (q (ReplayFast.packedGroup 6 0x56343988c971902144c65541179cd2068c089801f007229442849569022e337440b918f103e48ca08bc18d111a007a01cc08500fe020c6538b0705020624488401f8346021403f801f0072045c1948cb6822f068c03f80850072020c6538b07066632fc0c48113022e142c08e853b0a6a0ad420e800904fa331c16b842f068621ea08eceb91e19045e01c808500fe068c6658083194e0a0c5838333197e0cd400f811d218e04fc33d8145119e045c0da88f9196d05169788474823b00e4042807f0346020c6538b07066632fc0ce811c827f044c46c82af052a0d0c43b4039803e051c08981a3001a020403f941f283643ac9b383d307a24be4014836701724df448c8145027e32346498c8b192200e463f413f82260a1c149827c814301fc04183291945007e050801f0226068c03f8083283e04fc0d08cad07a2068c03f808308363c446548c970a8e01a20d0c333043606b209fc1a302260284a0f807f003e197487583d307a20d9c2118f1110e24df448c81ad027e0cd4781867910ba39e4735827a827f01fc0418caf195a1a9c65240a1834601fc0428083194e2c1c1998cbf01423c4408ec34f193102860d1807f010a2c1c0418ca7066632fc0c481130142431c16f819d19660d4464c40a180fe02140418ca724d614ec6678ccb0d4e0abc478401f84a2068c58381a1218e021403f8113033232640418ca7066632fc0c6818905060cd404e800d0142007c46a811d008a014c6198cc109ce569c65b8327205e09746648c83193e054417e8f2e803f01fc0428083194e007c09f8c5d10ba180c6618c9f1cf20c9c65b413f810a01fc5838199193202740068475027e14d46418ccb0a263322128c1130346086c1e8842121d60f4c1b3891926fa09440d885072591094608981a1218e0a1c148827c84373c441e841138346020403f808309fa064458c8b0703623214141828102261c7c10d8f112766434c0c88b070102020c03f8c8505060a040898b1903222c1c27e81b10102020c03f8c8505060a0438f821b09ce4b249ff82508437230408b83cb1d7d044e27e819103622c6432e956914a20f1c1e488c104360944a7b8eef03a620c405e867b0f8246ec08980f722e9094627e819103622c64a4684ef2252196414f884b0671086e00481b989fa06c436381d31d19068e0d18099010202140dc86b10bb23ac447d887104360944441888110fe41fc3cb87c320b62212128c25110b1086e35885d90132020404280830436358c14690c084a30204042807f04a222ec501904b06e642fa128c08500fe0944447837307ca1d9c3d2905b117d0946040808500fe41fc3cb876b0f860f9482d8373112906e60d1809904a206e415e82af8102021446988c911160abc82e80090ece4aac45042bd834609440dc80990102021404182951176232c15a90910a3a0af43e64295810a0ba443f91a3110906e60408085119a23c4461907f0a221e5c3cc87c3100a43bc43d82ed23860cf419f828d14e643240dc885c84a3068c14a809909fa09444788093010a0c6438f899d11d6142c108937908f2217427986790842490a128c093013213f418c871f133a142c108847926fa21c4042808304a22214439867106864a1a128d05d04a21d9c9578878852b13f40d180930132021404188cd11a60a5418c899d119613a42f3909126fa1f0c43b880323250a56279847b08f208420d1c19103461ac40498099010a06240c682950a1614ec212853500120ad413e82cf05ae0ba44759379264e2172174c081010a01fc82b82510ece421445f42d78102021403f88f11192228482b906122750b3e040808318ba2c3442e82cf11e2232447685e526010b3e042937911d6235c2178eda856b020444088cb119a234c27188ba852b0a540d186b10102021404182b51196233446988bb2122179c3e686c1057b1e64453904b0012280a15ac0990cba0204042807f04fa0a4c33d8009056a23c446488a120ae418482542b5856a22fc12888c2856b06340498081010a020c83f85110f2e378c3b587c3051a0cd4199828320ba29cc46a8b0d1d4e166a149c2af0526219a157c081010a01fc47888c91172415c8308b1c852b068c3588099243a0a1c13e819121d60f4c1b3937d12320a4643882910527021403f905704a21d9c3c888ae85230204461887b1dc622ca143c65d010a020c46588cd11a642443e18803281e21dc0c8867d05da3c0a13ec0851112222c44291a3032221fa0d1c1a30cba139c352427b994233442d48cc484d7139c7dc4251810a01fc041908d20ad09160f390bc839303d4034406583920192081c35d08220ea2004c19720e60022036cf6d053d002603686cb0dde09147798197065a4ebc800846b08fe150424d80190ff62d1c30184d30f121d5c00493671c3a206c70a4009a056149ca5f800880db4ebc03685d9032e0e441bf846b21d2040c08a8887050608442dd819f01e501b612293af071e0db4800819700d201b400c8a4080db062c00c8a4913f610bc03687d6848b3bcc0cb823b88d619ec348869d20c90846016888729e1065e9d7837f08d63aac9008115005a091c23591990d0611ac25c93af08d63aac1bf9201022a00b473286830cc245540cb420f84d20ed20cbd001275e1d7c3068211048a069c19b91670c060cfc1878197040a118a0cbc50b06da) (ReplayFast.packedGroup 6 0x9bc7ed820d16be00d416e849b0c9a192c5ed9533148a2f7c066903d17ba108c1298c74841b089c10b865d04a2292413c821f04de3f6c16e85a50b4609f409d830f18ea26645b48035183a302460c8a450562072c1068c1484fb19741288a490b46169410b822705c209e410f826f1fb6191c3268323183a20b490a427985ba09ac13c826304f72efc2d28bc884f3126c32f866104de2a94894811284a30944077826b97a2098c6024251842e089c17082d90c9a192c10f826f1fb60bdc1028be516e2094475b862d04a714bc84d42519856189c4488c31177a0acc064815b1e59089e11382dd0cba00644c1424b85ba08c632e8982844f085c32693f4842f097c15c825d05c2085c1138254842f126c11882172a1631d2118c027003a198408f8112844f1934325950b017a426c09d81df214d085ea8b946c80ff01fc8af404b8a22012a101c51108c226520f4cfb9012107062f381a18f9220044a1419d94ba30f20c9cea71a5d04b60118a170107020c2c741079e223eba07fce31020e0242028c12d00a100e607f80392802473c2fe82dd04620a040c98e751be9064e20e8d7c81ff195ca764039807203fc32f857d0bba0bb468b857b0caa3b4c16e8231053e013c9588e9281ff473c08385fd05ba08c473c94e6807353b401c857b0afa271446a4039807203fc05c80bb0bba2b1c99640ff80724be434e86b101fe189432a84ed14ee15e471885dd18f20224524811b04620a6419981c1032624847138e571cde0c3493340ffa5f200e422184268073195c2bc865525f215f471893d9033a1a7435884ed01fe0b7c3188039068e2b1a01cc019007103fe9ec80ab069203fc01ccb4b007106762bc865727b21774a8f413781a6218497c4083844e35aa03ac075040a3d6c949820280eb081410186671eb601d40cb89cb1cca01d60f4945504060814346827904d63d6c1298a59145a09440ce863b0c7209ec28181a100ea04dc7288082826f080c3318e4f18ba4b8203ac5030406198c09b92f529ba3d9c32586a50aba085c28180751d12092a0d0c2530a0609e413582051eb629645168251033a1a34101863b0c72177c041813725ea452c29681a08107133c4b68ad912d224a41b983bd167e129c041934684f7094499c83b719c909e68e7825084d708147ad8a0e84a708143468f5b1cf62b72128c2051eb626120f4c20513410676102868d009a067410282030cc6268422982ed1c6238240f4932104a20e74330846b076e316a128c8e71d4d0676102868d009a09440cb82050406199c7ad89cb08d619848ba81bb033a0edc09d846b158e31dc74183ac84a3081434682030cce198c7ad8add210e04dc26f917503764bd48c1864b08e62d4479a89c319f201d499091ad076611242bf400d801a2b2a11ac00d0f19086e0069550841b0034aab41ed801a3dea0d6c00d0ec5068e00687e28227044c60041a18d024fbc79c85b2833b094c803414594ee55aa09fcab115362a3c8788aa0825b52fc7b7411d9c6a48bc1bf8f511b1a1954a38411784722352089c703171d04260e788ee81eb183c2cf80a181de171a04ec235095e254474d81828117107470b408592622c0a041c18122ed020657987270d5101fe48d91688097012c77c87a920e100e608d8ddd1491003601c81130142221400687e90ed201fc04e8894801b02840068083003101fe08980a1110a021403f876921721e4c04090e7011502060508081010a117423684e5117d022e01c811301422214006801901de232c41b80f50116225434681970fd21e4c457846d20a5028601c800d01de416c3e487eb0f5e1a348d5804d06da02849d7810881430034077803920b61f243d791ab06da00643f5868d009a04b43e68799010202148288eaf0141044e01c800d003203bc0408085014e416c3e487cd0fd61ebc3cc812d04061a348d5804d06da29d408488a12096133c55e8733105104260068847099601a2045c00d0032013426581971129020e09688ec807300e446b808314a220da041c00d0072235c0848231106d00e6006801901de0204042807f00721f243e687eb0eda1e6409682030d1a238431d8667009a2174977888b01063a3c47888c920ae29644694039801a0064089885d011600e483389af11c1022e089885d0116219c42c8083801a006434080ef010a01fc041865f0af24fb456182ed022e3c0c6f28ccd051a417a08bc5d50af203ec9c493ed0cbe003400c868101de021404182ed1d4e3504560820d1bc9022e0068019022621740408085022e236c478812d0fd21e4c176808b1186412c859889918f622ca045c08b0019045e0068019022621740428083023a15bc31c82030fd21e4c09f81170bc6174209fc081010a238406988bd209642cc44993951155047604280830ba5045e754800c8227021404185770ba50286464904b11410276042807f216900e6006808501064164096400d801a21b200fc11504210036135882f0226068c00f8039013a09e4006409d80721424ab480b90312377c0d981ed07aa1414964400d8346044c00f86af00721424ab4808100fe020c0068c851926377c0d9828113ee170c64a8c8d08ce02741a590d70e5232248f38c7f0d4e129445c409d810201fc9be8c87262205bc788400d803e068c04e800d00fe020c08b8333231e32b44e980a11946))))) (q (q (q (ReplayFast.packedGroup 6 0x52fc611405396e202d400286a10d321a7c5fa8bd10766306c065803500e2126c381903d172a308c02980cc80e302d42cf80a50766001434f8d9504da39e4ac282c50532009c7d68b411e4a553c1eb81d1023201c2083cb6916da1924323864d0cba192c20d841d087611045b58b6f096624e4087849d107d029605a8bd116e2306c01a80a50b3e0014324864717ea303c2dc935f01960a9c08382c700de07e407286cf185e1d5c59594c1184507e60e5841503d907d600280cb01822fb40d2849d03e31c0c5c640a5814a180c05a800516e22fd45e88c0f185e30c40658035054e072c20c81ec82ab28cc92e40c1800a032c0608b768297001413640a5883a02d4002814b014a30445b88bf517a2032c0aa80e50ab6116c1eb806f0da21b7439f925d17022864611835b06ee1a8434c869f185612040d28b9482ab2ef40028bf506a2303a052c0a516ce01045ae414b816a00145b88bf517a2303c0658035020e20c42ad8f5f00de0f5c1fb86d117021b7492e4107800a2fd41a88bbc816b02d412c865d0c8e19242dc81071492180c09dd5332a69041e05a83b304b2191c32480550b72033400280ef0c06306c6118b7117ea2f946188bf70822032c92840e78b4a2922071cb930b4a2e2a066c65f0cc20d841f4839c816b347c5b180cd180a2fec05a859f0b42301c06fc41f01b30b1c30340b597f22fec0028beb01961a8432f86990cc21a7c05a94ff06c22ff461b94c103ea1d8496486d9028e01ca05ac00517d6032c5fc83e9016a458c5fe40cd800a09c205acbf907ee2de2052c037006a2f1a00bc3f31a35001600b80a5016a09a4003800501b22d6c06693d101bd033605a826901b202945ad8017000e00146fb80cd01bf2d640a88b6c81b3005c0528007000a036406f80cd1732054c5dc40df8d422e1c0d7814b27a22e6206cc017014a001c00286a1029e055406c81af27a22e1206cc017014a001c0ad814f000a2e8c066c6a10cc24f446e040bb840a3f6a05ac0a5002e02d405d800716c62ec435086990cc21a7c06c815503aa37040fa40bb980a0014324864704be000c5fd85a50b7219743308a490c7a300205ac65d002e301405280050176033405a825f0419033600b80068177029400b80050502001c05acbb10d421a6434f8b6301b2055405a81f4814b192432380e3014a037c07380bb0b3e2fec2dc935f04ae097c20f842317862d8c5ff8b0917f902ee07180a5002e197406f8c0501de039c20380bb14920944001825704be2f0c5b18227158e07ec5ff85412a9203347bf81f081cf09e405e40df800a1a84323864d0c9607440e981cf039a0c7460184ef03de039a052c0170cba097419680a501c6191c326958d28d2041c0e88322814b097432486470b72197406f8a49002e09740f78541065a0bdc1348263027607e40ff827b014a2d7c2d28b68814b0334aa486cf0db23cdc3ba80a483ff2f7c2d28c1483f3114c11340a583e2101c052840f18ea3a7c8f78be683e3197432f84390c1e011a09dc26b16e2086c01a860f18ea0b645638407184e033480a40df800a07c2038cb7122ba2e0200bc00500fa01c406f80b9015e02ec350865f0cba1984325948302763bc45a08c4918a64d7c27681f105562924562811b04362d1c2df801683e301340ebc0ef185504ee20e8ef081bf11041da407180e2239c0fc86a10c9a1a6406f82db280207c206fc64d15f63c8c3ad833680e3197403882db01be260c002864b1cd604ce829801881bf01c400281330a7a037c00c413380e20b6c11840df864a300a038c64700e20c940994071815602dc03e8147000a1a8432580df04ba098c038884b203e077c0eb84ef01ce077c0eb81b717762e945b78bab1eea03c43854071828e04ec002864d280219346068b6f17c62f3c01a81ff067201c488786cf174a3cdc11e413b800a192c285935701cf197409d40df815602dc00286a10cba192c06f88571a8e13bc09d820681bf01f400280df01cd081e3269401180504ee00c811a81cf19340be81d50671037e03e860081b3085c5ce400584fa0064125820715f604ec2cf849b0c92039c00282e301be03648f9825d04ae2ffc5b18b7917862fec01d8306800b192432380bb0009039e57d86490c8e039c624931305c5081e09d82d50c920a04993820707690a06324864704be16e213ed339027509e632682bb22c9094e35086992a2e22d210dc65d0c06086a128c5a517f5085e5b1814f176104ee09d8217044f197c32e8046842f3014134821702761974a858e9f04372d1c6184217827603bc3018c31044e085c07786031862197c10d82511675086e07782b704ea19843018c3106d60b34350869f003201d43f487b30f8e029c8d59515209a0db410d83b908060a2c3d04227827603bc3018c31059a2fa410b80a70cbe089c128c6c51679089e330836b01de006403a87e90f66545410d80ef0b92006403a87e90f66162c10f91ab06da1f1c41c86c284372aac72d8aa6842f029c2fa85e514a904ee09d82170cba09a4602820d97f6000c0acc5a502b104ee10b86470c9a197411382511492001c13c821f04de3f6c1068be516e200d410d80b902762e9c191814f10962ef210dcb7105ba192c63a8407133230bc60d90a90b520c3c6188c0f148a0ac40e5821b184d083611382170cba09445248279043e) (ReplayFast.packedGroup 6 0x5cc01b406f8cbe191c32e86610c96366c21484530966261c0e2893080a3178c285805101de20aa028c0050d3e0034000801704ce03740e98d4f053205cc330805111fe133c4cf4051801a013e000801702e63e9461540178d42005c027810b00a200540d7803327a2126c3818c2a80a30034000820500fa3f6a027c00d0002013c0b5817124e1013e00b8001001a1a8434c86610d3e00cc7ed820508262e52019c00d0002191c3268eb51db23f6a00bc017006500de323865d0cc2192c25989208067075c33080010c8e197432584b30241005e35086990acd003600680010c8e1974330864b18020054490849b0972044c07b94aa802b01f4000400d801a000435086990d3e15b459a856301ba353c41680e0801b000432486470cba30146008bfb001a000c2dc85a5149201f4472400d800230141d58bf91802197c32e866104b60b1c5e188230b0e094c03e893114810006000800d002e001434c869f2a224a2420e80150c5d00063268339001a000400b803308a64872019c00100664e3c1d74033801a00042758421002e4d8c90e40018002003400b80050d321a7c31b862f08ae0b0c04540018c92191c02785b90cba00045b48b5f02b22dc2000c0170c92191c02785b9001a1a7c06d84250c1e0014350865f0d3219843258037014a115c229844901160a84028849b04da514414d819f00de1b4c0198b8b172a038c000406f800a07c45f84037802e0014a88800d03b21924323804f0b7200dc002865d00de2fb45fa815917a901be00b8453001a4f5424d804f019601bc5ed8bd915722f7201bc033006e00c45c8819f16f501be00b860f09e1013e00b80a508ae003420e80050c8e1a6434f864b009e12e40ee80bd058e18ba027c01708a6003420e864d091500561648ee4801b005c052864b0c8e12cc00680c108a6197434c80d90892033405a80050d421a7c1d98325003201bc319811b17e630646178c0d1842032c1538411002a013c0708be301ea39e2037c0a50c96191c324864d214624e2006c0d9014a005c22480cd016a016c002865f0cc230a45f88c0b182e032c15381cb082a06b436783b318563ed4039865b00de00341a8814717c200cc2528bb925021f145c240db800a005c34c869f0c5d036605280170886115c05a80050d321a7c3178fcf1882036c5d18c291772305c0a780d91eed036e00b80a50c96198432384b308a619740fe40d9986a1b3a066c0a5002e300c0668bb108a630042a28c011806191c3258bfb0966127450940cd802e02940668c01039e0394601845303f60584089849d17f50336323864b096e300c5ce80b5014a005c6008153018205f40bd81a516f2403436786fd229206645d440b5814a191c3258b6f016a2d645b684b7093e1c0c5ab8017018219742298b6302de2d6c2a2830b15f902d605280b516da001400b865d0cc21a7c060849b0e062d5c07b8fbb22520a7c22988f6818319743308453124102d65b18b6f02ca2db45ab8703093a2da2052c017000a5442038c1e50359014e1918fda809f1d1436c8073028e0cb200bc3b5002e0eca01ac5bf0459005e02980b500e2029400b804f006a307a027d38f07d2033201ac01716da00145f880b5179a00d481d86cf0eae305c038805306ba1bc4888859f01be30b200bc0b500a601c4052800501b2013c00b8fad0182041c0648baf106207d45f940c1800a1a7c05a80c11e4a0a6402980db0cbe198400b8fb51f5a013c06c8071014a1924323865d0196044401a903b021e1b5438d8119029630644a78705176a3ebc0848155088216cc04e4155800a05a4139414b883a022c251845a8233036c0d28bb506a21c14604820b1831044606580db014a19845e4810f00662e2494081a5028e2eb403983510daa2f1438d820b0e0a2f3a060c0171f5a013c06c80b500a601c405280c1020e04445e48b750062043a088c0c11f5a029401a903b0da21b740878fa916f9043e002865f0cba1bc481e859f147a09542618f150355041e05a805300e202940028bed178200d481e90410942167c5cd811104a9005e02780d9016a014c03880a5000a197c32e866107ae111c21d83f7168203040db810717da2f0401a903d2082126c57385bf002d041e060810717922dd4208803103da1bc481e82a9054e167c24e8bd3178a3fdc5e74107806a40ec36886dd24ba2df4378859f0b42181c5c1404f81b202d4002804f07ae0fa41fb8bcb17de05545bf404f81b202d40298071014a001432f8661020e036c9c7804f18262f2c5f7839d006a40ec1ab86cf0daa1d5c38d9111184a107c22d80bd0a8220ec0db8f3f176d041e06c80b500a601c405280c1000a03345e58bef16fe3f747b48fa8819b1a8432f866106c2033206cc0b500a601c405286a10cbe198406c8b6b06c24e3c1f480cd819a12ac1f088e3036902963248647058e16cc05240d981b200145b081070d421a6408780db08b602f441d8b5b0ace0d440ef8b64821f03647d68b69016a2d740028b6100e21974330869f053e2d547d486df1e92530440d859f0936095478a82fa81b32da41ae8107016a2d740028b6100e2014c1eb83f716aa497436f8f49222253045b9859f01b1029632e865f000a1a7c15f829901de2702038c0b50295014e6158b71016a014c0028bf517a20ecc60d80cb006a01bc36787572982)) (q (ReplayFast.packedGroup 6 0x2a641c28a9e80830064089812100ea010405987eb05da029c03c812993fa19940e040b380ea1fa43d9820519aa18e41b980b2808301040898121151a2a4433280750fd60bb40e08a8a808304845058041002a029c03a87e90f8e033c507404185da01d43f487c70f261ecc102812902762274572857323560ef48b4804106de09d424b833d08d24ea209dc0750fde1b243f4820501b22822094c0750fd21ecc10291730b1643ec56d856f25c10486090821f00ea1fa43d982188243043408985d90232310c16e829f024204a450180750fe21eb400a8a0f000e21341224121821a044c4e2812082530bb439c81a526b1048617681290242005438f811f26b104a610281c8824301d43f887ad123a27f40348245000d03861c180e082330b7478a4113803201d43f487b30432087c3e380a7021a15cc1028d6f235504462768014821f1b1c00a410d803203bc086897300ea1fa43d9897f03ee54544b8410d8066024409c810f12ea0444176810d1df60052088c10f0d0a25bc1968a67136a23d2087c47d002a04364c280ef1eb603bc3f487b307ea0244828897516262c5a084c1d110963d92083c50b0975000600094aa81eb15bc7ae92f081cf064427e948d10aa4d92071d1cd002903861cb88a881bf382c70284dd1ac9036e210956a81b31f1c3d98573041246aa068c833142d000600089a4819b000495e40cb800239fa062c001164503060008a84817b000462d40bb80023a6205ac001236102960008f42813b000484f408580024772039c0011e3101be000862880a70004753405180021562027c0010d4900ce01990d9002900ce1fe838909b6024469b805700560be200dce131ad238b200bc5eb0c39005602789db0066288c00a8acf145a28043388343002e19ecac491190d22001c034869b0d3a079c266938b11ba43cc00d802908ee142c25b8c4f1aa9005e0198a23002a2b3c500804f13b628b41a18a11002e001c09294d900d2121c4bb40179422013c4ed8a2d0066288c00a8acf1402014400b806880a3568c00a40338066276c027d40d002900ce4bb804f13de00cc5148015145a0d0c33882f7014e179ca078e4b0ffe200c13a87c70d922bcc1dd8053066e16eca968a7729960b140288069106628942df90cf01a1014615085e71c96150421793df1ebe14ec30e85bf1cda375c168805080a7179ca0787ff0f8e2bcc1dd88050f5a200c36486710686392c1728653222e01a421793df0c3a16fc1a982d10546153c18080518a364782027c0150a12177c04c8fb900d2013c17a8053000e0144004892d1e9e06cc19a918e80a700cc514801500a628b2027c03314520054516804f00a70cac0b380150b7e3acc512404f802a177c7dc8069000e013c028ca2d068628447358129098e05b2027c0150bbe3ee4034800703ce0bdc59b8033145228b41a186710cf6002450084cd21e6142c05380010bbe026428481930bce34dc0d0836d096e1dec9084033800200544bb90c70d623a642ec8fbf145a089440a82dd140227bc21485e306e6464c3ff87690f8e0f9c043883522f1005e19581c6802b28b45158019002a005c01c80328087176404c80f30a120bb4200818906920ce2019c2ed145601d43f38e850fd21f1c053910d0066289201bc34f253100ce51180a7145601d43f487c70f660814332823714da2804a8a89ee802f00040538a2b00ea1f9c74287e90f8e1ecc102801505da52240488e910baa262c88689b12a2a26cc11b8992802b28ac4bb8089144628ac5168665003201d43f786c90fd21f1c0778015014e28a487a89ee802b28ac516866512ee006403a87e90f8e1ecc0778a6d014d0036000810c800b03140fb40018c961a7c330865d0d32191c3508001001a005c03e935f002a0004006935f000a1a7c34c862f00fa005c32e8661130e259409d8261180e2fac3098c04802b126c25c870308262e5c5c98b9511ca005200bc00d000a1a6434f862f001a000432f86490c8e19746158c0104c216d402340158b422922006c001001a099c01980370e06005c32e8661002a001c2618a0c806f30ac00b800d000200dc00680010c92191c91f80430066000403e87030936197c32e80c1008d010e00680050cbe192432386990cba1a7c31b80430b72011a021c261000100ce00b800d000200cc01bc26117c230ac32486470cba305c2dc80e68067001432e86610d3e0054019829f006e0bec000866100f6003413094ab01ee009c96480450c8e1934627882d00a500de34f800500660a7c00a8017001a0004350865f0c921a6432e8661172a23dc17d82611f2a47cc4e040338cba005c00a8007001a0004002865f0c92198434f8261006e013c02880331712161c56b818309863e5404291f30c0500ce00080430d42191c34c865d0cc24b240d294ab0826009c0198c4f0ace2482028c0010d421a64330869f172a06942098bbd02a22e9a01bc0010d42191c34c865d0cc21a7c1d58037172a0694a5584131ece0882027c0010cc22e440d28413176605445cf4037800200341308017000a1a8432f86490c8e1a6432e86610d3e0eac31b85b9013a29242b681a501c5005e0068001002e05cc05d8001001a005c0b9803700a21984323864b185612cc18d4037801a013c028800d0002005c0b985e301763d6c3f786c900de01440068001002e) (q (ReplayFast.packedGroup 6 0x28c9bc40398aee19b405483bd08c21f24a1492d926fd00468a180ef14a200440598019228603bc2a08005009600d4932813103f900468a1803301dd000603c85d900020274034803f01660044405801500720cec19b818105da266c05e40398002004440580150bb2027401f80b300d2029c01c80190ae601e413a8043017a19c41a182031e4e0b9496e40438002004440580150bb2027401f80b300d2029c01c80190ae601e48e18043030201fc07740118002176404e80a7007200642b980790772004497c83690a1648749bc83392386055432980bd0b6619c459840539d0a1e94040405188da16fc873836d1b8e16243d8850b0f4a4bf41dc9191014d00c62d28a1680030004621803e800300042ec933b043e01440008031067e029c01c801900a6055403281810322018400a4065814e019400a807926fe0ef407740658ae6031c27e83b903624dfc0438089029e1632029c00100a60644925833d03be0bb4a27405380a2087c053803900320054029818100c302cc077846119bd014e00080530679015617a8e0680a700540538039003215cc621821f00a2000419f85d905ca0bb416e829b010e014c02a8aef289d015600a811b025205644ca40538ae602240a78d7480a3000462180311bbe463c05d83310c56034a000c2dd066600c46ef80a7007200642b9832f05060ccc1608c4300620cfc2ec89c500020a340d8869d0a0e13f41208d430c6e48d42f180b90692076c21493d901860182000c9c5014e00e400c8573065e0a0c1998275188600c419f85d9053e021c01f80010692076c0ef94e7161e2d2c06080150266056408d80510bc618c41208429035e042c09f83bd07c645a2028c5731c96509c04440019886176414f808f007e00e400c8333058200c41a58d7d1a86400c08c8d950d3a20b421185ff01ce4edc9b2800101de00547da831101660dcc06f403185ba00e400c803103a2176402880530612015414d829f014e00fc199821f00ca001c0fd80e501a618dc077869d276e052c059810b099a3d62032c031064a014a02ac053068e014401881d1011e07ec0b98ac70769014e0188051007200640e8833f0bb20cb40d389c502e605bc0b4834b14ee0b2416082c501e6463ca5081a9033602b46c6833d0852456c0aa80a7214615c47e080c723ce03b4030403180ca00c416486308063019402881d10bb2032c06281fb1e22035c08485d905360cbc7f68039007e034c07780311d921a4c33580b48063029c30792f9078a0054018811b0d0632d402a8053073900c670d8e2118d232f41df83bd00620412062c05100ca07440f988c114ee0bb406980cb067e029c01f80e101d2493c00a92f50236386c1de812b02260314044819d02e903a6416900281c32cac80540d3826e45f2065c1d100a201b603e94a880cb01440e880e503f601f403282c504e101960e88ac680a31ad42ec808500a203a2030c015023605640999427018a06747828088807f17642838009007e0264069853525f23624065806d01c101360c78014807f03bc0268009007e006409780a70ae604740ac8061032221540329441037205140d28007065a0cec0f38d79228e0d346b94061814e005408d8465077a408c1728060809b00fc05380190ae6059400482ed009a046c030c015014e018403c80ef0f2e1e6433783bd0f862014356910b0ba50596004811c812f177c67282db012d058642a801480330064520413f803204fa0acc0190309018600c806081db00640764155803229220a7c01915d5052e00c8a368277006496b413380322b1208dc019023504ae00c883e82530064a304121803221a208ec0191439044e00c8a8e81df00644fd40c580322a8205ec01913cd02ce00c8a0c8113006455840798032295a03ac0191305015e00c8a570256062a020d48d002900de2368014803301e4283803700ae010400c82f9004e00ac114828301aa084498a811d104606640cf844d05390106044801500f200dc3068033003201d41768041018a03ba044c079006e00242368132806f00dc4bd807906ca024203cc079017a02244c24079816601e205ec0b3006e290c03cc079014e179c1328e5a816702cc28186b5010a00dc0598e3112f502ce03480370226281452184cb1e161fa43f387f10f8e3a143d68121138a069c05380b3003227cc17692fb137a00540f58a3b1a4a1c7c05e8a14824300dc4bd411381120242086d13d27be50d2077c037148503163f580370a222c5c9b48f85018a002454a83bd1601031656983bd151102ce00c82ed026e010a020ca2f006f006403a87e90f66086410f80a7003201d43f487c7008202cc23680150cb219543288037021a15cc8b4827500ae208412380c4816700640209081040a01d43f487b306da46ac0534037822600dc00c807505da1fac09480a6806f00dc08989fc809b11b49e640378082043401b86cb00f100de0898041021a002402680ef1eb61fc43d6812115322a7c01b80b2824300647ad87e71d0a1fa43e3811300820434004813b0296226c090850b137a4bf411b82d28297044c020810d0012006409d82ed1eb61f9c74287e90f8e1e4c19f91c3066e060413a814b137a36a435382370322285c77a801482972a5c54e8b1d22ce005209dc13b067e470c90e92f88277226c28592f882432a5c1c28a9c8167) (ReplayFast.packedGroup 6 0x36c02740118002480c34b8ef100760ed403b807b00223c44a348d471dde010401c810f023e005432c93c680230004008869724063bc401d803e80230004008869724063bc401d810f008200e49b24011800235ec01483b50d2e480c778803b002255ac29e8dfb036e07640ee8d671a6203c401b402980025034000869724063bc401d8029007e359a014c0011de2004453b8dfb005233dc90180b9028634c407581bd076a1a5c01d8037830e1c3c1a883a31bd2097c001402980020ed403b869724063bc401d80a314ee00a408f8039007e00dc04e8160805300a4026887481475034000409d8842013a02ec693007200fc0518d8e80770044056809c802300040088c65028e480c01d805d1a62054c70f405d800250346b8403b802231940668d7a802300040088d7b028e387c0a881571a6233dc07b94ab00125034a4a40118002004433e8147006252a451381d105da0c72018c697000100460008697144e34c400881a519ee053470f40118002051ca5481d31c42289c6988cb9002200ec6d1920304b6388c70f8eb31c1a000c24f8030802332e45138d3100ba051ca5481d11bf6074c7108f1101ba51a46a38d67036e033c001825b04be388c6d18de919623ea400882a70dc2143c36d8e251bc2183c0d689f71c99033e0008147295207446fd81d31c42289c69882fd0fee387c759849f0c1623449018a70819b056c70f40cb88aa489a063c327000101c601c80708147028c7ce8039007e0ce432c804e818b00fc19c40c39436295400b89e4818334e4717849f1c5502fe71585451c5d02f64a98f8b12cd02b605690d512b102b628e80ac816b285c53c851714fd02ce26384c3140502b6288893c8153077c02c40a3811e2caa04ecf9d1c41023e05b8f0e811319bc87f916a810f130c774852880af077c02b40818c2e41e203fc1d5039a05f203cca170a3a114203ac04f27fe0052038c03f00290026038800900e901c6038816280e7074c02b40718cf6262433d822b281a065c03a405180a24ffc01c801480cb019486b86590cae0bd417988650b3208cc535917b0fc9019604882ed1d960d9400e802701aa4f944118e3b023d018605581ef0312467a02dc56712c20162023d323002900d61c880470a0e002c7b080350722011c00586790b7201cc5784047801600d433c85ae806b0e44023837f006a0eac00588a9027206ec12485b7065a1a8a023c00b06fe0eac45481bb0b6208a41249063065a09ba01ac00b14c20e4400585b1023a011c0308033229a0dfc1d5800b06da019401a84930066453c02d810f01f21e9c124826d19ca01d2032c429014e00cc07793b10a1a01a2030c00b083e16dc1c8824905f1016e01a8110808f002c1c882f9049216dc31186211f7d008e114826d052e091c73c400b8016000600080748017002c0238178802f131c28b834302fd002e023801700160eac01982f71b4a3d7c1a5805b024e4f540a1934900460d0c52a402380462c9c4a24017801650344f2934f0d623ac44b7400b8016005c2df940d13c1016eac4823a802f002c307838f002e50345a44017a81a29ea005c04707560e3c00b85bf149616fc30782f7006636947af834b001617c430985f305ee0d0c03090ef100e1d2c032807906aa016c064815b1ee61b3c038806880f337b44128e4280cb31b44128c5e80c3142c9678a170046147401a8d76801719c42df860f05ee36947af834b206610a41a1861d06a6380c6c5883100164b3c0118a16802f183c17b80331b4a3d7c1a5860f20660bdc2148a4314760d0c030801700ce0b34302406181060d0c521404788520eac2298391071e0dfc030804700ca01e488b86630d2e28ec52185eb0686187403382cd04da0c144bd4079a22e194c34b8edd0b7e019c454897d050608a410e406588a6445c3298441130222a41148283000a54b458a4061871e0184229940d008d01862298b4913c1016626d853e80af136c29d405389b60f42028c4db07a500562778014809f13cc00a404b8a620052021c533002900fe0c88014807313f400a403589f2005200cc4730029005e336801680270bb4100400584260012008c03b00250016123821480030014000818a800b00140778043002a01e4307803f0032014405980a700ae00e4230857300224a5c0aa942700d20474285867f245603d425d80cd0b724b84a3f824d1e0e04f2002c043002a01e401f80190bbe029c00880690132001401a81950d16111c728802d22fa41140c680b908464c644e44043814e014c02580ef09f6177c02780790c1e00fc00c80330166010c52c86b680a7012c0778079007e006401a81668097136c1eb804b00f205542f5803f003200d4077812100a202cc09d80a7028256442c48ea525b610bc215843103960ab411a405181de01e4307803f0032029c02b8573001204743378cd7002a012c0298155006a01443e9810d00d1012e025846d032a3b5a025c03f003201e405980a70096010e08e866f08be010a025c60f0cfe02fc3359242808715cc06787c90f861ef440182e500b2438a01fc0010316473c528807902aa029c2bb85eb01de00fc08e8cd7002a010c4018ac925a201a428584f518f1010e2f5857719ae00543e1925327320ee413a80c6807f029c0aa85eb01de00fc00a8039001202ca01fc15508e600fc1dc9098807f)))) (q (q (ReplayFast.packedGroup 6 0xde0e8834a806b11842a687a90ef21e4c242913b021606049db401d8006033c06b80e901ce007478885ed0079007600e80d701d2039c0518f1128d21a6c0778035034a06649648609006e195c7bc40378006035c05285b519ca097414f403581ae03a407394691e220074051802b006a00dc6388d470d3a06cc0498d2301ae03a40738f11007b03bc921403787de000a01ac00301ae03a407380a3021e3c44a34801d0d3a1a6c077934901ca00cc04c8d4703664b2401a829f102e097401b838d1b1227dc8ad8338806f4b240738116806b08bc08b401d8006031c077801d0036035c07480e7021e3c4434e8033269237ac07d82f8803b25cc06b80e901ce006c78880a3005604ac00e81e3130a25bc018c55112e900ae073869d0251007606b80e901ce25e200dc0cf000500467888072801f1a746e089ba801725d4002c0390225000e08f810d001e0044090803101d6034c34e8651001638a400e8e27000602bc21d841f00da38ac0158e0e8007002c00e8e271c52006c05180310242043408f80351fb2524c0028e2b1a66000c2d18a17016a049405e4035801600747138e290036034c32980a300620484086811f166e0cdc73c86bb0486000c0468e2a803b034c32980310242003c05f80108017034c32980310242003c00880bf024200c405180eb0d3a034c32886530036047c086801d001600f459b803508fe003c02a8037076500f623f80b3099a284a01bc011006e02b40888a19049d00d600d800b08fe034c32880eb0d3a028c0188121001e004402a801d021a047c1d5803527aa050c62680791c4e00de69a8e11094200dc01e40798062048405694bf022100d600780110756006c005847f023e00c40518055021a02dc0558da50b563724171401b8146048402a807d246e003c008811f0062369405580b701460154086807d00fe16ac6ef82e28017034c32880eb0d3a00c4090800f00220074086811f00f238a4005801b1406281c04785170069002e4ff800b092101e6069865101d61a7405180310242003c0088055021a047c03c89ff0066124c248800b1b4a453c7fd83ab1b0238b48e99237187501e6069865300620484007801100aa0074086811f0036280c03c8a07011e38b405fc41d0915023e01a8a0b1db6281203cc5450a2e3604570803595d216fc502401b81a61944075869d014600c4090800f0022047c0198493092236948a78ffb006a006a010c0e70acd003e090803100d2047c0518429001e01e40478055021a00846c28a771fb2001400185a3017e360a002c0052b09023e05184291de252f408f810d0062023c0a2800f00aa37f46bc928d1c0234b470181510c22255203cc00f01d61a7408f8031014610a4778810d148e334c03c8145011e38043088e0280f3047c0868a47142e01e430180c080f310a4778803100aa043408f80790c222b8a03cc42912c6254c3088020801f028c0188055021a04bc7ce800f020201e471385491afd003e19f80d30ca60cdc051810d1cf2047c301800e825f034c19f8653018902a653b80a8811f023c868412b81b612e425d8073003104a63948d54821f3fb472f40fb8472537c142883a813752a41da406d9ebe36948a78c530221015601880a301d61a6c069865300aa026c0868339066e073473c806d0511026e7f68a7710b6070c7738f7880ab00c4048401d821a047c05180eb01a600c434d864f271653b42ca80fb23820e04432801d1de2026c78888d51c72015204dc0a3023e043401880d30c9e53b4075869b0b2a470400e8ef118e603ec2cb869d021e3fb404d9466821f034c075864f0d3616549c58e60811b168c05a402b8b4201e200ecf5f26aa0232000c02b003a23a400082390bc2113c08741278a0e06c41998297012100060f4800081ff03fc0004121a406000208fc7f70001018e0318000823b121c000411b885a000208cc8150001044e8638000821f52cc000410d9d660002084d1170001041688c800082073ee400040f79066000207acd4d000103ce348800081e33f4c00040ef9fa20002076cf0d000103ae756800081d33bac00040e78d660002070c68f0001037e33e800081b719ec00040d78cf2000206ac6b10001034e34a800081a3000488c80d0814333fc00080a11a9a034c67a8011076a098467882a504ce33b4684849b0b4a08fc392872d138e1d841d38103082e340c685827713ee33ca050cd0919fe0ed406b80d319ea0044130826719e233b415285a5047e1cb43b087450142183c3098d0b1a0a03541d38407082a18240478d0681ab000400883270656035206bc00100220c9c19583b504c2342467888331a0a33fc2d28a1701ab128424e8cd9297a341a069c20f0021033e1958000819b00fc19e40b98002060419f854114ee275c01f851100ae5204a1f87ff13fe1e4c33d84b708ba138204eceff13ae01ec7cb403b80d200043598011064e00ec03d8fd30d220d0c00080110656001c19389e113b2130c73380671baa169472a4047807e011a03dc34313ad00ee00086b30d22000401d80110656001c19386b31fa63bac32985030ac62cd41da8261008238f47208dc30986285c2d28e32808329dc53e403b8a06000435980110656001c19389d713fe04942b18177076a354469e82691fc649346938d530c26282a01bc945142e3b6c4a44029802a) (ReplayFast.packedGroup 6 0xa4087860b018639140088e46803f003c0a3800905ee04140798f11005604aa007c001028e002417b800d0216003c08280f300d21a7400f803d02ae053450789bb1aaa02e4689401f801e03cc34e810500d2051c00482f7001a042c4dd8d550d7201f4802801f14aa079c6cb8d8700220b2c6cc401f828e042c17b869d1aaa26ec0348671003e05241898d3f011e0b2c6ac400f801200340078069004200a6000803d016627fa010c10b03ce005450f8671003f01d4879401583ce01ac071400f80120bdc006810b028e039c281800f02ee1ae2007c00905ee01dc03e806d0212193c32980cb01ce003408585030ace15b40d7896129760e540ec808b00b2088c020804d005a087413f82c30106010a004c00d001e028c00080690216051c4f489d703ce133487b896f13b20024879854d1e4218ec3d489e10ef200748e7848322061a1c4ef400980d2142c2888008801f00840828015001e028c4ec4015814627a2007c001001e028c4eb400f814e19bc00790e301462792007c4c30ffe1de400780a313aa4ca408e89de801f039c05d400d8002007c05180a7001e041400a8029250a00344f289d713b250f4871400d8002003c08280a3003e029c00a8029250a039c0188a0b13fe179c87187ff10021f1c3a183030c820b9400685cd0b9e27ac1de8275019900c600781050146007c053801500524a14018812522d61ddc74287410d560bfc2f18d93258900c600781050146007c053801500524a140738a1b21c61ffc40186c9001a04744f68a1501b216fc068402994aa27a450f8001024a283c22f84c30cee039c8b5877d0eee1e0408180bb0f861d043c187090bba27f418182ff03c212a40ae815f14860b9c20a81bf01921dfc0d190830bd236a200ac0a7004e00544f48a1f0986117c09284850f020d3c9a5401581ce003400a85e7004e0cfc1a1802313b2022494b850b003300e4023401586862792007c00f003e01a40518027099a0cfc0a38013002a3bf400c8a54804f000403d8a0e8033051c051833f047200540098069003210a421780230bbe02547c3837d11a9008e4d589fc803300040348553013a1ea48168a0e802b0004011401383ce01a2007c06903ce000400780a314ee532c0a3810f1fda01a4053801f0026009c00a80570032283c266916d0f021de43a587a91b2e02041aa40198bce367200ac001021e00e400c8015007e00a407e8fba804f00040a3806914aa282c06184cd1dfa0062009d4cb01c6440c6748ceb00a6015c22d8ce319ce02841de85110c222aba008c6130c22026a007c001028e004ca1580a3003e003c0468011003a51a4788860b04aa3bbc09640118002028c009801f001e02340a392c928562c9c02288d4801f0004051814701e600440138af5001d009e00080db028e2c9c7b394aa8023028c0cc872900320ce400891e68027000403480a70146051c67d80b3099a079c5058a0f13fe33842f380130c1633f200fc9810002009c4bd8973014600cc2df8043130a01a44b78671028e13340f383431dfa43cc00f8030808703dc4be40338122041401984c312e900ce08480df020a343c0468d5712ea04944b74027804e04140484027814625bc4ba8001130a005c03480e70212193c8e089730206021c281803f00c20192011c0c50cb201c400c805c8043028c4b74013820a036c0098b370ff245d425d8cdd0e262d4200cc00101e61a7400c8009007e012c0218ee1009e435c96482f5012e0142004c01901e61a74004401f803200e42858008802b00fc01c81b08013036c6ff80148003009c0788001003e008c00084ff001242740848653004e2584010807928020b6c58d401f814a439c1bf803309fe3d04031800900f2067c00f90c28047000427f8009213a00cc6398079014a439c1d580271f7e3b5c01185e08003000400480271f7e015402482f901d20bcc11c864f00e601b403e821d024e0a3c0484055814a4202000c3b5014a141c248837f004e03a406f8f41000229dc08b40018002141c01380e901be02a405580b7010a194c2dd8ecd00de0152055c02701d2194c06f90d68153009c074865301be00cc6d290d680030294283849106fe009c07480df09263d040198c73001203e401680a908b63fb400040a9804e372a052c02701490026283802700121244052c65101d101e679d8027814a02a403e807300da0dfc1c8801b0d3a039c01380790926323c048407981ce01e434d8b4d005a455c14c8090804f02941c8802705f102a61da80a506fe0e44051803301ce03546d28f5f0696045a052c0e70d3a12442378471014600cc06a83b3075a01dc6d28f5f005a0d2c11c409b83ce1d2483c407f88a601fc1da40998bc604644b74093800e286c261845f2536142c28e8070811f17d405340758a22038a033c01d160a0b0c30580b12066039c9b94055814644c201ec4cd00d1002600d800907220dfc01e805503a2045a02ac5070926194407680332692026a01ec06300130dfc02a848d072200f41d580dd0146066403381150012046c0168e5f0471002600480a910e9019e283803300e9000e0338002811b5264001407fa4ae000a03ec261000501e6070800280e709a4001406d84ce000a02ac16f000500f6001803302de0ed401e80e118de000c0b78033007a037c32983f9269100f607681092691)) (q (ReplayFast.packedGroup 4 0x3c0088343143d0046034814703ce00540358f111dde0062007c9e913b2079c04f80a68007000400480030146275c4ec84c308be003c4b7800113ae039c05d811d014e008c8c089de801f028c00180f7021227843278b4929da25ba001c009067e0034085814705ee140c669800f0022287c09280f71496000c00e80e28007051c08486531aae0cdc00180671a42168c6ac401d8a06039c0d7818900b500461a18008801f0d0c0154009801a051c004800f003a007c00881090ca200b40128603005605340848653028e0bdc6b880210062130c24080d11d4a25d408e8a1480630004073801d140e140c0f7808f0ac601046a2402180560424328855b00e2156c0a382f71ae20074010800109861474503808f1ab900ae0008a0f0986287a010c42901a20084ad24025828e002400f801102121944016865305ee032c007801d004a29dc0e1803703a2216c7ec82c5008200ac09a402d800229540498a0a8057051c17b8d71003a00ac7378d571ce637cc6f38ddb08320494091893305a2017a015c14705ee35c40158125004100ae69486131ab1008606885bf0041009600080110a82051c007800905ee007c6b8800d0216252c7228d3f00e604946f68a1f1436034430b85bf007600864ba8025142900460a3800f00120bdc00f801d00d2) (q (ReplayFast.packedGroup 2 0x2a007c0010036001c03480a3002e275c04c8d3a801b000c07b80ed08a601fc3299375084a4f62004c0ff0007006c003800f000600240518027001a0cfc0828069099a042c0a380f30d3a3554008803f0312041c01a401186723b848f3400f8006041400940038012003400180a3005201a419f810b0186) (ReplayFast.packedGroup 1 0x2400d80a3000e000c07a800d00d2079c0008a4313d2287c015806b000a00ba000c0010036001c03481e701464a1400789d913fe0d0c26690f30a22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35034 : (runProg 6 (evenMask 217) (s35034,get4 s35034 0) p35034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h90 h93 h96 h99 h100 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R (R Z5374 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1974,(R (R Z6554 u28 28) u108 108),Z1974,Z1974⟩,⟨Z2858,(R (R Z7739 u28 28) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4527,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5507 u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2151,Z6905,Z2151,Z2151⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4784 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R Z5803 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2388 126),(R Z7155 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3425⟩,⟨⟨Z599,(R (R (R Z5205 u22 22) u26 26) u90 90),Z599,Z599⟩,⟨(R u100 Z1741 100),(R Z6094 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2548 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4034 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5390 u26 26) u90 90),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2018 71),Z6662,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2907,(R Z7760 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z308 7),(R Z4587 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,Z5736,Z1129,Z1129⟩,⟨Z2198,Z6968,Z2198,Z2198⟩,(R u126 Z3205 126)⟩,⟨⟨Z493,Z4852,Z493,Z493⟩,⟨Z1392,Z5825,Z1392,Z1392⟩,⟨Z2423,(R Z7223 u108 108),Z2423,Z2423⟩,Z3491⟩,⟨⟨(R u78 Z685 78),(R Z5277 u22 22),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1787 u36 36),(R Z6206 u99 99),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2619,(R Z7491 u28 28),Z2619,Z2619⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4271 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u20 20),(R (R Z5406 u26 26) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z2061 100),Z6751,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2946 57),(R Z7789 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4638,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z5762,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,Z7010,Z2245,Z2245⟩,Z3323⟩,⟨⟨Z543,Z4871,Z543,Z543⟩,⟨(R u32 Z1558 32),(R Z5858 u117 117),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2454,Z7262,Z2454,Z2454⟩,Z3572⟩,⟨⟨(R u7 Z716 7),(R Z5301 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,Z6358,Z1893,Z1893⟩,⟨Z2668,(R Z7598 u99 99),Z2668,Z2668⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),Z5468,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2089 57),(R Z6837 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7839 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4691 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1227 84),(R Z5782 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7073,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3376⟩,⟨⟨Z573,(R Z4893 u127 127),Z573,Z573⟩,⟨(R u65 Z1692 65),Z5986,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2500,(R Z7322 u28 28),Z2500,Z2500⟩,Z3651⟩,⟨⟨Z754,(R (R Z5322 u26 26) u90 90),Z754,Z754⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6434 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2821 u117 117),(R Z7647 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3967,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1981 7),(R Z6574 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7744 u28 28) u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4543,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1103,Z5711,Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),Z6923,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z436,(R (R Z4791 u26 26) u90 90),Z436,Z436⟩,⟨Z1368,(R Z5810 u127 127),Z1368,Z1368⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7165 u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3439⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z5218 u22 22) u117 117),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u100 Z1749 100),Z6114,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7458,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4047 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),(R (R Z5394 u26 26) u90 90),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2030,(R Z6690 u108 108),Z2030,Z2030⟩,⟨Z2920,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z319 71),Z4598,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5745,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z6977,Z2212,Z2212⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z514,(R Z4858 u127 127),Z514,Z514⟩,⟨Z1430,Z5835,Z1430,Z1430⟩,⟨Z2429,(R Z7244 u108 108),Z2429,Z2429⟩,Z3503⟩,⟨⟨(R u78 Z693 78),(R Z5282 u22 22),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1791,(R Z6254 u28 28),Z1791,Z1791⟩,⟨Z2632,Z7565,Z2632,Z2632⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4277 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R (R Z5410 u26 26) u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z2068 100),Z6761,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2951 121),(R Z7796 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4647 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5769,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,(R Z7023 u108 108),Z2252,Z2252⟩,Z3335⟩,⟨⟨Z547,(R Z4875 u127 127),Z547,Z547⟩,⟨(R u93 Z1591 93),(R (R Z5865 u117 117) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2472,(R Z7275 u99 99),Z2472,Z2472⟩,Z3618⟩,⟨⟨(R u7 Z723 7),(R Z5305 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,(R Z6374 u99 99),Z1902,Z1902⟩,⟨Z2732,(R Z7603 u116 116),Z2732,Z2732⟩,Z3805⟩⟩,⟨⟨⟨Z141,(R (R Z4305 u26 26) u90 90),Z141,Z141⟩,⟨(R u84 Z1013 84),Z5474,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2102 57),(R Z6845 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3021 57),(R Z7845 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R Z4710 u117 117),Z387,Z387⟩,⟨(R u57 Z1251 57),(R Z5787 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2332,(R Z7080 u116 116),Z2332,Z2332⟩,Z3384⟩,⟨⟨Z578,(R (R Z4900 u117 117) u127 127),Z578,Z578⟩,⟨(R u65 Z1704 65),(R Z6002 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2504,(R (R Z7358 u28 28) u108 108),Z2504,Z2504⟩,Z3672⟩,⟨⟨(R u32 Z778 32),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1951,(R Z6486 u116 116),Z1951,Z1951⟩,⟨Z2829,(R Z7692 u28 28),Z2829,Z2829⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3987 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z5382 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R Z6622 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2884,(R (R Z7751 u28 28) u99 99),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z288 78),Z4562,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1114,(R Z5716 u127 127),Z1114,Z1114⟩,⟨(R Z2183 u108 108),Z6927,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1374,(R Z5816 u127 127),Z1374,Z1374⟩,⟨Z2404,(R Z7192 u28 28),Z2404,Z2404⟩,Z3446⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5268 u22 22),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u100 Z1753 100),Z6138,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2596,(R Z7475 u108 108),Z2596,Z2596⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4214 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R (R Z5398 u26 26) u90 90),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2046,(R Z6710 u116 116),Z2046,Z2046⟩,⟨(R Z2927 u116 116),(R (R Z7768 u28 28) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4610,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5752 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2234,(R Z6982 u28 28),Z2234,Z2234⟩,(R u126 Z3301 126)⟩,⟨⟨Z523,Z4863,Z523,Z523⟩,⟨(R u93 Z1485 93),(R Z5842 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2438,(R Z7252 u28 28),Z2438,Z2438⟩,Z3519⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5286 u22 22),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u116 116),(R Z6310 u28 28),(R (R u100 (R Z1867 u99 99) 100) u116 116),(R (R u100 (R Z1867 u99 99) 100) u116 116)⟩,⟨Z2657,(R Z7589 u28 28),Z2657,Z2657⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4283 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z958,Z958⟩,⟨Z2072,(R Z6789 u108 108),Z2072,Z2072⟩,⟨(R u121 Z2956 121),(R (R Z7821 u99 99) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4670 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z1202 32),Z5774,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2261,Z7035,Z2261,Z2261⟩,Z3352⟩,⟨⟨Z553,Z4883,Z553,Z553⟩,⟨(R u32 Z1614 32),(R (R Z5871 u117 117) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2479 u64 64),(R Z7285 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3633⟩,⟨⟨(R u71 Z739 71),(R Z5310 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6394 u116 116),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7621 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4311 u26 26) u90 90) u127 127),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5480 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2119 121),Z6855,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),(R Z7850 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4727 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5791,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u125 125),Z7102,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3390⟩,⟨⟨Z586,(R (R (R Z5197 u22 22) u26 26) u90 90),Z586,Z586⟩,⟨Z1720,(R Z6022 u116 116),Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R Z7421 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩,⟨⟨Z791,(R (R Z5366 u26 26) u90 90),Z791,Z791⟩,⟨Z1957,(R Z6518 u108 108),Z1957,Z1957⟩,⟨Z2833,(R Z7723 u108 108),Z2833,Z2833⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),(R Z6642 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7755 u28 28) u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z4579,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1124 u94 94),Z5722,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2188 u108 108),Z6940,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u78 Z479 78),Z4807,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1388,Z5820,Z1388,Z1388⟩,⟨Z2408,(R Z7200 u116 116),Z2408,Z2408⟩,Z3471⟩,⟨⟨(R u78 Z679 78),(R (R Z5273 u22 22) u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1757,Z6174,Z1757,Z1757⟩,⟨(R Z2610 u116 116),(R Z7485 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4246 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R (R (R Z5402 u26 26) u90 90) u127 127),Z917,Z917⟩,⟨(R Z2055 u36 36),(R Z6738 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2939 57),(R (R Z7780 u99 99) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4619 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5757 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6996 u28 28),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3317⟩,⟨⟨Z535,(R Z4867 u127 127),Z535,Z535⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5852 u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2450 u127 127),(R Z7256 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3546⟩,⟨⟨(R u7 Z707 7),(R Z5290 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R Z6334 u108 108),Z1871,Z1871⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7593 u28 28) u108 108),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3782⟩⟩,⟨⟨⟨Z88,(R (R Z4291 u26 26) u90 90),Z88,Z88⟩,⟨(R u84 Z998 84),Z5454,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2076,(R Z6808 u28 28),Z2076,Z2076⟩,⟨(R u121 Z2963 121),(R (R (R Z7828 u99 99) u108 108) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4682,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R Z5778 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2267 u36 36),Z7048,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3359⟩,⟨⟨Z561,(R Z4888 u127 127),Z561,Z561⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,(R Z7289 u108 108),Z2488,Z2488⟩,Z3644⟩,⟨⟨(R u71 Z746 71),(R (R Z5318 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,Z6418,Z1925,Z1925⟩,⟨(R u126 Z2813 126),(R Z7627 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4355 u117 117),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1046 u22 22),Z5489,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2126 121),(R Z6878 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z418 65),(R Z4775 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,Z5797,Z1353,Z1353⟩,⟨(R u126 Z2380 126),(R (R Z7133 u28 28) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3417⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5201 u22 22) u26 26) u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1735 u36 36),(R Z6062 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2535 121),(R Z7444 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨Z802,(R (R Z5370 u26 26) u90 90),Z802,Z802⟩,⟨Z1966,(R Z6538 u28 28),Z1966,Z1966⟩,⟨Z2843,(R Z7735 u28 28),Z2843,Z2843⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R Z5375 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1975,(R Z6558 u28 28),Z1975,Z1975⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7740 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4531,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5508 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6911,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4788 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5805,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7158,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3427⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z5206 u22 22) u26 26) u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1743,Z6098,Z1743,Z1743⟩,⟨(R Z2556 u117 117),(R Z7452 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5391 u26 26) u90 90),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2019 71),(R Z6666 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2912,(R (R Z7761 u28 28) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u7 Z315 7),Z4590,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z5738,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,(R Z6972 u28 28),Z2204,Z2204⟩,(R u126 Z3207 126)⟩,⟨⟨Z499,Z4853,Z499,Z499⟩,⟨Z1393,Z5826,Z1393,Z1393⟩,⟨Z2425,Z7224,Z2425,Z2425⟩,Z3498⟩,⟨⟨(R u78 Z687 78),(R Z5278 u22 22),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1788 u36 36),(R Z6218 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2620,(R Z7526 u28 28),Z2620,Z2620⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4273 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R (R (R Z5407 u26 26) u90 90) u127 127),Z943,Z943⟩,⟨(R u100 Z2062 100),(R Z6754 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2947 57),(R Z7791 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4639,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z5763,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,(R Z7016 u99 99),Z2246,Z2246⟩,Z3326⟩,⟨⟨Z544,(R Z4872 u117 117),Z544,Z544⟩,⟨(R u32 Z1560 32),Z5860,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2459,(R Z7263 u116 116),Z2459,Z2459⟩,Z3575⟩,⟨⟨(R u7 Z719 7),(R (R Z5302 u22 22) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,(R Z6362 u28 28),Z1894,Z1894⟩,⟨Z2671,Z7600,Z2671,Z2671⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5469 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2091 57),(R Z6839 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,Z7841,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),Z4698,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u96 96),(R Z5783 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7076,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3378⟩,⟨⟨Z574,Z4895,Z574,Z574⟩,⟨(R u65 Z1694 65),(R Z5990 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u108 108),Z7337,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3661⟩,⟨⟨Z758,(R (R (R Z5323 u26 26) u90 90) u117 117),Z758,Z758⟩,⟨(R (R Z1948 u46 46) u54 54),Z6438,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,Z7675,Z2825,Z2825⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3982 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R (R Z5379 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),(R Z6586 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u127 127),(R Z7745 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4551 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1105,(R Z5713 u117 117),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z6924,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z440,(R (R Z4792 u26 26) u90 90),Z440,Z440⟩,⟨Z1369,(R Z5812 u117 117),Z1369,Z1369⟩,⟨Z2401,Z7166,Z2401,Z2401⟩,Z3441⟩,⟨⟨(R u78 Z629 78),(R Z5260 u22 22),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u100 Z1750 100),Z6118,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7460,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4189 u22 22) u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),(R (R Z5395 u26 26) u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2033,(R (R Z6694 u108 108) u116 116),Z2033,Z2033⟩,⟨Z2924,(R (R Z7765 u28 28) u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z320 71),Z4599,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5746 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,(R Z6978 u108 108),Z2213,Z2213⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z515,Z4859,Z515,Z515⟩,⟨(R u84 Z1440 84),(R Z5836 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2431,(R Z7246 u116 116),Z2431,Z2431⟩,Z3505⟩,⟨⟨(R u78 Z696 78),(R Z5283 u22 22),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u100 Z1857 100),Z6282,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2634,(R Z7568 u28 28),Z2634,Z2634⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4278 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z2069 100),(R Z6762 u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2952 121),Z7816,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4659 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,Z5771,Z1177,Z1177⟩,⟨Z2254,Z7024,Z2254,Z2254⟩,Z3337⟩,⟨⟨Z548,Z4876,Z548,Z548⟩,⟨(R (R Z1604 u96 96) u127 127),Z5866,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7276 u99 99) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3619⟩,⟨⟨(R u7 Z725 7),(R (R Z5306 u22 22) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1908,Z6378,Z1908,Z1908⟩,⟨Z2735,Z7604,Z2735,Z2735⟩,Z3806⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4306 u26 26) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5475,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2112 121),(R Z6852 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),(R Z7846 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4711 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5788 u127 127),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2336,Z7081,Z2336,Z2336⟩,Z3385⟩,⟨⟨Z580,Z4901,Z580,Z580⟩,⟨(R Z1706 u99 99),Z6006,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2505 u108 108),(R Z7409 u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3675⟩,⟨⟨(R Z780 u14 14),(R (R Z5363 u26 26) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1952,(R Z6494 u28 28),Z1952,Z1952⟩,⟨Z2830,(R (R Z7693 u28 28) u108 108),Z2830,Z2830⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3990,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5383 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R Z6630 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,(R (R (R Z7752 u28 28) u99 99) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z290 78),Z4567,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1118,Z5718,Z1118,Z1118⟩,⟨(R Z2185 u108 108),Z6929,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3120 u108 108)⟩,⟨⟨Z470,(R (R Z4796 u26 26) u90 90),Z470,Z470⟩,⟨Z1375,Z5817,Z1375,Z1375⟩,⟨Z2405,Z7193,Z2405,Z2405⟩,Z3447⟩,⟨⟨(R u93 Z637 93),(R Z5269 u22 22),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u100 Z1754 100),(R Z6142 u99 99),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2605,(R Z7481 u116 116),Z2605,Z2605⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4221 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2050,Z6725,Z2050,Z2050⟩,⟨Z2928,(R Z7777 u99 99),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z328 71),Z4611,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5754,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6986,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R u126 Z3302 126)⟩,⟨⟨Z525,(R Z4864 u117 117),Z525,Z525⟩,⟨(R u93 Z1487 93),(R Z5846 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2440,(R (R Z7253 u28 28) u108 108),Z2440,Z2440⟩,Z3521⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5287 u22 22),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),Z6318,(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7590 u28 28) u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4286 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R (R Z5415 u26 26) u90 90),Z961,Z961⟩,⟨(R u100 Z2073 100),Z6790,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2957 121),(R Z7822 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4671 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5775 u117 117),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2263 u36 36),Z7038,(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3353⟩,⟨⟨Z555,Z4884,Z555,Z555⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5872 u127 127),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7286,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3635⟩,⟨⟨(R u71 Z740 71),(R (R Z5312 u22 22) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6398,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7622,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4327,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5482,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2121 121),(R (R Z6865 u99 99) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),(R (R Z7851 u108 108) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4730 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5793,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2346 u125 125),Z7113,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3412⟩,⟨⟨Z589,(R (R (R Z5198 u22 22) u26 26) u90 90),Z589,Z589⟩,⟨Z1729,Z6026,Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R Z7434 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩,⟨⟨(R u78 Z795 78),(R (R Z5367 u26 26) u90 90),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1960,Z6522,Z1960,Z1960⟩,⟨Z2834,(R (R Z7728 u108 108) u116 116),Z2834,Z2834⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5387 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),(R (R Z6646 u99 99) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7756 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z296 u69 69),Z4582,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1126 u94 94),Z5723,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,(R Z6944 u116 116),Z2189,Z2189⟩,(R u126 Z3201 126)⟩,⟨⟨Z481,Z4808,Z481,Z481⟩,⟨Z1389,Z5821,Z1389,Z1389⟩,⟨Z2411,(R Z7213 u116 116),Z2411,Z2411⟩,Z3472⟩,⟨⟨(R u78 Z680 78),(R Z5274 u22 22),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1758,Z6190,Z1758,Z1758⟩,⟨Z2611,(R Z7486 u116 116),Z2611,Z2611⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4254 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R (R Z5403 u26 26) u90 90),Z932,Z932⟩,⟨(R u100 Z2057 100),Z6739,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2940 57),(R Z7781 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4623,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z5758,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z6997 u28 28) u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3318⟩,⟨⟨Z538,Z4868,Z538,Z538⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5853 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2451 u127 127),(R Z7258 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3547⟩,⟨⟨(R u7 Z710 7),(R (R Z5291 u22 22) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1874,Z6338,Z1874,Z1874⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7594 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4294 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z5464,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2080,(R Z6814 u108 108),Z2080,Z2080⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7830 u99 99) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4683,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),(R Z5779 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2295,(R Z7049 u108 108),Z2295,Z2295⟩,Z3372⟩,⟨⟨Z564,Z4889,Z564,Z564⟩,⟨(R u1 Z1666 1),Z5970,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,(R Z7290 u116 116),Z2489,Z2489⟩,Z3645⟩,⟨⟨(R u71 Z748 71),(R (R Z5319 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1928,(R Z6422 u99 99),Z1928,Z1928⟩,⟨(R u126 Z2815 126),(R (R Z7628 u108 108) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4359,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z1047 u22 22) u29 29),Z5494,(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u121 Z2128 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z421 65),(R Z4777 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,Z5799,Z1355,Z1355⟩,⟨(R u126 Z2382 126),(R Z7141 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3420⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5202 u22 22) u26 26) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1736 u36 36),Z6070,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2541 121),(R Z7448 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨(R Z809 u96 96),(R (R Z5371 u26 26) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1969,(R (R Z6542 u28 28) u99 99),Z1969,Z1969⟩,⟨Z2848,(R Z7736 u28 28),Z2848,Z2848⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R (R Z5376 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1976,(R (R Z6562 u28 28) u116 116),Z1976,Z1976⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7742 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1060 93),Z5708,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6920,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3071⟩,⟨⟨(R u65 Z430 65),(R (R Z4789 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z5806 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2391 126),(R Z7163 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3428⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R (R (R (R Z5207 u22 22) u26 26) u90 90) u127 127),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1744,Z6102,Z1744,Z1744⟩,⟨Z2560,Z7456,Z2560,Z2560⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5392 u26 26) u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u71 Z2023 71),Z6670,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2913,(R Z7762 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z316 7),Z4594,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z5741,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z6973,Z2207,Z2207⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z503,Z4854,Z503,Z503⟩,⟨(R u84 Z1428 84),(R Z5827 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2426,(R Z7225 u116 116),Z2426,Z2426⟩,Z3500⟩,⟨⟨(R u78 Z689 78),(R Z5279 u22 22),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1789 u36 36),Z6222,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2623,(R (R Z7527 u28 28) u108 108),Z2623,Z2623⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4274 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z944 84),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2064,Z6755,Z2064,Z2064⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7792 u108 108) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4642,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5766,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,(R Z7019 u99 99),Z2248,Z2248⟩,Z3327⟩,⟨⟨Z545,Z4873,Z545,Z545⟩,⟨(R u32 Z1562 32),(R Z5862 u127 127),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2461,Z7264,Z2461,Z2461⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R (R Z5303 u22 22) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1898,Z6366,Z1898,Z1898⟩,⟨Z2677,(R Z7601 u108 108),Z2677,Z2677⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4302 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5472 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2095 57),(R Z6843 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z7842 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4702,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R (R Z5785 u117 117) u127 127),Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7078 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3380⟩,⟨⟨Z575,Z4896,Z575,Z575⟩,⟨(R u65 Z1695 65),Z5994,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2502 u108 108),(R Z7354 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3663⟩,⟨⟨(R u32 Z768 32),(R (R Z5324 u26 26) u90 90),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6442 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,(R Z7676 u116 116),Z2826,Z2826⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3985 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z5380 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),Z6590,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7749 u28 28) u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4554,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1108,Z5714,Z1108,Z1108⟩,⟨Z2171,(R Z6925 u99 99),Z2171,Z2171⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4793 u26 26) u90 90),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1372,Z5814,Z1372,Z1372⟩,⟨Z2402,(R Z7167 u108 108),Z2402,Z2402⟩,Z3443⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5266 u22 22),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u100 Z1751 100),Z6126,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7470 u99 99) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3729⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4190 u22 22) u26 26) u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,(R (R (R Z5396 u26 26) u90 90) u127 127),Z897,Z897⟩,⟨Z2038,(R Z6698 u108 108),Z2038,Z2038⟩,⟨(R Z2925 u116 116),(R (R Z7766 u28 28) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4602,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5750,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2215,Z6979,Z2215,Z2215⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z519,Z4861,Z519,Z519⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5837 u127 127),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2432,(R Z7248 u28 28),Z2432,Z2432⟩,Z3506⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5284 u22 22) u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116),Z6294,(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116)⟩,⟨Z2635,(R Z7578 u28 28),Z2635,Z2635⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4279 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2070,(R Z6783 u28 28),Z2070,Z2070⟩,⟨(R u121 Z2953 121),(R Z7818 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4663,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5772,Z1182,Z1182⟩,⟨Z2255,(R Z7025 u116 116),Z2255,Z2255⟩,Z3341⟩,⟨⟨Z550,Z4877,Z550,Z550⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5868 u127 127),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7277 u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3620⟩,⟨⟨(R u71 Z733 71),(R (R Z5308 u22 22) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1919 u69 69),(R Z6386 u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7612 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4307 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5476,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2115 121),Z6853,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z7847,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4719 u117 117) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5789,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2342 u125 125),Z7090,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3386⟩,⟨⟨Z583,(R Z4902 u127 127),Z583,Z583⟩,⟨Z1712,(R Z6014 u108 108),Z1712,Z1712⟩,⟨(R Z2506 u108 108),(R Z7413 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3677⟩,⟨⟨(R u78 Z785 78),(R (R Z5364 u26 26) u90 90),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1954,(R Z6506 u99 99),Z1954,Z1954⟩,⟨Z2831,(R Z7701 u108 108),Z2831,Z2831⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4010,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z5384 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),(R Z6634 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,(R (R Z7753 u28 28) u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z291 78),(R Z4575 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1121,Z5719,Z1121,Z1121⟩,⟨(R Z2186 u108 108),Z6931,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u78 Z473 78),(R (R Z4797 u26 26) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1379,Z5818,Z1379,Z1379⟩,⟨Z2406,(R Z7198 u108 108),Z2406,Z2406⟩,Z3469⟩,⟨⟨(R u93 Z641 93),(R Z5270 u22 22),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1755,(R Z6162 u116 116),Z1755,Z1755⟩,⟨(R Z2607 u116 116),(R Z7483 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4223 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R Z5400 u26 26) u90 90),Z909,Z909⟩,⟨(R Z2052 u36 36),Z6731,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2929 u116 116),(R (R Z7778 u99 99) u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4614,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5755,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6993 u28 28),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R u126 Z3304 126)⟩,⟨⟨Z526,Z4865,Z526,Z526⟩,⟨(R u93 Z1490 93),Z5850,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2448 u127 127),(R Z7254 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3524⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5288 u22 22) u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116),(R Z6322 u99 99),(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116)⟩,⟨(R Z2661 u116 116),(R Z7591 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4287 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R (R (R Z5416 u26 26) u90 90) u127 127),Z969,Z969⟩,⟨(R u100 Z2074 100),(R Z6791 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2961 121),(R (R Z7823 u99 99) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4674,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),Z5776,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2264 u36 36),(R Z7043 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3355⟩,⟨⟨Z557,Z4886,Z557,Z557⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5954,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2482,(R Z7287 u108 108),Z2482,Z2482⟩,Z3641⟩,⟨⟨(R u71 Z742 71),(R (R Z5316 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6406,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u126 Z2809 126),(R Z7623 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4334,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1023,Z5483,Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z6866 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),(R Z7852 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4768 u22 22) u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5794,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2347 u125 125),Z7123,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3413⟩,⟨⟨Z593,(R (R (R Z5199 u22 22) u26 26) u90 90),Z593,Z593⟩,⟨Z1732,Z6046,Z1732,Z1732⟩,⟨(R u57 Z2516 57),(R Z7440 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3696⟩,⟨⟨(R u78 Z797 78),(R (R Z5368 u26 26) u90 90),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1962,(R Z6526 u116 116),Z1962,Z1962⟩,⟨Z2836,(R Z7729 u108 108),Z2836,Z2836⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R (R Z5388 u26 26) u90 90),Z859,Z859⟩,⟨(R u71 Z2012 71),(R Z6650 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7758 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4585 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1127 u94 94),(R Z5734 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,(R Z6961 u28 28),Z2194,Z2194⟩,(R u126 Z3202 126)⟩,⟨⟨(R u78 Z484 78),Z4849,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1390,Z5823,Z1390,Z1390⟩,⟨Z2413,(R Z7217 u28 28),Z2413,Z2413⟩,Z3475⟩,⟨⟨(R u78 Z682 78),(R Z5275 u22 22),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1763,(R Z6194 u28 28),Z1763,Z1763⟩,⟨(R Z2612 u116 116),Z7487,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4269 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2058,(R Z6744 u108 108),Z2058,Z2058⟩,⟨(R u57 Z2941 57),(R Z7787 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4627,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1165 71),Z5759,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2241 u99 99),(R Z6998 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3319⟩,⟨⟨Z540,Z4869,Z540,Z540⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5854,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2452 u127 127),Z7260,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3559⟩,⟨⟨(R u7 Z713 7),(R Z5293 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,(R Z6342 u116 116),Z1879,Z1879⟩,⟨(R Z2665 u99 99),(R (R Z7595 u28 28) u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4295 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),Z5465,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2083,Z6815,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7831 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4686,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1221 84),Z5780,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,Z7050,Z2310,Z2310⟩,Z3373⟩,⟨⟨(R Z569 u28 28),Z4891,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1672 1),Z5974,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2490,Z7291,Z2490,Z2490⟩,Z3647⟩,⟨⟨(R u71 Z749 71),(R (R Z5320 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,Z6426,Z1931,Z1931⟩,⟨(R u126 Z2816 126),(R Z7630 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4366 u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1049 u29 29),(R Z5498 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2131,(R Z6880 u108 108),Z2131,Z2131⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z422 65),(R Z4782 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5800,Z1358,Z1358⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7144,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3422⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5203 u22 22) u26 26) u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u100 Z1739 100),(R Z6074 u99 99),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2542 121),(R (R Z7449 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨Z811,(R (R (R Z5372 u26 26) u90 90) u127 127),Z811,Z811⟩,⟨Z1971,(R Z6546 u28 28),Z1971,Z1971⟩,⟨Z2850,(R (R Z7737 u28 28) u108 108),Z2850,Z2850⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R (R Z5377 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1977,(R Z6566 u28 28),Z1977,Z1977⟩,⟨(R Z2874 u117 117),(R Z7743 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z247,Z4542,Z247,Z247⟩,⟨(R (R Z1072 u69 69) u117 117),Z5710,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2160 u58 58),(R Z6922 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4790 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1366 u28 28),Z5809,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7164,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3430⟩,⟨⟨(R Z625 u29 29),(R Z5212 u22 22),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1746,Z6110,Z1746,Z1746⟩,⟨Z2576,(R Z7457 u108 108),Z2576,Z2576⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4046 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨(R Z2024 u99 99),(R Z6682 u116 116),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2914,(R (R Z7763 u28 28) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z317 7),Z4595,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z5744,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z6976,Z2210,Z2210⟩,Z3231⟩,⟨⟨Z509,Z4857,Z509,Z509⟩,⟨(R u84 Z1429 84),(R Z5831 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2428,Z7243,Z2428,Z2428⟩,Z3501⟩,⟨⟨(R u78 Z691 78),(R (R Z5281 u22 22) u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1790 u36 36),(R Z6226 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2630,Z7538,Z2630,Z2630⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4275 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R (R Z5409 u26 26) u90 90),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z2067 100),(R Z6760 u108 108),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2949 121),(R Z7793 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4646 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5768,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,Z7022,Z2249,Z2249⟩,Z3333⟩,⟨⟨Z546,Z4874,Z546,Z546⟩,⟨(R u93 Z1590 93),(R Z5864 u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2463,(R (R Z7274 u99 99) u108 108),Z2463,Z2463⟩,Z3616⟩,⟨⟨(R u7 Z722 7),(R Z5304 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1899,Z6370,Z1899,Z1899⟩,⟨(R (R Z2691 u20 20) u36 36),Z7602,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4303 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z5473,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2099 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R (R Z7844 u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4706 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1250 57),Z5786,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2321 u61 61),Z7079,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3382⟩,⟨⟨Z577,(R Z4897 u127 127),Z577,Z577⟩,⟨(R u65 Z1703 65),Z5998,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u108 108),(R Z7357 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3671⟩,⟨⟨(R u32 Z777 32),(R (R Z5325 u26 26) u90 90),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6446,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2827,(R (R Z7683 u108 108) u116 116),Z2827,Z2827⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3986 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R Z6594 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,(R (R (R Z7750 u28 28) u99 99) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z287 78),Z4559,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1112,Z5715,Z1112,Z1112⟩,⟨Z2180,Z6926,Z2180,Z2180⟩,Z3104⟩,⟨⟨(R Z462 u14 14),(R (R Z4794 u26 26) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1373,(R Z5815 u127 127),Z1373,Z1373⟩,⟨Z2403,(R (R Z7168 u108 108) u116 116),Z2403,Z2403⟩,Z3445⟩,⟨⟨(R u78 Z632 78),(R (R Z5267 u22 22) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u100 Z1752 100),(R Z6130 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7472 u99 99) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3732⟩⟩,⟨⟨⟨Z35,(R (R (R Z4191 u22 22) u26 26) u90 90),Z35,Z35⟩,⟨(R u84 Z902 84),(R (R Z5397 u26 26) u90 90),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2044,(R Z6702 u116 116),Z2044,Z2044⟩,⟨(R Z2926 u116 116),(R Z7767 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4607 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5751 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2228,Z6981,Z2228,Z2228⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z522,Z4862,Z522,Z522⟩,⟨(R u93 Z1484 93),Z5841,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2434,(R Z7251 u28 28),Z2434,Z2434⟩,Z3517⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5285 u22 22),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u108 108),Z6306,(R (R u100 (R Z1866 u99 99) 100) u108 108),(R (R u100 (R Z1866 u99 99) 100) u108 108)⟩,⟨Z2652,(R Z7588 u28 28),Z2652,Z2652⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4282 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2071,Z6784,Z2071,Z2071⟩,⟨(R u121 Z2955 121),(R Z7820 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4666,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1191 32),(R Z5773 u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2258,Z7026,Z2258,Z2258⟩,Z3351⟩,⟨⟨Z551,(R Z4882 u127 127),Z551,Z551⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5869 u117 117),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7284,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3632⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5309 u22 22) u117 117) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6390,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7615 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4310 u26 26) u90 90) u127 127),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5479,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2117 121),(R Z6854 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),(R (R Z7849 u108 108) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4722,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),Z5790,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u125 125),(R Z7097 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3388⟩,⟨⟨Z584,(R (R (R Z5193 u22 22) u26 26) u90 90),Z584,Z584⟩,⟨Z1718,Z6018,Z1718,Z1718⟩,⟨Z2507,(R Z7419 u108 108),Z2507,Z2507⟩,Z3689⟩,⟨⟨(R u78 Z788 78),(R (R Z5365 u26 26) u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1956,Z6510,Z1956,Z1956⟩,⟨Z2832,Z7704,Z2832,Z2832⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4014,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z5385 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),(R (R Z6638 u99 99) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2897,(R Z7754 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z292,Z4578,Z292,Z292⟩,⟨(R Z1123 u94 94),(R Z5721 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2187,Z6934,Z2187,Z2187⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u78 Z477 78),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1386,(R Z5819 u117 117),Z1386,Z1386⟩,⟨Z2407,Z7199,Z2407,Z2407⟩,Z3470⟩,⟨⟨(R u93 Z644 93),(R Z5272 u22 22),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1756,Z6166,Z1756,Z1756⟩,⟨(R Z2608 u116 116),(R (R Z7484 u108 108) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4239 u22 22) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R (R Z5401 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2053 u36 36),Z6733,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2930 u116 116),(R Z7779 u99 99),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4618 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5756,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2238 u108 108),(R Z6995 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z529,Z4866,Z529,Z529⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5851 u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2449,(R (R Z7255 u28 28) u116 116),Z2449,Z2449⟩,Z3545⟩,⟨⟨Z705,(R Z5289 u22 22),Z705,Z705⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6326,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7592 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3780⟩⟩,⟨⟨⟨Z87,(R (R Z4290 u26 26) u90 90),Z87,Z87⟩,⟨(R u84 Z997 84),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z2075 100),(R Z6804 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2962 121),(R (R Z7827 u99 99) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4679 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,Z5777,Z1212,Z1212⟩,⟨(R Z2266 u36 36),Z7044,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3357⟩,⟨⟨Z559,Z4887,Z559,Z559⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨Z2484,(R (R Z7288 u108 108) u116 116),Z2484,Z2484⟩,Z3642⟩,⟨⟨(R u71 Z745 71),(R (R Z5317 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1924,(R Z6410 u28 28),Z1924,Z1924⟩,⟨(R u126 Z2812 126),Z7626,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4343,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1044 u22 22) u29 29),Z5488,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2125 121),(R (R Z6867 u99 99) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z415 65),(R Z4774 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5796,Z1341,Z1341⟩,⟨(R u126 Z2377 126),(R Z7132 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3415⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5200 u22 22) u26 26) u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1734 u36 36),Z6058,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2518 57),Z7441,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1963,Z6530,Z1963,Z1963⟩,⟨Z2838,(R (R Z7734 u28 28) u99 99),Z2838,Z2838⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R (R Z5389 u26 26) u90 90) u127 127),Z864,Z864⟩,⟨(R u71 Z2013 71),(R Z6658 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7759 u28 28) u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4586 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),Z5735,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,Z6965,Z2196,Z2196⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z490 u90 90),Z4850,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1391,(R Z5824 u117 117),Z1391,Z1391⟩,⟨Z2422,(R Z7220 u99 99),Z2422,Z2422⟩,Z3489⟩,⟨⟨(R u78 Z683 78),(R (R Z5276 u22 22) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1779,Z6202,Z1779,Z1779⟩,⟨Z2613,(R Z7488 u116 116),Z2613,Z2613⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4270 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R (R Z5405 u26 26) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2059,Z6749,Z2059,Z2059⟩,⟨(R u57 Z2945 57),Z7788,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,(R Z4635 u117 117),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5760 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z7003,Z2243,Z2243⟩,Z3321⟩,⟨⟨Z541,Z4870,Z541,Z541⟩,⟨Z1553,(R Z5856 u127 127),Z1553,Z1553⟩,⟨(R Z2453 u127 127),(R Z7261 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3560⟩,⟨⟨(R u7 Z714 7),(R Z5296 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1885,Z6350,Z1885,Z1885⟩,⟨Z2667,(R Z7596 u28 28),Z2667,Z2667⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z5467,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2086 57),Z6830,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7834,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4690 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,Z5781,Z1224,Z1224⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7072 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R Z570 u28 28),Z4892,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1674 1),Z5978,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2495,(R Z7292 u116 116),Z2495,Z2495⟩,Z3649⟩,⟨⟨(R u71 Z751 71),(R (R Z5321 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1937,Z6430,Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z7631,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4523,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1050,(R Z5502 u127 127),Z1050,Z1050⟩,⟨Z2136,Z6901,Z2136,Z2136⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4783 u22 22) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1362 u28 28),(R Z5801 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2386 126),(R Z7153 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3424⟩,⟨⟨(R Z598 u108 108),(R (R (R (R Z5204 u22 22) u26 26) u90 90) u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u100 Z1740 100),Z6078,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2547 121),(R Z7450 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R u1 Z814 1),(R (R Z5373 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1972,(R Z6550 u28 28),Z1972,Z1972⟩,⟨Z2857,(R Z7738 u28 28),Z2857,Z2857⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35034 ok35034)
