import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s10309 : Store4 := (node (node (node (node (node (lf 548883) (lf 7584096337) (lf 837769590544482358) (lf 548883)) (node (lf 84023517546404981246148614) (lf 1925347) (lf 137997836402696) (lf 84023517546404981246148614)) (node (lf 12148056227) (lf 8121147495) (lf 138003205521450) (lf 12148056227)) (node (lf 35738356244535) (lf 3416479) (lf 936838887815561252) (lf 35738356244535))) (node (node (lf 13221666949) (lf 117112149942421) (lf 136351656640566) (lf 13221666949)) (node (lf 48930482233353) (lf 61029808136231) (lf 137998105427980) (lf 48930482233353)) (node (lf 129753983254668) (lf 2056427) (lf 1130522267014070342) (lf 129753983254668)) (node (lf 14295802051) (lf 136349643374616) (lf 14295802051) (lf 14295802051))) (node (node (lf 112711552835717) (lf 6510288983) (lf 1117015860944044096) (lf 112711552835717)) (node (lf 102265051635858) (lf 7584194667) (lf 1130525562327777302) (lf 102265051635858)) (node (lf 3691307031) (lf 3277079) (lf 666607513789169672) (lf 3691307031)) (node (lf 5973270537) (lf 963856088204754972) (lf 5973270537) (lf 5973270537))) (node (node (lf 7748434236364146507923) (lf 14832804045) (lf 126458199326806) (lf 7748434236364146507923)) (node (lf 2214846487) (lf 1657386792527921232) (lf 138003608223776) (lf 2214846487)) (node (lf 532505) (lf 3277151) (lf 8191246156226359771144) (lf 532505)) (node (lf 8707800064226900869260) (lf 954862082686713908) (lf 8707800064226900869260) (lf 8707800064226900869260)))) (node (node (node (lf 1597587) (lf 16107962577) (lf 12214337590) (lf 1597587)) (node (lf 118209782145171) (lf 15504007363) (lf 1130514566271811592) (lf 118209782145171)) (node (lf 6912663591) (lf 16712130775) (lf 138001997414462) (lf 6912663591)) (node (lf 5033746499) (lf 3383707) (lf 1044943972181000230) (lf 5033746499))) (node (node (lf 319495) (lf 990910679573102740) (lf 126456320278586) (lf 319495)) (node (lf 119307280507029) (lf 7584161895) (lf 137998641741844) (lf 119307280507029)) (node (lf 12550840499) (lf 2056413) (lf 1130522267282505802) (lf 12550840499)) (node (lf 954875284410613892) (lf 7896017197248293535772) (lf 954875284410613892) (lf 954875284410613892))) (node (node (lf 9961593097067841011718) (lf 8120967257) (lf 16107044928) (lf 9961593097067841011718)) (node (lf 12483518610) (lf 7584194605) (lf 137999044558874) (lf 12483518610)) (node (lf 135252212596886) (lf 3178785) (lf 7969687068957837836296) (lf 135252212596886)) (node (lf 1663051) (lf 126454307012636) (lf 1663051) (lf 1663051))) (node (node (lf 117108257235091) (lf 12913153249393756454942) (lf 15435874394) (lf 117108257235091)) (node (lf 4228112407) (lf 2023651) (lf 16844832806) (lf 4228112407)) (node (lf 34638576050203) (lf 3514795) (lf 693631310979350540) (lf 34638576050203)) (node (lf 5436465223) (lf 7896161325630509187124) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 4630585349) (lf 14430150867) (lf 8265105215404137693238) (lf 4630585349)) (node (lf 18143619768329) (lf 15638225061) (lf 1130484879725854732) (lf 18143619768329)) (node (lf 319497) (lf 16577650871) (lf 16845226046) (lf 319497)) (node (lf 13624729795) (lf 98966247473176) (lf 8191291226307494019142) (lf 13624729795))) (node (node (lf 10201669764) (lf 122610110881991) (lf 1117004865827602496) (lf 10201669764)) (node (lf 118757524684936) (lf 991337) (lf 137998775877654) (lf 118757524684936)) (node (lf 12282388643) (lf 3260675) (lf 1044949471014486096) (lf 12282388643)) (node (lf 127008023044291) (lf 837755296893321244) (lf 127008023044291) (lf 127008023044291))) (node (node (lf 5435957257) (lf 136903762043033) (lf 8265105231896812109908) (lf 5435957257)) (node (lf 15944730714125) (lf 1974509) (lf 1130525562596212762) (lf 15944730714125)) (node (lf 450613) (lf 3457325) (lf 7674584199774221926408) (lf 450613)) (node (lf 129206375243971) (lf 98967589650476) (lf 129206375243971) (lf 129206375243971))) (node (node (lf 99516071190661) (lf 1827030) (lf 128657893703776) (lf 99516071190661)) (node (lf 53330676293661) (lf 2056371) (lf 138003205521446) (lf 53330676293661)) (node (lf 4094124085) (lf 3482023) (lf 81366410854420) (lf 4094124085)) (node (lf 6375989323) (lf 12080332852) (lf 6375989323) (lf 6375989323)))) (node (node (node (lf 13221568645) (lf 14430134419) (lf 123157516910646) (lf 13221568645)) (node (lf 48929945346057) (lf 129757540286628) (lf 137998104789004) (lf 48929945346057)) (node (lf 10994736881380117200906) (lf 16712122584) (lf 1130525565414785092) (lf 10994736881380117200906)) (node (lf 1613893) (lf 10201071640) (lf 1613893) (lf 1613893))) (node (node (lf 1155085) (lf 9076798001593970114710) (lf 14227767360) (lf 1155085)) (node (lf 50031738724379) (lf 16712081641) (lf 1130512368188047382) (lf 50031738724379)) (node (lf 99517749035156) (lf 3244303) (lf 5460866824533992112136) (lf 99517749035156)) (node (lf 15436792007) (lf 8633995046589074866204) (lf 15436792007) (lf 15436792007))) (node (node (lf 10403094675) (lf 1117012018962530456) (lf 9150621005030519259220) (lf 10403094675)) (node (lf 120956816408716) (lf 15906480301) (lf 16844832800) (lf 120956816408716)) (node (lf 532533) (lf 3391829) (lf 999873890375483400) (lf 532533)) (node (lf 1679437) (lf 136350985551916) (lf 1679437) (lf 1679437))) (node (node (lf 7822122132367603810436) (lf 123710025179345) (lf 136355146301546) (lf 7822122132367603810436)) (node (lf 2886000675) (lf 1126035161941164210) (lf 16844832810) (lf 2886000675)) (node (lf 4362575901) (lf 3424633) (lf 84664945737754) (lf 4362575901)) (node (lf 7449862223) (lf 128654940913716) (lf 7449862223) (lf 7449862223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 132506252353741) (lf 837769592289312822) (lf 77978150488493595035746308)) (node (lf 84023517546408279781031942) (lf 1859779) (lf 137997836435464) (lf 84023517546408279781031942)) (node (lf 12148121765) (lf 8121147479) (lf 138003608223786) (lf 12148121765)) (node (lf 1432179320012849182) (lf 3441021) (lf 972867685371396132) (lf 1432179320012849182))) (node (node (lf 7231862348606289805445) (lf 121510599237829) (lf 1053944574500356154) (lf 7231862348606289805445)) (node (lf 5972959257) (lf 108203214782563847118798918) (lf 1130485979774369812) (lf 5972959257)) (node (lf 1974445) (lf 2056379) (lf 1130525565549002822) (lf 1974445)) (node (lf 117111747289221) (lf 9150359765465805717532) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 94568470126724) (lf 8120901719) (lf 15033172032) (lf 94568470126724)) (node (lf 10470252690) (lf 7315742797) (lf 137998776516630) (lf 10470252690)) (node (lf 34638307581975) (lf 3195163) (lf 675614713043927048) (lf 34638307581975)) (node (lf 5436383241) (lf 117658213859356) (lf 5436383241) (lf 5436383241))) (node (node (lf 1220629) (lf 1008927826794610844) (lf 128657222615126) (lf 1220629)) (node (lf 2080595991) (lf 16175145169) (lf 16845226016) (lf 2080595991)) (node (lf 991297) (lf 3375457) (lf 8560181037701221892104) (lf 991297)) (node (lf 8707854107422429315212) (lf 1008905279020466228) (lf 8707854107422429315212) (lf 8707854107422429315212)))) (node (node (node (lf 106663500726404) (lf 5839167571) (lf 7896161326730020814902) (lf 106663500726404)) (node (lf 100065759912082) (lf 15504007331) (lf 1130522262853320712) (lf 100065759912082)) (node (lf 10847144912192639614982) (lf 16712130743) (lf 138002265882686) (lf 10847144912192639614982)) (node (lf 13356277955) (lf 837769590141796359) (lf 8191246189211708604484) (lf 13356277955))) (node (node (lf 1122313) (lf 1761367) (lf 128655343566906) (lf 1122313)) (node (lf 119307280507017) (lf 860263) (lf 1130514567077117972) (lf 119307280507017)) (node (lf 12148170915) (lf 1941725) (lf 1130525565817438282) (lf 12148170915)) (node (lf 1630279) (lf 810733700873879580) (lf 1630279) (lf 1630279))) (node (node (lf 1140957193) (lf 123709622509781) (lf 16643981376) (lf 1140957193)) (node (lf 1286173) (lf 7315497005) (lf 1130511268944838682) (lf 1286173)) (node (lf 135252212596886) (lf 3260711) (lf 738665108095631368) (lf 135252212596886)) (node (lf 58829979639883) (lf 8855491083462813499420) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 99516339626131) (lf 12913148743045081579550) (lf 15704342618) (lf 99516339626131)) (node (lf 6375858207) (lf 2023603) (lf 138001997414438) (lf 6375858207)) (node (lf 16778748082) (lf 3359079) (lf 76968364343308) (lf 16778748082)) (node (lf 6376005711) (lf 9150539922645040398388) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 9463472261) (lf 14295916739) (lf 117659958689846) (lf 9463472261)) (node (lf 2214797335) (lf 15637979301) (lf 1130488178260787212) (lf 2214797335)) (node (lf 303113) (lf 2039929) (lf 1130512371275055172) (lf 303113)) (node (lf 14161600707) (lf 819738699360550936) (lf 14161600707) (lf 14161600707))) (node (node (lf 221195) (lf 122610110881943) (lf 963886874261880896) (lf 221195)) (node (lf 118757524668552) (lf 16175145191) (lf 137998775926806) (lf 118757524668552)) (node (lf 12282388627) (lf 3178765) (lf 138002668830800) (lf 12282388627)) (node (lf 14362927298) (lf 102265050841116) (lf 14362927298) (lf 14362927298))) (node (node (lf 1204243) (lf 136903762026649) (lf 9150548947436481200212) (lf 1204243)) (node (lf 18143888187405) (lf 16175177933) (lf 137999044952090) (lf 18143888187405)) (node (lf 532535) (lf 3277119) (lf 8191093033839028895752) (lf 532535)) (node (lf 13691871426) (lf 100067101294636) (lf 13691871426) (lf 13691871426))) (node (node (lf 117108257235077) (lf 1843297) (lf 131956428636256) (lf 117108257235077)) (node (lf 53330676293657) (lf 1859795) (lf 138003608223782) (lf 53330676293657)) (node (lf 4094124061) (lf 3506545) (lf 972859988789952534) (lf 4094124061)) (node (lf 7449731147) (lf 9150593965840568942644) (lf 7449731147) (lf 7449731147)))) (node (node (node (lf 10000375941) (lf 963886882651390098) (lf 126456051843126) (lf 10000375941)) (node (lf 5972893719) (lf 129757942939812) (lf 137998104838156) (lf 5972893719)) (node (lf 1417261) (lf 136905708339416) (lf 138001863524420) (lf 1417261)) (node (lf 5704884293) (lf 9150503878454858579992) (lf 5704884293) (lf 5704884293))) (node (node (lf 24740152582149) (lf 1777753) (lf 117653784674368) (lf 24740152582149)) (node (lf 50031738740763) (lf 136355549880550) (lf 1130514567211335702) (lf 50031738740763)) (node (lf 12148048020) (lf 3260687) (lf 5682227753418909384712) (lf 12148048020)) (node (lf 5436399685) (lf 8855355975473992138780) (lf 5436399685) (lf 5436399685))) (node (node (lf 14161191059) (lf 52232909840411) (lf 136353669906516) (lf 14161191059)) (node (lf 990878240020267148) (lf 62129856929895) (lf 138001997414432) (lf 990878240020267148)) (node (lf 8120705077) (lf 3424597) (lf 972852292208640008) (lf 8120705077)) (node (lf 114912724082885) (lf 100067638165556) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 7822230220957683957892) (lf 123709823844560) (lf 1130485978969063432) (lf 7822230220957683957892)) (node (lf 124256760660131) (lf 991349) (lf 138001997414442) (lf 124256760660131)) (node (lf 4094074925) (lf 3449251) (lf 972862187813257242) (lf 4094074925)) (node (lf 1712209) (lf 9150666023434607001652) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 1204357) (lf 131956429430988) (lf 8633913996089433210934) (lf 1204357)) (node (lf 100615582834835) (lf 1859747) (lf 137997836599304) (lf 100615582834835)) (node (lf 11611185285) (lf 7986798679) (lf 16845226026) (lf 11611185285)) (node (lf 4362592289) (lf 3473789) (lf 999889283538272292) (lf 4362592289))) (node (node (lf 73735) (lf 990910679573217476) (lf 12482986042) (lf 73735)) (node (lf 5972893705) (lf 135255501365474) (lf 1130488178797658132) (lf 5972893705)) (node (lf 1966252) (lf 1711434936395595836) (lf 138001997742150) (lf 1966252)) (node (lf 13758931077) (lf 6862999529118679597084) (lf 13758931077) (lf 13758931077))) (node (node (lf 112160656171140) (lf 6510288981) (lf 15435874368) (lf 112160656171140)) (node (lf 12483526811) (lf 7315742765) (lf 137999044313114) (lf 12483526811)) (node (lf 12282380438) (lf 3244315) (lf 7969669054559328321544) (lf 12282380438)) (node (lf 5973254153) (lf 123155772080156) (lf 5973254153) (lf 5973254153))) (node (node (lf 46732801187861) (lf 1826911) (lf 131955757547606) (lf 46732801187861)) (node (lf 4228112411) (lf 1007735) (lf 1130512369127571492) (lf 4228112411)) (node (lf 8120705049) (lf 3440993) (lf 8191291192222633558024) (lf 8120705049)) (node (lf 8707854109071898083468) (lf 12080119860) (lf 8707854109071898083468) (lf 8707854109071898083468)))) (node (node (node (lf 1089541) (lf 6107603027) (lf 8265096208204882935862) (lf 1089541)) (node (lf 963870386017198226) (lf 15772442819) (lf 1130525561388253192) (lf 963870386017198226)) (node (lf 319525) (lf 16577781975) (lf 138003205521470) (lf 319525)) (node (lf 13624713411) (lf 85772107743256) (lf 7969930296323065118788) (lf 13624713411))) (node (node (lf 139273) (lf 52232641372183) (lf 131953878499386) (lf 139273)) (node (lf 84122707067016) (lf 8121098345) (lf 936830094608564244) (lf 84122707067016)) (node (lf 12148170899) (lf 16779149532) (lf 138002266177610) (lf 12148170899)) (node (lf 6912925767) (lf 8633895967397272535068) (lf 6912925767) (lf 6912925767))) (node (node (lf 2214731789) (lf 119311441764505) (lf 123158993305676) (lf 2214731789)) (node (lf 18143888236565) (lf 1941739) (lf 1130512368456482842) (lf 18143888236565)) (node (lf 16510279830) (lf 3195179) (lf 74769341087752) (lf 16510279830)) (node (lf 58829979607107) (lf 128653330300956) (lf 58829979607107) (lf 58829979607107))) (node (node (lf 117110136283283) (lf 15034212566) (lf 16107044954) (lf 117110136283283)) (node (lf 35736342732825) (lf 2056419) (lf 138002265882662) (lf 35736342732825)) (node (lf 137451504287898) (lf 3285391) (lf 972854491231862796) (lf 137451504287898)) (node (lf 7449747535) (lf 116560312827956) (lf 7449747535) (lf 7449747535)))) (node (node (node (lf 10000343173) (lf 14295916691) (lf 1053942375477100598) (lf 10000343173)) (node (lf 48930482233367) (lf 129757943185604) (lf 76973665943564) (lf 48930482233367)) (node (lf 58827831877675) (lf 13872496543863466164312) (lf 1130517868833275972) (lf 58827831877675)) (node (lf 15235342531) (lf 100065759117336) (lf 15235342531) (lf 15235342531))) (node (node (lf 352267) (lf 122609976533143) (lf 1008922871206674496) (lf 352267)) (node (lf 1269787) (lf 16712016103) (lf 137998775959574) (lf 1269787)) (node (lf 12148162724) (lf 3162383) (lf 138003205701720) (lf 12148162724)) (node (lf 15436669122) (lf 1116978477548437532) (lf 15436669122) (lf 15436669122))) (node (node (lf 1812127763) (lf 136904298930329) (lf 1117009263874228308) (lf 1812127763)) (node (lf 10478020867438799912972) (lf 1941709) (lf 16844636192) (lf 10478020867438799912972)) (node (lf 450585) (lf 3227975) (lf 936823494652772360) (lf 450585)) (node (lf 15705145547) (lf 1116987273641459756) (lf 15705145547) (lf 15705145547))) (node (node (lf 117110136316053) (lf 53332689952801) (lf 136354475212896) (lf 117110136316053)) (node (lf 87046200935750735069642768) (lf 1859763) (lf 138004279394342) (lf 87046200935750735069642768)) (node (lf 4362575925) (lf 3252619) (lf 972859988790001686) (lf 4362575925)) (node (lf 6375989319) (lf 123157382692916) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 11074117765) (lf 12544308436063486623812) (lf 128655075131446) (lf 11074117765)) (node (lf 18143619751945) (lf 1892455) (lf 137998104870924) (lf 18143619751945)) (node (lf 11068532865973856010252) (lf 1007707) (lf 1130514570432561222) (lf 11068532865973856010252)) (node (lf 117111747289283) (lf 123155503644696) (lf 117111747289283) (lf 117111747289283))) (node (node (lf 42334217805837) (lf 5973401685) (lf 14362001472) (lf 42334217805837)) (node (lf 85231410240267290920763402) (lf 61030076604459) (lf 1130517865746268182) (lf 85231410240267290920763402)) (node (lf 4228309031) (lf 3162391) (lf 630578716770140168) (lf 4228309031)) (node (lf 4765294601) (lf 7896161312436369653788) (lf 4765294601) (lf 4765294601))) (node (node (lf 10403111059) (lf 15101305045) (lf 1117010363385856086) (lf 10403111059)) (node (lf 120956816359564) (lf 61030076833871) (lf 138002668584992) (lf 120956816359564)) (node (lf 434201) (lf 3490133) (lf 972852292208803848) (lf 434201)) (node (lf 114912724082829) (lf 837768491032854580) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 84022336846697872777953286) (lf 7181492323) (lf 1130488177992351752) (lf 84022336846697872777953286)) (node (lf 1351717) (lf 958549) (lf 138002265882666) (lf 1351717)) (node (lf 4094074909) (lf 3187075) (lf 90162503909408) (lf 4094074909)) (node (lf 6510223437) (lf 131953475846196) (lf 6510223437) (lf 6510223437))))) (node (node (node (node (lf 1597573) (lf 15034097868) (lf 102266795671606) (lf 1597573)) (node (lf 118209782161559) (lf 15772475619) (lf 1130512367248523272) (lf 118209782161559)) (node (lf 12148056197) (lf 16712130791) (lf 138001863180350) (lf 12148056197)) (node (lf 1597507) (lf 3506557) (lf 118753161887782) (lf 1597507))) (node (node (lf 188423) (lf 990910679573217428) (lf 8634112156672061128762) (lf 188423)) (node (lf 84122774184073) (lf 135255434215622) (lf 137998641659924) (lf 84122774184073)) (node (lf 12282405043) (lf 2056429) (lf 1130517869235929162) (lf 12282405043)) (node (lf 14295801989) (lf 810733699129049116) (lf 14295801989) (lf 14295801989))) (node (node (lf 918828892453707908) (lf 8120901717) (lf 1117024657037197376) (lf 918828892453707908)) (node (lf 102265051635858) (lf 7584194637) (lf 137999044395034) (lf 102265051635858)) (node (lf 16510279858) (lf 3490077) (lf 693629111553441800) (lf 16510279858)) (node (lf 5973352457) (lf 9150620974244193681436) (lf 5973352457) (lf 5973352457))) (node (node (lf 99516071190675) (lf 53332690034775) (lf 1053968763756265562) (lf 99516071190675)) (node (lf 6375596059) (lf 2056439) (lf 16844668966) (lf 6375596059)) (node (lf 991257) (lf 3490145) (lf 666609713215078412) (lf 991257)) (node (lf 5436465227) (lf 9150503893848021368884) (lf 5436465227) (lf 5436465227)))) (node (node (node (lf 872488965) (lf 6107619411) (lf 116560447045686) (lf 872488965)) (node (lf 13745439023113) (lf 15772442787) (lf 137997836992520) (lf 13745439023113)) (node (lf 2617548809) (lf 16577781943) (lf 138003608223806) (lf 2617548809)) (node (lf 14161584323) (lf 9150359763266782461976) (lf 8191291225207982391364) (lf 14161584323))) (node (node (lf 1122436) (lf 103367511432038939215151174) (lf 136351925076026) (lf 1122436)) (node (lf 118757524684948) (lf 925801) (lf 137998642298900) (lf 118757524684948)) (node (lf 12550856883) (lf 3195139) (lf 1130525566220091472) (lf 12550856883)) (node (lf 98531217821735768159698950) (lf 100066027552796) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 2214731785) (lf 136904298930391) (lf 136353133035596) (lf 2214731785)) (node (lf 18143888236557) (lf 15906726093) (lf 1130514567479771162) (lf 18143888236557)) (node (lf 135252212596886) (lf 3260715) (lf 972852292208558088) (lf 135252212596886)) (node (lf 99739700883462732043010058) (lf 136349911810076) (lf 99739700883462732043010058) (lf 99739700883462732043010058))) (node (node (lf 99516339658901) (lf 1835231) (lf 16643981402) (lf 99516339658901)) (node (lf 53328528777241) (lf 2056403) (lf 138002668584998) (lf 53328528777241)) (node (lf 4362575931) (lf 3375473) (lf 693635709025861652) (lf 4362575931)) (node (lf 5302214727) (lf 117659824472116) (lf 5302214727) (lf 5302214727)))) (node (node (node (lf 11074084997) (lf 14430134467) (lf 12214550582) (lf 11074084997)) (node (lf 1677910025) (lf 129757943185572) (lf 76974068596748) (lf 1677910025)) (node (lf 10994520700901422022666) (lf 16712122600) (lf 1130522266879852612) (lf 10994520700901422022666)) (node (lf 8338874188302428700867) (lf 102264782405656) (lf 8338874188302428700867) (lf 8338874188302428700867))) (node (node (lf 614411) (lf 9076770979996205891734) (lf 1117009263874179136) (lf 614411)) (node (lf 50029725442067) (lf 136905372803303) (lf 137998776123414) (lf 50029725442067)) (node (lf 12148162708) (lf 3211535) (lf 138003608354910) (lf 12148162708)) (node (lf 126458200121538) (lf 10469507100) (lf 126458200121538) (lf 126458200121538))) (node (node (lf 10134659219) (lf 1117015867454570708) (lf 9150593983432754987092) (lf 10134659219)) (node (lf 86321998758028) (lf 1941677) (lf 16844668960) (lf 86321998758028)) (node (lf 991287) (lf 3195211) (lf 972852292208607240) (lf 991287)) (node (lf 15705137346) (lf 11543248940) (lf 15705137346) (lf 15705137346))) (node (node (lf 117110136283269) (lf 1585320401457315920) (lf 136354877866086) (lf 117110136283269)) (node (lf 87046201075363972919787536) (lf 1728691) (lf 16845226022) (lf 87046201075363972919787536)) (node (lf 4362575917) (lf 3408249) (lf 972859988790198294) (lf 4362575917)) (node (lf 7449731143) (lf 9150620987438333214772) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 11074183301) (lf 12544308436063486623764) (lf 131953610063926) (lf 11074183301)) (node (lf 2214797321) (lf 61029942616135) (lf 1130512367516958732) (lf 2214797321)) (node (lf 11611185293) (lf 1007675) (lf 1130517868967493702) (lf 11611185293)) (node (lf 13758931139) (lf 128653061865496) (lf 13758931139) (lf 13758931139))) (node (node (lf 81000833945388945089052676) (lf 66526426882133) (lf 737344) (lf 81000833945388945089052676)) (node (lf 85232590831888008332066826) (lf 1126029664987136202) (lf 1130522263792844822) (lf 85232590831888008332066826)) (node (lf 4228309015) (lf 3227927) (lf 5682263782215928414216) (lf 4228309015)) (node (lf 5436399625) (lf 954848888949997596) (lf 5436399625) (lf 5436399625))) (node (node (lf 14161240211) (lf 15101305037) (lf 9150593984532266614870) (lf 14161240211)) (node (lf 2214846491) (lf 13577312605488510992464) (lf 138003205521440) (lf 2214846491)) (node (lf 991285) (lf 3359063) (lf 8191237149027105013768) (lf 991285)) (node (lf 8117504253868195217548) (lf 918833285130879028) (lf 8117504253868195217548) (lf 8117504253868195217548))) (node (node (lf 84023517438318590189256710) (lf 1892579) (lf 137997836353544) (lf 84023517438318590189256710)) (node (lf 11611185315) (lf 958517) (lf 138002668585002) (lf 11611185315)) (node (lf 4094009373) (lf 3219847) (lf 118753161691168) (lf 4094009373)) (node (lf 7583965261) (lf 136351522422836) (lf 7583965261) (lf 7583965261))))))
set_option maxRecDepth 524288 in
private def p10309 : Prog := (q (q (ReplayFast.packedGroup 6 0x1fe007832300fe10940b484e680ff039401980250096012419d836d06c2003c191807f098a140c072800f05da0b9c1358269045609cc152407f801e0bb417382a701be01fc0c3c2a108d101fe0078323098a1412025c1c1030e012c019802504e208ac0df807e830f061c0e0c1e903da079c2514187809607ec194827104de081c138822b037e13ac08c84b90466071a025c1bf030e012c08884e8830f0c840f581e70839012e072800f00660094024833b06da0d84088804a81bf0c8c212816909f5036616e84f8809713cc134827509a9003e007804b009e136204cc34901ed012e06c800f06421424025821b0931012e06c804b04e208ac0078033004a01fe2848235046212dc286805501c6026402485a500fd0366007804b0066009428881f7037e00441aa83750672012406f84d8802309bc0088187031210a401cc32103ad00460fb8271045609bc01281af03820a84171400f805a09ec0b48353001e0044190821b039202d41948323094607b40ee803903b203641d94011801e0d4c0fb8010816f09e40e081bd0a2d0046190846b03ad003e025835304de0c840eb818d01ca00cc012804906720dd419f842b069a0d4c190804b03ae063410d826f030e09c4115827b006603940128049066a0df4215851300220cdc1bf832f066603e408c8003097202dc119800f038f071c290442b837e07040de851704f214521a9c27b02d2012c1a9847b0856147411a84bb05e20b9c19184ed029e124e0a184068857012c13d835308f605a40f981cb06420c8c17882e703de10ac27b82350286053c202447b835607ba1a9c27b01ca012c019802500920ce41ba833f06a6124c23d851d046a12ec1388055045608c403f80990a51124e1a9803301ca0094024833906ea0cfc025846384e208ac0128525085608c402a807f013214d2216c5ad097910ae292823509850466072803302310d4e13d804b06a611ec1378429838206fc29482790a4d0d4e02581bf04de14cc14fc279038214d213dc04b053e072413d803e853f141414f81f7094909ee13781c1037e09ea14fc505053e012a1a6c02509d608d4259827100aa08ac118807f013213c2171c4f104f213ba14fc03301ca0094024833906ea0d5427e84e705c613ec11a829f09690b8e0128189054206bc1158270853f09c402a81430456009a13dc4ff04f21402103c23104f5046602a8143004d012e02581190642086c29181bd037e14640e9852e8233012c08c804f09c1060e15084268233012c295850f009614dc0f9803301ca0094024833706fe0d342798503057a05a407c81188097133c269804b0642075c0c68493037a141a025c32103ae0634173821b05da0a9c0f880e700660094191816903060124025805103ba081c21482a10935060e17382ed054e039c190832306760db41a98463030610a421582db085a132c08484eb09de0a7c17184f488c7118c29244d38222139a267c25b0a16096c27e816909da04f417882e70646051c20344cb837e070c28943578a6e08b426142078942167c29941d98a4a136c0f781ed019e07720e7c33b06da0d8419b837f06ae00fc26b8503039e0764134827304ea081c27f44c582d2109225fc4d70a0609a4078843e88f705a4190832308f5129e26181f30975129601f81f30a09128e190859a89270c84284850f0436096c285448b807e096c281447d81ba11f4269447b857a10aa238c21b0a5507be2d4852503de14b2235c18d08c706f428d441d8b4e14aa1fcc1bd09950a9627f81b904120b8c15242dd857a11aa0fcc323082e060421241f183f207c2070c0e1018a0c8c0648053019603e401a807d067a0d041be836d06920cec1a580f50092042c13982dd04de07c429b4091812a024204ec59900b2167424984a3013a12c21cfc015005d03761c082f105ce051a063c11f0b55004e002801301ba031a04ac0950962028423d40958132025423f4091897e137c048848a87031074190838102ae11e21c0c32108d60bc4173832302aa054418c839f07f2094412a813708c609b4238806700de099c06384d086b30e041ac441d8642107224cc50b03e61442249c091011e129a23ec4c7057a133a0edc1db08f9124624c84a50922033424944a581a6033c2524499894e1314068849883ab005c018403f864213f410d84fa801f0c840ea81dd03b2003c01f45b3811e01f22d8c32103e607dc276821b09d5009e01380490b4a020a0eec3210436075424f81dd0a3d16be27682a10a39126e277859f093516b628f82350a5d0e0e1c183248b57007402140db8652004c00a80da8b5307cc0fb851c8b3f0c842cf4235846a09c22d3c21b0a45169619f83750671168e0198035098d1686009802e818b0c8c062459f83ba07522cec32303eb017406441f1864207d40f8859b8a4a086c2964327805e0c9c176801700320a622ccc32301910d961248201055a0d922cbc087029516560378592845f0c140d6822e8b27049c09b437b86160c621bcc30904a20c621adc37b06b50ade15b8307860e0c5a1afc38906bd0d9618a827706f20dec1b24385800a00240d4421b8322075a0b6c32302d9016e02d821a84bf015c03c41e584be07920edc48904b612320e9c18d03b6074a1b8c1070202002a1a8c32506a20dc41c2405f80be030a10ac213042a002a18ac2fb0629) (q (ReplayFast.packedGroup 6 0xc442cb414d842e0dc2019c27700660dca014c02906dd05160ac844281d30b44074409184fe02420a1c19f053104fe0a18245049204fa0a1c145048e050a0a2c4510486115a0a1c23d08bd04fe120845282530ab415483f682470fc413383ee82370f940bb83d082330ffc0b183e481f70a1407d411783ae078a08ac17502f60f5a087c2b50635042e2c78591037a159207cc2d104fe0acc14a40f7864604bc18582f881eb082c22e405585360a5c0d28054808f0944184831a804f0bf4013401d803a011a075c15f088103a613f82b3052d039e0ac844681ab0b9c196402b80560352072c2b5060d038e10c82f881c306b415140df834a0376082829881b70bec17e83ea8197032c1ee8173074d03660b8817d02ea0ec2065c17902de0e92012c2cd0049032609781468187007c03d40c1860a0c0c23b40bf8516002a05ec1bb0ac902ee15d827f053102e605c85410a72033c29f40b9817214f406885468173034c066853a816f0b4414a409b8136150a05ac30b062d0286105822f04ee0d7c1b1409d86220be204cc25306310256127808080a7083401b403580a60e0a013c0270069024618782f8811f04fc2ba408385d604da02cc25d065901461858050805b01640614027805a009a040c309063101fe0438311047101f6188814880c30844113405d86460cb2012c281004900ae015802680ab0a14005405386b600da027c285009d014615c8316802f04a400b402f80ba030200cc019005d013e141800a801b0a3c006404d832a064c17c404b824e04d2024c2cf004900fe013803304ed00ee0a282eb029900de17e821e806b0bf410e403386d20d9a016c36906b900ae1b4834680530e241b54027870e0c92012c321057d005e191816a802b06440d9400f801e1232009c00f08fd0036146800a800300042ce82f105ce053c006802f002a0ca419180128023005c017400d816a0e040078489091e0af42414003810a0182000c2ed05ce0c84191800108fa039407180110a1613a427c8511096e08d415e82a70a1200b415080bb084d00062d182f105ce00040a7847d004e000c28584e90a2212dc15e8141001e12141908323080a105405c83ad01b600ba001c2f105ce053c1918169000613b424984ba80070bc4173814f000604f4014400382d20c84191838b080610140e5825b004a0af40e6805509ee14dc07c8271045604640418341067e0db41ba8331069e0d140018117017a003401d811b0196010c2504029827e12ca013c47d05e20b9c000814f001e120c27c84fd09ce12d4282814303e600a40d5802b04e208ac08c802709ad00ae245841680530bb417384fb054e01fc20d4001800211f4193800f05da0b9c190832309021214244848f02d20af421181db046a0a9c0c18486800313f428281f309ce00a40078483098e168c26b80010092009e02685a10939000628281f309ce00a419c837506aa000411a827109f608ac0c4807f035d000619d836d06c20cdc1bf83430a0a07cc273850304b612fc05f802b0002073a012c0950985003e00780dd06420c8c01284c90a22032400484d3057a075c2854025801e0c841918027004a086c0eb84cd00120322012c027001e037401282f105ce0c8c04c859d0192053c004805300b200cc138822b007e00dc15e84ed0a3a12ec25580f90286023c01a8080806f167427e84b501d200da01fc0250986141427b852501d2050c07c8091006b0d041b6834b02160a740da40338646032402c80530b3a003c06e8025006600d401b803f09da12ec25580f90286023c203807d022a0d041e9836d02460d2c20f82db021500de19180c900b2014c2ce800f01ba009401b81f3057a139c25484b5011e050c03e834106da0cec024804f09ad00d600780330646032402c80530b3a00942828537012200d40f8834106da0cec05b8048804f003c1908051004e09c413781ab001e037417382ef0132167411b8279009602740df8429057a13fa04ec09d0b3a003c06e80250986141427b84e302860382013c00f0642009c028c1d7001206342cc83f8804f0b9c17681ab054e003c06e82f105de07bc04c859d029e08e40288035004e0af42d7852b014212ea013c3230192014c2ce800f0066130c1ab84f70286009c05bc04f09c50286116846080a30b9c17681ab054e01fc0284099801e11f2048c025098612bc04884f6812b0af425a4091828616ca03fc5050542139a028c4e7096a050c20d404b809e014426e403381d203ac260859d09a100b6274851105da0b9c19082a70a120a84233400f805a003a008c0e501ce143a007c011001e0c8428880330a12086c06c850a80671444274802b85da0b9c0d581868023012c00782f105ce0c840728011006609c4137827300fe024410d82350462053c25381f9005616c40a18416805700ac2318535067a0254271837d0131024613781ef0a3e074c13c8513038a148203fc26f035607dc0f7853303a602da019c32103e214dc0fb81f308e2037a008c0e5009600cc012807f00920ce41ba8355067e0704008834d00fe012c0728033004a003c024833906ea0d5419f81c100220cd41be834904de09cc138822b04ca00ac17882e7023210b413c80a1046a053c258809103f203da050c4db0a42028407a810f0196033c27280c7093d07061378533053e118a0c3c2a7030d) (ReplayFast.packedGroup 6 0xea413383aa8017057418580690012000c16b800b01be0a6405f807b0396057418580090006002c06f80bf00d2005409780f700be05b200ac0ab037a0504017807b05ae0a640428015023e08240528023014600a41e44015802a074407740858616051a011c097017a042a005c069050605241488085015602a4011800a80d3067c0d280be80070b5c05d81c9057603440ba800b00d2000c04280c5029602bc0ce829481c70a0c06e403d85ae09fc06f817b01c600f4194811f022d018616b806080530f0c01483cc819b06a406680be81bb0c440bd81a30015034616b8105034e06aa05ec0bd037e070c2c540b3803202ca007c00f0659033616b828501fe0a6205dc2f301ba0852004c009011305740d7811880fb03a405d8167029d00ce0af83fc8013002408c4029855200a2004c00900a20482004c14102ba0de4004807d00660b241eb815907a101f61228241026900ce03e8201055e0564091803280fb039c1008115087a034421f404d809a05bc14a400983920572002c0050012022403e40b9819a02e407982750272025a066c0cd021a044c2a640f381e6073c0954167833e06940bd414d87360584218414587aa05841c7406588b201941e34141828a0fd209ac3e902b210ca090c3fd02b21122079c1cf0aa503362be81110a9500a60c78029019900461268011036902fe05f800a80a70c0c0b1843c806f014c01b814c8037006c090407380e6064a061c1410185006e00d80f280c3061c14c403984fe00e4108824d00c206c409a8329034e06420a1c14b052d0176131805c82830b0416383b8827307fc2264025831a0092084c16302ce0e62038c06700e2002a070c0e1077a083c1df40e1841a082c1e0406d835a0422024c1a100d9010e02180e0801b0034024800a81b30c74237404181b201041ea402d805a05b2020c0d90271008e020802280ef01dc0eb40ef85ee03ba09cc179074503660bf8177076901260e8804880570f3c06c844f02fe00aa05cc139022604442c040a38172044405141398aa204342aa40e386420a1c01ec0e3007a002a00ac015004904d6112832b053104ae0868558817b157c05e8560811f023c0a0813d0aed023e0478586812f025c23940ef85ea065a06cc3a108ea03bc1e74097812e11b2019c03305c1034e09a8137003e097a027c10301a601c4033804f033e04aa069c10305b204e406982f50285034e081813903820bd406f405581b20dc402a40bb85aa02ec069412b825604d20d5c0bb0535063e10081cc80ab036402a40e18406074a02dc18f00b5036614181ba81a30c740d54079824e01e2066c30501c1015e05980570161032e06c80ca8147028c06680d10af107160b181c48377067c0dd414985ea05220ebc2150449009e01383ec834702240a4414b85ea052a0cec2230659052e174814a80db01dc036419b84c2066c1138225033a01a20cdc2610426085403481a304510476165811c80db01b400540bf8266066a01ec217017d00ae01e802a83a70b4c0f240e184fa03820e7c113022216120e6c2c105b60b7a0e5c0110159048e09183f48327064c21840c387960b0c1dd405b8442016a010c0c300420a620e4c30b0131071e18f842e82e305c41d940d783ea035a001c133000501861088061049a00e4034818b044901ee004800700f507160ab840882e305c41db4181870a00820b8c181075d039e17e82ff07c1029e07383fa80e7058c0b8406980d201cc005408b814e022a01cc24d0071030618980c0809b0ba417a82ed009900d617e803482130aac0848588836f0ad405a411d82fe00f41a8811c813b049c04e41ab8482099c01f404f809e040c0d5404d809a06da0e0c12b027103c6078804a812f099c232402b892a125c01540938126025a030c24d00c106ae16b8298830f0bd41748146814b086c0d54079826a164c00f807881370e540c38398812f026c2a780970ae5026e052809a80fb05ec03e4021804201ea0dec25504a209b201bc20b047e00da02cc2d100b10346068856a80ab0b5402a41bb85aa0a5206ec2d7034e0372079c0450241038615480e0807308441888087046d000601c818d0001034e16a829a819b034c06685688147159c2b780cf0ae1024e049809f01461512045c057011503c6093801f026d03b60768443073203bc1db40ed81e20f14076839c81e303cc078838c836b021c05841b3824e053a06fc2d901bd06be185816a8357078419581de833702140a541758506068414a40c1818205d20cac119032a066c0c1859502c20e820cdc44b032b058c08c816702ae0e642ca8408832705641f3417182be0f7a0a6c163087504b6123817082370c7418f842481c70c3407140398072000204ec09d025a053206dc2ff01b50276093809c81eb046c07a845483230c3c0bd82f8825b0c44071412b825604b4005417b826204cc00540eb81d605ea08cc11902be0564225417d82fa10da0c4c06f0275061e0c0839682bb061c0b0815d0721061e0ae83e482cb060c0ab840902ca0e520c1c44b02a610820bec15907d505760ac815d073103ae0ac80ea82f70fcc0b183e282e707f40b94175860211820b9c19b048a16320adc15b087105c6121843282df062c0db40e185b603820b5c2550631046e106820f08a502fe18682f9051202fa08ac1150235056e0ad83ec829f))) (q (ReplayFast.packedGroup 5 0x26c06380b10ada00bc067857a802304f408884010ab605a42a4802f012602c41c940098012003e1cf800b030a00362bf81110a9d002e2c381110ab90026045808f0811001e000843502a61032002c00102c9000e0e280018002000c0d98003001e00042c980070096007c018812500a204041948005032a01e40248077049603b400940078006000402580f10202038c04e4001800e002407c8001000e000c093800901f2024402d8136800f000c0038127028e0c2c0ca40098006003c0924007800e018c00e80090562030400880148013000c004800f0016003400e80d901fa116c17e83cf07b20474227401d800600240068007001601d40848127028e0b9c007801d00b2049200ec075003a018c010400d800e000c00481070202002c007800d0212019c0388055033e0aec0218003000e002c011800d00a60ac4031813f002b0c541bb8359006e058c21c400d8006002c00380090202041c0118063001e049c00a806700e201540cf82bb005a003407a8043038e01041ec813f08f2116c1628034802b049c069825903aa0052011c2d5024e098406a8146804305140a682cb0055005604983a08023058c096400f8206012a005c0030616049c0a340098096000a003c593000702240018195000e0de40ae40078006065405a8003032a057400480030616001c18c8061061600ec06480a9023e035a003c30b02ba0a4c00c814702ce0dec0288205037a02e2001c00300a20462001c003001204c407f80fa8007000c187815d0012001c043800f021e03ac00a8205002201cc0058181015d00460088038802b0c3c087808704fe0b5c03e819b015e01ec010803d0032015a007c00702ba094408c400b82e6056c0be400780060c3c003810f0231001e0038003036e095a003c15d03920462001c15d00120b5c00180070622021c0a7814905ee04cc09780210196003c07582bb01b6002c0a18295015e0804082806904760374039820503160b1c03f8265007e0b9429884ad06ca0aa40328128801f021c12880ae800f001c08c400b8066029a003c30b0632001c004815d0006002c16b805c800f057418580070012000c16b800f02920a6408280bf00f6072a007c009001e047c004800700c1003e017815d015202ac004800300160b5c13181bd00460edc00780150789008e16b84910659001e005800902ba000c0c080b306160324004815d0006002c0c08007003202b2003c02f02ba02ac065823b0012000c0058181033206f408d8023000e009401380450145009e1db80e1018605640134025804a008e004815d0006002c102830b019a041405c400b86f6002c05a401582b2) (q (ReplayFast.packedGroup 3 0x8f400281368017000400983da800f002c00380010012107c1ca82b708360aac16882b9062e011c02682e9082602dc0d68589022200642b14007800e002e001800e800f00040098007001a00541ed40078002002c00080110476001c122823d01021042003c0110476000400382410102102a00ac09900ea020a008c37901ca00042098001081e0044000841a8023000420c82010142099c008401382b200040a884088023000420b8153087d003e0008420801b0004005c40902c200041ca400980020584204400580120034004800b001e005c008806f00d6001404d809301020232008c1710022155c089809f0b06) (ReplayFast.packedGroup 2 0x1000a000c092810305ae013c0c4801b02750006000815300260f92002c00102ae054c22580030002054c15b82b9008e06e4222806d0879000e000815502a60e62000c0070002002c00483950006060c04a816b04aa005420982eb081e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10309 : (runProg 5 (evenMask 217) (s10309,get4 s10309 0) p10309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h87 h88 h94 h100 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u85 := (R u88 (R u87 (R u71 Z1158 71) 87) 88)
  have u83 := (R u88 (R u87 (R u71 Z1161 71) 87) 88)
  have u95 := (R u88 (R u87 (R u71 Z1163 71) 87) 88)
  have u119 := (R u88 (R u87 (R u71 Z1165 71) 87) 88)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u96 := (R (R (R (R (R Z1655 u80 80) u92 92) u94 94) u95 95) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s10309 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u36 Z2047 36),(R Z5418 u96 96),(R u1 Z16 1)⟩,⟨Z517,(R u121 (R u114 Z2538 114) 121),(R Z5980 u83 83),Z517⟩,⟨(R u114 Z899 114),(R u57 Z3020 57),(R Z6480 u85 85),(R u114 Z899 114)⟩,⟨Z1554,Z3875,(R Z7496 u83 83),Z1554⟩⟩,⟨⟨(R u65 Z70 65),Z2171,(R (R Z5508 u63 63) u127 127),(R u65 Z70 65)⟩,⟨Z564,Z2632,(R Z6100 u119 119),Z564⟩,⟨(R (R Z1127 u85 85) u94 94),(R u126 (R u121 Z3155 121) 126),Z6640,(R (R Z1127 u85 85) u94 94)⟩,⟨(R u114 Z1746 114),(R (R Z4903 u63 63) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩⟩,⟨⟨Z292,(R u36 Z2247 36),(R Z5636 u96 96),Z292⟩,⟨(R (R Z646 u69 69) u79 79),(R u62 Z2774 62),Z6224,(R (R Z646 u69 69) u79 79)⟩,⟨(R u28 Z1349 28),Z3427,(R Z6733 u80 80),(R u28 Z1349 28)⟩,⟨(R u36 Z1827 36),(R Z5021 u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩⟩,⟨⟨Z436,(R u126 Z2391 126),(R (R Z5810 u63 63) u127 127),Z436⟩,⟨(R u7 Z710 7),(R (R Z2904 u24 24) u64 64),(R Z6340 u80 80),(R u7 Z710 7)⟩,⟨(R u28 (R u20 Z1411 20) 28),Z3754,Z6866,(R u28 (R u20 Z1411 20) 28)⟩,⟨Z1973,(R Z5342 u96 96),Z1973,Z1973⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u65 Z32 65)⟩,⟨Z535,(R u121 Z2547 121),Z6008,Z535⟩,⟨(R u20 Z926 20),(R u121 Z3047 121),(R Z6576 u95 95),(R u20 Z926 20)⟩,⟨(R u1 Z1672 1),Z3881,(R Z7616 u83 83),(R u1 Z1672 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2188 u122 122),(R (R Z5580 u63 63) u127 127),(R u7 (R u1 Z100 1) 7)⟩,⟨Z576,(R u36 Z2672 36),(R Z6124 u85 85),Z576⟩,⟨(R u121 Z1268 121),(R u126 Z3198 126),Z6660,(R u121 Z1268 121)⟩,⟨(R Z1760 u100 100),Z4943,(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R u36 Z2259 36),(R (R (R Z5651 u63 63) u96 96) u127 127),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R u62 Z2787 62),(R Z6260 u95 95),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1390 u92 92) u95 95),Z3469,Z6775,(R (R Z1390 u92 92) u95 95)⟩,⟨Z1871,(R (R Z5050 u63 63) u127 127),Z1871,Z1871⟩⟩,⟨⟨Z470,(R Z2425 u63 63),(R (R (R Z5831 u63 63) u109 109) u127 127),Z470⟩,⟨(R u7 Z722 7),(R u121 Z2955 121),(R (R Z6416 u83 83) u95 95),(R u7 Z722 7)⟩,⟨Z1461,Z3763,(R Z6919 u83 83),Z1461⟩,⟨(R u7 Z1984 7),Z5373,(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z2112 121),Z5474,(R u1 Z39 1)⟩,⟨Z551,(R u114 Z2590 114),Z6032,Z551⟩,⟨(R u28 (R u20 Z978 20) 28),(R u121 Z3060 121),(R (R Z6600 u95 95) u119 119),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u65 Z1698 65),(R (R Z4798 u63 63) u127 127),Z7824,(R u65 Z1698 65)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z2220,(R Z5606 u96 96),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R (R Z597 u80 80) u92 92),(R u36 (R u20 Z2686 20) 36),(R Z6176 u80 80),(R (R Z597 u80 80) u92 92)⟩,⟨(R u121 Z1276 121),Z3323,Z6683,(R u121 Z1276 121)⟩,⟨Z1805,(R Z4966 u96 96),Z1805,Z1805⟩⟩,⟨⟨(R u7 Z341 7),Z2278,Z5754,(R u7 Z341 7)⟩,⟨Z657,(R u126 (R u114 Z2809 114) 126),Z6284,Z657⟩,⟨(R u28 (R u20 Z1396 20) 28),Z3531,Z6801,(R u28 (R u20 Z1396 20) 28)⟩,⟨Z1903,(R (R Z5207 u63 63) u127 127),Z1903,Z1903⟩⟩,⟨⟨Z480,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R Z5849 u63 63) u127 127),Z480⟩,⟨Z774,(R u121 Z2960 121),(R Z6436 u83 83),Z774⟩,⟨(R u62 Z1507 62),Z3830,(R (R Z7069 u80 80) u83 83),(R u62 Z1507 62)⟩,⟨(R u7 Z1992 7),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z2125 121),(R (R Z5493 u63 63) u127 127),(R u65 Z65 65)⟩,⟨Z555,(R (R u114 Z2611 114) u122 122),(R Z6044 u80 80),Z555⟩,⟨(R Z1049 u23 23),(R (R (R Z3120 u92 92) u122 122) u128 128),Z6620,(R Z1049 u23 23)⟩,⟨Z1712,(R (R (R Z4837 u63 63) u96 96) u127 127),Z1712,Z1712⟩⟩,⟨⟨Z247,Z2241,(R (R (R Z5616 u63 63) u96 96) u127 127),Z247⟩,⟨Z609,(R u114 Z2703 114),Z6208,Z609⟩,⟨(R (R Z1339 u94 94) u122 122),Z3385,Z6713,(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5008,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩⟩,⟨⟨(R u65 Z418 65),(R Z2292 u100 100),Z5781,(R u65 Z418 65)⟩,⟨(R (R Z702 u80 80) u94 94),(R u126 Z2818 126),(R (R Z6316 u80 80) u95 95),(R (R Z702 u80 80) u94 94)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z3708,(R Z6815 u83 83),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z1924,(R (R Z5312 u63 63) u127 127),Z1924,Z1924⟩⟩,⟨⟨Z488,Z2485,(R (R Z5871 u63 63) u127 127),Z488⟩,⟨(R u1 Z823 1),(R (R u121 Z2964 121) u122 122),(R (R Z6460 u85 85) u95 95),(R u1 Z823 1)⟩,⟨(R u62 Z1516 62),Z3860,(R (R Z7294 u80 80) u83 83),(R u62 Z1516 62)⟩,⟨(R u7 Z1997 7),(R (R Z5414 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2070,(R Z5423 u109 109),(R u1 Z18 1)⟩,⟨Z519,(R u121 (R u114 Z2541 114) 121),(R Z5984 u85 85),Z519⟩,⟨(R u114 Z908 114),(R u57 Z3021 57),(R Z6484 u85 85),(R u114 Z908 114)⟩,⟨(R (R Z1579 u23 23) u63 63),Z3876,(R Z7497 u83 83),(R (R Z1579 u23 23) u63 63)⟩⟩,⟨⟨Z87,Z2173,(R Z5562 u109 109),Z87⟩,⟨(R u28 Z565 28),Z2634,Z6104,(R u28 Z565 28)⟩,⟨(R u88 (R u87 Z1212 87) 88),(R u126 (R u121 Z3157 121) 126),Z6644,(R u88 (R u87 Z1212 87) 88)⟩,⟨Z1756,Z4935,Z1756,Z1756⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u36 Z2250 36),(R (R (R Z5637 u63 63) u96 96) u127 127),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R u62 Z2780 62),(R Z6232 u119 119),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1358,Z3443,(R Z6749 u80 80),Z1358⟩,⟨(R u36 Z1831 36),(R (R Z5028 u63 63) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨Z440,(R Z2396 u109 109),(R (R Z5813 u63 63) u127 127),Z440⟩,⟨(R u7 Z716 7),(R u88 Z2923 88),(R (R Z6348 u80 80) u119 119),(R u7 Z716 7)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z3758,Z6867,(R u28 (R u20 Z1412 20) 28)⟩,⟨Z1975,(R Z5345 u96 96),Z1975,Z1975⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u57 Z2086 57),Z5464,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z540 u67 67) u79 79),(R u121 Z2548 121),Z6016,(R (R Z540 u67 67) u79 79)⟩,⟨(R Z943 u23 23),(R u121 Z3048 121),(R Z6580 u95 95),(R Z943 u23 23)⟩,⟨(R u65 Z1689 65),Z4313,Z7800,(R u65 Z1689 65)⟩⟩,⟨⟨Z141,Z2189,(R (R Z5583 u63 63) u127 127),Z141⟩,⟨Z581,(R u36 (R u20 Z2676 20) 36),Z6148,Z581⟩,⟨(R u121 Z1270 121),(R u126 Z3207 126),Z6664,(R u121 Z1270 121)⟩,⟨Z1765,(R Z4944 u109 109),Z1765,Z1765⟩⟩,⟨⟨(R u7 Z335 7),Z2269,(R (R (R Z5652 u63 63) u96 96) u127 127),(R u7 Z335 7)⟩,⟨Z652,(R u62 Z2792 62),Z6264,Z652⟩,⟨(R (R Z1391 u83 83) u92 92),Z3503,(R Z6779 u80 80),(R (R Z1391 u83 83) u92 92)⟩,⟨Z1885,Z5051,Z1885,Z1885⟩⟩,⟨⟨Z472,(R Z2427 u63 63),(R (R (R Z5834 u63 63) u109 109) u127 127),Z472⟩,⟨(R u7 Z725 7),(R u121 Z2957 121),(R Z6424 u83 83),(R u7 Z725 7)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u95 95),Z3784,(R (R Z6933 u80 80) u83 83),(R (R (R Z1495 u85 85) u94 94) u95 95)⟩,⟨(R u7 Z1986 7),Z5380,(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z2117 121),(R (R Z5480 u63 63) u127 127),(R u65 Z62 65)⟩,⟨(R u28 Z552 28),(R u114 Z2602 114),Z6040,(R u28 Z552 28)⟩,⟨(R u28 (R u20 Z984 20) 28),Z3071,Z6604,(R u28 (R u20 Z984 20) 28)⟩,⟨(R u65 Z1700 65),(R Z4800 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2222,(R Z5608 u96 96),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z598 u80 80) u92 92),(R u114 Z2693 114),(R Z6184 u83 83),(R (R Z598 u80 80) u92 92)⟩,⟨(R u121 Z1277 121),Z3372,(R Z6688 u119 119),(R u121 Z1277 121)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z4978 u63 63) u127 127),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩⟩,⟨⟨Z387,Z2284,Z5759,Z387⟩,⟨Z663,(R u126 Z2812 126),(R Z6292 u119 119),Z663⟩,⟨(R u28 (R u20 Z1399 20) 28),Z3610,Z6803,(R u28 (R u20 Z1399 20) 28)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z5221 u63 63) u127 127),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩⟩,⟨⟨Z481,Z2454,(R (R Z5851 u63 63) u127 127),Z481⟩,⟨Z777,(R u121 Z2961 121),(R Z6440 u83 83),Z777⟩,⟨(R u62 Z1510 62),Z3831,(R Z7198 u80 80),(R u62 Z1510 62)⟩,⟨(R u7 Z1993 7),Z5401,(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2131 u109 109),(R (R Z5502 u63 63) u127 127),(R u65 Z66 65)⟩,⟨(R u28 Z556 28),(R (R u114 Z2612 114) u122 122),(R Z6052 u83 83),(R u28 Z556 28)⟩,⟨Z1076,(R (R Z3121 u92 92) u122 122),(R Z6628 u119 119),Z1076⟩,⟨(R u36 Z1723 36),Z4857,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨Z259,Z2242,(R (R Z5617 u96 96) u109 109),Z259⟩,⟨Z615,(R (R Z2717 u84 84) u100 100),Z6212,Z615⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3386,Z6715,(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z1819 36),Z5009,(R u36 Z1819 36),(R u36 Z1819 36)⟩⟩,⟨⟨(R u65 Z422 65),Z2310,(R (R Z5788 u63 63) u127 127),(R u65 Z422 65)⟩,⟨(R Z703 u94 94),Z2826,(R Z6324 u80 80),(R Z703 u94 94)⟩,⟨(R u28 Z1407 28),Z3710,(R Z6825 u85 85),(R u28 Z1407 28)⟩,⟨Z1951,(R (R Z5326 u63 63) u127 127),Z1951,Z1951⟩⟩,⟨⟨Z491,(R (R Z2506 u80 80) u128 128),Z5964,Z491⟩,⟨(R (R Z859 u83 83) u85 85),(R u62 (R u57 Z2966 57) 62),(R Z6468 u85 85),(R (R Z859 u83 83) u85 85)⟩,⟨(R u62 Z1518 62),Z3861,(R Z7328 u83 83),(R u62 Z1518 62)⟩,⟨Z2030,Z5415,Z2030,Z2030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2077 u100 100) u103 103),Z5427,(R u65 Z21 65)⟩,⟨Z522,(R u121 (R u114 Z2542 114) 121),(R Z5996 u95 95),Z522⟩,⟨(R u114 Z909 114),(R u57 Z3032 57),(R (R Z6492 u85 85) u119 119),(R u114 Z909 114)⟩,⟨(R u28 Z1612 28),Z3877,(R Z7498 u83 83),(R u28 Z1612 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2183 u122 122),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z566 28),(R (R Z2661 u83 83) u119 119),Z6108,(R u28 Z566 28)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96),(R (R u62 (R Z3194 u46 46) 62) u64 64),(R Z6652 u119 119),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96)⟩,⟨(R u114 Z1757 114),Z4938,(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R u36 Z2253 36),(R (R (R Z5646 u63 63) u96 96) u127 127),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R u62 Z2781 62),(R Z6236 u80 80),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R (R (R Z1388 u83 83) u92 92) u95 95),Z3445,Z6760,(R (R (R Z1388 u83 83) u92 92) u95 95)⟩,⟨(R u36 Z1833 36),(R (R Z5041 u63 63) u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩⟩,⟨⟨Z459,Z2401,(R (R Z5815 u63 63) u127 127),Z459⟩,⟨(R u7 Z719 7),(R u57 Z2938 57),Z6376,(R u7 Z719 7)⟩,⟨(R u28 Z1413 28),Z3760,Z6875,(R u28 Z1413 28)⟩,⟨Z1976,(R (R (R Z5351 u63 63) u96 96) u127 127),Z1976,Z1976⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z2089 57),Z5466,Z35⟩,⟨(R Z543 u67 67),(R u121 Z2550 121),Z6020,(R Z543 u67 67)⟩,⟨(R u28 (R u20 Z972 20) 28),(R u121 Z3058 121),(R Z6588 u95 95),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u65 Z1692 65),(R (R Z4750 u63 63) u127 127),Z7808,(R u65 Z1692 65)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z2207,(R (R Z5585 u63 63) u127 127),(R u36 (R u20 Z160 20) 36)⟩,⟨(R (R Z593 u80 80) u92 92),(R u36 Z2683 36),Z6151,(R (R Z593 u80 80) u92 92)⟩,⟨(R u121 Z1271 121),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z6672 u119 119),(R u121 Z1271 121)⟩,⟨(R u36 Z1773 36),Z4962,(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨(R u7 Z336 7),Z2272,(R (R Z5737 u63 63) u127 127),(R u7 Z336 7)⟩,⟨Z653,(R u126 (R u114 Z2803 114) 126),Z6268,Z653⟩,⟨(R (R (R Z1392 u83 83) u92 92) u95 95),Z3519,(R (R Z6780 u80 80) u83 83),(R (R (R Z1392 u83 83) u92 92) u95 95)⟩,⟨Z1888,(R (R Z5053 u63 63) u127 127),Z1888,Z1888⟩⟩,⟨⟨Z476,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z5836 u63 63) u109 109) u127 127),Z476⟩,⟨Z770,(R u121 Z2958 121),(R Z6428 u83 83),Z770⟩,⟨(R (R Z1498 u85 85) u94 94),Z3823,(R Z6967 u83 83),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u7 Z1987 7),(R (R Z5381 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z2119 121),(R Z5484 u109 109),(R u65 Z63 65)⟩,⟨Z553,(R (R u114 Z2607 114) u122 122),(R Z6041 u80 80),Z553⟩,⟨Z1032,(R Z3092 u64 64),Z6612,Z1032⟩,⟨(R u65 Z1701 65),(R (R Z4812 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2233,(R Z5610 u96 96),(R u7 (R u1 Z206 1) 7)⟩,⟨Z599,(R u114 Z2694 114),(R Z6188 u85 85),Z599⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z3382,(R Z6700 u119 119),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z4989 u96 96),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩⟩,⟨⟨(R u1 Z398 1),Z2287,(R Z5766 u109 109),(R u1 Z398 1)⟩,⟨(R Z678 u46 46),(R u126 (R u114 Z2815 114) 126),(R (R Z6300 u80 80) u83 83),(R Z678 u46 46)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z3645,(R Z6813 u83 83),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z5245 u96 96),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩⟩,⟨⟨Z482,Z2463,(R (R Z5852 u63 63) u127 127),Z482⟩,⟨Z780,(R u121 Z2962 121),(R Z6444 u83 83),Z780⟩,⟨(R u62 Z1513 62),Z3854,(R Z7223 u83 83),(R u62 Z1513 62)⟩,⟨(R u7 Z1995 7),(R (R Z5402 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2157 u46 46),(R (R Z5505 u63 63) u127 127),(R u65 Z67 65)⟩,⟨Z557,Z2613,(R Z6056 u85 85),Z557⟩,⟨(R Z1102 u24 24),(R u62 (R u57 Z3130 57) 62),Z6632,(R Z1102 u24 24)⟩,⟨Z1743,(R (R Z4888 u63 63) u127 127),Z1743,Z1743⟩⟩,⟨⟨Z267,(R u36 Z2244 36),(R (R (R Z5624 u63 63) u96 96) u127 127),Z267⟩,⟨Z620,Z2735,Z6216,Z620⟩,⟨(R u28 Z1346 28),Z3422,(R Z6716 u80 80),(R u28 Z1346 28)⟩,⟨(R u36 Z1822 36),Z5012,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨(R u65 Z424 65),(R u126 Z2386 126),(R Z5794 u109 109),(R u65 Z424 65)⟩,⟨(R (R Z704 u80 80) u94 94),Z2837,(R Z6332 u80 80),(R (R Z704 u80 80) u94 94)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z3713,(R Z6852 u95 95),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z1954,(R Z5327 u96 96),Z1954,Z1954⟩⟩,⟨⟨Z514,(R u57 Z2518 57),Z5968,Z514⟩,⟨Z864,(R u62 (R u57 Z2971 57) 62),(R Z6472 u85 85),Z864⟩,⟨(R u62 Z1519 62),Z3866,(R (R Z7398 u80 80) u83 83),(R u62 Z1519 62)⟩,⟨(R u36 Z2041 36),(R (R Z5416 u63 63) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5430 u63 63) u127 127),(R u65 Z23 65)⟩,⟨Z529,(R u121 Z2544 121),Z6004,Z529⟩,⟨(R u114 Z910 114),(R u121 Z3046 121),(R Z6572 u95 95),(R u114 Z910 114)⟩,⟨Z1659,Z3878,(R (R Z7601 u83 83) u95 95),Z1659⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2185 u122 122),Z5577,(R u7 (R u1 Z99 1) 7)⟩,⟨Z574,(R (R Z2665 u83 83) u119 119),(R Z6112 u80 80),Z574⟩,⟨(R u121 Z1265 121),(R u126 Z3197 126),Z6656,(R u121 Z1265 121)⟩,⟨(R u114 Z1758 114),(R Z4939 u96 96),(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩,⟨⟨(R Z298 u69 69),(R u36 Z2256 36),(R Z5650 u96 96),(R Z298 u69 69)⟩,⟨(R (R Z650 u69 69) u109 109),(R u62 Z2786 62),(R Z6248 u85 85),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R (R Z1389 u83 83) u92 92) u95 95),Z3456,(R Z6764 u80 80),(R (R (R Z1389 u83 83) u92 92) u95 95)⟩,⟨(R u36 Z1836 36),Z5049,(R u36 Z1836 36),(R u36 Z1836 36)⟩⟩,⟨⟨Z469,Z2402,(R Z5828 u109 109),Z469⟩,⟨(R u7 Z720 7),(R u121 Z2954 121),(R (R Z6404 u83 83) u85 85),(R u7 Z720 7)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z3762,(R Z6888 u83 83),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u7 Z1981 7),Z5371,(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z2095 57),(R (R Z5472 u63 63) u127 127),(R u1 Z36 1)⟩,⟨Z548,(R u121 Z2551 121),(R Z6028 u119 119),Z548⟩,⟨(R u20 Z973 20),(R u121 Z3059 121),(R Z6592 u95 95),(R u20 Z973 20)⟩,⟨(R u65 Z1694 65),Z4782,Z7809,(R u65 Z1694 65)⟩⟩,⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z2210,(R (R Z5586 u63 63) u127 127),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R (R Z595 u80 80) u92 92),(R u36 (R u20 Z2685 20) 36),(R Z6168 u119 119),(R (R Z595 u80 80) u92 92)⟩,⟨(R u121 Z1274 121),Z3319,Z6680,(R u121 Z1274 121)⟩,⟨Z1791,(R (R Z4965 u63 63) u127 127),Z1791,Z1791⟩⟩,⟨⟨(R u7 Z339 7),Z2274,(R (R Z5752 u63 63) u127 127),(R u7 Z339 7)⟩,⟨Z654,(R u126 Z2806 126),Z6272,Z654⟩,⟨(R (R Z1393 u83 83) u95 95),Z3522,(R Z6789 u80 80),(R (R Z1393 u83 83) u95 95)⟩,⟨Z1893,(R (R Z5056 u63 63) u127 127),Z1893,Z1893⟩⟩,⟨⟨Z478,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R Z5837 u63 63) u109 109) u127 127),Z478⟩,⟨Z771,(R u121 Z2959 121),(R Z6432 u83 83),Z771⟩,⟨(R u62 Z1504 62),Z3826,(R Z7055 u83 83),(R u62 Z1504 62)⟩,⟨(R u7 Z1990 7),(R (R Z5389 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z2123 121),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u65 Z64 65)⟩,⟨(R u28 Z554 28),(R (R u114 Z2608 114) u122 122),(R Z6043 u80 80),(R u28 Z554 28)⟩,⟨(R Z1044 u23 23),(R (R (R Z3119 u92 92) u122 122) u128 128),Z6616,(R Z1044 u23 23)⟩,⟨Z1706,(R (R Z4825 u63 63) u127 127),Z1706,Z1706⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2239,(R Z5615 u96 96),(R u7 (R u1 Z207 1) 7)⟩,⟨Z606,Z2697,(R Z6200 u95 95),Z606⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z3384,(R Z6708 u119 119),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R (R Z4990 u63 63) u96 96) u127 127),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩⟩,⟨⟨(R u65 Z415 65),(R Z2289 u100 100),Z5772,(R u65 Z415 65)⟩,⟨(R (R Z699 u80 80) u94 94),(R u126 (R u114 Z2816 114) 126),(R (R Z6304 u80 80) u85 85),(R (R Z699 u80 80) u94 94)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z3663,(R Z6814 u83 83),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z5246 u63 63) u96 96) u127 127),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩⟩,⟨⟨Z486,(R (R Z2475 u46 46) u64 64),(R (R Z5868 u63 63) u127 127),Z486⟩,⟨Z783,(R u121 Z2963 121),(R (R Z6448 u83 83) u119 119),Z783⟩,⟨(R u62 Z1515 62),Z3859,(R Z7261 u95 95),(R u62 Z1515 62)⟩,⟨(R u7 Z1996 7),Z5410,(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2159 u46 46),(R (R Z5507 u63 63) u127 127),(R u65 Z69 65)⟩,⟨(R u28 Z563 28),Z2619,Z6076,(R u28 Z563 28)⟩,⟨(R u88 Z1114 88),(R u62 (R u57 Z3131 57) 62),Z6636,(R u88 Z1114 88)⟩,⟨(R u114 Z1744 114),(R (R Z4900 u63 63) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩⟩,⟨⟨Z269,Z2245,(R (R (R (R Z5631 u63 63) u96 96) u109 109) u127 127),Z269⟩,⟨Z621,(R Z2766 u119 119),Z6220,Z621⟩,⟨(R u28 Z1347 28),Z3425,Z6732,(R u28 Z1347 28)⟩,⟨(R u36 Z1825 36),(R Z5013 u109 109),(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩,⟨⟨(R u65 Z431 65),(R u126 Z2388 126),Z5800,(R u65 Z431 65)⟩,⟨(R u7 Z707 7),(R Z2899 u64 64),(R Z6336 u80 80),(R u7 Z707 7)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z3716,Z6860,(R u28 (R u20 Z1409 20) 28)⟩,⟨Z1972,(R Z5341 u96 96),Z1972,Z1972⟩⟩,⟨⟨Z515,(R u121 (R u114 Z2535 114) 121),(R Z5972 u80 80),Z515⟩,⟨(R u114 Z897 114),(R u62 (R u57 Z2972 57) 62),(R Z6476 u85 85),(R u114 Z897 114)⟩,⟨(R u62 Z1520 62),Z3868,(R (R Z7419 u80 80) u83 83),(R u62 Z1520 62)⟩,⟨(R u36 Z2042 36),(R (R Z5417 u63 63) u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10309 ok10309)
