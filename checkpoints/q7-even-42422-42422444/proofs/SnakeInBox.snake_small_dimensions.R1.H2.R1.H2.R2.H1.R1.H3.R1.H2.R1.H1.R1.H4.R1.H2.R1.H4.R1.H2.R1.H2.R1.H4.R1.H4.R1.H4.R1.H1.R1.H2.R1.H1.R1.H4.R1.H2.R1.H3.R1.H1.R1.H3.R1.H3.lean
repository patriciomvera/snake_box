import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s21695 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043735278220454035508) (lf 90117) (lf 90117)) (node (lf 1450033) (lf 720657306387398676) (lf 1450033) (lf 1450033)) (lf 1892455) (lf 819738701508034584)) (node (node (lf 46732801155093) (lf 1053942376416755766) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 1071975469308297248) (lf 1564735) (lf 1564735)) (lf 991351) (lf 8043591149838238384156)) (node (node (lf 14966579355) (lf 981896877006602316) (lf 14966579355) (lf 14966579355)) (node (lf 112713499443340) (lf 1071978771601277022) (lf 112713499443340) (lf 112713499443340)) (lf 3547567) (lf 7527082322370501181480)) (node (node (lf 26940786647049) (lf 747672307484508168) (lf 26940786647049) (lf 26940786647049)) (lf 14564376728) (lf 85768349646855) (lf 8633895976193365557292))) (node (node (node (lf 11275468937) (lf 1026919677798645812) (lf 11275468937) (lf 11275468937)) (node (lf 12550840499) (lf 936836688792256534) (lf 12550840499) (lf 12550840499)) (lf 9076870067985174806694) (lf 83570937364504)) (node (node (lf 2214797335) (lf 981886981401952314) (lf 2214797335) (lf 2214797335)) (node (lf 1613893) (lf 7674728331454972461094) (lf 1613893) (lf 1613893)) (lf 210014640652350) (lf 7822257242551085383708)) (node (node (lf 1400997) (lf 8412697198885266473044) (lf 1400997) (lf 1400997)) (lf 16040845519) (lf 3318163) (lf 8633895973994342301736)) (node (node (lf 1400875) (lf 8781343808202534502408) (lf 1400875) (lf 1400875)) (lf 745557) (lf 117654187327495) (lf 963864884700430380))) (node (node (node (lf 81605370723245044590002182) (lf 963870381587365942) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228309031) (lf 1071965570347876374) (lf 4228309031) (lf 4228309031)) (lf 130857655943338) (lf 8634058094784834912280)) (node (node (lf 85232590831888008332066826) (lf 1035944469373550664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15436726471) (lf 1071975470382039088) (lf 15436726471) (lf 15436726471)) (lf 3195163) (lf 8633995046589074866204)) (node (node (lf 12148088997) (lf 1026938369496318038) (lf 12148088997) (lf 12148088997)) (lf 5839151171) (lf 3506539) (lf 954855486422417448)) (node (node (lf 26941055131661) (lf 7231871349203642138632) (lf 26941055131661) (lf 26941055131661)) (lf 122610245099727) (lf 8412417942723020161048) (lf 7527091336166825705524))) (node (node (node (lf 5436219409) (lf 8634031089679745056822) (lf 5436219409) (lf 5436219409)) (node (lf 8120606761) (lf 1044926383752790048) (lf 8120606761) (lf 8120606761)) (lf 7449747505) (lf 8043537106642709839900)) (node (node (lf 87971467575436) (lf 125352379449416) (lf 87971467575436) (lf 87971467575436)) (node (lf 129207314800843) (lf 1044949475913236548) (lf 129207314800843) (lf 129207314800843)) (lf 3211569) (lf 8634058096983858167836)) (node (node (lf 12282306727) (lf 1053962167626055770) (lf 12282306727) (lf 12282306727)) (lf 12618104422856248672326) (lf 3449251) (lf 1026913082071089192)) (node (node (lf 4228259887) (lf 7674755336560062316552) (lf 4228259887) (lf 4228259887)) (lf 1876195) (lf 774702705234247704) (lf 954862082686779444)))) (node (node (node (node (lf 2483101701) (lf 8634031088580233429044) (lf 2483101701) (lf 2483101701)) (node (lf 11215841098488869093392) (lf 1044923084412551188) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13208400242012120989734) (lf 819738703118647320)) (node (node (lf 117110136316053) (lf 102261024423994) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325111) (lf 1044939578160955428) (lf 12819325111) (lf 12819325111)) (lf 974951) (lf 8633886960198017777692)) (node (node (lf 10625756950164884652056) (lf 112158239883340) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 6376005711) (lf 3162443) (lf 810740298346299432)) (node (node (lf 97318121824393) (lf 909801896485765128) (lf 97318121824393) (lf 97318121824393)) (lf 6376087627) (lf 954857684640038923) (lf 981879282807144492))) (node (node (node (lf 352267) (lf 8486529193584326639668) (lf 352267) (lf 352267)) (node (lf 1532083) (lf 891802890870751254) (lf 1532083) (lf 1532083)) (lf 128108541542568) (lf 918817894920978456)) (node (node (lf 2214797321) (lf 1026922977675739194) (lf 2214797321) (lf 2214797321)) (node (lf 55531042086981) (lf 1044949473899970598) (lf 55531042086981) (lf 55531042086981)) (lf 3514795) (lf 918820090991411228)) (node (node (lf 1466535) (lf 1026937269984690260) (lf 1466535) (lf 1466535)) (lf 5436448841) (lf 3375461) (lf 954855485617012776)) (node (node (lf 102816082665643) (lf 7010483398720960593928) (lf 102816082665643) (lf 102816082665643)) (lf 794701) (lf 1035947767908483079) (lf 8486484153190006341676))) (node (node (node (lf 1433759) (lf 1035927976699035702) (lf 1433759) (lf 1433759)) (node (lf 104465887019174) (lf 1071971067906097174) (lf 104465887019174) (lf 104465887019174)) (lf 7449960551) (lf 1053925882802733080)) (node (node (lf 120409073901723) (lf 117654187327560) (lf 120409073901723) (lf 120409073901723)) (node (lf 40136939708425) (lf 1044942878440718398) (lf 40136939708425) (lf 40136939708425)) (lf 3244321) (lf 954848889352650780)) (node (node (lf 15369412773) (lf 1026938370838528086) (lf 15369412773) (lf 15369412773)) (lf 119861130461395) (lf 3408241) (lf 954855488033030184)) (node (node (lf 1351106279510458380) (lf 1044926382142177288) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 122610177917086) (lf 756688305114120216) (lf 819754094670823476))) (node (node (node (lf 14026940557) (lf 963870383869182006) (lf 14026940557) (lf 14026940557)) (node (lf 1405189058061467672) (lf 7305793446681575456800) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 974947) (lf 756690507358601244)) (node (node (lf 2214846491) (lf 954875277631717452) (lf 2214846491) (lf 2214846491)) (node (lf 128657491869899) (lf 8781587036667273412678) (lf 128657491869899) (lf 128657491869899)) (lf 3424565) (lf 1053928081825988636)) (node (node (lf 127005875314855) (lf 1053968763756265568) (lf 127005875314855) (lf 127005875314855)) (lf 119311441748167) (lf 3219847) (lf 7822230229749414133804)) (node (node (lf 7449468967) (lf 999917873659625480) (lf 7449468967) (lf 7449468967)) (lf 1876069) (lf 810731500642664472) (lf 1026919677798449204)))) (node (node (node (node (lf 188423) (lf 8412679166894570913844) (lf 188423) (lf 188423)) (node (lf 11879686289) (lf 1044939577087213588) (lf 11879686289) (lf 11879686289)) (lf 135805324288199) (lf 837753101628162072)) (node (node (lf 116560313385109) (lf 8633995063081749282874) (lf 116560313385109) (lf 116560313385109)) (node (lf 12819292319) (lf 1071975469576732708) (lf 12819292319) (lf 12819292319)) (lf 7986667575) (lf 7822239228152575868956)) (node (node (lf 10805829789) (lf 1035940072535146572) (lf 10805829789) (lf 10805829789)) (lf 14027448519) (lf 3490133) (lf 810740299956912168)) (node (node (lf 128104984289445) (lf 127552475807752) (lf 128104984289445) (lf 128104984289445)) (lf 12765570287405265141786) (lf 112156629106695) (lf 918828888426643500))) (node (node (node (lf 95118293082253) (lf 1035926878395613236) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387137825643986964) (lf 936853181466918934) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1630363545429098570) (lf 8486457120597125791768)) (node (node (lf 119307817394313) (lf 981896874993221704) (lf 119307817394313) (lf 119307817394313)) (node (lf 15302557893) (lf 1071984265803972646) (lf 15302557893) (lf 15302557893)) (lf 3244301) (lf 1026906483658915868)) (node (node (lf 1017911383730471076) (lf 8634103163766457532500) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 14027440332) (lf 3539301) (lf 1053934678895558696)) (node (node (lf 129205167038635) (lf 972865489569316872) (lf 129205167038635) (lf 129205167038635)) (lf 630813) (lf 1053968763756265483) (lf 1035922479141093420))) (node (node (node (lf 1187857) (lf 8043699250522946633782) (lf 1187857) (lf 1187857)) (node (lf 135252682399910) (lf 8781559990880253329434) (lf 135252682399910) (lf 135252682399910)) (lf 7449960551) (lf 1026904285978066968)) (node (node (lf 1286173) (lf 1035947767908483144) (lf 1286173) (lf 1286173)) (node (lf 1477220814650114056) (lf 8781541996272953114686) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3227943) (lf 954848890963263516)) (node (node (lf 125906229502117) (lf 1035947767908532314) (lf 125906229502117) (lf 125906229502117)) (lf 119311307530437) (lf 3359091) (lf 981877084186689576)) (node (node (lf 97318390292621) (lf 7231979435594699227144) (lf 97318390292621) (lf 97318390292621)) (lf 53332689952801) (lf 8412471985918548705304) (lf 819754096281436212))) (node (node (node (lf 11879587985) (lf 981884782378696758) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629402) (lf 972886381901168672) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 2023651) (lf 7822194192156302082076)) (node (node (lf 2080595991) (lf 954875279242330188) (lf 2080595991) (lf 2080595991)) (node (lf 5167947789) (lf 1071984267951456326) (lf 5167947789) (lf 5167947789)) (lf 3211577) (lf 1035913684256079900)) (node (node (lf 1384489) (lf 1035953266674679908) (lf 1384489) (lf 1384489)) (lf 999917878962176198) (lf 3408255) (lf 8633886968994110799916)) (node (node (lf 16040468655) (lf 1044925282898968588) (lf 16040468655) (lf 16040468655)) (lf 1603336999258325028) (lf 810731502253277208) (lf 7822338320538517733428)))) (node (node (node (node (lf 79790579942186610048679940) (lf 8412697181293080428596) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3691421747) (lf 999917874464931860) (lf 3691421747) (lf 3691421747)) (lf 9076870068535266394278) (lf 981868287690866712)) (node (node (lf 84023517546408279848181766) (lf 954865383637680186) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1450145) (lf 1044931881713664038) (lf 1450145) (lf 1450145)) (lf 135805122822326) (lf 8633895967397272535068)) (node (node (lf 10805813393) (lf 8412679184486756958292) (lf 10805813393) (lf 10805813393)) (lf 14966972619) (lf 3473755) (lf 7896026211044618059816)) (node (node (lf 1044931881915957412) (lf 6125012661583527231496) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 122060489244826) (lf 981901273039798283) (lf 954857685445673004))) (node (node (node (lf 94568470151309) (lf 837769592691966006) (lf 94568470151309) (lf 94568470151309)) (node (lf 99517749035156) (lf 936856480001851414) (lf 99517749035156) (lf 99517749035156)) (lf 131407411765419) (lf 963853889584152600)) (node (node (lf 118757994471560) (lf 963886874261880904) (lf 118757994471560) (lf 118757994471560)) (node (lf 98530627489893313900199942) (lf 972881984928333872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3162391) (lf 7822338307344378200092)) (node (node (lf 55528894308389) (lf 1053958869091172436) (lf 55528894308389) (lf 55528894308389)) (lf 1728595) (lf 3359083) (lf 8486421100596199784488)) (node (node (lf 15772115115) (lf 7010501413119470108680) (lf 15772115115) (lf 15772115115)) (lf 6510338135) (lf 6715317487938654404632) (lf 8634112148975479734316))) (node (node (node (lf 2214731785) (lf 8043735279319965663286) (lf 2214731785) (lf 2214731785)) (node (lf 3691323417) (lf 8781650062872800903194) (lf 3691323417) (lf 3691323417)) (lf 131407344877742) (lf 6641584557038233780252)) (node (node (lf 88521223397517) (lf 126450683084872) (lf 88521223397517) (lf 88521223397517)) (node (lf 99739700883462732043010058) (lf 999917877283504190) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3391789) (lf 963856090218020892)) (node (node (lf 10846928735012546469894) (lf 8634103167064992415834) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 118761551708308) (lf 3252619) (lf 1026913080728879144)) (node (node (lf 95119165653132) (lf 1044939576281907208) (lf 95119165653132) (lf 95119165653132)) (lf 7181475939) (lf 6715389545532692463640) (lf 837768493180338228))) (node (node (node (lf 1812127763) (lf 100063611977782) (lf 1812127763) (lf 1812127763)) (node (lf 104466155454634) (lf 1044949473497317408) (lf 104466155454634) (lf 104466155454634)) (lf 1859763) (lf 6715425576528734748700)) (node (node (lf 10805829787) (lf 963882478497087564) (lf 10805829787) (lf 10805829787)) (node (lf 114912724033677) (lf 127557846040656) (lf 114912724033677) (lf 114912724033677)) (lf 3391803) (lf 774711502937882664)) (node (node (lf 3288670247) (lf 7674512142180183867400) (lf 3288670247) (lf 3288670247)) (lf 1108007568553951430) (lf 3539327) (lf 7896026213243641315372)) (node (node (lf 12819226791) (lf 1044949472155140108) (lf 12819226791) (lf 12819226791)) (lf 127558718603460) (lf 6863008534118911098904) (lf 8486421107193269551156))))) (node (node (node (node (node (lf 155653) (lf 954862083492184116) (lf 155653) (lf 155653)) (node (lf 3288719405) (lf 936830091722407956) (lf 3288719405) (lf 3288719405)) (lf 61029808136231) (lf 8412535036313332006936)) (node (node (lf 46732801187861) (lf 918836583665827898) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341815) (lf 1044926384021225508) (lf 4228341815) (lf 4228341815)) (lf 8121147495) (lf 810733701276532764)) (node (node (lf 14966841503) (lf 1026932871938179148) (lf 14966841503) (lf 14966841503)) (node (lf 114362968211596) (lf 130857454731374) (lf 114362968211596) (lf 114362968211596)) (lf 3293511) (lf 7822230227550390878248)) (node (node (lf 3288670217) (lf 855758700152012808) (lf 3288670217) (lf 3288670217)) (lf 14564360344) (lf 85768349646859) (lf 819749698234925100))) (node (node (node (lf 11275534473) (lf 1035926877187604532) (lf 11275534473) (lf 11275534473)) (node (lf 1482931) (lf 118757993480214) (lf 1482931) (lf 1482931)) (lf 128108608659625) (lf 7822338305145354944536)) (node (node (lf 1677910025) (lf 1026922976333529146) (lf 1677910025) (lf 1677910025)) (node (lf 46734412161093) (lf 7674737338654227218470) (lf 46734412161093) (lf 46734412161093)) (lf 210014640521278) (lf 8043618171436002656284)) (node (node (lf 1466533) (lf 8486484175180238897236) (lf 1466533) (lf 1466533)) (lf 8781650092566125297862) (lf 3440993) (lf 819747499211669544)) (node (node (lf 58827831877675) (lf 6051252706886319079432) (lf 58827831877675) (lf 58827831877675)) (lf 745549) (lf 117654187327499) (lf 8634040091381441675308))) (node (node (node (lf 1302673) (lf 981884780365283382) (lf 1302673) (lf 1302673)) (node (lf 4228309015) (lf 936859778536783894) (lf 4228309015) (lf 4228309015)) (lf 129207784521898) (lf 981868289704280088)) (node (node (lf 102815008792731) (lf 1053958868151468104) (lf 102815008792731) (lf 102815008792731)) (node (lf 15436792007) (lf 1071984266475061296) (lf 15436792007) (lf 15436792007)) (lf 3244315) (lf 918820093944234012)) (node (node (lf 15369314469) (lf 1035945568885276758) (lf 15369314469) (lf 15369314469)) (lf 14430150867) (lf 3539307) (lf 8412670153098246389800)) (node (node (lf 24741897609229) (lf 7305658325498614562824) (lf 24741897609229) (lf 24741897609229)) (lf 122610245099679) (lf 702645112806801432) (lf 7822239241346715402292))) (node (node (node (lf 9731940489) (lf 954863184614424630) (lf 9731940489) (lf 9731940489)) (node (lf 8120606745) (lf 7305766425083811184672) (lf 8120606745) (lf 8120606745)) (lf 24696963152) (lf 756690505747988508)) (node (node (lf 86321998758028) (lf 126451891093576) (lf 86321998758028) (lf 86321998758028)) (node (lf 119860593524939) (lf 127557845942340) (lf 119860593524939) (lf 119860593524939)) (lf 3244337) (lf 981870488727535644)) (node (node (lf 15503532199) (lf 1035953265466703968) (lf 15503532199) (lf 15503532199)) (lf 12618104422856248672278) (lf 3473785) (lf 1035920281325846568)) (node (node (lf 7449485359) (lf 972891877848776712) (lf 7449485359) (lf 7449485359)) (lf 15772475619) (lf 8633850929201975492632) (lf 963869282075738164)))) (node (node (node (node (lf 4630585349) (lf 954862085102796852) (lf 4630585349) (lf 4630585349)) (node (lf 11879702701) (lf 972868788909555732) (lf 11879702701) (lf 11879702701)) (lf 135805726957799) (lf 837753098406936600)) (node (node (lf 117110136348821) (lf 102262635036730) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325103) (lf 1044949473765752868) (lf 12819325103) (lf 12819325103)) (lf 974935) (lf 810733702887145500)) (node (node (lf 10625756950164884619280) (lf 8486529206778466173004) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 5302214727) (lf 3195211) (lf 8412526037910170271784)) (node (node (lf 128104984289447) (lf 936823494652641288) (lf 128104984289447) (lf 128104984289447)) (lf 6376087579) (lf 1035926877187244043) (lf 94564443029548))) (node (node (node (lf 614411) (lf 8634103146174271488052) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 118758396182550) (lf 1482805) (lf 1482805)) (lf 15638249640) (lf 8043735262827291246616)) (node (node (lf 88520954912905) (lf 1035930176930496570) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377247941) (lf 8781587019075087368230) (lf 125908377247941) (lf 125908377247941)) (lf 3227913) (lf 954848888547246108)) (node (node (lf 1859751) (lf 1035944469373648980) (lf 1859751) (lf 1859751)) (lf 6510223437) (lf 3391845) (lf 981877083783888936)) (node (node (lf 129204361732267) (lf 7231844327605877866504) (lf 129204361732267) (lf 129204361732267)) (lf 794653) (lf 1035947767908483083) (lf 8634058105779951190060))) (node (node (node (lf 1695903) (lf 1053942375476953142) (lf 1695903) (lf 1695903)) (node (lf 1107989974220161190) (lf 122060286967830) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 909419) (lf 83570937561112)) (node (node (lf 102265185861787) (lf 1026938369496236104) (lf 102265185861787) (lf 102265185861787)) (node (lf 44535120453641) (lf 7674737351848366751806) (lf 44535120453641) (lf 44535120453641)) (lf 3195173) (lf 8412670146501176623132)) (node (node (lf 99517413531813) (lf 8634112172065223917654) (lf 99517413531813) (lf 99517413531813)) (lf 1744981) (lf 3441009) (lf 963862685677174824)) (node (node (lf 1351104630041640972) (lf 7674611221371986198536) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 122609909481630) (lf 7822176175558769311768) (lf 8412535051706494795828))) (node (node (node (lf 10805715081) (lf 981884780768084022) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 7674728328156437577760) (lf 1531963) (lf 1531963)) (lf 811091) (lf 6641602571436743295004)) (node (node (lf 2214846487) (lf 8412670172889455689804) (lf 2214846487) (lf 2214846487)) (node (lf 1679437) (lf 127557845958726) (lf 1679437) (lf 1679437)) (lf 3473717) (lf 85769960816668)) (node (node (lf 15503581351) (lf 126451891093600) (lf 15503581351) (lf 15503581351)) (lf 122610110881991) (lf 3416479) (lf 8043591158634331406380)) (node (node (lf 7449600047) (lf 127557845450760) (lf 7449600047) (lf 7449600047)) (lf 55531981545509) (lf 7527082313574408159256) (lf 1035926877187407924)))) (node (node (node (node (lf 319495) (lf 8634040095779488186420) (lf 319495) (lf 319495)) (node (lf 11879653521) (lf 972886381095862292) (lf 11879653521) (lf 11879653521)) (lf 135805324288167) (lf 918817891968155672)) (node (node (lf 954862087519273109) (lf 8043735281518988918842) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 860289795624386718) (lf 1044957170347261988) (lf 860289795624386718) (lf 860289795624386718)) (lf 16577781975) (lf 8043600157037493141532)) (node (node (lf 10805829785) (lf 1053954471044661324) (lf 10805829785) (lf 10805829785)) (lf 14966989007) (lf 3359063) (lf 819747495990444072)) (node (node (lf 128104447385737) (lf 1071931485487022088) (lf 128104447385737) (lf 128104447385737)) (lf 122610245066955) (lf 112156629106699) (lf 918828890037256236))) (node (node (node (lf 112710479126669) (lf 1053941276905127988) (lf 112710479126669) (lf 112710479126669)) (node (lf 99517816152213) (lf 118760006991894) (lf 99517816152213) (lf 99517816152213)) (lf 1630363545429098538) (lf 8634031073187070640152)) (node (node (lf 87971199090824) (lf 112156629106760) (lf 87971199090824) (lf 87971199090824)) (node (lf 125358554316997) (lf 1044931881982099498) (lf 125358554316997) (lf 125358554316997)) (lf 3162383) (lf 1035913683047874588)) (node (node (lf 1351717) (lf 1026937271326900308) (lf 1351717) (lf 1351717)) (lf 114912791199888) (lf 3359079) (lf 92367030386728)) (node (node (lf 12550791339) (lf 8191075019440519381000) (lf 12550791339) (lf 12550791339)) (lf 12839366270349736509468) (lf 126451891093515) (lf 1053936877919010860))) (node (node (node (lf 1140957193) (lf 918834385984782390) (lf 1140957193) (lf 1140957193)) (node (lf 3691421737) (lf 972891879056736282) (lf 3691421737) (lf 3691421737)) (lf 131407411994831) (lf 1035911485232824344)) (node (node (lf 15944730714125) (lf 1053962166686400584) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477224663142154248) (lf 972891881472655422) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 3260711) (lf 8043744272225569259548)) (node (node (lf 1026919682631073957) (lf 1053962166686449754) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 117112149942421) (lf 3391859) (lf 8412697174696010661928)) (node (node (lf 97318390243469) (lf 7305766411889671651336) (lf 97318390243469) (lf 97318390243469)) (lf 1585320401457250336) (lf 8486258962213521129496) (lf 837768491569725492))) (node (node (node (lf 14027071633) (lf 1026920777310273590) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814563866) (lf 1044943975939096608) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 2023635) (lf 8043555121041219354652)) (node (node (lf 4228112411) (lf 8043744298613848326220) (lf 4228112411) (lf 4228112411)) (node (lf 114912724082885) (lf 8781650089261079969866) (lf 114912724082885) (lf 114912724082885)) (lf 3227961) (lf 1053928082765594652)) (node (node (lf 26940786663461) (lf 1053967665184194660) (lf 26940786663461) (lf 26940786663461)) (lf 1108007568621101266) (lf 3441023) (lf 810742498980167724)) (node (node (lf 11745452199) (lf 1044928581433901068) (lf 11745452199) (lf 11745452199)) (lf 195719848296484) (lf 8412526029114077249560) (lf 8043699249423435006004)))) (node (node (node (node (lf 79791760533807327459983364) (lf 8486484157588052852788) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959857203) (lf 127557845549076) (lf 3959857203) (lf 3959857203)) (lf 8781695141208057757862) (lf 83569326751768)) (node (node (lf 1253401) (lf 963872581281824826) (lf 1253401) (lf 1253401)) (node (lf 12752126112) (lf 972881984257245222) (lf 12752126112) (lf 12752126112)) (lf 25233924214) (lf 819740902141902876)) (node (node (lf 10805780625) (lf 8634040113371674230868) (lf 10805780625) (lf 10805780625)) (lf 16040714443) (lf 3490139) (lf 8043600163634562908200)) (node (node (lf 1044928033423917192) (lf 7010456377123196321800) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 122060489179290) (lf 116554675683335) (lf 8412670155297269645356))) (node (node (node (lf 112160656195725) (lf 837769594302578742) (lf 112160656195725) (lf 112160656195725)) (node (lf 12148048020) (lf 127556502716438) (lf 12148048020) (lf 12148048020)) (lf 129207851638955) (lf 8412679151501408124952)) (node (node (lf 972865490711117960) (lf 981901273039798344) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 98531217821735768159698950) (lf 972891880533131312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3227927) (lf 8043699236229295472668)) (node (node (lf 55528894341157) (lf 8412697199984778100822) (lf 55528894341157) (lf 55528894341157)) (lf 5839167571) (lf 3391851) (lf 918826691014000680)) (node (node (lf 1053944579064430763) (lf 7674584199774221926408) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6510338127) (lf 702645109585575960) (lf 1035922480349102124))) (node (node (node (lf 3288473609) (lf 954863183003811894) (lf 3288473609) (lf 3288473609)) (node (lf 8120623145) (lf 1044925284241145888) (lf 8120623145) (lf 8120623145)) (lf 1076488969238724782) (lf 6715371533333206204444)) (node (node (lf 86322065875085) (lf 128649974775880) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416455883) (lf 127557845893182) (lf 120410416455883) (lf 120410416455883)) (lf 3457325) (lf 981870487116922908)) (node (node (lf 10847144912192706764806) (lf 1026940569861783642) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 117112082825364) (lf 3375481) (lf 1035920280117837864)) (node (node (lf 96768634421388) (lf 8781505937789120135176) (lf 96768634421388) (lf 96768634421388)) (lf 7181492323) (lf 7527046284777389129752) (lf 8633913994989921583156))) (node (node (node (lf 1220629) (lf 1026920778652483638) (lf 1220629) (lf 1220629)) (node (lf 104466155454618) (lf 8781587015776552484896) (lf 104466155454618) (lf 104466155454618)) (lf 1728691) (lf 810733699665920028)) (node (node (lf 12819112095) (lf 981896875395989580) (lf 12819112095) (lf 12819112095)) (node (lf 114362968260804) (lf 1071975472529522768) (lf 114362968260804) (lf 114362968260804)) (lf 3440955) (lf 6715425583125804515368)) (node (node (lf 26940786663433) (lf 972858892499451912) (lf 26940786663433) (lf 26940786663433)) (lf 119311441764505) (lf 1035911484024225803) (lf 8043600165833586163756)) (node (node (lf 16040452263) (lf 999917873928060940) (lf 16040452263) (lf 16040452263)) (lf 127558718603428) (lf 819738699897421848) (lf 8633995059783214399540))))) (node (node (node (node (node (lf 155659) (lf 8412670159695316156468) (lf 155659) (lf 155659)) (node (lf 3288703017) (lf 127553281114132) (lf 3288703017) (lf 3288703017)) (lf 13208400242012121219142) (lf 8486322012608304431128)) (node (node (lf 99516339658901) (lf 954865381221662778) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228341807) (lf 1044928583044513828) (lf 4228341807) (lf 4228341807)) (lf 8121147479) (lf 8412526031313100505116)) (node (node (lf 1318945) (lf 1035940071327137868) (lf 1318945) (lf 1318945)) (lf 1695823) (lf 3457353) (lf 7896017203845363302440)) (node (node (lf 97318121824421) (lf 882780298318888968) (lf 97318121824421) (lf 97318121824421)) (lf 1794139) (lf 1035913683047514123) (lf 7822257251347178405932))) (node (node (node (lf 106507) (lf 1053941275965521972) (lf 106507) (lf 106507)) (node (lf 12550856883) (lf 999887084514967574) (lf 12550856883) (lf 12550856883)) (lf 15638249700) (lf 8043699234030272217112)) (node (node (lf 2214797333) (lf 1035930175722487866) (lf 2214797333) (lf 2214797333)) (node (lf 55530505183301) (lf 972891879862042662) (lf 55530505183301) (lf 55530505183301)) (lf 210014103650366) (lf 837755299040804892)) (node (node (lf 1859749) (lf 8634058127770183745620) (lf 1859749) (lf 1859749)) (lf 1712209) (lf 3490145) (lf 7822257249148155150376)) (node (node (lf 10994520702001000833034) (lf 6125039683181291503624) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 745501) (lf 1035945568885194759) (lf 963864886311043116))) (node (node (node (lf 1433745) (lf 100062001168438) (lf 1433745) (lf 1433745)) (node (lf 3691307031) (lf 118761215098902) (lf 3691307031) (lf 3691307031)) (lf 1071985919098699946) (lf 1026904284635856920)) (node (node (lf 120407194837147) (lf 116556286296136) (lf 120407194837147) (lf 120407194837147)) (node (lf 126458200178887) (lf 7305793463174249873470) (lf 126458200178887) (lf 126458200178887)) (lf 3178785) (lf 7896161312436369653788)) (node (node (lf 12148121765) (lf 117655798022230) (lf 12148121765) (lf 12148121765)) (lf 14698586323) (lf 3285391) (lf 8486457129393218813992)) (node (node (lf 26941055082509) (lf 7674593206973476683784) (lf 26941055082509) (lf 26941055082509)) (lf 122610177982670) (lf 6641584554839210524696) (lf 7896026217641687826484))) (node (node (node (lf 10805715085) (lf 8043744286519220420662) (lf 10805715085) (lf 10805715085)) (node (lf 8120508441) (lf 7674701306558673305632) (lf 8120508441) (lf 8120508441)) (lf 24696963120) (lf 8486258964412544385052)) (node (node (lf 87971467526284) (lf 7896161338824648720460) (lf 87971467526284) (lf 87971467526284)) (node (lf 128656686547147) (lf 972891882009526342) (lf 128656686547147) (lf 128656686547147)) (lf 3375413) (lf 1026906483659112476)) (node (node (lf 100617059377319) (lf 1053967664244621408) (lf 100617059377319) (lf 100617059377319)) (lf 12618104419007622332438) (lf 3506553) (lf 1053934679835361320)) (node (node (lf 3154468903) (lf 1044949471886704648) (lf 3154468903) (lf 3154468903)) (lf 1892579) (lf 774702706844860440) (lf 981883680853655604)))) (node (node (node (node (lf 2483134469) (lf 8043744285419708792884) (lf 2483134469) (lf 2483134469)) (node (lf 11879702697) (lf 1044926382947483668) (lf 11879702697) (lf 11879702697)) (lf 131407277777095) (lf 7527109335172172431384)) (node (node (lf 98966516727957) (lf 7896125300132025040954) (lf 98966516727957) (lf 98966516727957)) (node (lf 12819325087) (lf 999917875538673700) (lf 12819325087) (lf 12819325087)) (lf 974903) (lf 819740898920677404)) (node (node (lf 10625756950164750401552) (lf 1026932873280389196) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 7449731147) (lf 3375445) (lf 8486313014205142695976)) (node (node (lf 128104447402121) (lf 118756382785544) (lf 128104447402121) (lf 128104447402121)) (lf 6107586635) (lf 100062001020939) (lf 1053936877918814252))) (node (node (node (lf 1155085) (lf 1026919679140855860) (lf 1155085) (lf 1155085)) (node (lf 3557187621) (lf 127554489204758) (lf 3557187621) (lf 3557187621)) (lf 15638233256) (lf 954846690329395224)) (node (node (lf 119307817394325) (lf 954875276826345544) (lf 119307817394325) (lf 119307817394325)) (node (lf 14228750533) (lf 999917875672891430) (lf 14228750533) (lf 14228750533)) (lf 3293449) (lf 981870486714122268)) (node (node (lf 1466539) (lf 1053958868151566420) (lf 1466539) (lf 1466539)) (lf 6510223433) (lf 3424613) (lf 92365419773992)) (node (node (lf 12550774955) (lf 7305631303900850290696) (lf 12550774955) (lf 12550774955)) (lf 696397) (lf 126450683084811) (lf 981879284820557868))) (node (node (node (lf 1695919) (lf 100063611781174) (lf 1695919) (lf 1695919)) (node (lf 135252682399922) (lf 15571025942) (lf 135252682399922) (lf 135252682399922)) (lf 909415) (lf 8486529178191163850776)) (node (node (lf 119857371906203) (lf 117655797940296) (lf 119857371906203) (lf 119857371906203)) (node (lf 44535120437257) (lf 972886383914434622) (lf 44535120437257) (lf 44535120437257)) (lf 3162407) (lf 8486457122796149047324)) (node (node (lf 125905692598437) (lf 1035945570093285462) (lf 125905692598437) (lf 125905692598437)) (lf 5704818709) (lf 3457393) (lf 8412679160297501147176)) (node (node (lf 1351106279510409228) (lf 972874285662470152) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 6510338129) (lf 8043537104443686584344) (lf 8486322028001467220020))) (node (node (node (lf 11879456905) (lf 8412697182392592056374) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 972885282389524512) (lf 34638576050203) (lf 34638576050203)) (lf 811059) (lf 6715389547731715719196)) (node (node (lf 4228128799) (lf 8486457149184428113996) (lf 4228128799) (lf 4228128799)) (node (lf 5167996997) (lf 1071975471858434118) (lf 5167996997) (lf 5167996997)) (lf 3522869) (lf 1026906485001322524)) (node (node (lf 15503646887) (lf 128650914381920) (lf 15503646887) (lf 15503646887)) (lf 135804653084887) (lf 3359103) (lf 810742497369554988)) (node (node (lf 11879702699) (lf 1071975467697684488) (lf 11879702699) (lf 11879702699)) (lf 195719848542276) (lf 7822230218754297856024) (lf 1053941275965325364)))) (node (node (node (node (lf 581639) (lf 963869284357554228) (lf 581639) (lf 581639)) (node (lf 797232803100295312) (lf 972891878654083092) (lf 797232803100295312) (lf 797232803100295312)) (lf 128108608413863) (lf 954846689523990552)) (node (node (lf 84022336846697872777953286) (lf 954865382027067450) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564849) (lf 1071984265669754916) (lf 1564849) (lf 1564849)) (lf 16577781943) (lf 819740900531290140)) (node (node (lf 88521223381137) (lf 8043744303011894837332) (lf 88521223381137) (lf 88521223381137)) (lf 16040730831) (lf 3424599) (lf 7527091329569755938856)) (node (node (lf 128104984289417) (lf 5903651732698609958920) (lf 128104984289417) (lf 128104984289417)) (lf 122610245001371) (lf 1035940071326973963) (lf 7896161321232462676012))) (node (node (node (lf 112711552868493) (lf 837769591081353270) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148162724) (lf 127556100014102) (lf 12148162724) (lf 12148162724)) (lf 1630363545428901930) (lf 954846691940007960)) (node (node (lf 118757994471572) (lf 1035940071326974024) (lf 118757994471572) (lf 118757994471572)) (node (lf 1630279) (lf 127557845729322) (lf 1630279) (lf 1630279)) (lf 3244303) (lf 1053928081825792028)) (node (node (lf 29140078370853) (lf 8634112170965712289876) (lf 29140078370853) (lf 29140078370853)) (lf 14027440272) (lf 3424615) (lf 7822338313941447966760)) (node (node (lf 15772016811) (lf 1044923083607244808) (lf 15772016811) (lf 15772016811)) (lf 1826911) (lf 6198808653873847435288) (lf 94566053838892))) (node (node (node (lf 2214731789) (lf 8412634131997808754742) (lf 2214731789) (lf 2214731789)) (node (lf 3691421721) (lf 8781587012478017601562) (lf 3691421721) (lf 3691421721)) (lf 131407411994799) (lf 1053925883742339096)) (node (node (lf 1946378261) (lf 119854821228616) (lf 1946378261) (lf 1946378261)) (node (lf 1477224663142137864) (lf 1044949475510583358) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3309863) (lf 963856088607408156)) (node (node (lf 1368103) (lf 119854821277786) (lf 1368103) (lf 1368103)) (lf 119311307415701) (lf 3424627) (lf 8634058103580927934504)) (node (node (lf 96768634470564) (lf 7674701293364533772296) (lf 96768634470564) (lf 96768634470564)) (lf 1859683) (lf 8633832914803465977880) (lf 7527109350565335220276))) (node (node (node (lf 14027202705) (lf 1035927976699232310) (lf 14027202705) (lf 14027202705)) (node (lf 1414162721943142426) (lf 7674755349754201849888) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 2023603) (lf 774704904257503260)) (node (node (lf 4228112407) (lf 963882476886474828) (lf 4228112407) (lf 4228112407)) (node (lf 114912724082829) (lf 1071984268219891786) (lf 114912724082829) (lf 114912724082829)) (lf 3277113) (lf 7822194198753371848744)) (node (node (lf 2751782949) (lf 1053968764695822438) (lf 2751782949) (lf 2751782949)) (lf 1108004270019068102) (lf 3473791) (lf 819749695013699628)) (node (node (lf 12819226795) (lf 1044931879968833548) (lf 12819226795) (lf 12819226795)) (lf 128108474425541) (lf 8486313005409049673752) (lf 918833286473154612)))) (node (node (node (node (lf 92369178460297) (lf 8634058110177997701172) (lf 92369178460297) (lf 92369178460297)) (node (lf 3959873587) (lf 1071984264596013076) (lf 3959873587) (lf 3959873587)) (lf 9076843046387410583718) (lf 1026904284635660312)) (node (node (lf 1677910037) (lf 963872582892437562) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 1044939578295173158) (lf 4765294659) (lf 4765294659)) (lf 7449862207) (lf 837755297430192156)) (node (node (lf 725166411895472272) (lf 963886876543598676) (lf 725166411895472272) (lf 725166411895472272)) (lf 14966972615) (lf 3178845) (lf 819747497601056808)) (node (node (lf 1044931881915957384) (lf 7674539163777948139528) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 120410617757850) (lf 116554675683339) (lf 954857687056285740))) (node (node (node (lf 112161729937549) (lf 918834384642572342) (lf 112161729937549) (lf 112161729937549)) (node (lf 1499191) (lf 936857579513495574) (lf 1499191) (lf 1499191)) (lf 130857656139978) (lf 981868288093667352)) (node (node (lf 1269787) (lf 116554675683400) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 999917876343980080) (lf 127008023109831) (lf 127008023109831)) (lf 3277079) (lf 918820092333621276)) (node (node (lf 10773348927599102173188) (lf 8486484176279750525014) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 6107603027) (lf 3441003) (lf 7896161319033439420456)) (node (node (lf 1417261) (lf 1044925282630533128) (lf 1417261) (lf 1417261)) (lf 6376087639) (lf 7822122132363240767512) (lf 6863008549512073887796))) (node (node (node (lf 3288604689) (lf 8412670160794827784246) (lf 3288604689) (lf 3288604689)) (node (lf 8120623129) (lf 7305658338692754096160) (lf 8120623129) (lf 8120623129)) (lf 131407344681134) (lf 7527028272577902870556)) (node (node (lf 88521223348365) (lf 8053850184) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509478091) (lf 1044943978355015748) (lf 129206509478091) (lf 129206509478091)) (lf 3522861) (lf 8412697168098940895260)) (node (node (lf 88859811120685952419553286) (lf 8634112174264247173210) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 118761551593620) (lf 3408249) (lf 1053934678895755304)) (node (node (lf 3288719403) (lf 1044942874816839688) (lf 3288719403) (lf 3288719403)) (lf 15504023779) (lf 7822194189957278826520) (lf 837768494790950964))) (node (node (node (lf 29139004497941) (lf 8634112154473037873206) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466155389082) (lf 999917875270238240) (lf 104466155389082) (lf 104466155389082)) (lf 135255098540210) (lf 7527082315773431414812)) (node (node (lf 14966595743) (lf 8486484170782192386124) (lf 14966595743) (lf 14966595743)) (node (lf 936861435992506508) (lf 1071984268622544976) (lf 936861435992506508) (lf 936861435992506508)) (lf 3473723) (lf 6862999535715749363752)) (node (node (lf 2751782921) (lf 720650709317632008) (lf 2751782921) (lf 2751782921)) (lf 14564376788) (lf 918820090991050759) (lf 819749696624312364)) (node (node (lf 16040583343) (lf 127557845483532) (lf 16040583343) (lf 16040583343)) (lf 125909249589412) (lf 7527091320773662916632) (lf 918833288083767348))))) (node (node (node (node (node (lf 872488965) (lf 8486457135990288580660) (lf 872488965) (lf 872488965)) (node (lf 3288702993) (lf 972865490374623252) (lf 3288702993) (lf 3288702993)) (lf 13208400242012121219110) (lf 8633895965198249279512)) (node (node (lf 117108525703317) (lf 981886979388538938) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228341791) (lf 1044931881579446308) (lf 4228341791) (lf 4228341791)) (lf 8121147447) (lf 8486313007608072929308)) (node (node (lf 10625473221738958618640) (lf 1053954470105055308) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 5436465223) (lf 3490121) (lf 8043591156435308150824)) (node (node (lf 128104447402149) (lf 891787497707847688) (lf 128104447402149) (lf 128104447402149)) (lf 6376087635) (lf 954857684640038919) (lf 954857684640268332))) (node (node (node (lf 221195) (lf 98964100350004) (lf 221195) (lf 221195)) (node (lf 1499315) (lf 127554086502422) (lf 1499315) (lf 1499315)) (lf 128108541542568) (lf 918817893310365720)) (node (node (lf 1677893641) (lf 102262635233338) (lf 1677893641) (lf 1677893641)) (node (lf 55531042054213) (lf 8191291208715307974694) (lf 55531042054213) (lf 55531042054213)) (lf 3482023) (lf 837755300651417628)) (node (node (lf 1400999) (lf 981901275053113428) (lf 1400999) (lf 1400999)) (lf 5436465225) (lf 3514795) (lf 837761896110571560)) (node (node (lf 11745468587) (lf 6272613635771236352008) (lf 11745468587) (lf 11745468587)) (lf 794709) (lf 1035945568885194763) (lf 981879283209945132))) (node (node (node (lf 1695889) (lf 1026920777310076982) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 127557308121110) (lf 34638307581975) (lf 34638307581975)) (lf 1957999) (lf 1035911484024815640)) (node (node (lf 120409073885339) (lf 981902372551442504) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535120453701) (lf 7674728344649111994430) (lf 44535120453701) (lf 44535120453701)) (lf 3211553) (lf 8043735265026314502172)) (node (node (lf 15369347237) (lf 8486529212276024311894) (lf 15369347237) (lf 15369347237)) (lf 14698602707) (lf 3375473) (lf 8634031081983163662376)) (node (node (lf 1351106279510458404) (lf 972868788104249352) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 122610177982622) (lf 6715371531134182948888) (lf 8043600170231632674868))) (node (node (node (lf 11879456909) (lf 963870382258569270) (lf 11879456909) (lf 11879456909)) (node (lf 1405152774043533336) (lf 1044939577892519968) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 24696717360) (lf 8633832917002489233436)) (node (node (lf 1302559) (lf 8043735291414593568844) (lf 1302559) (lf 1302559)) (node (lf 128657491853515) (lf 1044949476047454278) (lf 128657491853515) (lf 128657491853515)) (lf 3391797) (lf 1035913683048071196)) (node (node (lf 127005338443943) (lf 125352379449440) (lf 127005338443943) (lf 127005338443943)) (lf 122610110882003) (lf 3187075) (lf 7527082324569524437036)) (node (node (lf 4228243495) (lf 8781587002582412951560) (lf 4228243495) (lf 4228243495)) (lf 1925347) (lf 6715425574329711493144) (lf 98962489540660)))) (node (node (node (node (lf 73735) (lf 963869282746941492) (lf 73735) (lf 73735)) (node (lf 11879686313) (lf 972874286467776532) (lf 11879686313) (lf 11879686313)) (lf 131407277777063) (lf 837753100017549336)) (node (node (lf 116558702772373) (lf 918836585008037946) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819292335) (lf 127557845680164) (lf 12819292335) (lf 12819292335)) (lf 7986798679) (lf 7527091322972686172188)) (node (node (lf 88521357631641) (lf 8634112166567665778764) (lf 88521357631641) (lf 88521357631641)) (lf 14027448523) (lf 3391829) (lf 8633886966795087544360)) (node (node (lf 97318121808009) (lf 999873890375352328) (lf 97318121808009) (lf 97318121808009)) (lf 6107521051) (lf 126450682888203) (lf 94566053642284))) (node (node (node (lf 80999653353768227677749252) (lf 8634112153373526245428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557072917) (lf 891817184522125334) (lf 3557072917) (lf 3557072917)) (lf 1925227) (lf 8412670144302153367576)) (node (node (lf 119307280490633) (lf 963882476215304264) (lf 119307280490633) (lf 119307280490633)) (node (lf 15302492357) (lf 127557845696550) (lf 15302492357) (lf 15302492357)) (lf 3195149) (lf 85768350007324)) (node (node (lf 1859755) (lf 116556286394452) (lf 1859755) (lf 1859755)) (lf 5436416017) (lf 3457381) (lf 1026913080728682536)) (node (node (lf 15772000427) (lf 7674566185375712411656) (lf 15772000427) (lf 15772000427)) (lf 696349) (lf 1035953265466703883) (lf 1026915279752134700))) (node (node (node (lf 113261375897744) (lf 7822338321638029361206) (lf 113261375897744) (lf 113261375897744)) (node (lf 135252212596902) (lf 130857453862934) (lf 135252212596902) (lf 135252212596902)) (lf 909391) (lf 8634103130781108699160)) (node (node (lf 119859250970779) (lf 119853210615880) (lf 119859250970779) (lf 119859250970779)) (node (lf 1477224663142154308) (lf 1044943977952362558) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3211559) (lf 8634031075386093895708)) (node (node (lf 125906229469349) (lf 1026940568519573594) (lf 125906229469349) (lf 125906229469349)) (lf 1531270608053633044) (lf 3482023) (lf 963862687287787560)) (node (node (lf 97318390292645) (lf 1044931879700398088) (lf 97318390292645) (lf 97318390292645)) (lf 6510338081) (lf 756688306724732952) (lf 8633895980591412068404))) (node (node (node (lf 14026940553) (lf 8634058111277509328950) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629418) (lf 7674737335355692335136) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1666396739890462770) (lf 7527046286976412385308)) (node (node (lf 6375612447) (lf 8634031101774372962380) (lf 6375612447) (lf 6375612447)) (node (lf 5167996941) (lf 1044957172628963398) (lf 5167996941) (lf 5167996941)) (lf 3178809) (lf 8634112140179386712092)) (node (node (lf 1035927981531660455) (lf 8634112179761805312100) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 135804250415303) (lf 3383707) (lf 8412526040109193527340)) (node (node (lf 12819243183) (lf 1071984263790706696) (lf 12819243183) (lf 12819243183)) (lf 195719848542244) (lf 8043591147639215128600) (lf 98964100153396)))) (node (node (node (node (lf 1122313) (lf 981883681256456244) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1044949472692011028) (lf 1466419) (lf 1466419)) (lf 9076870068535266394310) (lf 963853888912949272)) (node (node (lf 84023517438318590189256710) (lf 8412670162993851039802) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564833) (lf 972874287675736102) (lf 1564833) (lf 1564833)) (lf 16577650871) (lf 8412535038512355262492)) (node (node (lf 10805813401) (lf 963886874932985940) (lf 10805813401) (lf 10805813401)) (lf 13893198023) (lf 3391835) (lf 7822239234749645635624)) (node (node (lf 792726454291169416) (lf 6051225685288554807304) (lf 792726454291169416) (lf 792726454291169416)) (lf 122060489244874) (lf 981901273039798279) (lf 8043735273822407524396))) (node (node (node (lf 112711552966797) (lf 7822257256844736544822) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148162708) (lf 891820483057057814) (lf 12148162708) (lf 12148162708)) (lf 1630361895557480490) (lf 8043744270026546003992)) (node (node (lf 118757524668552) (lf 112158239719496) (lf 118757524668552) (lf 118757524668552)) (node (lf 56630687899719) (lf 1071984266072408106) (lf 56630687899719) (lf 56630687899719)) (lf 3260687) (lf 85769960620060)) (node (node (lf 55528357437477) (lf 1035944470581657684) (lf 55528357437477) (lf 55528357437477)) (lf 14027423888) (lf 3457383) (lf 918826689403387944)) (node (node (lf 129205167055019) (lf 6125057697579801018376) (lf 129205167055019) (lf 129205167055019)) (lf 6510338139) (lf 6346382606463792283672) (lf 1026915281094344748))) (node (node (node (lf 3288473613) (lf 918834387595395126) (lf 3288473613) (lf 3288473613)) (node (lf 8120623157) (lf 127557845598234) (lf 8120623157) (lf 8120623157)) (lf 131407344877774) (lf 6346436651858344083484)) (node (node (lf 88521223397525) (lf 125351037239368) (lf 88521223397525) (lf 88521223397525)) (node (lf 1663051) (lf 8781587032269226901566) (lf 1663051) (lf 1663051)) (lf 3195179) (lf 8412679153700431380508)) (node (node (lf 56628540153895) (lf 8486529214475047567450) (lf 56628540153895) (lf 56628540153895)) (lf 118761551708356) (lf 3473779) (lf 981877085797302312)) (node (node (lf 96768634470540) (lf 972881982243979272) (lf 96768634470540) (lf 96768634470540)) (lf 6913040483) (lf 756688308335345688) (lf 7822257255745224917044))) (node (node (node (lf 1543675923) (lf 1053942375477149750) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 972891879459389472) (lf 105015911211163) (lf 105015911211163)) (lf 1859795) (lf 774704905868115996)) (node (node (lf 6375858207) (lf 8486466156383682871372) (lf 6375858207) (lf 6375858207)) (node (lf 112713566560397) (lf 999917878491463760) (lf 112713566560397) (lf 112713566560397)) (lf 3359035) (lf 774711501327269928)) (node (node (lf 22542605918217) (lf 7674476113383164837896) (lf 22542605918217) (lf 22542605918217)) (lf 1108007568621101254) (lf 3506559) (lf 7822239236948668891180)) (node (node (lf 16040452267) (lf 8781532961585907662860) (lf 16040452267) (lf 16040452267)) (lf 128108474179749) (lf 810731503863889944) (lf 8412634130898297126964)))) (node (node (node (node (lf 10201727113) (lf 981883682867068980) (lf 10201727113) (lf 10201727113)) (node (lf 12282405043) (lf 891800691847462934) (lf 12282405043) (lf 12282405043)) (lf 9076870068535266164902) (lf 1035911484024619032)) (node (node (lf 18143619768329) (lf 981886979791339578) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 7305793449980110340134) (lf 5033746499) (lf 5033746499)) (lf 210014640652382) (lf 7527109337371195686940)) (node (node (lf 1368229) (lf 981901273442500692) (lf 1368229) (lf 1368229)) (lf 16040714439) (lf 3277151) (lf 8412535045109425029160)) (node (node (lf 1044931881915941000) (lf 1044919785072312328) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 794715) (lf 1035944469373550603) (lf 8043744281021662281772))) (node (node (node (lf 253969) (lf 954863182198407222) (lf 253969) (lf 253969)) (node (lf 3691405335) (lf 127556636950550) (lf 3691405335) (lf 3691405335)) (lf 130857656139946) (lf 8486484142194890063896)) (node (node (lf 85231410240267290920763402) (lf 1026937269984591944) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14362984647) (lf 127557845778480) (lf 14362984647) (lf 14362984647)) (lf 3293463) (lf 8412634117704157593628)) (node (node (lf 11611218085) (lf 981902374564741206) (lf 11611218085) (lf 11611218085)) (lf 6107619411) (lf 3457387) (lf 8043735271623384268840)) (node (node (lf 26941055131685) (lf 7010510420318724866056) (lf 26941055131685) (lf 26941055131685)) (lf 105784551419033653416149022) (lf 702645111196188696) (lf 819754093060210740))) (node (node (node (lf 5436088337) (lf 8486457137089800208438) (lf 5436088337) (lf 5436088337)) (node (lf 3557105689) (lf 7674593220167616217120) (lf 3557105689) (lf 3557105689)) (lf 131407076245678) (lf 7822176177757792567324)) (node (node (lf 87971467575444) (lf 1035953265466703944) (lf 87971467575444) (lf 87971467575444)) (node (lf 129207314784459) (lf 972891881875308612) (lf 129207314784459) (lf 129207314784459)) (lf 3178801) (lf 8486484144393913319452)) (node (node (lf 11745435815) (lf 1035947769116541018) (lf 11745435815) (lf 11745435815)) (lf 1761367) (lf 3424633) (lf 92367030583336)) (node (node (lf 3288719399) (lf 1044943974328483848) (lf 3288719399) (lf 3288719399)) (lf 15772459235) (lf 8043555118842196099096) (lf 918833285130944564))) (node (node (node (lf 46731190542357) (lf 1035927977907241014) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816283967642) (lf 127557845647392) (lf 102816283967642) (lf 102816283967642)) (lf 2023543) (lf 7822230220953321111580)) (node (node (lf 12819095707) (lf 8634058123372137234508) (lf 12819095707) (lf 12819095707)) (node (lf 114362968260748) (lf 127558248759390) (lf 114362968260748) (lf 114362968260748)) (lf 3522875) (lf 810740296735686696)) (node (node (lf 3288670245) (lf 738665108095549448) (lf 3288670245) (lf 3288670245)) (lf 119311374647448) (lf 918820090991050763) (lf 8486322023603420708908)) (node (node (lf 8781505959783715651750) (lf 1071984264059142156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127558718357668) (lf 8043600154838469885976) (lf 7896161325630509187124))))))
set_option maxRecDepth 524288 in
private def p21695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75a0d2c1dd0412135c0d2457788660a040d082788a33146c2bb85190a7e112c2188be388d2127a5f0c06700792f7e144822504f12c2658484a297bb00dc07241ef83de0a4a5edc32116312f6619683369457090c5154bd787ae0fba5e8c40716f314cc29449f987ae2de22d9c085046d16c61a383988b5f112c25045ad85022e1a2d5c34506ad169e1f6859f8a1214f22cac03703b5163e099823485eb0bd4198457b894e119a1acc2f70559009e01385b285e70d141ac4027804e00a62ae8bb8804f2f442d7853b004e00a42d8402797a216bc28b852b0af6120401285ad074e167c013835b05420ea41f6849b0b2a0f542b184a70b1e10941968463088e10f417b82f313f1009e013802b06720d141a185ab0b4e2f561de839097a70d141ad4bd18b5a15ec5e883a70b3d2f2e24083df05be0e5c5e5843c97a30e7c1d485ab0b2a0d145e7c2ab06b52f3624b83789797111c5e4c3b5093d2f1e1a183589787031c2c2c2df073915ee2bd859f074e16b22bdc57b178616125e2c2ab07f92f0e1d585ac9783112c21a4bbf87be10f25dec55f09352eee16f83969773120424d458b818e0e622bdc08b010e162c131857a976f0d141cb4bb5836210fa5d9c3df07f52ec610d8274805300ac0148bac975f157c29e4bad87b210da5c2c1f504ee2e125d5c02b061a12ca5d4cb3b009d2e9e29b846e8aa703f40398552974b0f8c21e4ba387822e861a38396812b090c04a456b80da15aa5cfc0f901ae032a5cec153172b088c11b4b71848e2e5425e81588adf0c5422f456b832a00822b4c4d102b1159e10f823484db0f7c1fc40f384da03cc05f4561851a013a2acc45f08ba0ae61f18442853b0a7415c455780da007a2aac24516e212f40ae44d386260f2a0f2c4d303c9154610d826e8a9f0dac15f454583fa117a29ac3e7088513d618f82c089a7134c27a8266895f09140f284bd16e10946031802080af015c00681c5095d0926124847504a112be01284ae86e30dc41b9402f804a00ba290c0eb0a41006600780188037003c00d40bf804e02fa0acc01302b1030601380c08573005415c42bb802a0aea0adc01302b50576009815c812f004404b40998022026204ac01101290b6601582d88a5b15842aa45278ac214d228ac5610a2914262b0852c89b315ac26c44f38ab213ca259c567096514062b3850889ff140427f44ed8a0213b226ec50109b9149629385248a37149c28d45118a4e1442283c5270a0d14fe2a7853e8a6f153c29b45058a9e1412297c54f0a5d14762b7851c8a7315bc29c45338ade14ca28fc5450a3d13d62a284f4899715a4265446f8aae11ba28ec55108dd0ece28e83b280a70164007805283cb004c0f24b7180f200445b84b9b80e62c725ccc06f16352e5e031801e80a7014c00c44db8a9e136a270c05d0411135e27084d6971f03cc5ca8b8f020d2e560798013048e2e525c8c3c907960d1c1ce479f87721e7a25cc077097112de035801e808312dc0204b7780ea0c440274b6180ea154e189804e83cb07940ac450b8ad2142a256c24709591486007809f012d135604f8b90896712cc02044c38ad6154c23744bf8242076a255c4ab09c512b600784ad0a4213540ac44ad801e12b425f8b76821701045b0810a896312ec261405396fe041a017c00f00a600bc00d84ab09612e5603c8094834b00a40d24b938ae213e62b584f89723003c02c80eb020e02545c7c4bb09912e3603680209717019c0e98038895312a428845178ad6145a2afc5610abd143e2b5850e971305a41254b8789160ee42514b8581fe0a4a5c1c21d050609c25b9c06516e515b62b7856d169d2e0618a804e89a315642684b7f899212ae2ac84aa89ef15bc27b4b7d80960a4a5bdcb070a512de61f78b6b88de2dac29444b5896a0102281c4d50a42140a5bbc01900060252257c02f041212bc270c56909c12dd6187804e8977156425d4b7381ba00e225cc011045e0274133809509de159c25c4b7181e20252266c567099913062b484c096df13342b384c496db041c0208b6196c2131225ec4bd0a8a134a5b5c56f0aa12da602e84de96cf15c429dc56b0a752d9602f810696c707d40dd44df8412010426f8b618ace12ca5afc0430a9b011414944a7894e15325aec48109422d6e584849a96b30c9417d4b57829e08d25aac4970257089c1264129825204ac23e44a9895215925a9c03306052d46241849a969f120425144e78ad6139a1b0c48f056e0d825a6c21f046d2d2e24684a2969302145a3c221046d2d1604380de96870d0c1bd8b41810e0d6259fc089046d2ba622682b715d12bb615b8aec8aab155423745138ade144a59ec22904f513a62b084e89677046401980e096730aac17d4b3785be0bea19bc49f08c615b42b7854686630cc40238336966b048c599c12104fd2cc618b82e8965f011c025811c965b01ac055801e9657088411a4b298246049423e437189260dc4593c31705812c9618b82be96470c641744b2180d602c400f4b1f815a0e0a58ec3130669063e036818f00412c6e0c98020963307c422f437786ee11cc1b84b1786260cd402183c8962b0dcc1b88493078f0c4416043c5878e012c1e24b1380de0082588c2f3061e0b8a587c47b029208d2586c55d0a5715ac2954b0b88f611cc07f824c9613156c583c56f0ad92c16194832d1211) (q (ReplayFast.packedGroup 6 0x24026b0c46d0461357e04383809abb35741cf8d3312d53576699895e9ab712546274d5992b60e7c4b3406780ce00e26abc3bd076e25126aac6e312aa0e9437546e3873e0eac3714d538fea0e8c40b4d4788ee11cc6a34d5190320e7c41046818d021a0c1d288168d030e7c1d586809a9f098c3014d4d84ae21cc1cf886c8e3f095c130871e9a972c3424d4d49844a30ca6a3c16d084135161de894089d311e413c43f189d214241188d3907e1350e12a88569a830d146384d3f84ae214a69ec49308f934ee0b183e5026134e6150807b06b534de41383ab0d151b0e69a86c307521baa69ac3b10756242235fcd3507520eac35f4d3592060ec4372467d8cfa1fd41d886828cfb0ea41d5867c9a67114460e8b6717f134c642c839f10b51e5e3cb839f0f311b1e363839f074a1b22363c91f07561b1a697cc1d16ce34723c0c13b0f0134b619d893e9a3f0ebc68f4d2b847e0d8a694c25d0be5349e08b80e49a4b095c4284c9587c23252691c3a1074e254a690c07b0461347e1d083a70db534762288489093d346e12b877c9a33095c4354d1784ae1dea678c28902d233c268ac70b04b61f2a689c3a1074e205a688c3a1075a0e9c47d4d0f8772127a686c3a70d29342e2b18537080932661ed8451193134261f083fa9a0f095c42d4c2785b6031c636839908ee11ec599827b07fa0bdc0708cc7184d341624a824e9a072f7c1448cfc998f00cc0708cc701c53406140827899ff11444184cfd824e318267dc25710b933e612b884e99ef095c3c04c6b98d6031c07080e319eb045c0484cf3844a0a2413d4cf1892a318235cccf119e61ae41d486c899e70eac1d888e899e30eb41d383af0d7933be0a681d499db2c345dc4ceb817a16c2674c31705c9339e187833499cb011c1744ce389261082670c20f0331337e4198cb9105d32166428c1c99bb09843904cdb85d20c3c1814cd98896335e1de8bd092770ee449d4cd58a7a14246164cd380960ba2668c64304aa21c2667c20f03b5333665a8826999714e42a34cc9821e013a663c1150121331606180e09987095c4374cc182ea101a65fc12f02420fea65ec495049532ee15083f8997311345ae4cb780e60cd265ac39f103d32ce29d8cb18a92118a657c32d08c532b6107814d03b532ae244844d093d317e1ec8c5e99530cb43f64ca7889a24d248ac3b70772245255ccabd1582127455c4ca584b61f22651c8c5126e2bb448e4ca1877a250a64fc45117a132763e7825b1065175613182610ba9326e10881da99330adc2024c9788962f4221bc53d086d325609083fc9927112c5ae4c918a7e15d42504c8f889a2fe2646c2610eb9322e12b8872991324e449a8c751235321e5e08c85975e2d422cfc59f07dd320e12d85e69903095c13182610b8d31fe082829a98fb0cb42334c7b804202ca63cc25710c12bb62288aec98ef2e4c2504c75889a31ce1dc8bd0988f20cc387825b0f9d300e2448c4697ff004c5ff4a6986f629a25b8c1e716e12b761928adc97ab300c57540bf80f202fa04ac0f5012900be19f8bd4800f001c017439582020e52635cc6b007931c6157835698df031c1cd4c6d818e0e6423d827e98d7011c1724c69864207dc027454f863a153a633c47504f1319609d81ca98c7031c6294c61844a092a62fc13907dd317609b8bd692f711ec127443b8876263404e897a98b7125c24a82c295bb0b2c56e4a6b93d629ac5754c59982e119262bc4bd013131560f381588077018c01d4c53868a0e62628c1010195313e1f2847c97a312045ad849e88b3103427a439586320e541e4445788ae013422c44cf83620752265c3d717ae11345e8413d82b204f426584ce95bb2b741668ae6989b03d420f49af87060e044d6c34306b526ae4d589af058e26b2625c2c7131531265f48462988f113420245078a0e0b3a601c2c915c529ae1658af894d3125c60149c994d20b2c535417382e62722283c5070ac93116216842b07ba0ff2256c3d707d9107e0f384ac8837107c238841a98870d0c5e74c418902127a61fc2df0879281e01b8302853f0a7c16c4a0182760fca4e7c33b06c1047608e8a06887702a405380a3140105ce0b989ce8873031c06f4417887210ec20b4c3d88ee11ec0984c3b86ae024261cc45307c6105a171c2f705c52db60768b6c986f019406c803880ef03d403b809d012930d606d80ca8d0b0b6c5d1462f817a0b5c1cd45c18d0a18bc2e080810d9518be03e80830c5d1a162f9868500fe2012619c3431863125c23e4c2f854e30b61ec83ec9857125c614c347072e2c9c1bc4c2781f62f9a612c03d01c1308e16f830098430b7417f45a788960f642d38430983f112c5f683d90a5214e42184c1d88920f6c2184c1b806e075a60cc20108c9305e284854a982b0ca42314c13876a0e6a608cb070941303e157835a8a2314442b2849a981b14bc2754c0b87b20fba604c4a708c5301e29f84fc980b2ef427d4c0386860dcc1ba8c01863a0b02186c12d025e11f215dc30d053e100c15d4bff83ce03dc25a4bfd80ce074401e4bfb81fe09dc0654bf9891212825fbc0fd009d2fd618f82c497e72fcc4e7817d15312fce0bc818313912fc62b6855a97df0d1c2c54bed87b20fc25f5c46517d3129c2b14be783ea013a05fc0f1017e12c404b4be5892a11f226bc047008a117201ac211006a) (ReplayFast.packedGroup 6 0xc6443242e785ce2c6c1558ccc9af30cac19687de9aef09742f74d758f9209742f84d5f87b611242194b3986ae357c1ad4b1b96360d1463180c706ae0e741bc831916720f2a6b7cd27104d35761108d33811608da66dc3b9076e203258dc2e716360d0c1ad808b19b6333666687f31a4d34be19584629a4f1fd441287e708962ee4624c3291891336e58d834306b6022c1738cdb07c235246938833103e1f443f783b7089612345ec4d2796360f841fc82e704520d0c1ad808b178a11f4599849301ae10ac0c8829b050234966498cde99b70b9c58d834306b6022c5a185f1104e0f846a4825d0f912c6e66d82e701162c6c3f98cfc9a330414100829a99b70d7466d838081f703ec06f4cdb963631b608b80e519b600f258dcb1b18da34641c083569a3311dc23d8bc51666036c5fe4b1b810e045c1ad80e508ee00cc5e283f9163602ca67ec817101e209466c88268fe70ea41cf87f299b7018c0594cd187c204c2312c3a9073e1892428c3a9073e2142636c9af06b92ff666d830090cf1214243886685cf0b9c1a280c7073a318c18c886506f20f2c1ab8b3986da2c5a4d6c25704c623fe1d485fc91e7095c131860690cb0aac172453d84aa21e2176c2570a790b9e17382ed10ca23cc47f8d63073e31b2479c2ed076a26b44798c9712a923ce17382ed10ca23ca58bc22907c211f2479cbfd1ac5219658b8b3885db219417688f3073e3342676c3b90916112c24f4cd78c862d0c49f4cd187520aac48048f390ca0aac47982ec98db31b4643c44b06560e3a636c8b11813112c196838e90cb302443282ed1ac60b9c59c832512c2112c6368c6b10e2123419b4c6d877224fc6358b4319a130261cf82ec9713112c231486585da2194479c39f11fe112c5e883b904c60ea44798b430c491906131864095e7113419b4a59810e349a528c49502d20f74211841890cb0b9c1768b39064a0e7c528844b08c6151c5838c4104ae098c1dc8c6b0bfe2d0c4324a5198d6330a4fbc44b18810e2624a8b8885db26b41c4844b05da0aac47d88cf065225541c7c46305df152c2af8bb885db255417387a708960e3c47d8d19089633cc5ef81a1024e1464239849506b6115c4a880db190e0bbc17689f68a330a24630438f96720c04192802d07c22f1409984630a9213640e581a117be14621c4c38917fa0aac6b14389935a2ff41738d6316720c040348a51064a112c1c480db18860e3c245894494a30c5419a438f9886355c19b438987122bcc1c58a5087130e241c78a5897fb3024155825704c60e8c429862717be0a24043811701ca2ff414d4c099812095c13183a3070e35bc3134c0984ae098c1308c6b0e3a1804043835b08ee050c5e249ad92a625b44d682ab0746241a4d6c25704c621dc6b786488ccf1134231454182da146e20e8419072b0c7c15f42e785ce0c641ca83c906f3040c59e42e784560b9a017c2e719da199c173802f05ae0e7c49383790723095c42c437988962f7c0d08bc10a7e2f9c2ba8915188100be16b891f125e341c679828917be02f40d081271782150428d802f122e125c63042e78cce0de41738c6307520e7c1c88d251ac50e4622582ab07c20ff40998391168626b403d8c6d0432095c11888d5181213aa636c871183b098c2ff439188960e442468257127e0ee419b832d11a90e464388c7310c90b9e63182e6870f21ac1d1885286f3318c17383910a320d0c3338c6316620b5c1d18c1d1ac6214c2408219070e0de42498904983b2d0c1a182d705560f841fe8c1d0432123412b838712d6124c5944c1d90f214f613186008723318c17383910a3334644aa43918cce318c22582e705ae0e8c63682810a7a23d419f83bd167a146405e83908a7b199c631844b05ce0b5c66b83e1178a095c4a28d57067e14641c880bd16690e1e60e83db1a5e14f41c3852c99af21e466b886698db0e8c6368d3f1ac531b61558c6d07ba0fe42118cfd04ae094c3af4cfd96ba21e2636cd331aba095c43a42e785ce0aac635cc9517bd199e3338d7697cf0a245ef849719f9199e3338d751ae631ac0638c6d05b60e6423d827b198e0a345f34d759aea359c4b64d778cce1b3e6bb83a707561b3a6bac6671aea35e41d389389af30e9c12b8d6b10c135d66ba86671aef24b41d786e89aeb199c6ba8ced984e31aa492c92519da24d26bac6671adb35b46b9c3a7073e24926b6cd2312591b861d489128ccf1b8463186670de725b41d586f28ccf1b8463186671ace0eac12b8d6b0d31359e3d989650276095c43b828917be049c630849512d232365eb852f0e43158c5a846678dc2318c33386ef9ace1b061d583a90d81199e39083ab0556199c3778b51089a1ad42b18c09865a3022333c3dd07f2108c13086668e430f845e2814319191b8637087210dc225b2676c3b719551c861cf89608dc335b439086e105420e7c3d58ced12b11b866b6825704c60e7c370886f0c8235be5ef8289010e049c1ad847318c11c866b688ff0556095c13082630e420d6c6b782e89ae30a241244d6f8556011c1878c9506062f7c01c80870c0d1c86155847707fa32545ef81430e4133b66768a009adb095c43b8d6b97be0a24093824891ff0ea41cf88fe8dc30eac1cf86e09ad302f40174d67920e0ec4374493b876e24ea6b2c0210171358e6b183a3073e24226b1c9550752))) (q (ReplayFast.packedGroup 6 0x2aa23c4c3b50b150dce1b98375063a0f223aac09101bd0b9e02383ca801b0034173857b818e27ea291c2d716b11296102857b17710b9e291822116ae12943c482e712a6234c3d587550902126c2b184a7162d0b9e25282e7073e0e844964789894a0b9c2bbc939074e25b2252c4a50aee148c1108b570f121d4458987a6967b081423247898a4630243c44b17840a31f23c4c22116ae1e243958b139772112c1028bea871f112c1c74577894a0b9c49383a712a91296291822116ae0b9c252839f07421d0413285b30c591296291822116ae15dc3da875f07c22bb42258205085611942528d5709262c3c23e45778a4608845ab83b70aee0cb422584a508c515de110878f0e66112c102857695db0f840a483fa95730b5c15082fa93f708845998b2a91cf0ee4655457788ca12962a485470a762c1c24f84a508d215da006c9fb05ce003447387f1874e0ea43f849fb801a35bc473c00d05ce239c492c925074e27ea556c44b091a127a4fdc3a911e1249649783ad1211239e291800d11ce031c67982e7074e0ea467c48e791ce148c0638cf3001a0eb469f48e78a46031c67982e71a0d219618c82e490bf01ec06f48598cce2fa45a8443b9a2210ea291c00d0a460b9c3f9856d90060e8440b45239ad600341738d110a45156601680e48a47148c1cf885904ae249a291cd07125d10ee21d83a9073e239a21dc8e90746247a209c3dd17c90e4645683a911790d661f0814307f900362098b3b001a0d645f7868507862cf4145804e86b30d642098cf305ce10ec1c88b3d05020d241d383a11926254a1c8c42307222ae221dc3e1166a0fea1c8c42307222ab21acc41307c20034173843b068e0e7459a8b3d07fa0a5c1ac80e088770b9c21d80a489531234250443b88260f8459a83fd07f610ac0068493162e0ce459e829701be01ec150843b177212a41a7443b88262cf414082e713f633cc2ac441387c2104c1fd8143018e104c00683e1197e2f7c1fd82e710ca047c140828b052a148c22b843b188e15b4388877319fe0814561456d962627ea21dc00d018e0f842098cbf07f6219408f828b0a460b9c5768413197e2f7c21d85588a47124c20e84191662148a2acc2e70ad9148e15e85588827031c00682e70826148c2118be7124a2ab458987ef104e207c4198cff10be1f42589cbb90ac6129c1d088170fca206c1968666924b2494576c349157324dc4978927127223142448451076e2f62492c3910902126c2ae853b07420e9c1148279034225446af89528723120424d855b160e341c492844b17a20edc1c845238826031c173842b0a46344c556c8011012202c401844b076e2f42291c0c705ce148c052c349014929f6130872c943308140e34523801a148c24982e71432318421d4a198ada124c630486582421042209c0c705ce0a0414488650846104c66f8c930fde1f44413881f19fe217e196848d076e0cda209c2890502031c20980c7014a095c65c885e90cb0a0406382e710ca344c4fdc8091926202a432c289018e21941a4843b874e10ea432c28905ce15b443182530e9115b6130850d84ae1c5a209c34904ae0e9c209443b84c2102e12b871c86930e9c1d0895486470e7c3a040a598d624ba006c00d018e0b9c1918379076a0f2c16d831d06420c4c59e839d05420a0419c847308ee11ec13f8127084233cc052807b069210ec692434986fa0d24205834f0a1a2c1c5c38b4b10d110ee12b841308760d3c2b6850c8877324c6444413992621da205c8dd12da2514576896a86930df4651893886270c4c16d82fa8647309c63740a585ce003406380df01c602941ac839d08f604f614b827a816f2fc45dc40a5801a031c06f8297192a09f2017c31907950036173837d001a00bc67a82290122342405c814316263394010402f801a0b9c05b837d005e32fc5ef80a4801b0f1417380b706fa102c67e8cdb08260d2467a83f7151a0fa4191823d19e60a2406d852315b227ec556800d03ce05d409e44139ad6029667e8cdb078a2c6c05282970a4610ea052ca1901ca29f417c80a515ee0cb42f4440b85ce02dc1be8d6b005e0d2467a832387ee0fd41148b1701221264209842302620c8c14d856b01710c8e0488277198e3592017c02f197e102c14b8c670645102e05b802f078a0b9c1be8b1b064611d423883fb01ca0be45cb812104f20a0443283d195f229fc1e88afe86470b9c55c402f816e0fdc6b582e706fa2c6c19181050532046414b801f0a46065c2158ab908ea11fc205827b01b200ba55cc349162d148e0938411845209e2191c2e707ee0fd41e280df06920394061803306b20be42918b1708ea102c2088413064606ce09881b3009d148e24c8b16805f0b9c1be8d6b16360f1455c802f05fe0c9461d85230abe126c1d38c6b873e249a61dc3d3074e245255cc2ed15721ed4102875e9637045c05a457b8af6158a20dc2bf08352c4e59980db05fe050c589443b878a33f466d8a19155a292c04e82450bcd00be1e283a7005d02de5fe8c95045209e414b828105ce02dc0488b9716360df421d8c3b0c860e8431a4c3b992635ca58dc0b705ce0df45fe8b97069232541148c3b04f20a0414b88658876192c6498648816f0b9c1be834917fa31ac11483e1162e32541fc849904fe108c06d8251016d0b9e6ae8b1b05ce0d1463180c7073a) (q (ReplayFast.packedGroup 6 0x31ac3b94c9581160d6c23d823692bb122c4ae402f805e0e72648c0cf01bd2196432839c836706cc69689269917013c1e1c3c3191303141cc4c79892a089c23e4c6b8fba068c4194c6386ce0db45944b0989022ee41408b088177036406d80ba989f0d141ce80db05e524fe1dc893e923f245448f4361878a0f2c087c0c5021e037a19fc33f077a0d8261dc71b076e1c72617c03705fd309e23d824a923f245c1de891e97cb2f9431e83bd0c71304e062839c86f312041bc4bed822a3322003c9eb000e27f25f5c03101c11586145856097cf030c13e4bad806208440eb4b6788960cda51cc5b30c2928de2498418930b28e44c282cb146d2d3e1298b3384aa175a556c2530ead2576244894c92b304ec09c86f890df0f6421848678896167e5f58bb8867b0aa419e455980f61562272c13b09c912462958cb086f3122c2468868867b0a9c45b41b3867a0cfc48e400d88de00340d989670922003423781b312ce0de441082571ad621ca2c7c257104112461108225191620821bcc46f036600344b38d6b0b6621cc12e8644836711bc00681b3073e0e9c4ac8931001a11bc0d98973068a031c631839d06321244045882b0b3e21ba1a4c0c719e506ce1bc81b3044a08841a4846f001a25741d381b3044a08841a4846f001a163a1bcc1b3044a088423d834908de00341bc8d4d1aa106ce237800d036621bc1cf886710da2f9c23781b310de00341a4893b192d219e1a4846f001a06cc437886704ae35424aecb430f61219e69981b3869211bc00683a7124206cc406c9190772325a3d8c7b11a9e1f2a3d8c2571a51163e67d880486930034237858f105a1ec423d82251ab211bc006887b06920de45a182550ca11ec6237800d069221bc6ac458f8442163a3cfc85b0c830e84435459f844a11ec063858b073a0c64248808711e514b61cf881c8a33084c027451584ba17a2237c22908dd12461ad80e305ee0b92237c52d0a2a11bc4b6800d1acd11be2488be70c8212445a1846f0a2a0bb4296449188de0f6428a864110de14b42488bdf0342049c28c847f092a167c3d087a70f620ef42288b67093d167e237852d0a2a12445ef81a102760f64225859e8923346c09d88670a3911be28a86410a5a11bc5a1864b17ce14f2237c52d0a2a1ed409d864110de25544a2833f0f3e21e4248846e8f3f1454320886f12aa14b43da813b17be049c28c8d57092a25ac5eb8b7b1a3911be1ec821908de14bc60546498926313a320c52d0a2a00341a48d670c820d242968515090219241d0880d0f4d1926240880d0f3119061a480c704fe068413d8281169d14b628a852d0c8234cc41246418a5a21bc28a86490c8225745a1879e92bb205c66c880e90df06cc61d46499a6614b632085150a5a20946b585b310ee0974324452d8a2a14b440186411926344c1408801818e09ea3cfc5f104ba35ac3e4452d8a5a190628a88270b1f34cc1a44515873e14522bdc1370a3914562bd879f0a2a2d0c0d9858f0c8214545f3857b0a2a06cc3cf8b430b1e1204406877b04ba177a2bdc51517ce15ec28a81b30f3e2d0c2f7858f04ba1f1a3cfc57b0b1e14543cf81b31002095c5f3886e900314545f3858f090215ec28a879f03662eb23d5c1e100c2137a3cfc1b3100206cc40e8bb90aba14ac61787e48a2b163c2bd851518762ccc5568bdf024e146424a879f0f56257409d8c8c975b203468b4b3399b6325c40e45158b1e15ec5998515155a2f7c0938519092a35cc3cfc481101a1e7c64f87a8955b330c68b8481101b04ec28e451599b6207428a8bdf024e146424a8c9f1035145640e83d91002203419d84810f8e2ab42b88573098614546954b338b1e15ec063827b04fe2ccc0638cf3175a33dc0d08281018e2d3a5d6c0c719e6120409d83a70a3a31e2599c0c719e606841d387c30ffe20241dc8b32969f2ee42ae855b0a762c1c5d68b4f05ae304a2c7c39f0b1d2cce1ec8bec8b1f0d242bd858f0366207c5998be710e12cce1af825519ad06ce0638b3304fe049c0d9458f869215ec61d87ad12c224fc1ec881f02760ee42c7887117be06840938519092a257c2288b671a39163e24583d904322ab42b88573184e130a2bdcd33074e0d242d98d6b0af618cc12e88608af70d24296c4810b1e14721a4c00d0692147e4b383a712650d26114852d0af6209c28f83490f6a04ec4b680c719e609fc5998879024e086424681b309ca25120d9c0c704fe04bc13d828d17de0d1c1e0839d03662cec1724c67822e3022630c44b0865304624b824e8af7147c2bd83488a5b0e9c28fc92f1822202c29688630a3e33ca296c93918d60f64063852d04f609f423d81a10b160ed45f6452d818e0a04146828b075223c459d804f05b61a141ce891d067214b42b98b86982324bc2bd8c6a97db112c5568b6796ce10ca586ccd5162d147e0638c6a8a3b126c5868c0a877f30442a340418082147c1df44e587b20cec28e852909ca2fb41a68230988f0ef447a4c3b868a0de2613c33907e114b610c84910a59302605e80de97e32dec6054be397c610ca2cfc59f162d2fa61d387968f3f0edc3cf4be5876e0ee431b4bd999222c5a5acc04300960cd417482fa962f0f642194379818e162c1ce8379005d2c4e09d8a01039613742984921874e0e7c49049fb874e0e7c45d4953874e0e7c400415782ae) (ReplayFast.packedGroup 6 0xe9c3504d9b87560ebc44a4d4b9a9630b2368c6d1074e1baa365c3ab074e1b2a351cd9b113e0eac3514d9b874a0e7c3524d9986060bfc15082d70b4d365e08b808717b92d8601b80c516c212fc60d4d95835a10425b0c20b04220b6c1cb8b6105fd364e0638229027a03826c8c3a907621a926c7c3e1028e2f126c6c421164a10f26c5c2510165362618d85449b0f05a42124d858f86096c3814d8384c232926c0c2610e2d35fe13085d096d72dac1f64d7d84ae20126bdc5f7027619426b7c6d101021a2a6b3c653010220c26b2c21b034609d25f8cbf10b5d35761f1843e9aa70a9c30d4cb3840232ca637c36b16490e4e1c982e898a30d1454cc39d18a20e5a255c1ad04fd09ee155835683030b7c637417b86420c645d24177820209ea0b9c17702e626f20bbc18102f605dc54341819506060454c4015801e004400a8986803300640c084aa9a370edc6204cfd850608741374cc7889a122419b4c7f83ee346a613c473184d0b1618882c497ff2ffc0ba817f15312ffe543817915052e9e0b4819896b704d409b882c8033002400c445d83fa11724c6c0a1015226320dac079012d03a622a81b5087d006e074801a895712ac1044019830200623d5c28118fd1c8610e8270834b06fc0d2401d80de0072187c30f06011ba61ee8d5c889f2e5c0cb43bb889e0eec24f46d583f605ba2c1c20108cd087e10f8cc68b03112c2488c0a8ae70ca4152816788c6305c1f6411b82ce046c34181410cc5137e15384199a960fca167c4cb0482354a0c3c1690491046e08d8166830b2e9c202411b8cc61bac12b82630d2a16fc0c382cf16ba0a0420c815502ca06140b4812702260a6c373811b009e137c5aa86d489bf12045a88bd10ac60ef429b86db080e0f541ed86e905c2110a20cc6eb04ae092434a42cf888e113422586e70dd205a424a83e30831061e0c382cf0dce125426f844708961ba41f185808abf089c60844df89022d6c17884a0859f137c167857289bf061c64782f185020922167c55f16a1059e33182cf0dca1eac0b38201041e084c26f86950ace1a0c33a82f10a921194223844d08961b9c3748169092a160621f8ba519fa04b46088b2485e304ec29584d91402302c0e682a10dd200b417886bd06060cd416e830089bf2ffc3754167859e1b9433186eb0f56059c26f81970b021a5412e82570b7e1a0c11a823b165611ec04480ab0e420a6a2c0c24905020a243528d670dd6120424d8c9316ba1574374844709f210fc0d0855089bf1bac24085830cc616040aa8d6502d21b9c1eb844d0996101c29b85270aea152c6558c8f0cce119407b81e109be04ec6b3c5670d053596375869517ff095c3418bf9844608d2390c293020603fc1cc86c682cf1bac2408bf902aa059c37383d7089a101c29b872097f3065c5fc8695051e09225fcc6eb04ae1a0c11d8b2b165a1a9414d828303ea07f421f8bf88f571bac23c82350d06095c34a87ab08f211c4125828119721b9c1f18bf999261ba23d5c663059e1bac23c82350d06095c34a83d50dca12042c1858102aa05a437384cb089a04ec20385370a4e15d42a58cab191e199c232846b861203dc3d5411382260d96148829a859f198c37584811aca0b3c1b283fb07aa11e41ee8b570dce1a0c12b8695049e09340aa8281080e2fe41fac5370ae90d9633186eb08461b9c1b283df07ea1ba423588590d93148c642446b8d5e1b2437543658cc6108c37386af1aca0ff41b2846b0d931af4283c32910b111ae2408bc50d9232e424d85630a6e0e8460184070db60adc12086d518621a521b2c2a10cc6108c37386af09020f6c374849b0ac6156c2538b070a0e14dc35e836508d6359a283c3290ccd11ae5e286c907421b6c1a38bca86cb198c21186e70d5e12042048365083f141c24d43658cc6108c37386af0b060c9c1978cb917a2079c120856917fd0b3e3318d650dd6120423a847116ae0fec1fe868308460a8412b82630d5e1b9c34a84970daa0adc65c849b17a2158c2ad80f70a0a14dc28982cf05a2300c204832f083e11ac1b24d67856e1b526b2c44b089a1ba437383df1abb108c1fd4d53991e2dec5eb4d29822e0a6a26fc0610612137a659c3d90a5e14fc69483ee886332cc2184361810e2d0c1b04b75836e06a4006407381f201cc5ba4d4f837604bc21e4d4d87be10fa69fc3b9016d2ed61f18bb496ff086c138401b80b2041c5bf801a95c30b245704d33822e02e2696c56309352ef62328bbd0a9534ae23c8471049d34a658b813303420752692cbb5036213a2265c4890995347e01b83008d8f347c36344038482315215dc4030576140c0ae42118422082c0274d1d829608d268dc0731701345e09983f29a23052c5954d079a0e098c13287029a0f17b413085ca993700c464d4cff8092012c22e4cfd887e049c2104cfb996208525eacbd513d533e61be80b499ef0aac1fc4cf580c600f2679c7f31aa533960b0813092bb12044ae4cdf872e0e745d18101009d0e461c883a7075a22ca66cc4950839335e1a280ce99ab0f840a383fa999b03e406749558122039249fcd57127e2552664c93708a224e2663c11f1821071e0d181c69987033c070427b820609ea618c227146d07b60f681ba946f0d1c618441b946e106a658c1ed03e210fa651c25904be1f4264fc0ff019d1ca6130872898d7)))) (q (q (ReplayFast.packedGroup 6 0x2a7268bcc3f08ee2eea5f5c11917d509fe0dc827e95c3050411d49dd93ba27945708ae6883b11e423a847b02521072689c42d08392b76186844293bf0a9420c49dd95ba27744ef48838752220a59fc223167d343e10e821b0f91336e1a98b28902f0f8408f83fa901f1fa412b884689bb336c4078816838f13740e34d0b95c62bac1638af899df080469e4ce9904e2c6c4534ce587520ec408d4cdf824e065a65dc3811a81315e1f381af087d0c2e0d881d681eb03d41238c5706152ebe45a88ed054e242a407c3bd101d2d465a88baf1abd0046008801314592aa61228a34942f285c5238aa9151601dc56a4ca987620eb43554c9d8f061dcc12a85e4991301240218214807300e417f4c4d835e0f9c6724c0585be2e925b0c27b08ee2f125a7c447187d25ee1f38130918f10ac5d9406b80d60082041c22707ce30ca03fcc05176101f60418d6f00fe01f440540838c6a170c04185f68d3f223c1d5869e8d4f229c1d586a690670164626482f874e1a0a415c47508f60c32412c25702d520761418b4a88070cb419488fa8617079c6d643078916343a14fc30b053d0a76183829c81d30f94074417582ea100a409c34719bd0aee0f482ba8fdb095c5a747db844e356a0dac8c70772233a078c0f103691f3e17b82ae8ee309dc64f470f88e625ea344cce9176d14b6100832508cd05ae412816b10260ee43f6416b82d620cc3b88bb90aba13e429687db0d1220741a38399017a2e0c3e782270c911a261cf88248a5b20943b8882b0d122fbc296416b906620bc5a8855b160e2d840b5870e8ff70a0c65c416b905e20cc41586890ff620943b8844d1972346c140881d068e1a14644816b0a320a6a0b5c16b10652d8664e8833104a20bc5a8855b160e1dc42268d1b185620723fdccbb0ff520ae1d58824901311341df4771876a1fb20b5c825074e20241cf881d07561a243f683b518a60ea43fd8bb7068a035c1ad82ab10560bcc59082a105b6322465482990902216408c8b61083220bc0278771026604dc0b581970e1d32a6654882499770ea44124c8b82da04c23f6c8250fda0cb441980b717720a042b18565094e14942338d1907a51466106851898ab0f745e24c0d841e33ba25ec3ef181a2c6a258c44b089a25d2079c095096203ca03bc175048a01dc25e8c549807337c1708c8a931b08144c643f587ae32ac1fa8c028923112c2488c2c98b3110c21e81f708bd0efe1df8462980f11340b34bf7837204c258dc21b04612a1610e84c2944b0d1c5dd4a23827614ac2738d6107dd280e55984770b0927d644c83a7114d027e04f80eb00a527ce1a282df153127c61ef8ab30242369236ac40f0da927b62258b1693d3068c6af49b3856e342c5a844338866301c13742e38886076418d82e2931f0f9c559498d889a316462e497983620762356c127197907061d786ac837f0c645fb40a7838227d44f881bf13e5027604e8a03014e262a04ec09d014625e249ec93d077225423cfc79f144a028c4d9479f815202844c7424d88e611ec1264789856e102228bc9e913da12744eb416787ae059a288c075163911be4c68a2288930d14240835b0542352a069c21b027635940d18c6501a608c21f5c34304f50d8e224846285ab11b41ea82ab178a0d6c0998d2085530a8416b8d1e847f068c67e423988ea11cc045835b04720a8468b417b847e125423a82a9046a16cc30082650e3a2d5c43982370116216c099847f0a3a0eb43cf887702f6214a154c495047e11fc23987c905da045c1548087108a0d6c24d82a10aba158c059852b0a0a005c16a832910a60aac6cb887314021df2154c495047e216c23987c905da045c1d6879f10a60aa414d820102f6219c43b417b892611cc2c28bbb018a05ea154c281016e324c1da8bbb10ed08fe12b825d04b614442f88709022e124c23f8473047e2084154849b0ac6141458d837d06b62a1415587f48553108c249880f00f6021c401833b08fe11c424d855d0a1e32ec1a7423f84ae09742f88117101e11fc238847508e6126c2ae85630ab613e428785170a0a144c154846f00f6021c401833b069e344c1f584c3047e08741b187890fb111be23787f5150a0eb44014a8586b61f9c15083290166005c16a446f901e2f7406f80bd17061f64063846f102e06e454242a988fe126c2ae852b08e60fcc15082a906b6200c26f87e6855311fc24d855d0a560fcc1508c0b104a11cc04388030552344c3fa858501b6308a288c47f08ea08dc2d9807b011618b42e78b570c8a144424986390676354c1a7417b82f60f2a6dbc103079536d60d884429ad30f9c0dc8ab385be110a368c6d1075e0eac497406985f60c040348038950b110c13f82d71ad1071623c84710495070e0a686e88383070455981c3150d07060e281c1150936ce22b845f0636110a6d8c2dd174936be17b803c9b5b091c0ac4dab82aa09226d4c3e90859369e5c2829a9b4b0f7c1fe4da380ea0cd25c0c0751701351e1138d471ab52e060f88b80853b0b1c14e4da18096010c19a4393887e0e4a6cfc03101c9367604380ca86d32d04065416f86de0da423e40fd81fa05ba511c9b10146288a07ec11f033d03e607c80fd0731366e3e4877d027621ca69ec133099d197e1d383ab0cbd277616582c713b91a961a18d3c834b2e6c17f406180c20692350cd9b0d4a) (q (ReplayFast.packedGroup 6 0x234e0a08bf890c321dc1d38860909f0ea41d3884e8d971b2c1d583b110a51a46469885b07561a4232ec3ab07521972047c08f046d1b2e34783a90d29145636585151251197e46d865f0e8122d646c83a91169248e1d183a912a118161318604904b27dc5e083b51049247e1ee8cf68b8f171c12b825d0b89171e37d82630b8d23b624084a08e27095c38948eb99fe0a4a46dc3af074e198a469c3af1a1923465cb819e919b09843f4479797d21e5c1d087a68e632fb4072467f8e6219fc1d588028c5f0f8451b44358346359431784349193309c1cb48c3806e32b2444c889120a0eb449547458eb60e9c3a248bd8522092240bc47908e2205c12748bb855622b61f083f8913f0dec1f5488b873e0e9c4914889874e0ea44764887861a0752386c70d04c6174a441cd45129d212e1d689289023208413087588e9b1d341308810909304440628c2487870d1c1e1470b9a9e110226ecbe504c61372356c3a7075a1cda173c04305cd089611282890d5a2f7a2e8c84904ca1c2c2e848499afe17ca23ec34508f9210648f8c40907f0f2c080839c906b0ac417d482f87420e9c44f482585ae2eda3e9c34516511cc61d7882e8c7718ec13188108d670ea41d388ea8d1b01ec58d45158d960ebc37240358d1a00d40e08515001a1f4a28ac68d0a2a070435987d3022e021c5a18439036a02dc390c22903723402359c68d0d5e095c358c7e1074e1f9a357c845074e20fa346c6b10d562cfc34683ab1b921aba346cdc70d191ac60e08b49168e022c35883a70c36097442246b18c2a097441f46ab9b721acc35540358d6212040e087310d6212040e0803503821ac439086a88e631cc441288431a591cc62408d11165604cc28e884b04b61cc2412c825109500d624d8841106a00d44244841828a2caa390c4810e4221044248835093521266368848908334445a48dc4806b06c401a8bb508a6203a41ac563094e1574295844d17ae33bc232480f8ac21042390c1b1176a2eb439046b1908e070412b825d0fd218741108b3f0b661ac2390c45308aa15845f3804e8d6736e435941b5836a0edc1de88c8847300dc07041c18472070435b83ab11b907060e0823911162134141880f0fde095431080871686045c46680df11ba2e1c05e857109f22e0a2fdc283160e13dc5a583b50bf61c82407c1c1047221340458b3f0c42096411d81410e6517ee05e8c52847317ec11c87d38d5e095c305c67b07561f9a2fdc1c104721f4c2fd828304ae09742f48b430fc634fc3f345fb8bf62d0c422884107722f4464b83a91b9a111c22688ba8717220c4444239871608e43574557834627b211cc2390717070430584870936157427c828319722d7405b8c93170633f422383b5071602f40d08c530aae357446942398382203c0458bb90aba14ac11c88451b9a0ea41a28449107a2344425480f95c2211a305c83503822cfc30547e5841e113c667460b84ba182a0e0c6b503821f946a9883e8fcb221c0e0880f115a1f94141848117720eb405b855d076a13e45c18cfd017a06841cc8339150a0f6412b87df140605aa3f2c1c1115a0e843f248ad874e2112407c1c1101d221e0e087d2910b112c43741c183821ad6462869d874e23720e0c8870d3a0702359c3ab11791a7634e8481177215742ad84f9160e1acc41f828319fa1fec2d781a11182230c65483e3156622b2359c88505062d742238bb90ab62c1c24087fb0b5e0ebc35986b5180a36ea358c8bf075e1ac2442c3af0d191a7644283af0d39221e44381c1177215742ad84f9160e236c41f828317062d2c05e83b5073211ec12e8a3891b72ee42ae84f9074e21141418b8319fa324c05e81a10722280c46d48bb90962124602883c910f22141d388889087112c65941c18382210c46283a111a9210e421825d1772157427c8887110a18545c18117010a3022443cbb90aba13e44438b83017a0e8430c81171b59221e1d088868383070445d86aa908720fc1d0884291770ebc1d288ba9873114c22a804e862f114c61c8317174931b612b87ea83ff021c636416582ca07fa20cc2a108313736422839f1085372e0d08ab29b93097430d4dc784ba16ea2fdc7bf04c617ea6e2cdc504ba096c2e44dc58bf609943894b1784b2213229cc5290a722c5a570c25b0e5e097430e808915c1370e1a1864891670f541f646af8d1a0eac42246a98d520ec41d588b28d531abc1d486a89b83030c1084dbf85e6333666680e2814727ac0518a4c9b7b36f430e452d8a5a281a468c2df07ce2b722abc8d9073e234207fc19b0aae066207dc0ff01f536f613187e89adf22dc19e8d6f11b936ee1d783ad0d5136e61d783a70d5d01ce01b8bdd140e347c03980e28e531ca43f04a7d94fa1f9a6dac3d5187d36b604280de9adf0cac56f4d6185022dfa28ac5151abf098c12b85fa8a2b14543df47d38fa620d20e0c3a10381071e0e38c0a9ab700dc0ec4cb3894e32cc23241c7838e14c26a9c2570fc113a60d884e91b692e461908b90867b231419e88e09a7b0dec17947e584ae1f923e9c2570fa5333666680e49893312424d470b8ec2098c3854aa185922a82086c9910152289a050c0a3014226d2084c29305350276196809c807f043401f81089a430b245374d1b83462c3268cc08b06b50d76045835c82e7109c0b94a2d848609045164aa99552) (ReplayFast.packedGroup 6 0xa6c140835c8d1329ac62989dc883b002c3448985085a10746e14985988608cc5f64689846a1aec216841c843f159c10f800a8157002c0558221843e159a055c8d30155055e1f282230d4902ae35c891f044602ac110823502ae051410a82c082af055c110cb9500162fe41198dc281571ae44698b3f00162614026804b165e0a6c5be80ab044228e41a18b290d1211c40b7814918e1261611182350016370c16086898292055e08f82af02ad0dde58f83768ba7124c1f284208aab0be46d08cc2896f12dc1c186d486d70dac34444b78686346210ac04d008e0852214ca79059629ca1e8c2ad0da90b261e8855505920b3456543d1958e27441658ac486bb175c65c85d282af10a419889dd006a004c42685b502ae238a11dc3e30d49037617d8b2713b9028e19683290e6d004e01a87328017028c06e800b002608ec07280b5172d08ee08b84b681bb002c009808507a102ae2b38b2b0525002e00580a384760df2005c91f0016004c158801b81162e52005c91f1966004c1ae80a30daa03440558b4d130a0c0c06d80dd13d62b8c52b8a7f001602a400d498580260d7465980a30daa0e42055c1c1006a2614503800d166e02aa051c0131a66004c1ae8cb3131e2f540518615074e186a4c7c331164a0c44180898d80660cd24c3c863074e21e24c2c3311add1b565718af9059a27aa2dac8b7065623722d5c6130656186a2aac9d3058e2752012c0350e661e3c470898d11c5004e0098b3f004a0f464698022872b0484221402597f20504012417d865a0ca43134025804a2fe202acb2517ea2efa012c17d002616d402a814502920f441578121131e0f9c2218025072a02aa02ac5b500262cfc11d85ab01462f9402a4445824e1b546a644038c360e7c30c4395962229aa184cdc50e663714184862083e3261451e81f08613371458b417d82fa2fe20f8cc4b130d05f6469830903e208ac2158121023e27ac557817d072907c6469830903e20524115842d023e04845f9839483e32f9c1f28149085a047c0f88ca887a30d545ce43958146106a184c01304772cfc1c0410b88060cb462340ef8aaa2a92055c1b500ab0f1457f4025964a0e54222401391a6042c011810b047602ac04d825100d6063c08f802100de0b9c1be8aff07a227f455f8af9155e29fc0778309004a077c00980548477042c21689cd0157159c11d8b2b01552736085825117320fdc67b45559576291452981df0aa9271e09085ca8217042c5fc440d9b6610fa0f2cb25081a2efa038c07119f5042e2da81e506fa27ac051810b02fa047c55741e5938e16d40f249c786fa11bc2da89eb0456048408f841b02fa2aba2e5c3e7087d16d60a4842c821716d41d785ca80ab0154085410d821a05e40be89cc821b271c0c18a96821304241228241146504265158a9a815702ac08440a1814204324e0ca9f138134363ae83a70e8d34062a6829a858b2b8c4f58bd5059a0b1457c454d96fa36842a6833499ef0c0c35c41e586fa27ac04d822b05322afc0c18a4d023e04840f24cef86fa02e2659c8d30859106e52681e5955e09140f241f1809a07c420d4ca9842a049402384d7083532861888da295472cac11d8b2d02130084036c045008601b408446358c6a0e9c3254aa1852a092a4e1c17d156127064e089c491d707f447549c193820b1c4e14a9f95420b341658a9e95432a845514a3d859a0b2451e497780aa25da636c44b077d314e1aa8b94988b068c3ce4b7d809a2df255cc1031b6e01341494923965e32da47ec3e1044e30ca47ac92311fa0e7c48246db87520e8c1d886da8d7b2d1c54288f48cc714ac29d8c2d157221ba280c3a507461af21d9c7370762198a16cc3b30a020b62373c6e7074a2542483c663074a1d423bec30d1ab51dde3bb83a70ef91a5634a83a510d50fe621183f8870f21441c348ef91de0eb41d38906984b01ec6124c4182a22fe208ac1151b3d24a649489210742253a372c94f074a1b9244dc769074e1db22b5c2510ad6076a446c88d0752226a3ebc7d7074e1f62612c2a117a52dae1ec8b6a9813050c3744865868a21946294895801a2252601c3ab075e18b25f6c3dd0d492fa662283fe97cf05145fc444f829a113a5d6c3ab10ed14b6296859496931ddc1d0877a88d7112c4338c9313ee11ac23148ef91de0ea44964b47865a0d8a481c32d12052b860d68c3c889f07540ed8127089d1aee1f08bc48d2f1a5c35d439386320e4a1a9c35301210b8e171843e86d30d1c60140f380f203ca02dccd706d1006602d8018950b123c64c491f82922fe2415c423123d052e68e814b041e20ac0ea4333862a0cca51cc2211b85224e1a386488dbb0e7c1d586dc90bb21741d388728f371ebc1d3879a8cdb19b41d5877c83cb2ad40f28aae905f1e5c4498d23034620ba449ca390346224c1cf88948c8334c41d38640925324844944a399ae624b249dc60104c61f2236bc94107561b5a2c7c58f1af9212608b80b28b1f0e9c2c7473580862122356c6ad0e820ea439a488390460e9c403460584ae1812366c6cd074e0ebc37346cd92560eac3664697873e1af20cec87307561a5a0bbc93b11050326064819d073611ec0bb419d81920e7207ec0fd033924f649e83b71941212e359884b120528de36582570cf9236e12b87f18fe2200c1d687f4909f213c42983ad10b5))) (q (ReplayFast.packedGroup 6 0x1aa4672844b0d7a23dc1838904888b002c1bdc67d04c20eca1b9c34306f6125c1b941e5858629aa0dac2ad0de9042e0af842b021504c613186fe8217205c1fd405b80b600ba021c04302be2ecc22286e907be089c61981e51a8e111c63c816d072a309a021c15f07be11141138c330086042c22688f48217120424d8563094e2f440da84631892042a021c15f0e3a04c40b080430c1b0a541244131835e3032021c00b02be2ecc1ef8445044e1a241a2871d008611f423f849b0ab62c1c2ae84f918661cd40b0802f032e02f467a8131034229641248281104a1544131860d0752183a412c4f904e622345c387d880870d146198043031622f433b404382c2065c33b80430226007a38ec44502be089c1a28413118d1c5e13087f08dfb049c61346c98ffe239c401468983722f7a1c3c11106c9057e0058689070e1b24227815f0816209413083a90e291b260af884e86571c741d3871682bf0e1c344800b090e096c12b815f02d62244283844f0e121c0437e832b050631b2227cc0d041e1b242274809992605aa364c1171b4e2d121c3c68900161b2441788a5070e20240b548a5909e20be34486c900162244243849b0aba13e412b816b04ba003445287f307520d1441785ea914b095c3b6823f0fb1224600588da911f1c241d387028d93057c00586890d9220941c3c263070e0d1441788ff05d91b26427815f8016057c12b825b0e921ba436483a90daa2164411482f810e2d04058c0b1109120963e083a90f91057e114815e90131f0464387c88a0f06b40ea829508210e2e29d838b104a141c1d488908e931c041d487088a0f223c28388a4888b0ab46d2415f87be11145fb86e902bd1bd61f083fc80d70f0c64d806b06d208440d581d48ddb36043e146e58756208a205cd8308161c2236ec25b0f811b561948d790fcd1b263e087d50ff61fe234fc3cd08c51a260058a3682bf0f7c093815f081919de065802e85c706c417144458452111201cc2df187e31640238315007111165d9844517ed198e6c8869e8cc306bc171465d8dee0e9c37a465787c63632324c2dd009d170e1be842b157d14e629c8c0a8b7b1cfc1d387508b6f1b2c12d83b283cb079421645b58cae0eac37b43b38cba0eca2d9c39f0cc116ae36e86e48a9b19dc1d587b489eb134c17f44b78dda0eac4b3433d8652240a0a7c2b7029d05160a2833c8837111c232417d82fa16aa1e3c49b0aba14ac28e8bd7121e0eb449a439585022d720fac1fd03ea10fa07fc42501fd0d8e364836286ef0f5c203431186423162187c3250cc50c261d388a2860325441d0892a85fb17841d585b685d3068405e8a0285c32c9c6008bb6859b26ac160c9c9059a348215ec5c30756192a098c3df02610a8e34282df18b108de0308464846b0ed42238d1684672c9c27a843c8447112c32a422191260ba210fc3e3072905be673830082af2b4456b82cb13b5053e1eb840516f20fba042c14f074e112c04241519272311444c414f8896329a07ecacf01fa2b52023c045008e117a058ccf5016203920a4c9d915aa0b2c5674145828a0524499414b8076337a0a4c2a3054e24320a2c2a5054e23c20a0cb050b6904f61d385bc821b25ac1dc894c81fb0b1c56440cd884a03f2055cad313ae0b2c566408b854e29b2042c44d12d101c6244880880db12c4580402f805e0e62035c2e11745009614c80e080271bbc43386c28017002c1108013004a234c0118251022e02140724025804a01ac0a48aa3002501ae1118b56804b004c012814b028a09445c681da804b004c0058bf911a6008c010842d00d62e7459f80af0446010c023806f00da0ac403880250582342a00dca3b058e28fa009c21f17ce247c00d8013044616cc11b808b01560e0c06680d702790336659823508de08ac08f8121021a106a055c013044608dc04585b30036002c6598383038202ac6808cb717360c441bb40ab85621b52050c32d07a5006e00d8013001602842d988d30562107421684b7061102865fc823311a62e7200dc01b0025023e41781c90f2d01a615282a711d1019e2258b0c8027002c1108069014202ac00983c717f22c9c17d82b105820544023803880272e540058069057a019c0508bf90466052415880131b420cd465b804505360a4c038cb3511260332009c23300e210b408f8bf3024a004c0b786d480e305040cf8415032d019e5ca80ab014201a46508071164e019c5fc8b8b05fa0ac416081510429019e593820d041e019c5fc814f05620bf46d08b7680e301a405080ab00160af46d188d317f22e2c038815105620c0a038c23317160af46d1849302ae023c15883e50c920bf40b78347166201c405c4157961e2ca2034cb9502ae234c2158aed17f202840ab88d3023e10ac055830f08fe0ac40a2802513ba2f5458f841d17e60a6c03482811b12271c1ae8bb90ab6343458385ae883b08546d1435d8e920e9c3af430f81422fe40ab88d30856047c055800b05622ca40a28347061e2fcc0098bd513ba2c7c6d0829b019a2cd42a6430f971608546d182fd05d22c644e341578016124c4698bf90292049408f8d12814302ac0508bf90016055c59382c1078e011c0a2803881432cfc05588d3083a2fe408f83090856002c1a18689124602846298b1508de14441ae40a1924610ac050835d17160c3c6d1435d97e6) (q (ReplayFast.packedGroup 6 0x9162408b5d093608d465c84470aba10fc38f83e303e9085e5c2875481df03bc04783e70dda111c1ca841083db0b7418a82fa81df164404783e901de037c0f6829b048a0f9c10b424587d2164404780ef01be07b414d820101361a640598bb902e2063c0ca81890ac600d467c84a706be09c406780e70202368450b824508ca0cb424e856d045e2a4a122ca3515122a7412284b884e3283450280f5142107b607d8b85052607f42e540ef8b22023c1f4807b07ce03bc14d820103da085e36086bc83eb206c1cf882281df164404783e703ea2df45af86cb193e03842c883e716fa2d7c0fa86cb0d3205c464f828100f6026c1f48bb916ba1574223871f0b9610f4093812105ea32e410b8197015e00d4077832d0ad9085e10081ed87d200d45dc855d0ac61c7c2538c7d0ad9023e047822081bb112c2918bb8811f16440f680df017a0394019802d001a0fa434c803519f2023c14d828116fa23ac07d8335052607e406780dd002e2d7405b8bb90ac614142ae84f9010a174c44982b5042e0b441698271054e0f3444a408f9772157426c800d040207bc04741ed83da08865dc862f0896148a0f6c07b0b2200340f6831305360a045be8b5f066a0c0c06d8bb9016e15741da85b10e3e202206ec2fb032e037409182208627164434c82010e6a07be1e186850a3107b61f480350b22026c006869902e20df40f6829b16fa2d7c47580b9066a0c0c17d80db164a342c212818d08020f9421080ef065a05ea0f6c37d07d2026c2c8800d0d3205c410081ed0e6a07bc06280b9032a06245268ab5155e12bc52b41ef817207bc28c818f032a0624084831314fe2bfc54783cf1b351a6620583a70d311cd64338d6c8e3f095c5118b4885f32e6c17c8bbb1999037621280dc8e3b037c66b835a8e2f017c5c74715823204441078c1b0356013c16e82b11a3d0b96172830a8e03083c14d46f5970a306a291c55d0a5630b41508563094e14ec437852308c51bbe0378b528ddb06e421f46e998720602372c45308aa30e45d480cf0dbb00cc1588c228c930b742b04181887e10f45ba864881930b7c61f8181018e03245c841a588ee0b7c5dd858501b2069236dc2df187e2acc61c8c6918fe31641cd8c3718411b2e16f8c3f0cda30e462c46c185be30fc1908da310691af616f8c3f0cda2e0441a466d85be03141cd45fb89b207242fd41f5820607d414945918016164433682570d0119b62c885928cc730743e34591801616443368d690cc6095c0b5826b00c1198e2c8866d1ad209ac0308662899705e426546958d2a05aa030cbb90ac6129c2ae853b09021474225886713da118c0bf80608d2b095c34a46998dda095c6c2469599ba05aa348c00b0d2a1a42336c00b0d3219b232cc3ab0cb119b633686bd1772158c42186628cdb002c336869984ae1b040b58695068a2a6416b86988d8316444f9869584ae19fa336c00b0d7a1a445dc855d0d2a19b235ec59113e61a4234ccbb90aba14ec44246958a7614ac36d816b0aae1ef2349ca01069a288a347cc850ce71b943434663975a1a62317c8f302d508d65ae8235016d17ee3b483a10ed510460dc84108bab1dec3bf833f0ef1164e34a83ab0b2516ce48383ab0b6516de2db839f074a19d22dbc7a7075619ca2c9c39f0d2516461f4800b0cfa164412b885307561a3a2c8c03b026600d42bfc48113bd15f60b08c108acf0f8c63c452784c217a201dc03b0a4e159c1bd45518fea098439b4527807616da284c3d70a12149c6608bd689d318bc13082570e290e6600587b080cb0bb46ba403b8076004c35f403b8d7a1ae40b88bb90aba158c2ad84f9094e2c1c672866f037a083c01d83ab0baa15fc2be834508d61b042678ccf0cc607540d081ab1762154405e828107320e7414d8065037d00ee10781bd09d22ee42ad8b070ac6129c0b880130b22164c47d846b0dde133c6678663007617ec0cb819f1b0e1b2a337c4e90a561b741d585d50db619ba36ec52b0f2223ec36dca23184a2802313c2630c4d1af6005867c8d2f30e421f46898e3e3452317c6dd0e01171e64085c704ca320a2eac6db0d2d14065a18b38884f091c21344e9873e14021c9c4770725109e0f3856887f712144d9438b811a0bca172c1b109d209f4692831b1b810896093842717fd05ce0938172842b0d143ed41d9868a31e20e8c31b19c5057e542816a821717540b5405b868a016a021c3450ced004e085815f0026083c02181d107c20fec1c5842a8087083c0ec82e5085632fa009c0130d7a042c021815f001a07b410a82270d11085610a8be1191200340678024842b085439a82270c5e089235ec0430216080443388ee85cb076424a8227024e2a82009c04302160804009422587960b945db410b82be042c11281d5024e183e1138d048a0f044c0438117192109ce38b86ac844b057c085804307ba0894139838a888b108c5d3438b844e322a139cb63024e04b465e410b8086057c0da84450216075428381db0342049c66a842b032e2e5c08980871a52045c06f8281017a033c240849b0ab62c1c2ae84f904e60e2a085c043088a057c0da810b03fe0034113860f003e01140dd868982c23342307c161032d1116021844500162ee42b184a70cfa1bbc225846304c605f2222c04302be06d45348481088a126c0b885630ab614dc2538b070dde) (ReplayFast.packedGroup 6 0x157429583e90fe20e4409d8a01191a0a9c034857f175e2394087c16905e1013600383c7177215742958481010e29645a183e906922f4c224810f05e60a843e784ad176e0f2c2a7804d06421c2c6a382c50f710f1e043811701be058445e8d71019d0e562958a231a7228021bdc52b1446280403d82a1135e2f1a19ac2270af905b60b68a68843f0b7c10f43178a5612b4441431385be2322187c0c900190bc61788b86858b126c2ae852b1a9628040b5424f8cae2cdc61181ed131904561f482b081f3112c0b540078016001c07c820f0902080408a8867021504561008c57088e2ef207cc0f9058a045413981d38b2a048460d4115822a089400382c5049e03e41c38115092a0fa45dc85631086042c18b81d307960d145dd8cba858b091408a40f9800e04f408a80f9044b0d0c3ed40f9800e093c08a84951a06074c1a2804301f20d920e9c4dd078a073e1c08afe822b001c0e78201041e0454226859e839f001c0e981cf07d207541128115089a0f5c1388bd107f60ee439641d3839e076c003824f11a1073e003813f0266323408ac70d04ca09842fa406f822e021c08a8c7a800f001c0b6806e82e730e46ae412b852a1254095406f800e093c24a830e800f001c0378173052a2d520b9c1d5024e157a037c007023e157a003c00706f601bc12780070626026c0b98201066905ce1be8a8f037a170c0ed81d504a2049c4f58aaf03be0062003c06f06fa026c12781bd07d204cc158817301a2073c0c781d3058a001a1bdc37b04020c4c240806f0936158c253811708ce0c941398d5b006e30bc0708127117a06b410882db019d0dee189806f0b2a09ca19ac4810936158c2538465089a1b320e7c481026634a414781250242103460d83c682e73234366406f94d20c4c03780ad822e29640438d8a80df0c4c03782010902126c2b184a708ca11343398261066901be189806f090207541f481db04a205cc24d855d0a5602b415084ad066902b6037831303aa049c08981cf05122b8414d8357015a0d6a0e7c3e903b609440ea81730b660d145e98c35005d01be1898133090201bc105811f039e074c45e8bdf14b2032c1bd8295184e0714017840d08322ff2037c3e9022601bc6cb81171a522d1414482af19ae1402037c31309020dec24d855d0a5604cc1278c8d07e60a841ca802184a200840378302872b047c5f983358cca0eac3ad4313849e083c188c161027e06620b6c16d0abd0c3e1f28540849f093c6d442d38cbe098433f42d1884a04fc0b487e4857f0abc59c429d806e04fc66742939a520a240438507055e2f4a13bc7df075a1f8208ac0870229093e1f48425048b05a4307413d8cfe098c601813d0b7d0886138880683eb239c13841c9844e058412741a587ce30fa048c09117b906060908534820b0c4421e40c9978611dc06440fd8016006a032c0370e2a255200dc181020a006c0c085c7041e01942c880370b2a04cc240849b0a3a1574317852b07e60a841cf8c2301f9060600d8591022e06040438b451b3e02cc010820f05362e1409f81d4830306043f8808f0303006c2c881171b2e1a6407dc03701c2083c37a87008037006c07d810580ca26b41d485eb04ba1f0207dc591003607fc00d87f1011f095c427401b8036019407d8591011e044408c839f020a03f633182571aed023e00d80fb011e03f46b4872100ca02dc65c84dd076e198c114825704ba08ec2fa40fd8036120424d8563094e019407d83e901fa0a6c1008467065a00d207ec5c705020a545af8b5d088e007c2e581270242065a07dc01b044103a622585af18da0c3c2b8401b811e1644043811714b2037c01980e90036104406183e70dda09dc14586e91b65006e074808f0b222d0c2408087022e126c2ad85130ac6129c2ae84d90a5629640598251005a0fa401a8181009603ec0878da1057e0a6c1f38201031e06540c4801b0f9e106c21e401b810e285c5a1850101fa006c2398c3d0486146c0d081c90ba9060601980df07d21c7466b82a10f9e22cc21e8add18721262074c08f0b22021c08b8481001a03a4150871d17a62d62074c49b0aba14ac6a583f302d6095c3c0408f8b22023c08c8111030203a4082c1a50db503a62c8808f022e0604088811905320414074824506be09c40fa828d87c61ba2122c3c509ba2c2412240e98b22023c08b81810222046414c83e9052e0ac408281fd0792013c122835f04e203a40fa42719772158c25385370aba14ac24083d717ae12b43338cb9089a101c20281750a060a72122cbb90aca14941bf84dd15b22f4455e8a4b08c2090c1e9893a83fb013416e81ed0e1506062c8808f022e0882047c181011e0a845dc855d0a560fb41ea81fd042f2ee42b184a7046a30fc140844718320a6a0fecbb90aba14ac1f981fd045e07e20fec71f03f3254c2b64181811e0a842408d4b01df05ac12b8860811f164404780ef0b8e120424d8563094e07e40fe83e705361d54100821301861194223818083fb0a041468b5d046a32e422381f507c61ba421f8771167507e62c8808f01de120424d8563094e07e414d8201012203940168467064a2cdc100848107d2126c2ae8563094e119423384470b96068401a85fb065a0bb20fac60503e907e607785c70b22023c1f48281042e091403d80fb052607e40fe843f08ee11c41f18b2901fd))))) (q (q (q (ReplayFast.packedGroup 6 0x237401f82a7056229b20fec91d118a202c497879d065a04ec1cf892707ca0ee42458581066e2d3c49c41f587d2001c02ec33105660df402e41d9984607f44c68b3683330ee41fa415b96f612b20acc2b705862baa02ec14502822b7a021c00700ba0fa4021820f0332072a09ec32d0b0103760d68bde8087001c04d8171047a09a427784cd09e2142c02e80dd0086066422b84b105d605c41f4823d084a35541c282e115e20a7c57a82db02c222f4558851902b2077c561404380ba037400383e9016a05a46788335117a010c0ad40dd80ba001c09e819901ba35520adc3310282056a0e5c4250621066610a8d54827b017409e415b813605c411e826909de13342008169117a0dcc49f83c502b62a9a09ec0070d8502d622b8331084a02d209bc13f044e3132092c345022b0f9c085410f87b204ec1a28a990d4e0b5c10d81a307e210da085cbbb187e2acc2c282e7020231a206ec3e7007103561a2802e80bb0fa4043805d022e083c6cb80df06ca34a41448cd7181d02d6258814115f90176043809b02e2001c1f4823d14b209a4278850b03fe0bac113805d024a04841e3847d156607641c28bd318b612c422b84250f9e2bc414f8af480bb0fa41e383450fb60584212860d033101365dd82df0209001e005805d009a04f402e800703f2001c02e804d016a099444780d5048a200c5dc855d062e0a9c3f340d5800e0174240804d016a09944478bb90ab62c1c3f883a701aa0d7c0f7822101ba04cc28e821f02d503760b48197022a2e5c06e8c2302d503561d387ff170e0a043648187110502d62f683a70be1001e02e804d000e098c05a8797177215742958a2314020d34315839f0c5902d602e804d04c6001c05a85dd074e178205ac263027602d43168bb90aba14ac34940b5874e0ea4683862309022ee428e855d0c6614ac11a8bd70502061c318408d8be2099438440698e0e09942f7405d80ba01340038069011a1db41cf876a811b098c2ef839f0bc1022e42c881a80d3013402e8069011602d41af8343011a0e7c06e827101a902361a1835f01ba09c404640b5809a0174034808b09ba2f4405b8281016a0374226824d01ab05ac2b38822816b02dc1408bb90ab62c1c1cf824d01ba07d4046c16b0ace206a045cbb90aba0dec1ca84dd016e0a04126406980ba013467982630c4a189c1d1863c80bb0d14026800707d201740a9848117721574034803b1ad627cc08580b50af60e5432c870880d3013402e8bb90aba0d14003808d00d20e54045408d809a01741a280dd0216020c16f8bbb0702304c62784f481171d2413280618be20ea42f5405d809a001c02e80611ad627cc04682fd04c6022a046cbb90aba14ec1a2839502d62a6416b888480c30174026800700c2020c06a810f04c60232087c0dd0bc503565dc855d068a0e54046c0dd02d501860268bb90aba14ac1a283e916720a840b087db07e604cc07f405d809a017401d81330fa611fc046841917a501765dc855d0a76001c1a48345009a01a41ca805d00c2020c2ab816a80d301a4131876d07521d9a034c5e10752176a030c7d907521f5202ec34507d20afa026c00b00ba0134169805d009a034c5dc855d009a001c1f4805d02a600ec1a2806104c20e542da40619772157429d806117be35a40d0806881a716cc1308680816b16d4130808b8cd60eac3b6405d80ba0134363833502e2001c05a8cf10d9a2ee42ae852b17ae0f5c240867f011608b409d827109860cec3cc40b59772157427c84e709b214ac33f86b90d42022c08d83af0f3204ec51180d307de035436783d51b962ec2045c6b91772156c583855d0a5612041d383ab0d8a19c4183813b088e14741f78db50d9d0176003816d009a01743408bb90aba022c144824d072a16da045cbb90aba13e429581710b6e1a8c09d839514462f5c23d808b02361b9c06a8d610711022e5dc855b160e0eac1cf86d3021e1b7a02ecbb90aba14ec0b6804d00ba01845ef81a1024200ec6b4806993da05aa030c67d13e605ac628821505ae1a3a02ec3451772156c583855d000e0e5402e826b19e22f7c03081b90f721ecc47387a280bb2ee42ae8345072a05c4672866f13e60174089867680bb2ee42b184a70402219c23387b3065a1e32026c04d000e01745dc855d00d21e5c0fc852b04c2280451185bd069a0c8a034c34917721574295848100ba013400383e904e601a4447889b026e15ec62e83ef02d6220c1ea8ab3187e1b9409388bc80d32ee42ae852b0902045c00382610cba04ec5008a230a3a0fbc1a6874707aa085a02ec0ad009b0cd408b804d01a2001c034879701360df402e856d17721574511807b016901765dc85650a4a156c5838563094e12041d3839f13f6245442083bb0b2e166419680b7014207ac233805d16d901a60268171000e0d240348bb90aca14942ad8b070ac6129c2ae850f0902022c3cc878b0f42137c153833b069e08bc3b6408b874e1e542c485870f0a1e1c5c383b907760cb4143828501422da42334069809a045c0b880d1013608f41be80690396099c08a84f30992093c1d387e7007e022a127cbb90ab62c1c364880701ba12540b4824f02d5072e5dc855b160e157426c852b0902045c09d8a23140214741f7807b069a0f54072802d039607340d08201156634a448d85ad125901a65dc855b160e) (q (ReplayFast.packedGroup 6 0xcb41388345022621643ed8738822701941cf8007075202a41388345022609ec1c082150136078a138c5b30e0e02b413185cc8227001c032839f074e1d4c3a18215022502a63b080a906ba1d5c39d82ab068a0f846188b38811705543c4406580ca0cb40e3839f07520a1c1388bb910b2022c2b1855b11061fe42538b07068a118c5e580f884e3071c1d483a7073e0cb44188d37103e1ff4405827100e20f0c1a38685010607bc24b8281029d0a1e0e3828704c6078a103c2ab0a01078e1d483ab073e0cb45dc88590ac6129c231846703c6112c10080a1076a0ee424e820718560e7c44588f5113e18fa103c20711ee08d44a540a19772159429280b70f560282103c4811772156c58383bb0aca1494013893d0f5216a405b80a1040e2db2143c39f038e09c4143895f07c230c2143c497065a12242268af308c60ed42a484e718520ea41cf80a51202310c15583e100f60ff46a4813316362282138c3a9074e0eac1cf832d12ba09c4579895f0de2093c0e4893684e324fc1dc88f90db224740e4c34505562ce20e3c42307ba29440b48cd9063e071c45e8518838f050c222417f82862d820bcc3e30752354461f87f680cb0cd40038065074e044c0bb89210a2a1acc4998267101a24c20bbc215078e16aa089c32d0226251c42c894882270ea41cf832d09160ee419b8b67088e11344b78957034a242a032c32d000e09141d38381084a2be46d084d300ca0f3c1dc817714fe1b5c48c834905e62e7c06a40dd87be30fa037cc8f12c5010e22b84b11562270c0bc89ef031e115c2588ac2800f002c003401d9912044a003c00701ba010c00e81c7104e05fc037815881bb071c0bf801d000e03740e483490149072600e81c702fe037408b8043000e2494052835d006e2f7409c807b03920e9c4538ce9097a13ac1ec852f04e225b20e4c899039212f427583d90a5e24e4138c3f30542308a06ec117168a365c14380dd04e10a1e04383e9181d09c65858cd682ff001c368800700863554054821504e20eac0bf86f084e305fc4b541c7838e09c400381f484e3071c00e8271000e045c0218959050e0d74102828908ca152426c8a230ab20732144c0a5124a111c22581a50aed0a1e00382858f6a0e9c3ce4271838e001c36841c7800e010c0e3801d015a34da112c42d150d071e6b58043003a02b41128007008602a42a689590d4e1bcc10281c6844b010c00e80ad000e00741128d55068a159a112cd550d8629a409240a98ebe0eac334401d800e00740218711045a0564003801d00861c44116817f10620e7c10a881e803b00741128007003a08b412f800702fe194c1cf82150c85007600e82710086001c3af85d707d210b4399832d073e2be43ab83310d0a008c65b89eb015229fa138c043000e1d7c00e83e90e9e0ee4216873315fe0cb41738b1d15f1007600e8382844b001c12f8634803b001c1c0801d045a09cc138817f044a20c2139c7ef04be1882138c00704be04e409e80830ca908b6413825f0c9500761c08043000e1d7c00e839f0eae0ea41d5873b0cd21a141e18211186204bc60d401d8ebe1ccc19685d70e220e041f4842d02a61be409d8a8b066200744de80a914b60e7c65b86850ead0886110874107421d42110c39f074e1cfa10bc491055210c20eec1eb16d905fe244844d0a12152c232817f099507463cc83af0ce905be0b783308393202c58d8898828b0e0c0a282b302820cc456f41c582820cc450a419f8706085a0b2c4bf03ad043e124829b024e03fe06c81d6816b24fc1e28065884a073a02bc3c5127e0cc40a0838115ed010e021800700ca015c49286d1053a1b440528925001602d424b83470d0a07bc1e180ff029e0a3c087804e829f0a6c22b8119061a059402740ff87861a140a7804f051e03fa0a7c00b021f0464019895481ff05a40e28c30816b1b440528349001602d407f8cc90f3a202c49b891d12ba04ec0a788c481ff0e9c413896d114e1ed44a2821b12ba139205ac169030e0a4405a806d82d234ac24a8421164a088403640b588ba0c8418d806d8e1e0e5a02bc0650086001c02b806d0686125c1f482251652058407f406d870224fc1e281c9092a115c036405780ca02d4021800b000e0fa402b8197021e083c1688310821f125c0038d370de6340c087854c832f0e041c54057832e07bc24b80d1068a05c418687d3042a115c25884251586067c54a8ab703ba2e5c02b89fe832f0d141c087db08ae12c42128b02816b010c00386c31ac60fa465d80b506d6350205ac4970fa602d40b481d1032e007c26b85d283a305a41e18213041a0a5428c8813038a0742032c043000e08b40324217884a286a032c3e90016029449286d100ca099a08ac2170229099e1a482b103b108b60038043045a125c1a1822702c22ca4186897a849f25ac1d48910845b09141f4821f084a0e040e483e708e6042c1e2893f15fd088618e83ca843f10941c0833102822be210bc3e7054507f631c839f0c6d07d64138159874e202a02ec1f51249010e19a8159000e010c1f4805d03eb083c368813f0b290566003809b02e208f413484f30992010c1f481f502b2026c1d783a7007e0df421286d1022e29fa0acc3e906fa109448e88c502b224da0fac04303ea001c04d8171047a09a427984c900160df40fe809b07d20ebc36883a7022e) (ReplayFast.packedGroup 6 0x16c0c3828100fa2d7405b844700da137203ec90d0752259a02dc3310702109410f8af9067a36f2028c01d041e074c01dc01d00a200ec1bf809300b60534009807d0389016e00386be8077014400e805b027e00ea02dc19700ad014602d801d041e06f402880b5829a303409387e480a3024c1bf8171000e08f42e0819f141e10040b4818714160a440ef815d09a2138c10484e100a2047202dc05b048a001c05a8dbd0c762ee42b1853701ee04942d540b5848a065c05a40f7890203dc131815f105103de3278c990c99019614b824c80730f7c01c40438cce0f346554041845a1d7a01fc0650ec10076020803f003a010c037806914fa0e9c0b6872880df099409840698a4e172200ec03f0082010c53e8043007e010403483a7003a1ca4003803f0082015407b80ad01a500761d483a7073e00fc020804300d2001c02a842b003a05dc169401d917600744584069823e0e9c1cf8d07042a1cac034825f0c310156466872e808700fc3c780410e661fbc09a8273000e238446e83a700862312020c06f0082046c01f87e704c6186c0e388d900aa1aa408986aa80df010401f800711ad010603781c7023600fc02087eb089a21641e68bd08083053c03781c7023600fc13183a9074e0eac02086ab02aa05de02a88c0808329a430f84030b7601043094155874e18520a7c06f023600fc0a741518936158c2538362829f071c1d383a9029e31d445c8113115d053e45a81131181047e240849b0ab62c1c08f82630fc6239c3f5411f8c2e239c30f406f800e00fc08d87e904c618741d388bf02da232c1dc8bd1089a01bc46f411b807e237408d803f07520e9c45b81131189046e01f800711c10236046826104c6173a06ac74304c22012065c3df081902c6228816a80b70e040bf401d803a22ec06a801302422f7c02d80cb1b3a02c2041c1eb175500fe003803f02e2020c130811b011a20843b6811f040a09840b88bb910ce158c0b584a708ce2cf4194844701ba154208fc0d3015a07e208dc03f010609841328171073e047c196826104ca001c08d814f04c2129444d414f81ee078a08fc0d303f202b42f7411b894a1dba072c6bb0025020e01f8007010608b44b388270f6a04d410280430da202941a48117114e0a24232854909b2139c0e68559163502a603d80e4808708140b880a900860504361846714b2152401684d90399010e35d8043092a1f4a054c0ad1aa9020e01f8007065a0e9c08d80830da22494052879d10160d24102813508ce152426c8a19034205441ef8ab2810700fc19683a901520d1404180070236047c10284670a921364273814f1a6e081c3fe414f840a04d450c81cd034200b45ef8a590d861a9c155868d06b5047e2a682070f25046e0b8842d02a61edc5ad820515161074112408382e2001c0328083092e1f4c08d862904be1ff208dcc55008502a61cf81710dc6207c12f80ad0c85020e1a2838104f60854011833108560792021c17108560aac5f4826d023e010a032c82d04be194201fc00700ca00fc3af87590e121bdc13185cf0106197c356822106921c9c5dc80550ab61d6c58383dd01021d745e58347015102065dc855d0a7613e404040a9846a042c55982810df9020e04180a902da1d2a054c3450e121d7c07b80a90eb503de1a2849507ba2ca413840a9890a126c2ae84e7089a01541fd82d50765020e05685b280ab046c5dc404187860d0c24b868503de020c0a78281197100fe19a8065007e01540e380a9047a055424d8563094e05dc02080f703a222240d2818516b9069622381a501090746054849b0237158c25381fc81ef02a424d855b160e158c253853703a21b3408d844d10b232e465583af08ca0cbc19380f70b3a166c48b8203096a15a43c4404182ee02a4020864704c6208a020c3850936156c5838563094e113442c8cb91956099c232832f064e03dc2d187a10b42080c02042678936158c29b844d19721e241408daa82ef02a424d855b0a26158c25386c702ee0c040fec44d197206162328281040234a20bbc1f904c6137431681fd139e191a0aac055007e044c0a1801280ab00fc03280071282121424d855d0a7613e441082630c8a1ebc02a8cf1114601bc49485151096099c4b28081992e112c1da843480df001c0bb4055800e121424d855b0a262c1c2b184a70a6e258c03782b7150a0cfc333844d19560a042048965129e0cf41da8155062500fe032800712ce00fc0e387b511fa1b4449280a5068e0d244538055076a2f345938ba080ab25ac2268489093e15c429d89e9022a25b201fc065000e259c0e3896b128a0adc0038967038e25ac11e844d00aa026c13484f30992026c0e3808106fa1b440688117007e29c45fa8a808103071c089809b02820cc469a86c3007e045c1618a6e80ab25ac4a2848f104e192c1c082870da22494052892f06920cec04088a7043606141ea83db12da01540ec804d06a6284a143c17f02820cc457c8afb08b22b92138cbc50025044e155835881531214241894280cb001c032839f075202a41d3832d0226125c138874304420d1c18682210d5a2ee442c85630e8a129c1ee8ab308c6112c3a34271892e0d0c1388b2900260aac5f44271800e05b42e84113800e01941cf83a901520e9c19681130e7a2ee41dc85630142129c2c14113800e01941cf83a90152))) (q (ReplayFast.packedGroup 6 0x434093810f18de2772087c11706320d8403c801701720434106810f02c6117a087c3190a320404081827d041e045c1b08213004a36bc03c8017017222b40868393021e0584094836d0931043e0b481c0821b005c0864079822e0c6428c81010206037c01282f5041e084c6d7800b01ce026c0688171000e01e40878195031e02bc1ff811b15a62a945228b7114a5046e54781090143366c19680a1108d043e06881170632146407381030202009417a8079013605c4087811b023a260c4c0897d023f05d45b78b64823b04744ca899b13322d9421384c8823b03045b289a916e2269208dc9c513aa262c5b8899c821f045c18c851901720344073810302020d8401282f500f2026c08789bb03222792087c0d1021e0644086410f937226dc4bf89970e2e268a086c19b18c60df203cc09b0312062c03c40f181822d9203cc9e500f22d944da4079899212ec4ec8991133e01e404a40c1898e130426484bb00f203c4060835f01ef0e141e240c58232013a01ac007018a00d407b8257107a0ea442240fb981a32b4107814d089e052a07bc035116e0ea446e40d5822e03ea01ac0c5000e035401a81c101921a7446288dd07560e7c35b88d5022e021c21c40d581aa001c06280f704ae1aba07bc6b501ab002c062811300d1034e35d8117010e2964019814318f503260038d5f000e213412a8620818b002c00387bf0fde096c12e80350dfe0314064811300161ac2064c00b0fde19ec01d85e903fe09da062c0d10016182a05dc44d091a2c1c2998c8f04820dda05bc283086500ee107814d007502a611f828318ed02863df813b0ee901a6050800700d1028613080070e2501be00387be80d3213439982530fdd01963918b330e210176141861080af00340dd405580aa01a44384055803a1e0c006806f1075007600e808d0d3621e406480650f06002c3e883a710c6015c02e8055015102761d3886280cb00741508065013a21ec046869b05be30bc192816710fe0f8c04fc1af15650076046869b05be007204ec9f10556261a049c15b195502361d58878810b0a9460a8c1707e501be44081a30896213443c832d08c6112c2a4854709f214ec5838c6117c633b423683b5076e21a413a8ceb10e101b600587d080d30e7c43c4065888e112c2268881180a21fa02ec2a1055621ec09d8a010a6213b458d883b07560e7c02b869b1b2621c202bc02d05420aac17b884d10f60cb46038491162621fc44081a10571015643c87830232044402a802d16e6015c15082ab109a21ec196813b180e1604589887f110206840b9405797a60e7c43840558f0620ec43c81170222182402b8dbf01c6335c1ad82ab1642213443d805511020be404e4057823201ec06b805710f60aac0b7830280af21e409d8b1b09d614fc1cf8871068a0e7416f85571101015609d821b07b202f466b8d6507e213ea028c5e503461842020c0070a7900fe00588268047094c43c401d8192347c0ec40199af61792003c00b003a001c66a8019003a022c0034019800e00640118051007e00741fb8b43036a04ac2ca4019803210aa01fc01d000e335400e80070116001c00c8051003a10ac01183f7007e23f4156403f98aa024414c85948047007400c802304a22e340b2402380a201041be8d3300820df40038051003a006402a833100ae00fc01183d108de017201fc0190046007402880070082015402b833106fa034411e803f052a11bc0be8a77157629144f1818309aa000c04f403f803a001c0288041007e015421d805706fa034403280c50ea9019614d8331047a08442378249060a05f420a840f14ee2b4c52289e315f6005402c84d503d600145b6405d80d2188202bc00700a20444020801d00aa10ec14b829900ca043c0174055806e255414c81470b290106003803f07ba014400e80190082045c52c8b4504a202ec63c83510115010601f8007003a00640208381042a01b41e28d8f0662015c57b817d065a01ba01fc007011a0072003c019000e00fc02a83a700b900fe0038019007e02b4028c05100320b4c368405180a202141a28093044e104a049c01d00a2023600c842b19a9022e1f0814707f9021600c808480830234020408581a63552036c4dd127d014602880070a2a0064003816d007d0176408896680ab0354499403f8ba200fa028c019000e0144408874d07722ee42b184a700aa016e050832d0b05014600384b680330cd400c403b8b2a004a013c339009a06ca00cc05d0032016c1be801d00a2070c0a6803b02e206f409b845700da2ee42ad8b070ac6129c4a580270b4a11aa036cbb90ab62c1c0458cb880bb006402d891d074e251200cc05b003a014400c814d0369006602d837d003a01440e1814d007601b422b808500ba2f4400c8b5c81171134655801996060ed45488281013606f41078249158206340f080190a2d01b600e80510386257402d805d0936158c29b806d053a1b32036c44d197231cc5e88281076a0ef4124824d1776022c467405b803a01440a686bb0026016c47c83a91289016e0e1895d029a1aec0098141066204dc22b84b1066e0ee408682c315d22372028c05100b6001c425405180b6007401d8051041e0a4a02dc01d053a01460038515003a014410a80070b55014610781ca8077007401d814d02c21f9201dc03b003a001c107838700a2) (q (ReplayFast.packedGroup 6 0x68c04a4097800e009c07e885d0106069402c4083805e016402581bd061e020c141802711da00f42b8809709f208fa00dc00700361a2204cc02700960bbc59e4027804e002c0fa40918f920e9c3e1402780b2009c02581bd005e249418789f4804f01640138925013215dc02b80908133012c0d1821b01320252013c0270a3d0256225826f086613fc2348094812f25941d38930804f0164017804b037a2494187802713ea012c2bb81a3013e150c27f8cfd012d027e2bb89f50aae012a04cc283012f001c4c34027805e016449286dd004d0246003801c804f016449283e7187e2acc223802f00b2249416f804b037a0c3c4fa821b024e07dc0978369025a009c609866d08e6040c125803d00a9009e492804b027630e400a8027091227e203cc727074e1c9202fc837074e20e202cc00b03f2029412b80070c81012e003804b00b201e402f83e7013d01e6017804b00b2009405280fd1251017e02f80fd130e12342bb809113ea0a0c03c80bd170613fc04ac5790b5d024601780c700f3261c017804b00b208e45f5811700f2024410581a7183502460df8553185d017e017804b00b2009402f885c81070c2444b4079805e044408c804b00b20e6c2d882db06fe0a6414b804f021207cc60d407798360a6411c405f805e012c02c80250a3e002c2c74059850a001c3bb80fd0f36095c48f889a80af0374223803c80a7112c34f89f6809724940038891109d00f62468283094215c427c8cfd05d22e0a017c6d1000e1a42012c1471882335401288c3006e356c2ca86bb053208e404883e107fa15ac0d6812d085600bc067855519a60bfa017c89319dd00960a381af1ab5005e0d681b90019005600b8025002a22ac01e802f0352082c13e80ff004a00f4017820b053500be0128015115600f4471802f0096030c13e896b1b4206c4196845b007a00544558025018609f40d88007024e21fc2588aab15ae091c524402f804a0054455803d12d60e7c4af8801018e11ec5f5802f0b160f040274025802a22ac01e800710fe0a04145848d004a25c40298975096216bc2ba84a712d632bc47140538362032a012c01511560a2c01e802503620f9c2064025802a001c43f848d0502002c4188975096216bc2b8852b18be16bc2ba84a717b22fc411b8c6c802b00f400a8053126e25ac1d48d8f1221005600a895f073e25aa00ac015126e015c1a28115049d005600a80590456015c003887f091a0a0c02f84ff004a2e0c03d8c671acd017e2bc84a109460eb422383b51a2e2442012c971000e21fc10e8025007901661d786f0804b13b427f8231004a33f202bc97112ea0f64003887f043a12c42468283094215c427c853b098621bc19c82d7071a257c1ce80bd16fe0052029c3a712d500f601e8017802e1bc201ec24f12d60e7c1d3895f126e00f41a28114807b1eec003887f12ea003445584b1005712340544025834204cc09c81d5041e1d8a00bc3ab12d5005600588308023001c3d8400f84c21f12004c3150a8a15bc0fd8008800b094c12d881480071d3c12b8704800300140ca8017031600041068213022e00d428883b50136083c0018295001e00445a18813016600542238bd1014900561af82cd01a205c42e98425177e015c15682ff01b600f400a8a6314ba03d450f4015859629d45108a6514f6297c12182ba80232124043837c801f29c44d882cb14ed001608b80350a2200040018429136a29fc0c4818f015e0a545308a5b144e282403b8a668007000c03c40018002065428880050312063c04d80d1151e2abc0078195052a2b6a007caf901da047a002c00b041e00d42888001032a06240028305031e026c06880af1a120a541248011142e002402f80a1065a2a24541858d03ce2db2004ca2d1551001608b8511032a063c0c4820f001614640818101117a037c0578d0902122be40508a8e8007063c0ca820d0426144400b820f0049000614a80350a22026c068817101060c1418e8321000a003c02c801501da041c02984c9098a00040018009097612cc0f58095021e292200ac005001e020c190831d022e00d42888017013603440ab80ab0166021c1be835f023603ac51882cb145d00160418321063a0c1408b820d006a144400b820f0136034405980b9002a021c1be835f000a279c4f089d5017e00ac0f580db12ee2db2002c01500be03040758b650992131425d80970132001425980e70486055a073c1e903d626fc0c58148818326244c9898300560772041c117041a084c01a8511002e026c068820f02e20d8402780e7020201e405c801506fa0d7c08680f1023602fc02f8b65098a03044c480831305030626484bb01320304121899a817f27544c5899d01e602fc4e5826b1a9d046e0b8805300b2000c00481070992131425d8521021e28c40418a42821f0b2c5148191147d03c60ab80f100a6016400181070992043c25d82cb012a2902087ca4901822952078c9e7132603c44d0410d822e0834109804f01720d841be836706da005c5ed8cff07ca2b7201ec995134e26a4079897c804b0c7402783610202009401e8d09106901e608b854f0171005e08b809b041e084c0b883190a32040c08080251b5e0bd403c8017017204340c58035002e31bc16089c103e220cc164410d822e0c6428c8079002e02e4080802505ea083c1098daf06c2) (ReplayFast.packedGroup 6 0x1df41578c0d00fd036624983430142001c031835701b6044411c80d881b7028406d88650d0a00dc108816481b7124c1a1800700c60d5c0708b1506e2036a070c3430142001c0318beb06ae2c8c58e80db985e03661578cd5089e10aa031c06301af0284075408b81fa027a031cb4300c60f9407680d680c7001c1aa808b03820d540508beb00c60cc45a18343003e03cc4ee836f165204a4670807e81af0d0c24986a50246221a031c03702de281a00fcb2d003e018c07040a181b2035c06d8b43000e03b4050829a81e710941ac842a81e30ea432540d986860d6c5a1800701e203cc15780d9029a01fa06cc1db03aa03646d340f3968603b2066c007035608ec06640f1806e2f7414c816481df2ca41f3866081db083c03f40eb845212aa023c0470665039e1a28bd30f9e0e72069c00710f5033e1968034801f001c00788688197184400380cb0bf1027e03280b5002100a604f800b019600a4067800700ca02d42ec40cf89ce13e429d80cf034608fc01383a9073e001c07e85fd0bfe002c301834500c20b5463040cf800e0eac0de842f019616e400685f88197095c005806081930a0c25440c1865a122c1dc8af28173114c6d840b7800e1432034c00b00d21bfa025c04b015e02dc4118827000e1fec3e4404b904e001c07e8821017205ac02581b1181a102a05bc827000e03f441080b7009502e6003804b0172208441380c10e12070c606882303422d42060cca5104d02e607e88268097209c01cc039000e012c3e4882104ba17c401380d303fd00e60258821017219f434080390182032205cc0cb000e1db43e480b902d6033c0578d0f01bb0a0c04a40cf818202e605c826d0846102a065c04b10410326057876d004e1a040b581a318a20b5c5dc855d0a762f02060c02702d602e43b68481001a19f40a88867104608144158708817302ec69380b90d0602ec1d887f4817302e43fa80bb8556009a05cc48105d602ec05c8d4c817f001c20540bb8176004c1fb82a10fea12043f386d510b2107c41182b502f6105a05dc7f507be120421e80b9888e31243f340b78386102a059c34517a6308c4f980db0b0901060208008815f001c41c800b0fb2095c45340a9800e327203cc00710e101862fb80a90be6018405280790b8902ae2258d1a81530fa404c40798bd201e42b184a7022617b4054844701f203741d085ee8153118c19685f0814b05c4032408f800e1d94047816a812f094c40f408f84a62202042c007110101fe005806580ca01fa041c0150e9e0adc399406d8ac209e201ec44b007900c6003806c8013026c004803080cb026c018c00b00c90026005809b010a20b404180a5006200242118015011e001c3e8848d104e0cb457983b7103e0c3c04b40098016026c042882d0012020a052c00b0fba020c04d8085105a0294004c009002a20ac01340a58016001c3e88283010a20b404d808f08460054038832d104d021604280838016020a042c00b010a00c469b8827061e32d2042c00b010a020e04183a9104d0216042800700161f443ee8827073e00bc40f4085800e002c3e887dd05060874018816b18d60f6422584328063002c69b820f000e021408c803105360384050cb8503ad021600580a10fba002c413809b016a20b410780070fa2021400a80bb089a0b3c2a381331a5e0292042c00b104e026c05a882d041e023c042816b07b2112c09e8573026602962ca8082810b133c1858bb5026600dc2238085010502860058827013602d400387d1091a0a0c05080a5011e0cb41cf83bf103e111c6028d5d028a06ac1b48cba814b026c05a8015084a0022050c00b013602d4416816b000e1f441418827041e12342d7844b0aea2f6425381a1183634bc041403f93d2332c5a34009880200fc02a825d00161134004808f065a01c2004c05504ba002c12a87ef00aa090c01f832d149e0024523403f80aa024412a825d007d0246003864b05da002c2f84055800e024402a8879000e098c00587c8813f002c04cc00701fa1ec204bc3ab0101015604883a9004e025c02a83a9123e22ec0414055804e02441d48097003b0e7c1d583a9000e020442b887110f60154005801d006e01944408ccf026604f404740978122001c13180fd0732001c48f88bb0f8102460038601004e182407e8603075222ec2fe408f81921fba041c0071a861ff2032c0070b8e328c00385c700c90206040825504ba002c3454081800e1a6c131800b0cf101fe00385c70bee1fb430440798936001c24385e680bf001c42d800b1006095c49740598346087405b4023904e008c3af4057907e0f1201ec3d9006e36641928216805f0b7c141803d088e345c22083b503422d2c5c98cfc804f001c017800b0fe2023c013404b800e03f2017c00700b2017c013807f05be0f8c6028443088e068424080811812002c24d855d09f200bc04c832a805f00bc02581bd061e015c1298cfd00f1020602c805f00fe3014223802701fa020a03fc02701fa01fc04080838106217203fc0270016112c077405380a621d202fc02f00b2012c0de830f004e001c04b800b013e017c04880a107be0b7c2408ab3020a0e6c0d080bd00fd028600380970103027c017804b037a0164013830f0016024402f808110c1027e02c80270016095c02bc02f009606f418787d70506015c10e816b012b)))) (q (q (ReplayFast.packedGroup 6 0x26005800f003600440138013029a002401e8a3703fe02440148606807b002412b806103fe28da00dc027001e00441ef814304e1003e005800f0902004401a849b0ac6156c2538b07003600f434a8257017e001402d83b5077230ec001834717de2f2c32d83b109d100f6008800b003605ac240849b0ab62c1c2b184a7001e00d405f805b076e0ee41da801700060d1c5f78bcb0cf9006e005803500360e3a007c00b090200d4007849b0ac6129c34a8b8900370cb405f400f8016004400d800f007a0aac0598055002d00f600584e90022039424080351892111c0908d4c801f0014007401b80160e9c05f4011801603f400880fd00d601b400d804f004e00f4000801704ae03f41cf8872800329640438b43022e0c3c5e987cf176e000455c829a80db006c03681ff004d01b607e86be8037006c07e806b809e095c0ce401b809e002c07e801b013e095c06a887307522152027c0fd00161f2c24380350936158c253804b065a0e3c42c846302d620a42238178807b002c00d402d843a037200bc017000e00b401e80fd10da21ac428804d8226009a01ec257005a002c00380fd103200d4005804b065a216401387f31056206a016c005009a002c38340179ac6005c4ad802d011a0094006802d12c2112c046801712b600943d688a1000e00ac438402d802e256c01683df000e002c438881f007a0fe4556403d87be01a4013402d802e02ec4ad4017802e14ac01688a1007a01ac15083ed07e60f54099804f05c61eb2035c03d005a2284046806b0f5a00dc503830b00ea05ba035c035007a00b445080170a5602340278bd707e6005415380b9124e325440f8a23001201ec00c88490dde1584208403d805a2284046808b12c100b600b853b011a00b44b08557007a1eb2016c01709f2139c295808d006a00b43d6804f07e60a841538927192a207c5118007001201ec438801918ce2e0a027c13b009d00b6035804f026604e4016875680d7023401b8be707de0fcc40f83d505422c6c03f8072805b023401b8cce802f1524046806d002e00f45038961064a118c2238c56802f005c45085710f5a002c40f821b005a01e406e80c900d62582016c8a1103e1eb404681a1000e0024438801919fa13f426d8c65004e00b452c406d802e2284150806d034202543d6804f140214a400384f719fa21c204ac06d011a00f40d7896080db0a842a4808d00da1eb401b803d03ae2584100806b08c901b600b88a10ae202ac4b0806b019201e200bc549011a025404b8017005a00dc17b87ad001a14d415081a11626013e005881e802f025c04e808d1b32258400b8c2100da06dc04d804e80db023404b809d1b322584610801712f21eb41f4806b08ca080404d806d014e013c23c842508aa10fa00bc9790f5a0234022801707ce08a4035840d1a762cf43ab409d85420c945888b8908c6301c4b08447174a005204bc08d0a5a003400b8096813704446624097811a01ac231832516a60bec16e880e80d7111c226806a812b02342b88549012a1eb4006812108220a0464780150b96111c2508b3d091a1d5c6788870812b023401b803d12c206c4185820108ca111c2e5408d800e355404682570b2502360058680811700f40064081854e00d203fc1ab1962075a039c07b00e501be043873080d322ec5e2814308550196114827e80a3028c03440398096009c1d483ab073e1fe4343881b05560d14280803880630edc6634005801605c4032800504b200c403080ad00a101ae6ae801480cb00c4025800504b600c40ac4051800a096c0188d36800b002c002803100dd0016002803184c20192002c17100160144196800500d6001c018848109360e3c2b1855b02d6129c583805b0772000c1a38bcb075213a2035c171000e002c00d87d100cb08ac0b880070046001c129825f0c1202741298171000e0194056869a80cb2cfc0b880070756008a02ecb43004d00160028171073e014202ac39f017d014600380bf10f10016028825b00160012028c00710e2098400587c6809b001c13082570e35003e05b8702800b001c04b88708007003c0028002801f001c0078718807f002400cc64b00320ea43144019857a00fc328804d04461954005803d001a00640288538807f013432a800b00c20af401285e5001a032c10d809500ba00fa026c0f10c52009c325839f0c860d141f3804d0216370c0968ab280830f8c559403f800e182201dc2dd03da10f201cc00900c100760058009803a095412e8008803b00e4131809b00ca015401d801508460074020403b8072098c003807f1076026c032803b016a02a401a80070802010401f80c107520e7c1f0806b110101fe003803904c6026c032803b016a00d420080630102010400680c107520e7c1f0806b90d2215c151887080c7001c046403b8136100421280548073012c0038039075619e201cc063000e1bec04d80550012026401d84230f7e1f3442c832d0071018e04d80a4803f028400f80e3006e2d0c00380630142007c00580e3006e2d0c00380e70116358a031c0fb00fd007e00f806306860d5c06c849301b6336c035401f81b2001c5a180a10686007c03180d707ce08cc1ba847501c207042128a6b00fe03b419880cd18350386003806301b20fac0a380fb118d036e1a1849301dd0366031834306ae2d0c06c8b29061a) (q (ReplayFast.packedGroup 5 0x1a401b80cf076e12340188337002a111c1f186ec806f012c01b40398072037c00d8087004d00e608b801a806f007c032800c804b0444062401f80720e7c044839f000a01ac1078025001200dc00f8c1b0002017c0d0808100cd00de0d8803718360a541724025807200940464039809603aa00fc039003e00dc0128a59070203dc04a8aff027e10b2027c08f009e08fc045402b80560122046c39f01130e8c03c402b81f200aa014c03f005100d6163803480ff0c9c01a407b856e00d2031c3850791005e16f80168097031c00b4023800e008a021c39f009501060258041076a0edc1dc8017144a01fa020c04b006a0cb4663801507c60e7c00b8041068a042c249830c80570004039802b0085016e1d4806a8087001c036402f805e02340488027055627c40008345179e01ec225801b01121aec04f813300b6118c2a484e70462001c10c804280b70d145e78089006a0cb40038113004500be0058011011a024401780271ad20004225800907b200d402d8bd31a7a0a8424883ed0b4e0cb429482d7010a2c1c5db848b1791016e0468091005e35a4000800900f6016c04d8d9501d60a045fd8bdf01d21234021405b811a0244017800b1ad2000404f8009006a04ec09e8c0b00ea14c427682310432018a017c09d0012001c0218091011a00bc0008283091a03a2021c0610756010a009c21b0432016a004c00900250066004801880c7002403140238012008a041c009010500560048014813f002469b409d80121a9a04dc0090a9902660048140812f002425840958012355a048c0090d85023e00488688117002444e40858012251203fc009102901f600488f880f30024484407580121baa039c0090fb901b600487d080d700243af406980121ed2030c00910f1016e004883a80ab00243c1405380121cea027c0090f49012600487728087002434d4001804e0024021896d0dc20004022c00b004a365c008400180860024005808f00120214004896d0016011411e839f002e0044013800103fd01160218045001225b4013839f0752005c0e48912808b010c004801d00ba0062021c0090de5006e004801a807f0d1400b403d87c6011402481b70d2d00260038008807306b46ad4029872e005a009cd59002612da00dc01d0031004e00580d3002601f418788a9105a086c3db80dd005e25ca009c07d00160044003800501aa1d82008c099007d003e1f080688013009c0058011001e006c004882b1772158c2ad84a7160e004c0b5825710ee010c43e401380120044007882b09020aac005801304ae054401c401380120044007882b05562ee42ad8b070ac6129c240815100a5) (ReplayFast.packedGroup 4 0xa404a80f715de00d40494029804e005c01283e7020900660048015004e004401482e701ee2c7400c82a1180d00a600a80270022009404a8cc6804b005c0144021804e004416180210047000c011820f03fe00ba011c02700220b0c0108023022e00ba011c099002a0a6c140807080430054013801107020cc404c8ae500f601f41d480848007000c013801108560b0c0108005002a10ac0138011089a020c0288af1008e2b9a010c8bb004d000e00580150012009c00880050006008c0418198803f0e9403a4019802e0bea008c02f1686006a006c00d005d003e000806d009201cc0588058801b009c008801f006e00e400680c307be012c1558113001e00ec010803d051a0094031803314b208a400c8bed012a1e7a008c04b006e004404a802701ee007c006805f0062073c52c8181082200cc3244031803e0034020822b001200c409d804b002200dc07b80950072009c02e80c30326109414680b9007a0464019806f0f3e006202fc04b006e00c40208011012a002401c8027018603dc00f813b001a2a4c212828d017200f4019806f07022a3202ec153085a2a4a00ec01d00b90106020804a80bb07fc00c4041803e0034013800b00810046005805d0021012e00f800d011a012a02ac0cf00d1012e02580648063007c006800700aa))) (q (ReplayFast.packedGroup 3 0x2cec00481731446044442f400d800a00341cf80ae800b00bc0028027003a009c006800b000a001c001800f000200ac0098027007e004459c82ab00120f6417582a101a20de41a583ed16d614a427b804f0682124402a80cf00fe04ec16c8c1e800b000c0178015002e070c0024017805e0054013803f00220afa00ac045004d003e05c8016800b001402d80528007006c0068003002a006400083db0016009c008848908ae025c010804d001210940038499005e0354043800f143a004c11789f9152a0ce459440218046009a00bc011007e005c02b80248033000c01380210226004416184250012005401380110032) (q (ReplayFast.packedGroup 1 0x2e0c67e80bd034201dc0464001800e00340138011000a0254001839f00c201a4016881d003e0e8c000857100f213e41298b8319fa01ac05e81a11056) (ReplayFast.packedGroup 0 0x340138011000a0254003800b008600041cf8061103a0e942b8807509f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21695 : (runProg 6 (evenMask 217) (s21695,get4 s21695 0) p21695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h56 h63 h64 h66 h75 h81 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s21695 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5374,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1182,(R Z7038 u75 75),Z1182,Z1182⟩,Z2613,(R Z4806 u112 112)⟩,⟨⟨Z456,(R Z5504 u124 124),Z456,Z456⟩,⟨Z1553,(R Z7485 u44 44),Z1553,Z1553⟩,(R u63 (R u57 Z3019 57) 63),Z4944⟩,⟨⟨(R u71 Z746 71),(R Z5730 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7850 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3620,Z5077⟩,⟨⟨Z982,(R Z6751 u75 75),Z982,Z982⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z4093 u112 112),Z5218⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z5397 u112 112),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u121 Z1268 121),(R Z7197 u75 75),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2665,(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u28 Z552 28),(R Z5564 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1712,Z7607,Z1712,Z1712⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4969⟩,⟨⟨(R u81 (R u65 Z843 65) 81),Z5762,(R u81 (R u65 Z843 65) 81),(R u81 (R u65 Z843 65) 81)⟩,(R u71 Z2023 71),Z3756,Z5098⟩,⟨⟨Z1023,Z6778,Z1023,Z1023⟩,(R u62 (R u46 Z2354 46) 62),(R Z4593 u112 112),(R Z5278 u112 112)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5445 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1346 28),(R Z7277 u75 75),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2769 u118 118) u125 125),Z4879⟩,⟨⟨Z621,(R Z5667 u100 100),Z621,Z621⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R Z7729 u44 44),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,Z3443,Z5008⟩,⟨⟨(R u81 Z892 81),(R Z5796 u112 112),(R u81 Z892 81),(R u81 Z892 81)⟩,(R u57 Z2097 57),Z3808,(R Z5150 u112 112)⟩,⟨⟨Z1079,Z6810,Z1079,Z1079⟩,Z2438,Z4745,Z5316⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5469,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1409 28),(R Z7421 u52 52),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u56 Z2888 56),Z4913⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5696 u100 100) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1911,(R Z7810 u52 52),Z1911,Z1911⟩,Z3546,Z5032⟩,⟨⟨(R u81 Z945 81),(R Z5833 u124 124),(R u81 Z945 81),(R u81 Z945 81)⟩,(R Z2210 u44 44),Z3861,(R Z5181 u124 124)⟩,⟨⟨(R u7 Z1137 7),Z6869,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 (R u81 Z2542 81) 121),(R Z4777 u112 112),(R Z5353 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5378,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1203 u32 32),(R Z7080 u52 52),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2638 u52 52),(R Z4811 u124 124)⟩,⟨⟨Z482,(R (R Z5525 u100 100) u112 112),Z482,Z482⟩,⟨(R u96 Z1580 96),(R Z7537 u52 52),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u63 (R u57 Z3029 57) 63),Z4948⟩,⟨⟨(R Z781 u32 32),(R (R Z5736 u112 112) u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,(R u7 Z1986 7),Z3661,(R Z5081 u112 112)⟩,⟨⟨Z1002,(R Z6758 u75 75),Z1002,Z1002⟩,(R u46 Z2297 46),Z4215,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5403,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u81 Z1279 81) 121),(R Z7208 u75 75),(R u121 (R u81 Z1279 81) 121),(R u121 (R u81 Z1279 81) 121)⟩,(R (R Z2716 u100 100) u124 124),(R Z4857 u124 124)⟩,⟨⟨(R u28 Z563 28),(R Z5575 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1729,(R Z7625 u52 52),Z1729,Z1729⟩,Z3337,(R Z4991 u100 100)⟩,⟨⟨(R u81 (R u65 Z851 65) 81),(R Z5768 u112 112),(R u81 (R u65 Z851 65) 81),(R u81 (R u65 Z851 65) 81)⟩,(R u56 Z2042 56),Z3775,(R Z5128 u100 100)⟩,⟨⟨Z1051,Z6784,Z1051,Z1051⟩,(R u62 (R u46 Z2362 46) 62),Z4629,Z5287⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5449 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z7286 u75 75),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,(R u56 Z2826 56),(R Z4885 u112 112)⟩,⟨⟨Z641,(R (R Z5673 u100 100) u112 112),Z641,Z641⟩,⟨Z1822,(R Z7774 u52 52),Z1822,Z1822⟩,Z3471,(R Z5014 u112 112)⟩,⟨⟨(R u81 Z899 81),(R Z5805 u124 124),(R u81 Z899 81),(R u81 Z899 81)⟩,(R (R Z2131 u73 73) u97 97),Z3827,(R Z5155 u124 124)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z6816 u52 52),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R (R Z2451 u112 112) u127 127),(R Z4756 u100 100),(R Z5320 u112 112)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5479 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u28 Z1419 28) u32 32),Z7461,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R u57 Z2939 57),(R Z4919 u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z5710 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7826,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z3566,(R Z5038 u112 112)⟩,⟨⟨Z952,(R Z5843 u112 112),Z952,Z952⟩,Z2217,Z3868,Z5198⟩,⟨⟨(R u7 Z1148 7),(R Z6878 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2560,(R Z4787 u100 100),(R Z5357 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z1222 96),(R Z7143 u52 52),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2647,(R Z4824 u124 124)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z5538,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u96 Z1585 96),(R Z7563 u44 44),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u57 Z3034 57),Z4956⟩,⟨⟨(R u96 Z787 96),(R Z5745 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,(R u71 Z2010 71),Z3713,(R Z5086 u124 124)⟩,⟨⟨Z1009,(R (R Z6762 u52 52) u75 75),Z1009,Z1009⟩,(R Z2321 u61 61),(R Z4525 u112 112),(R Z5261 u112 112)⟩⟩,⟨⟨⟨Z287,(R Z5410 u124 124),Z287,Z287⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7260 u75 75),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2740 u54 54) u61 61),Z4863⟩,⟨⟨Z590,(R Z5655 u100 100),Z590,Z590⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R Z7632 u52 52),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,Z3375,(R Z4996 u100 100)⟩,⟨⟨(R u81 Z859 81),Z5775,(R u81 Z859 81),(R u81 Z859 81)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3783,(R Z5134 u100 100)⟩,⟨⟨Z1058,(R Z6789 u44 44),Z1058,Z1058⟩,(R u62 (R u46 Z2368 46) 62),Z4695,(R Z5293 u112 112)⟩⟩,⟨⟨⟨Z334,Z5456,Z334,Z334⟩,⟨(R (R Z1392 u75 75) u92 92),Z7387,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,(R u63 Z2836 63),(R Z4892 u124 124)⟩,⟨⟨Z652,(R Z5682 u100 100),Z652,Z652⟩,⟨(R (R Z1842 u44 44) u52 52),Z7781,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3501,(R Z5019 u124 124)⟩,⟨⟨Z908,(R Z5818 u112 112),Z908,Z908⟩,Z2164,Z3833,(R Z5165 u112 112)⟩,⟨⟨Z1105,Z6848,Z1105,Z1105⟩,Z2463,Z4762,(R Z5325 u124 124)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z5486 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7470 u44 44),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2955 121),Z4927⟩,⟨⟨(R u7 Z716 7),(R Z5715 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u46 Z1942 46),(R Z7832 u52 52),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z3582,(R Z5049 u124 124)⟩,⟨⟨Z970,(R Z5855 u124 124),Z970,Z970⟩,(R Z2237 u75 75),Z3882,Z5204⟩,⟨⟨(R u71 Z1165 71),(R Z6957 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2585 u54 54) u58 58),(R Z4792 u112 112),Z5363⟩⟩⟩,⟨⟨⟨⟨Z162,Z5391,Z162,Z162⟩,⟨(R u57 Z1239 57),(R Z7167 u44 44),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2661,(R Z4841 u100 100)⟩,⟨⟨Z518,(R Z5549 u124 124),Z518,Z518⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z7586 u52 52),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R (R Z3069 u124 124) u127 127),Z4962⟩,⟨⟨(R u96 Z798 96),Z5755,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u71 Z2018 71),Z3738,Z5093⟩,⟨⟨(R Z1018 u92 92),Z6766,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R (R Z2344 u110 110) u125 125),Z4559,(R Z5270 u112 112)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5424 u112 112),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7267 u75 75),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2761,(R Z4869 u112 112)⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z5663 u100 100),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1787,(R Z7701 u44 44),Z1787,Z1787⟩,Z3422,Z5002⟩,⟨⟨Z879,(R Z5784 u124 124),Z879,Z879⟩,Z2083,Z3801,Z5143⟩,⟨⟨(R u81 Z1067 81),Z6797,(R u81 Z1067 81),(R u81 Z1067 81)⟩,(R u63 Z2407 63),Z4736,Z5303⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5465,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1402 28),Z7396,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R (R Z2873 u120 120) u127 127),Z4905⟩,⟨⟨Z680,(R (R Z5688 u100 100) u112 112),Z680,Z680⟩,⟨Z1893,(R Z7791 u44 44),Z1893,Z1893⟩,Z3528,(R Z5027 u124 124)⟩,⟨⟨(R Z938 u17 17),Z5824,(R Z938 u17 17),(R Z938 u17 17)⟩,(R (R Z2185 u110 110) u122 122),Z3854,(R Z5172 u112 112)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z6854 u52 52),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u57 Z2512 57),Z4769,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5492 u112 112) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7481 u52 52),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2962 121),Z4937⟩,⟨⟨(R u71 Z733 71),(R Z5723 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1963,(R (R Z7844 u44 44) u52 52),Z1963,Z1963⟩,Z3591,(R Z5071 u124 124)⟩,⟨⟨(R u28 Z975 28),Z6743,(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z2241 u75 75),Z3886,Z5213⟩,⟨⟨(R u71 Z1172 71),(R Z7029 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2607 u118 118) u122 122),Z4799,Z5368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5375 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u56 Z1186 56),(R Z7048 u75 75),(R u56 Z1186 56),(R u56 Z1186 56)⟩,Z2632,Z4807⟩,⟨⟨Z459,(R Z5521 u100 100),Z459,Z459⟩,⟨(R u63 Z1566 63),(R Z7499 u52 52),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u57 Z3020 57),(R Z4945 u112 112)⟩,⟨⟨(R u71 Z751 71),(R Z5732 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7851 u44 44) u52 52),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3649,Z5078⟩,⟨⟨(R u28 Z987 28),(R Z6755 u75 75),(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z4095 u112 112),(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z5398 u112 112),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u121 (R u81 Z1270 81) 121),(R (R Z7198 u44 44) u75 75),(R u121 (R u81 Z1270 81) 121),(R u121 (R u81 Z1270 81) 121)⟩,Z2696,Z4849⟩,⟨⟨(R u28 Z554 28),(R Z5566 u112 112),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1723,Z7613,Z1723,Z1723⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4971⟩,⟨⟨(R u81 (R u65 Z845 65) 81),Z5763,(R u81 (R u65 Z845 65) 81),(R u81 (R u65 Z845 65) 81)⟩,Z2024,Z3760,(R Z5100 u124 124)⟩,⟨⟨Z1032,Z6779,Z1032,Z1032⟩,(R u62 (R u46 Z2356 46) 62),(R Z4595 u112 112),Z5281⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5446 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1347 28),(R Z7278 u75 75),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2770 u118 118) u125 125),(R Z4881 u124 124)⟩,⟨⟨Z628,(R Z5668 u100 100),Z628,Z628⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z7732 u52 52),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,Z3445,(R Z5010 u124 124)⟩,⟨⟨(R u81 Z894 81),(R Z5797 u112 112),(R u81 Z894 81),(R u81 Z894 81)⟩,(R u121 Z2112 121),Z3809,Z5151⟩,⟨⟨Z1082,Z6811,Z1082,Z1082⟩,Z2440,(R Z4749 u124 124),Z5317⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5471 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1410 28),Z7454,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z4914 u112 112)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5700 u100 100) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7813 u44 44) u52 52),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3547,(R Z5034 u124 124)⟩,⟨⟨(R u81 Z947 81),(R Z5838 u112 112),(R u81 Z947 81),(R u81 Z947 81)⟩,(R Z2212 u44 44),Z3862,(R Z5185 u124 124)⟩,⟨⟨(R u7 Z1139 7),(R Z6874 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2544 121),Z4780,(R Z5354 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5380 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1210 96),(R Z7103 u44 44),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2644,(R Z4814 u100 100)⟩,⟨⟨Z485,(R (R Z5530 u100 100) u124 124),Z485,Z485⟩,⟨(R u96 Z1581 96),(R Z7559 u52 52),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4950 u124 124)⟩,⟨⟨(R Z783 u32 32),Z5738,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u7 Z1990 7),Z3663,Z5082⟩,⟨⟨Z1003,(R Z6759 u75 75),Z1003,Z1003⟩,(R u46 Z2299 46),Z4295,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5404,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1288,(R (R Z7223 u44 44) u75 75),Z1288,Z1288⟩,(R (R (R Z2717 u100 100) u120 120) u124 124),Z4860⟩,⟨⟨Z583,(R Z5579 u124 124),Z583,Z583⟩,⟨Z1755,Z7626,Z1755,Z1755⟩,Z3353,(R Z4992 u100 100)⟩,⟨⟨(R u81 (R u65 Z853 65) 81),(R Z5769 u112 112),(R u81 (R u65 Z853 65) 81),(R u81 (R u65 Z853 65) 81)⟩,(R u56 Z2044 56),Z3776,(R Z5130 u100 100)⟩,⟨⟨Z1053,Z6785,Z1053,Z1053⟩,(R u62 (R u46 Z2364 46) 62),Z4631,Z5288⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5450 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1389 u92 92),(R (R Z7287 u44 44) u75 75),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u63 (R u56 Z2827 56) 63),(R (R Z4887 u112 112) u124 124)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5674 u100 100),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1825,Z7777,Z1825,Z1825⟩,Z3489,Z5015⟩,⟨⟨Z901,Z5807,Z901,Z901⟩,Z2136,Z3828,(R Z5158 u112 112)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6824,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2452 u112 112) u127 127),Z4758,Z5321⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z5481 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,Z7463,Z1447,Z1447⟩,(R u57 Z2945 57),Z4921⟩,⟨⟨(R u7 Z710 7),Z5711,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1924,(R (R Z7828 u44 44) u52 52),Z1924,Z1924⟩,Z3568,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u81 Z956 81),(R (R Z5845 u112 112) u124 124),(R u81 Z956 81),(R u81 Z956 81)⟩,Z2220,Z3875,Z5200⟩,⟨⟨(R u7 Z1149 7),(R (R Z6879 u44 44) u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2570,Z4788,(R Z5358 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z1225 96),(R Z7154 u44 44),(R u96 Z1225 96),(R u96 Z1225 96)⟩,Z2648,(R Z4838 u100 100)⟩,⟨⟨(R Z492 u66 66),Z5543,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R Z1605 u127 127),(R Z7564 u52 52),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z3058 121),Z4958⟩,⟨⟨(R u96 Z790 96),(R Z5748 u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,(R u71 Z2012 71),Z3716,(R Z5090 u100 100)⟩,⟨⟨Z1012,(R Z6763 u75 75),Z1012,Z1012⟩,Z2332,(R Z4527 u112 112),(R Z5266 u124 124)⟩⟩,⟨⟨⟨Z288,(R Z5413 u124 124),Z288,Z288⟩,⟨Z1322,(R (R Z7261 u44 44) u75 75),Z1322,Z1322⟩,(R (R Z2741 u54 54) u61 61),Z4864⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z5656 u100 100) u112 112),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z7641 u52 52),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z3382,(R Z4997 u100 100)⟩,⟨⟨Z864,(R Z5777 u124 124),Z864,Z864⟩,(R (R Z2079 u100 100) u120 120),Z3784,(R (R Z5136 u100 100) u124 124)⟩,⟨⟨(R u81 Z1060 81),Z6790,(R u81 Z1060 81),(R u81 Z1060 81)⟩,(R u46 Z2370 46),(R Z4703 u124 124),(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5457 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1396 28),(R Z7388 u44 44),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2863,(R Z4896 u124 124)⟩,⟨⟨Z657,(R Z5683 u100 100),Z657,Z657⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7787 u44 44),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3503,Z5021⟩,⟨⟨(R Z916 u66 66),(R Z5819 u112 112),(R Z916 u66 66),(R Z916 u66 66)⟩,Z2171,Z3835,Z5166⟩,⟨⟨Z1114,Z6849,Z1114,Z1114⟩,(R (R Z2479 u44 44) u64 64),Z4763,(R Z5328 u100 100)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5488 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7472 u52 52),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2956 121),Z4929⟩,⟨⟨(R u7 Z719 7),Z5717,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1951,Z7841,Z1951,Z1951⟩,Z3583,(R Z5052 u124 124)⟩,⟨⟨Z971,(R Z5858 u124 124),Z971,Z971⟩,(R Z2238 u75 75),Z3883,(R Z5206 u124 124)⟩,⟨⟨(R u71 Z1167 71),(R Z6980 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4793,Z5365⟩⟩⟩,⟨⟨⟨⟨Z163,Z5392,Z163,Z163⟩,⟨(R u57 Z1242 57),(R (R Z7168 u44 44) u52 52),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2662,(R (R Z4842 u100 100) u112 112)⟩,⟨⟨Z546,(R Z5552 u112 112),Z546,Z546⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z7601 u44 44),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4964 u124 124)⟩,⟨⟨(R u96 Z801 96),Z5757,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u71 Z2019 71),Z3739,Z5094⟩,⟨⟨(R Z1020 u92 92),Z6770,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R (R Z2345 u110 110) u125 125),(R Z4561 u112 112),Z5271⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5429 u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z7270 u52 52) u75 75),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2764,Z4870⟩,⟨⟨(R Z598 u92 92),(R Z5664 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1791,(R Z7723 u44 44),Z1791,Z1791⟩,Z3425,Z5004⟩,⟨⟨Z882,Z5790,Z882,Z882⟩,(R u57 Z2086 57),Z3803,(R Z5146 u124 124)⟩,⟨⟨(R Z1073 u69 69),Z6801,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u63 Z2409 63),(R Z4739 u100 100),(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5466 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1403 28),(R Z7409 u52 52),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2874 u120 120),Z4906⟩,⟨⟨Z683,(R (R Z5689 u100 100) u112 112),Z683,Z683⟩,⟨Z1899,(R (R Z7792 u44 44) u52 52),Z1899,Z1899⟩,Z3531,(R Z5029 u112 112)⟩,⟨⟨(R Z941 u17 17),(R Z5826 u124 124),(R Z941 u17 17),(R Z941 u17 17)⟩,(R (R Z2187 u110 110) u122 122),Z3858,(R Z5173 u112 112)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z6855,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u57 Z2518 57),Z4773,Z5336⟩⟩,⟨⟨⟨Z440,(R Z5497 u124 124),Z440,Z440⟩,⟨(R (R Z1496 u94 94) u125 125),Z7482,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2963 121),(R Z4940 u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z5725 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7845 u44 44),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3593,Z5073⟩,⟨⟨Z976,(R Z6744 u44 44),Z976,Z976⟩,Z2272,Z4031,Z5214⟩,⟨⟨(R u71 Z1174 71),(R Z7031 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2608 u118 118) u122 122),(R Z4801 u100 100),Z5369⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5376,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u56 Z1195 56),(R (R Z7051 u52 52) u75 75),(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R Z2634 u52 52),Z4808⟩,⟨⟨Z478,(R Z5522 u100 100),Z478,Z478⟩,⟨(R u63 Z1568 63),(R Z7510 u52 52),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u57 Z3021 57),Z4946⟩,⟨⟨Z758,(R Z5733 u112 112),Z758,Z758⟩,Z1977,Z3656,Z5079⟩,⟨⟨Z997,(R Z6756 u75 75),Z997,Z997⟩,Z2295,Z4103,Z5225⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5399 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),(R Z7199 u75 75),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),Z4851⟩,⟨⟨(R u28 Z558 28),(R Z5567 u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1724,(R Z7623 u44 44),Z1724,Z1724⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4972 u112 112)⟩,⟨⟨(R u81 (R u65 Z847 65) 81),Z5764,(R u81 (R u65 Z847 65) 81),(R u81 (R u65 Z847 65) 81)⟩,Z2030,Z3762,Z5105⟩,⟨⟨(R Z1044 u17 17),Z6780,(R Z1044 u17 17),(R Z1044 u17 17)⟩,(R u62 (R u46 Z2358 46) 62),Z4601,(R Z5283 u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5447 u100 100) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1349 28),(R (R Z7283 u44 44) u75 75),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2771 u125 125),(R Z4883 u112 112)⟩,⟨⟨Z629,(R (R Z5670 u100 100) u124 124),Z629,Z629⟩,⟨(R (R Z1816 u67 67) u100 100),Z7769,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z3469,Z5012⟩,⟨⟨(R u81 Z895 81),(R (R Z5800 u112 112) u124 124),(R u81 Z895 81),(R u81 Z895 81)⟩,(R u121 Z2115 121),Z3823,Z5152⟩,⟨⟨Z1088,Z6813,Z1088,Z1088⟩,(R (R Z2448 u112 112) u127 127),Z4752,Z5318⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5473,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1414 28),Z7456,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z4916⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5708,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7823 u44 44),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3563,(R Z5036 u112 112)⟩,⟨⟨Z948,(R Z5839 u112 112),Z948,Z948⟩,(R Z2213 u44 44),Z3863,(R Z5188 u124 124)⟩,⟨⟨(R u7 Z1141 7),(R Z6876 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 (R u81 Z2548 81) 121),(R Z4782 u124 124),(R Z5355 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5382,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1213 96),(R Z7105 u52 52),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2645,Z4815⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z5533,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u96 Z1582 96),(R Z7561 u44 44),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4954 u100 100)⟩,⟨⟨(R Z784 u32 32),(R Z5741 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,(R u7 Z1993 7),Z3707,Z5083⟩,⟨⟨Z1006,(R (R Z6760 u44 44) u75 75),Z1006,Z1006⟩,(R u46 Z2300 46),(R Z4343 u112 112),(R Z5254 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5406 u124 124),Z247,Z247⟩,⟨(R u28 Z1290 28),(R (R Z7225 u52 52) u75 75),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z4861 u112 112)⟩,⟨⟨Z585,(R Z5653 u100 100),Z585,Z585⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R Z7627 u44 44),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,Z3357,(R Z4994 u100 100)⟩,⟨⟨(R u81 (R u65 Z854 65) 81),(R Z5770 u112 112),(R u81 (R u65 Z854 65) 81),(R u81 (R u65 Z854 65) 81)⟩,(R u56 Z2047 56),Z3778,(R (R Z5131 u100 100) u112 112)⟩,⟨⟨(R u81 Z1054 81),Z6786,(R u81 Z1054 81),(R u81 Z1054 81)⟩,(R u62 (R u46 Z2365 46) 62),(R Z4655 u112 112),(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5452 u100 100) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R Z7288 u44 44) u52 52) u75 75),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,(R u63 (R u56 Z2830 56) 63),Z4889⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z5678 u100 100) u124 124),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1831,(R Z7778 u44 44),Z1831,Z1831⟩,Z3498,Z5016⟩,⟨⟨Z903,(R Z5809 u124 124),Z903,Z903⟩,(R u46 Z2154 46),Z3829,Z5159⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6835 u44 44),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u46 Z2456 46),Z4760,Z5322⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5482,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R Z7464 u44 44),Z1461,Z1461⟩,(R u57 Z2946 57),Z4922⟩,⟨⟨(R u7 Z713 7),Z5712,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u46 Z1929 46),(R Z7829 u44 44),(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z3570,(R Z5045 u124 124)⟩,⟨⟨(R u81 Z958 81),(R (R Z5848 u112 112) u124 124),(R u81 Z958 81),(R u81 Z958 81)⟩,Z2221,Z3880,(R Z5201 u112 112)⟩,⟨⟨(R u71 Z1158 71),(R Z6880 u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4789,(R Z5359 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5388 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1231 u120 120),(R Z7163 u44 44),(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2649,(R Z4839 u100 100)⟩,⟨⟨Z514,(R Z5544 u112 112),Z514,Z514⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7566 u52 52),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u121 Z3059 121),(R Z4959 u112 112)⟩,⟨⟨Z795,Z5753,Z795,Z795⟩,(R u71 Z2013 71),Z3719,Z5091⟩,⟨⟨Z1015,Z6764,Z1015,Z1015⟩,Z2336,Z4535,Z5268⟩⟩,⟨⟨⟨Z289,(R Z5419 u100 100),Z289,Z289⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z7263 u52 52) u75 75),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R Z2743 u54 54) u61 61),(R Z4866 u124 124)⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z5658 u100 100),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨Z1765,(R (R Z7683 u44 44) u52 52),Z1765,Z1765⟩,Z3385,(R Z4998 u100 100)⟩,⟨⟨Z875,Z5779,Z875,Z875⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3787,Z5138⟩,⟨⟨(R u81 Z1062 81),(R Z6791 u52 52),(R u81 Z1062 81),(R u81 Z1062 81)⟩,Z2401,Z4733,(R (R Z5296 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5458,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1397 28),Z7391,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2864,(R Z4899 u124 124)⟩,⟨⟨(R u46 Z659 46),(R (R Z5685 u100 100) u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7789 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3505,(R Z5022 u112 112)⟩,⟨⟨Z917,(R (R Z5821 u112 112) u124 124),Z917,Z917⟩,Z2177,Z3837,Z5168⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z6851,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2507,Z4764,Z5329⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5489 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7474,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2957 121),(R Z4930 u112 112)⟩,⟨⟨(R u7 Z722 7),(R Z5718 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1954,(R Z7842 u52 52),Z1954,Z1954⟩,Z3585,Z5063⟩,⟨⟨(R u28 Z972 28),(R Z5864 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z2239 u75 75),Z3884,(R Z5210 u100 100)⟩,⟨⟨(R u71 Z1169 71),(R Z6990 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2589,Z4794,(R Z5366 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5393,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u57 Z1248 57),(R Z7172 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2663,(R Z4843 u100 100)⟩,⟨⟨(R u28 Z549 28),(R Z5557 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u1 Z1663 1),(R Z7603 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 Z3231 63),(R Z4967 u100 100)⟩,⟨⟨(R Z806 u112 112),(R Z5759 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,(R u71 Z2021 71),Z3742,(R Z5095 u112 112)⟩,⟨⟨(R Z1021 u92 92),Z6774,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R (R Z2346 u110 110) u125 125),(R Z4563 u112 112),(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5443 u100 100),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1341,(R Z7273 u75 75),Z1341,Z1341⟩,(R (R Z2766 u118 118) u125 125),(R Z4876 u112 112)⟩,⟨⟨Z599,(R (R Z5665 u100 100) u112 112),Z599,Z599⟩,⟨Z1808,(R Z7727 u44 44),Z1808,Z1808⟩,Z3427,(R Z5005 u112 112)⟩,⟨⟨(R Z888 u17 17),Z5791,(R Z888 u17 17),(R Z888 u17 17)⟩,(R u57 Z2089 57),Z3805,Z5148⟩,⟨⟨Z1076,(R Z6804 u52 52),Z1076,Z1076⟩,(R u63 Z2413 63),Z4741,Z5313⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5467,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1404 28),Z7416,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R Z2875 u120 120) u127 127),Z4910⟩,⟨⟨Z689,(R (R (R Z5691 u100 100) u112 112) u124 124),Z689,Z689⟩,⟨Z1900,(R Z7801 u52 52),Z1900,Z1900⟩,Z3534,Z5030⟩,⟨⟨Z942,Z5828,Z942,Z942⟩,(R (R Z2188 u110 110) u122 122),Z3859,(R Z5174 u112 112)⟩,⟨⟨(R u7 Z1132 7),(R Z6861 u52 52),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2535 121),Z4774,(R Z5338 u124 124)⟩⟩,⟨⟨⟨Z452,Z5499,Z452,Z452⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7483 u44 44),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4941⟩,⟨⟨(R u71 Z740 71),Z5727,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1973 u118 118),(R Z7848 u52 52),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3594,Z5074⟩,⟨⟨(R u28 Z978 28),(R Z6749 u75 75),(R u28 Z978 28),(R u28 Z978 28)⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z4077,(R Z5215 u112 112)⟩,⟨⟨(R u71 Z1175 71),(R (R Z7032 u44 44) u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2611 u118 118) u122 122),Z4802,(R Z5371 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5377,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 Z1198 56),(R Z7078 u44 44),(R u56 Z1198 56),(R u56 Z1198 56)⟩,(R Z2635 u52 52),Z4809⟩,⟨⟨Z479,(R Z5524 u100 100),Z479,Z479⟩,⟨(R u63 Z1569 63),(R Z7520 u52 52),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u57 Z3022 57),Z4947⟩,⟨⟨(R Z779 u32 32),(R Z5734 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u7 Z1984 7),Z3658,Z5080⟩,⟨⟨Z1000,(R Z6757 u75 75),Z1000,Z1000⟩,(R u46 Z2296 46),Z4213,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5401 u112 112) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u81 Z1276 81) 121),(R (R Z7200 u52 52) u75 75),(R u121 (R u81 Z1276 81) 121),(R u121 (R u81 Z1276 81) 121)⟩,(R (R Z2714 u120 120) u124 124),(R Z4852 u112 112)⟩,⟨⟨(R u28 Z560 28),(R (R Z5570 u112 112) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1726,Z7624,Z1726,Z1726⟩,Z3335,(R Z4977 u124 124)⟩,⟨⟨(R u81 (R u65 Z849 65) 81),(R Z5766 u124 124),(R u81 (R u65 Z849 65) 81),(R u81 (R u65 Z849 65) 81)⟩,(R u56 Z2036 56),Z3763,(R Z5108 u112 112)⟩,⟨⟨(R u81 Z1050 81),Z6781,(R u81 Z1050 81),(R u81 Z1050 81)⟩,(R u62 (R u46 Z2360 46) 62),Z4603,(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5448 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R (R Z7285 u52 52) u75 75),Z1358,Z1358⟩,Z2825,(R Z4884 u112 112)⟩,⟨⟨Z635,(R Z5672 u100 100),Z635,Z635⟩,⟨Z1819,Z7771,Z1819,Z1819⟩,Z3470,Z5013⟩,⟨⟨(R u81 Z897 81),Z5802,(R u81 Z897 81),(R u81 Z897 81)⟩,(R u121 Z2121 121),Z3826,Z5153⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6814 u44 44),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2450 u112 112) u127 127),Z4753,Z5319⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5474 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z7459 u52 52),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z4917⟩,⟨⟨Z705,Z5709,Z705,Z705⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7825 u52 52),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3564,(R Z5037 u112 112)⟩,⟨⟨Z950,(R (R Z5841 u112 112) u124 124),Z950,Z950⟩,Z2216,Z3866,Z5197⟩,⟨⟨(R u7 Z1146 7),Z6877,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 (R u81 Z2551 81) 121),Z4784,(R (R Z5356 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5383 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z1219 96),(R Z7124 u44 44),(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2646,(R Z4819 u112 112)⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z5535 u112 112),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u96 Z1584 96),(R (R Z7562 u44 44) u52 52),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u57 Z3032 57),Z4955⟩,⟨⟨Z785,Z5743,Z785,Z785⟩,(R u71 Z2007 71),Z3708,Z5084⟩,⟨⟨Z1008,(R Z6761 u75 75),Z1008,Z1008⟩,(R u46 Z2304 46),(R Z4495 u100 100),(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨Z268,Z5408,Z268,Z268⟩,⟨(R u28 Z1302 28),(R Z7258 u75 75),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2719,Z4862⟩,⟨⟨Z587,(R Z5654 u100 100),Z587,Z587⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R Z7628 u44 44) u52 52),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,Z3373,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u81 (R u65 Z856 65) 81),(R (R Z5772 u112 112) u124 124),(R u81 (R u65 Z856 65) 81),(R u81 (R u65 Z856 65) 81)⟩,(R u56 Z2049 56),Z3780,(R Z5132 u100 100)⟩,⟨⟨(R u81 Z1056 81),Z6788,(R u81 Z1056 81),(R u81 Z1056 81)⟩,(R u62 (R u46 Z2367 46) 62),Z4675,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5454,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z7292 u52 52) u75 75),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R u63 (R u56 Z2833 56) 63),Z4890⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z5680 u100 100) u112 112),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7780 u52 52),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3500,Z5017⟩,⟨⟨Z905,(R Z5817 u112 112),Z905,Z905⟩,(R (R Z2160 u44 44) u58 58),Z3830,(R Z5163 u124 124)⟩,⟨⟨Z1103,(R Z6837 u52 52),Z1103,Z1103⟩,(R u46 Z2458 46),(R Z4761 u112 112),Z5323⟩⟩,⟨⟨⟨(R u71 Z367 71),Z5484,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7469,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4926⟩,⟨⟨(R u7 Z714 7),Z5713,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u46 Z1933 46),(R Z7830 u52 52),(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z3581,Z5047⟩,⟨⟨(R Z968 u67 67),Z5853,(R Z968 u67 67),(R Z968 u67 67)⟩,Z2223,Z3881,Z5202⟩,⟨⟨(R u71 Z1163 71),(R Z6883 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4791,(R (R Z5361 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z5390 u112 112),Z141,Z141⟩,⟨Z1235,(R Z7165 u52 52),Z1235,Z1235⟩,Z2660,(R Z4840 u100 100)⟩,⟨⟨Z515,Z5545,Z515,Z515⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z7584 u44 44),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u121 Z3060 121),Z4960⟩,⟨⟨(R u96 Z796 96),(R Z5754 u112 112),(R u96 Z796 96),(R u96 Z796 96)⟩,(R u71 Z2016 71),Z3735,Z5092⟩,⟨⟨(R Z1017 u92 92),Z6765,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R Z2342 u110 110) u125 125),Z4557,Z5269⟩⟩,⟨⟨⟨Z293,Z5421,Z293,Z293⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z7265 u75 75),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R Z2744 u54 54) u61 61),Z4868⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R Z5661 u100 100) u124 124),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1773,(R Z7687 u52 52),Z1773,Z1773⟩,Z3386,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z877,(R Z5781 u124 124),Z877,Z877⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3789,(R Z5141 u112 112)⟩,⟨⟨Z1064,Z6793,Z1064,Z1064⟩,(R u63 Z2404 63),Z4734,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5462 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1398 28),(R (R Z7393 u44 44) u52 52),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2872 u120 120) u127 127),Z4904⟩,⟨⟨Z679,(R (R Z5687 u100 100) u112 112),Z679,Z679⟩,⟨Z1871,Z7790,Z1871,Z1871⟩,Z3519,Z5023⟩,⟨⟨Z926,Z5823,Z926,Z926⟩,(R (R Z2183 u110 110) u122 122),Z3839,(R Z5170 u124 124)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z6852 u44 44),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u57 Z2509 57),(R Z4766 u124 124),Z5330⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5490 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R Z7479 u44 44),Z1487,Z1487⟩,(R u121 Z2961 121),(R Z4935 u124 124)⟩,⟨⟨(R u7 Z725 7),Z5720,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1957,(R Z7843 u44 44),Z1957,Z1957⟩,Z3589,(R Z5066 u112 112)⟩,⟨⟨Z973,Z6726,Z973,Z973⟩,(R Z2240 u75 75),Z3885,Z5212⟩,⟨⟨(R u71 Z1171 71),Z7015,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2602,(R Z4797 u124 124),Z5367⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R Z5395 u124 124),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u121 Z1265 121),(R Z7195 u75 75),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2664,(R Z4844 u100 100)⟩,⟨⟨Z551,(R Z5559 u112 112),Z551,Z551⟩,⟨(R u1 Z1672 1),Z7605,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4968⟩,⟨⟨(R u81 (R u65 Z840 65) 81),(R Z5761 u112 112),(R u81 (R u65 Z840 65) 81),(R u81 (R u65 Z840 65) 81)⟩,(R u71 Z2022 71),Z3754,Z5096⟩,⟨⟨(R Z1022 u92 92),(R Z6777 u52 52),(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u62 (R u46 Z2351 46) 62),Z4571,Z5277⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5444 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1344 28),(R (R Z7276 u52 52) u75 75),(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R (R Z2767 u118 118) u125 125),Z4878⟩,⟨⟨Z620,(R Z5666 u100 100),Z620,Z620⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R Z7728 u44 44) u52 52),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,Z3428,Z5006⟩,⟨⟨(R u81 Z891 81),(R Z5794 u124 124),(R u81 Z891 81),(R u81 Z891 81)⟩,(R u57 Z2095 57),Z3806,Z5149⟩,⟨⟨Z1077,Z6809,Z1077,Z1077⟩,Z2423,(R Z4744 u112 112),(R Z5315 u100 100)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5468,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1408 28),Z7418,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R (R Z2876 u120 120) u127 127),Z4911⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5693 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1905,(R Z7808 u44 44),Z1905,Z1905⟩,Z3545,Z5031⟩,⟨⟨(R u81 Z944 81),(R Z5830 u124 124),(R u81 Z944 81),(R u81 Z944 81)⟩,Z2189,Z3860,(R (R Z5176 u112 112) u124 124)⟩,⟨⟨(R u7 Z1135 7),(R Z6867 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2538 121),Z4776,(R Z5352 u100 100)⟩⟩,⟨⟨⟨Z453,(R Z5501 u124 124),Z453,Z453⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7484 u44 44) u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z3018,Z4942⟩,⟨⟨(R u71 Z745 71),Z5728,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7849 u44 44) u52 52),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3596,(R Z5076 u100 100)⟩,⟨⟨(R u28 Z981 28),(R Z6750 u75 75),(R u28 Z981 28),(R u28 Z981 28)⟩,(R (R Z2291 u112 112) u124 124),Z4079,Z5217⟩,⟨⟨Z1177,(R Z7036 u52 52),Z1177,Z1177⟩,(R (R Z2612 u118 118) u122 122),Z4805,Z5373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21695 ok21695)
