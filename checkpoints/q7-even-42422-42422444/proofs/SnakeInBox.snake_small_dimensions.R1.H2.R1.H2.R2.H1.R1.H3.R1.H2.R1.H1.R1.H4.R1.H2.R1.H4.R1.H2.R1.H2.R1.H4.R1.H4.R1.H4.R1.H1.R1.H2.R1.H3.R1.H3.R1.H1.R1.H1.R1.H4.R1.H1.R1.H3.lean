import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s23627 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 954865386053599260) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 1117024663613931632) (lf 55528894275619) (lf 55528894275619)) (lf 118761216065672) (lf 15906480301)) (node (node (lf 81000834017446539126980612) (lf 1117021361723605032) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 1103486372243030036) (lf 792726454291169416) (lf 792726454291169416)) (lf 132506252353743) (lf 140753998954686)) (node (node (lf 46732801187861) (lf 9150548929844295155764) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030800529) (lf 134701986463792) (lf 132503030800529) (lf 132503030800529)) (lf 16711885015) (lf 3522881)) (node (node (lf 981886983952621714) (lf 963886880972783700) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516129) (lf 6125039693076896153626) (lf 516129) (lf 516129)) (lf 15772459235) (lf 1116978478555529244))) (node (node (node (lf 1335443) (lf 837768498012127272) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 16442900502) (lf 125906229469349) (lf 125906229469349)) (lf 1053962173263995074) (lf 140753663525040)) (node (node (lf 81605370723245044590002182) (lf 8486529189186280128556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053937981860438178) (lf 1103496268250480666) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14698602707) (lf 3211529)) (node (node (lf 99516339626117) (lf 9150620987438333214772) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557072917) (lf 134703731245130) (lf 3557072917) (lf 3557072917)) (lf 990912328639266970) (lf 3342673)) (node (node (lf 990878240020267148) (lf 1080989267377651812) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 909820590197129258) (lf 15235375299) (lf 15235375299)) (lf 130307497435301) (lf 1116991672695062580))) (node (node (node (lf 13221601413) (lf 1053942379637555240) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707747) (lf 1103490769484300296) (lf 100616656707747) (lf 100616656707747)) (lf 8707800064226900869260) (lf 2040053)) (node (node (lf 3288473609) (lf 918836590645182516) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 134700912721952) (lf 97318390243469) (lf 97318390243469)) (lf 9003002018649834406036) (lf 3162391)) (node (node (lf 100615985488019) (lf 8412670160794827784246) (lf 100615985488019) (lf 100615985488019)) (node (lf 855784546461073558) (lf 6124985642184786214924) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025195735) (lf 3375461)) (node (node (lf 12819095707) (lf 8412679184486756958292) (lf 12819095707) (lf 12819095707)) (node (lf 15369674949) (lf 936859780147445834) (lf 15369674949) (lf 15369674949)) (lf 135255434215590) (lf 1008923973335646294))) (node (node (node (lf 1188972292462395396) (lf 8265105207707556298792) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 2751782921) (lf 1103489670241091596) (lf 2751782921) (lf 2751782921)) (lf 13893198023) (lf 206716307046488)) (node (node (lf 1543675923) (lf 8855355988668131672116) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 1103490771497566246) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061571270) (lf 3309863)) (node (node (lf 118757994446984) (lf 9150593966940080570422) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015911276699) (lf 6125039689778361270292) (lf 105015911276699) (lf 105015911276699)) (lf 1585320401457315920) (lf 3457393)) (node (node (lf 1008894837821505680) (lf 8412724221582542372950) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 127008023044291) (lf 13282196226605860044840) (lf 8412471988117571960860)))) (node (node (node (node (lf 548875) (lf 9150503880653881835548) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 9150621011627589025888) (lf 55528894341157) (lf 55528894341157)) (lf 120410416455883) (lf 1648379043718479918)) (node (node (lf 112711552868493) (lf 9150395803058917769260) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 1103500665894404116) (lf 1400875) (lf 1400875)) (lf 132506252353741) (lf 2105585)) (node (node (lf 10537312403) (lf 1117012566435889204) (lf 10537312403) (lf 10537312403)) (node (lf 1080961229026295952) (lf 134702925938750) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1777877) (lf 3227975)) (node (node (lf 15944730714125) (lf 1080980471284629588) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 792721502327144480) (lf 1597507) (lf 1597507)) (lf 15504007363) (lf 1035920282332479528))) (node (node (node (lf 872488965) (lf 981883686087983144) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 16443277380) (lf 125905692565637) (lf 125905692565637)) (lf 42336231399437) (lf 1153054011597390000)) (node (node (lf 1695889) (lf 9150666019036560490540) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 1103473178908606496) (lf 1417261) (lf 1417261)) (lf 14698569875) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 918836590779400246) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566751380) (lf 134704133898320) (lf 134152566751380) (lf 134152566751380)) (lf 14832853197) (lf 3473749)) (node (node (lf 2214846487) (lf 1117019163908309094) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 909823888732012592) (lf 55531042086981) (lf 55531042086981)) (lf 9003074083391570215076) (lf 1008906381149601846))) (node (node (node (lf 73735) (lf 1080966176425508904) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 1103503963624030216) (lf 127005875314855) (lf 127005875314855)) (lf 1695823) (lf 2040055)) (node (node (lf 9731940489) (lf 1008908583192756276) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 96768029491236) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1761367) (lf 3326231)) (node (node (lf 10134659209) (lf 981902378725457974) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974220062870) (lf 6125039685380314759180) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101321423) (lf 3506533)) (node (node (lf 14966841503) (lf 1035947775290556500) (lf 14966841503) (lf 14966841503)) (lf 117111747289221) (lf 1108012517094375590) (lf 126458467762187))) (node (node (node (lf 11342585993) (lf 9150548923247225389096) (lf 11342585993) (lf 11342585993)) (node (lf 7046766629) (lf 114358605185036) (lf 7046766629) (lf 7046766629)) (lf 1712209) (lf 140754200461528)) (node (node (lf 10403094675) (lf 8265096207105371308084) (lf 10403094675) (lf 10403094675)) (node (lf 7583703087) (lf 134701315375142) (lf 7583703087) (lf 7583703087)) (lf 9076798002144061472918) (lf 3391789)) (node (node (lf 87421711769747) (lf 9150611981338590085174) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155389082) (lf 855765300040679444) (lf 104466155389082) (lf 104466155389082)) (lf 123710025212113) (lf 3408249)) (node (node (lf 2886000675) (lf 8855464093750886432854) (lf 2886000675) (lf 2886000675)) (lf 13356277897) (lf 129758144315562) (lf 9150359765465805717532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150611967044938924060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905424130211) (lf 8855473108646722584676) (lf 125905424130211) (lf 125905424130211)) (lf 129207314784459) (lf 62129856913457)) (node (node (lf 112711552966797) (lf 119859251085356) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 1103469879702585366) (lf 102815948431523) (lf 102815948431523)) (lf 15101206673) (lf 17248952545)) (node (node (lf 117108525670547) (lf 8855446060660679245876) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 1103503967650562116) (lf 12148170915) (lf 12148170915)) (lf 122610379350219) (lf 3293515)) (node (node (lf 1279039888305586188) (lf 125358956822628) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277955) (lf 972865487422292000) (lf 13356277955) (lf 13356277955)) (lf 8634112179769926238370) (lf 819754097288069172))) (node (node (node (lf 4630618117) (lf 1053941280125911080) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 2007150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114912724082885) (lf 2007219)) (node (node (lf 1433759) (lf 7896026217641687826484) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 1103490771094913056) (lf 26941055082509) (lf 26941055082509)) (lf 186922882998340) (lf 3326221)) (node (node (lf 10256777044238822162438) (lf 1026922981836488758) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309031) (lf 14496366680) (lf 4228309031) (lf 4228309031)) (lf 15101304989) (lf 3408215)) (node (node (lf 4228112407) (lf 8486466156383682871372) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 909831585313407038) (lf 14295802051) (lf 14295802051)) (lf 61029942616103) (lf 1116992772206690358))) (node (node (node (lf 1122439) (lf 8855355982071061905448) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 1103463281961631756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7449747535) (lf 2023655)) (node (node (lf 10805715081) (lf 1080966177230815284) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 1103492970386636836) (lf 4228243499) (lf 4228243499)) (lf 1540282755513507910) (lf 3440925)) (node (node (lf 10805747849) (lf 8855401025763917086774) (lf 10805747849) (lf 10805747849)) (node (lf 450601) (lf 7969759128750899150860) (lf 450601) (lf 450601)) (lf 14967070879) (lf 3457383)) (node (node (lf 10625756950164884652048) (lf 9150593983432754987092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12027736546106338197510) (lf 66528037642343) (lf 1117015861950873696))) (node (node (node (lf 106507) (lf 8486511172588747358248) (lf 106507) (lf 106507)) (node (lf 57727649128457) (lf 9396092940) (lf 57727649128457) (lf 57727649128457)) (lf 12396644407632502292496) (lf 2007277)) (node (node (lf 12013723795) (lf 8855392017465150701620) (lf 12013723795) (lf 12013723795)) (node (lf 7583703081) (lf 1103500667370799146) (lf 7583703081) (lf 7583703081)) (lf 66526426882133) (lf 3244337)) (node (node (lf 102815008776339) (lf 1080992565644099638) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911309471) (lf 720658410730946582) (lf 105015911309471) (lf 105015911309471)) (lf 123709890896033) (lf 3506553)) (node (node (lf 15235063971) (lf 1117021364810612822) (lf 15235063971) (lf 15235063971)) (lf 14564335813) (lf 15906726117) (lf 7896017197248293535772)))) (node (node (node (node (lf 1597573) (lf 6641602578033813061672) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 1080992568865325158) (lf 99517413531813) (lf 99517413531813)) (lf 129207314768067) (lf 1657386792259289136)) (node (node (lf 918828892453732493) (lf 9150539918246993887276) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129204361715875) (lf 134700241584150) (lf 129204361715875) (lf 129204361715875)) (lf 14430150867) (lf 3318163)) (node (node (lf 14295474325) (lf 8855464075059188760628) (lf 14295474325) (lf 14295474325)) (node (lf 12282388627) (lf 134703462809670) (lf 12282388627) (lf 12282388627)) (lf 120410684874907) (lf 3490125)) (node (node (lf 88521223348365) (lf 1080987068354396256) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 972867686445547556) (lf 13624729795) (lf 13624729795)) (lf 195720049893412) (lf 1035926877187244043))) (node (node (node (lf 10000343173) (lf 7822239234749645635624) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1103472077786349576) (lf 1368103) (lf 1368103)) (lf 114912724033677) (lf 1859795)) (node (node (lf 1140957193) (lf 8486322028001467220020) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510409228) (lf 1103500666699710496) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 117112149942421) (lf 3260687)) (node (node (lf 14429642899) (lf 9150503894947532996662) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 6494001586253917896712) (lf 100617327796375) (lf 100617327796375)) (lf 8265136760400524181660) (lf 3440993)) (node (node (lf 10805829783) (lf 9150611993433217990732) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 909835983359918150) (lf 125908377182403) (lf 125908377182403)) (lf 1612345848116068390) (lf 963886877550231636))) (node (node (node (lf 1122313) (lf 8412670153098246389800) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1103473177566429196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449862223) (lf 16577781943)) (node (node (lf 14027071633) (lf 981896881033019444) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 134701181108260) (lf 11879702699) (lf 11879702699)) (lf 122610110881991) (lf 3277089)) (node (node (lf 87970997764232) (lf 1117012566570106934) (lf 87970997764232) (lf 87970997764232)) (node (lf 991285) (lf 891789699013197836) (lf 991285) (lf 991285)) (lf 1843297) (lf 3309935)) (node (node (lf 10805813393) (lf 1080992567657365588) (lf 10805813393) (lf 10805813393)) (lf 15503777987) (lf 62129454227497) (lf 1080990361923141643))) (node (node (node (lf 1155085) (lf 9150611973642008690728) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 1103472078591655956) (lf 97318121824393) (lf 97318121824393)) (lf 123709085573325) (lf 17248805055)) (node (node (lf 7748434236364146507923) (lf 8412679166894570913844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849705) (lf 1103500667773452336) (lf 132503030849705) (lf 132503030849705)) (lf 14564384981) (lf 3350935)) (node (node (lf 837756402579759250) (lf 1026932877709574220) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292335) (lf 891795196571336726) (lf 12819292335) (lf 12819292335)) (lf 9445746397716005191840) (lf 3416479)) (node (node (lf 12013887651) (lf 1117018066544164964) (lf 12013887651) (lf 12013887651)) (lf 118761216065732) (lf 16175177933) (lf 837769596718465052))))) (node (node (node (node (node (lf 548869) (lf 1026922980091658268) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 8486529217773582450784) (lf 29140078370853) (lf 29140078370853)) (lf 118761216049288) (lf 8855504637150434525356)) (node (node (lf 86321394720901) (lf 9150666016837537234984) (lf 86321394720901) (lf 86321394720901)) (node (lf 92919873962120) (lf 1103489670777962516) (lf 92919873962120) (lf 92919873962120)) (lf 15101206733) (lf 17181687998)) (node (node (lf 46732801122309) (lf 1008926175378800692) (lf 46732801122309) (lf 46732801122309)) (node (lf 797232803100295312) (lf 1103489673596534846) (lf 797232803100295312) (lf 797232803100295312)) (lf 1777879) (lf 3547567)) (node (node (lf 1286173) (lf 119860996030548) (lf 1286173) (lf 1286173)) (node (lf 4228259873) (lf 7305631313796454940698) (lf 4228259873) (lf 4228259873)) (lf 15369789635) (lf 810740300963545128))) (node (node (node (lf 1597587) (lf 7527082322370501181480) (lf 1597587) (lf 1597587)) (node (lf 125905424130181) (lf 16442933274) (lf 125905424130181) (lf 125905424130181)) (lf 1053962173398212802) (lf 132506990543024)) (node (node (lf 1187975) (lf 9150611975841031946284) (lf 1187975) (lf 1187975)) (node (lf 1053944579064430763) (lf 1103500666297057306) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14430134467) (lf 3227913)) (node (node (lf 117108525670533) (lf 1080992565509881908) (lf 117108525670533) (lf 117108525670533)) (node (lf 169328347742228) (lf 134703731294282) (lf 169328347742228) (lf 169328347742228)) (lf 999919527894007962) (lf 3375445)) (node (node (lf 990879889489035404) (lf 1117018064396681316) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8338874188302428700867) (lf 972870984980430890) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1099008066820260036) (lf 102266796302390))) (node (node (node (lf 11074183301) (lf 9150404808059149271080) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774371) (lf 1103496267042521096) (lf 127004935774371) (lf 127004935774371)) (lf 8707854109071898132620) (lf 2007269)) (node (node (lf 5435957257) (lf 954865387664212020) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 10738319392) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9002984002601856041108) (lf 3227927)) (node (node (lf 118209782145171) (lf 1053958873251741750) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 7305577262904345001996) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101321435) (lf 3391845)) (node (node (lf 14966579355) (lf 8855401042256591503444) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 972891875701358672) (lf 14295801989) (lf 14295801989)) (lf 127008761233574) (lf 1035945568885194763))) (node (node (node (lf 1188972292932182022) (lf 8412679160297501147176) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 7046766631) (lf 1103490769752735756) (lf 7046766631) (lf 7046766631)) (lf 14966972619) (lf 140754200477940)) (node (node (lf 1812111379) (lf 9150503893848021368884) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1103492970520854566) (lf 12819226791) (lf 12819226791)) (lf 8191327264458147414166) (lf 3162411)) (node (node (lf 118757994430600) (lf 8486529194683838267446) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015911211163) (lf 7305631310497920057364) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457315872) (lf 3482023)) (node (node (lf 1335331) (lf 8855446079352376918102) (lf 1335331) (lf 1335331)) (lf 8486466157489704943750) (lf 129207851638955) (lf 8486258964412544385052)))) (node (node (node (node (lf 286739) (lf 9150548916650155622428) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1117021365481701472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 129206509478091) (lf 13503521126143398363182)) (node (node (lf 95118293049477) (lf 8412535047308448284716) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 1103503964429336596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 123709085556881) (lf 2105569)) (node (node (lf 12147925139) (lf 8412724202890844700724) (lf 12147925139) (lf 12147925139)) (node (lf 1080961228892078224) (lf 1103490773510832196) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1843417) (lf 3260743)) (node (node (lf 18143888187405) (lf 1117009268303659092) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 855771897110446112) (lf 4765294659) (lf 4765294659)) (lf 15504007331) (lf 1035920280117379083))) (node (node (node (lf 1409359877) (lf 8264952085320225423400) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 16443375696) (lf 125906229436549) (lf 125906229436549)) (lf 44535388872717) (lf 2023669)) (node (node (lf 1302663) (lf 837769598329077812) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 1103475377931894816) (lf 26941055131685) (lf 26941055131685)) (lf 8043744303020015894674) (lf 3178765)) (node (node (lf 1237015) (lf 954865387798429750) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 134704133947472) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14832853149) (lf 3490133)) (node (node (lf 4228128799) (lf 136355146842232) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021381) (lf 936845486496284720) (lf 55531042021381) (lf 55531042021381)) (lf 1099008066820014244) (lf 1026920779659116598))) (node (node (node (lf 188423) (lf 1116994973444538408) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 134699302060040) (lf 100617059360931) (lf 100617059360931)) (lf 5436465227) (lf 16712130791)) (node (node (lf 10805715085) (lf 1026922981702271028) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1103486373316771876) (lf 1433647) (lf 1433647)) (lf 52232775720983) (lf 3162395)) (node (node (lf 14563860629) (lf 8265105215404137693238) (lf 14563860629) (lf 14563860629)) (node (lf 9076653868811560468630) (lf 7305631306099873546252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321375) (lf 3539301)) (node (node (lf 1318945) (lf 1117012568583372884) (lf 1318945) (lf 1318945)) (lf 8412670172895966150788) (lf 62129454243941) (lf 1026943869403299936))) (node (node (node (lf 1187977) (lf 1026940573083009064) (lf 1187977) (lf 1187977)) (node (lf 57727112224777) (lf 1103500665357533196) (lf 57727112224777) (lf 57727112224777)) (lf 62128917192783) (lf 2105589)) (node (node (lf 12013707411) (lf 8412670159695316156468) (lf 12013707411) (lf 12013707411)) (node (lf 3288703017) (lf 1103489672254357546) (lf 3288703017) (lf 3288703017)) (lf 9076798001593970114710) (lf 3440941)) (node (node (lf 102814874558611) (lf 1053968768856539190) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 891794097059708948) (lf 102816283967642) (lf 102816283967642)) (lf 123710025179297) (lf 3424633)) (node (node (lf 11208532131) (lf 9150611998930776129622) (lf 11208532131) (lf 11208532131)) (lf 14564335815) (lf 1062978719843958954) (lf 6715425576528734748700)))) (node (node (node (node (lf 1106053) (lf 9150620974244193681436) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 9150621013826612281444) (lf 99517413499043) (lf 99517413499043)) (lf 120410416439491) (lf 62129856716849)) (node (node (lf 774704907479523460) (lf 128655344107564) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129204227498147) (lf 1103472078725873686) (lf 129204227498147) (lf 129204227498147)) (lf 16174948497) (lf 3187075)) (node (node (lf 117110136283283) (lf 9150593965840568942644) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 134703328591940) (lf 12148170899) (lf 12148170899)) (lf 122610245066955) (lf 3391821)) (node (node (lf 88521223397525) (lf 15705260218) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 7969759141945038684196) (lf 13624713411) (lf 13624713411)) (lf 1876069) (lf 102266662084660))) (node (node (node (lf 2483200005) (lf 8855247895680004816936) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 1103464381204840456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 121510062301387) (lf 2023651)) (node (node (lf 1695903) (lf 981884786404933684) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458404) (lf 1103492970118201376) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 186922882998292) (lf 3162383)) (node (node (lf 10256777044239291965446) (lf 128655344189494) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309015) (lf 134704670818392) (lf 4228309015) (lf 4228309015)) (lf 14832804045) (lf 3424599)) (node (node (lf 6375596055) (lf 9150548943038434689100) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 936853183077679166) (lf 15369543875) (lf 15369543875)) (lf 57731273252903) (lf 126456320278539))) (node (node (node (lf 1237127) (lf 9150503887250951602216) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 1103469879031496716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5302214727) (lf 2023639)) (node (node (lf 11879456905) (lf 1116994974249844788) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 1103496268921569316) (lf 7449468971) (lf 7449468971)) (lf 1540282755513507862) (lf 3473693)) (node (node (lf 14563942549) (lf 9150548930943806783542) (lf 14563942549) (lf 14563942549)) (node (lf 991287) (lf 7969786150348663422988) (lf 991287) (lf 991287)) (lf 14967038159) (lf 3309929)) (node (node (lf 10805829789) (lf 8486529211176512684116) (lf 10805829789) (lf 10805829789)) (lf 12027736550504854511622) (lf 62129454243881) (lf 1035953265466703883))) (node (node (node (lf 221195) (lf 9150593959243499175976) (lf 221195) (lf 221195)) (node (lf 7046766601) (lf 134699570544652) (lf 7046766601) (lf 7046766601)) (lf 12396716465226540220432) (lf 2007261)) (node (node (lf 14161207443) (lf 9150539922645040398388) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 1103489672657010736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 66526963769431) (lf 3473717)) (node (node (lf 120407194820755) (lf 1117021362663129142) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325111) (lf 765694407004733462) (lf 12819325111) (lf 12819325111)) (lf 123709622460577) (lf 3539321)) (node (node (lf 11476983971) (lf 9150666042126304673878) (lf 11476983971) (lf 11476983971)) (lf 14027366537) (lf 15906726093) (lf 8412526031313100505116)))) (node (node (node (node (lf 1204359) (lf 981879288041406504) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 1117021365884354662) (lf 95119098552453) (lf 95119098552453)) (lf 981897982156300482) (lf 132507057660081)) (node (node (lf 918828892453707908) (lf 9150548925446248644652) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 129205167055019) (lf 1103469879971020826) (lf 129205167055019) (lf 129205167055019)) (lf 14698586323) (lf 3482023)) (node (node (lf 12147925125) (lf 9150611980239078457396) (lf 12147925125) (lf 12147925125)) (node (lf 12550824099) (lf 134703462858822) (lf 12550824099) (lf 12550824099)) (lf 999920078253867210) (lf 3539277)) (node (node (lf 720662262378037388) (lf 1117015865373425760) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 792724800862027814) (lf 14161600707) (lf 14161600707)) (lf 195719848296484) (lf 128654940471303))) (node (node (node (lf 11074084997) (lf 7896026211044618059816) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 1103473177297993736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 130306155323533) (lf 1859763)) (node (node (lf 2214731789) (lf 1053942380442861620) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 1103503965234642976) (lf 97318390292645) (lf 97318390292645)) (lf 119311307415701) (lf 3326223)) (node (node (lf 12282224791) (lf 7896161326730020814902) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 747672311913824264) (lf 105015642742935) (lf 105015642742935)) (lf 1826911) (lf 3490145)) (node (node (lf 12819112095) (lf 9150621000632472748108) (lf 12819112095) (lf 12819112095)) (node (lf 14295867589) (lf 936857581124190278) (lf 14295867589) (lf 14295867589)) (lf 127008828350631) (lf 1008922873824018516))) (node (node (node (lf 9740061023700435124228) (lf 8486457129393218813992) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 1103475376589717516) (lf 1384489) (lf 1384489)) (lf 14027448523) (lf 16577650871)) (node (node (lf 14027202705) (lf 8265060178308352278580) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 134701181157412) (lf 11879702695) (lf 11879702695)) (lf 119311441649815) (lf 3195173)) (node (node (lf 972865490509791368) (lf 8412724203990356328502) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8120606761) (lf 972854492306014220) (lf 8120606761) (lf 8120606761)) (lf 53332690018385) (lf 3342703)) (node (node (lf 15100813469) (lf 1117021364676395092) (lf 15100813469) (lf 15100813469)) (lf 14430101703) (lf 66527500738601) (lf 1117019159478976523))) (node (node (node (lf 42334217805837) (lf 8855473075661373751336) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121808009) (lf 1103473178103300116) (lf 97318121808009) (lf 97318121808009)) (lf 132505178595533) (lf 16577716415)) (node (node (lf 1220629) (lf 8486466143189543338036) (lf 1220629) (lf 1220629)) (node (lf 97318390276241) (lf 118759067680816) (lf 97318390276241) (lf 97318390276241)) (lf 14564384981) (lf 3408193)) (node (node (lf 981871590655615122) (lf 128656552181836) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292319) (lf 936831192845123606) (lf 12819292319) (lf 12819292319)) (lf 9445746397716005126304) (lf 3383707)) (node (node (lf 15235113123) (lf 1080990369036763238) (lf 15235113123) (lf 15235113123)) (lf 972891882010476680) (lf 16175177901) (lf 8412535038512355262492))))) (node (node (node (node (node (lf 286727) (lf 128655343976476) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 8855464099248444571744) (lf 55528357437477) (lf 55528357437477)) (lf 1663051) (lf 62129856897071)) (node (node (lf 95118293082253) (lf 6715425585324827770924) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768366002312) (lf 1103492969312894996) (lf 96768366002312) (lf 96768366002312)) (lf 16174948557) (lf 16510599358)) (node (node (lf 10182836931262867980292) (lf 1026940573888315444) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080961229026328744) (lf 1103496270666399806) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15101272277) (lf 3195205)) (node (node (lf 18143888236565) (lf 1008922877246570580) (lf 18143888236565) (lf 18143888236565)) (node (lf 401441) (lf 765696606027989018) (lf 401441) (lf 401441)) (lf 15369789603) (lf 819747500218302504))) (node (node (node (lf 1597603) (lf 7822230227550390878248) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 16443015204) (lf 99517413499013) (lf 99517413499013)) (lf 1679437) (lf 1153054011597390000)) (node (node (lf 1302673) (lf 9150620983040286703660) (lf 1302673) (lf 1302673)) (node (lf 1053944578930204834) (lf 134700510019610) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14430134419) (lf 3260681)) (node (node (lf 117110136348821) (lf 1117021362528911412) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 1103500669920936016) (lf 99517816152213) (lf 99517816152213)) (lf 15101305051) (lf 3391829)) (node (node (lf 1302559) (lf 128658297012326) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 855780693203468336) (lf 1613893) (lf 1613893)) (lf 1099008066820260004) (lf 954863185621057590))) (node (node (node (lf 13221666949) (lf 1026922980896964648) (lf 13221666949) (lf 13221666949)) (node (lf 100617059377319) (lf 1103500665089097736) (lf 100617059377319) (lf 100617059377319)) (lf 8707854107422429315212) (lf 2007253)) (node (node (lf 5436088337) (lf 963872586918969396) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 1103473179177041956) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9003002017000365523092) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 8855392018564662329398) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220161174) (lf 6125012663782550487052) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123710025162959) (lf 3424613)) (node (node (lf 12819095703) (lf 9150548947436481200212) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 114356592115792) (lf 15369543813) (lf 15369543813)) (lf 1108012517094375590) (lf 1117010364392734806))) (node (node (node (lf 11342520453) (lf 8486466136592473571368) (lf 11342520453) (lf 11342520453)) (node (lf 57727112241161) (lf 1103492968776024076) (lf 57727112241161) (lf 57727112241161)) (lf 14966972615) (lf 1153058410315284696)) (node (node (lf 1812127763) (lf 7896161325630509187124) (lf 1812127763) (lf 1812127763)) (node (lf 855780697969082534) (lf 1103500667102363686) (lf 855780697969082534) (lf 855780697969082534)) (lf 9076798002144061571222) (lf 3195179)) (node (node (lf 1269787) (lf 1053967669344895030) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 765693307493105684) (lf 104466155454634) (lf 104466155454634)) (lf 1585320401457250336) (lf 3252619)) (node (node (lf 2617548835) (lf 9150593984532266614870) (lf 2617548835) (lf 2617548835)) (lf 14027382981) (lf 129758144512202) (lf 8855193845887406506012)))) (node (node (node (node (lf 548883) (lf 9150593952646429409308) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 9150666047623862812768) (lf 95119098552483) (lf 95119098552483)) (lf 120410282221763) (lf 1974385)) (node (node (lf 112710479093893) (lf 1053942379905990700) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 134700107366420) (lf 102816082665643) (lf 102816082665643)) (lf 132505178579089) (lf 17249018097)) (node (node (lf 14295408787) (lf 8486511179185817124916) (lf 14295408787) (lf 14295408787)) (node (lf 12282405043) (lf 1103496271069052996) (lf 12282405043) (lf 12282405043)) (lf 16711950553) (lf 3293511)) (node (node (lf 1279039888305635348) (lf 1008923976758198358) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 891800694129475616) (lf 5033730115) (lf 5033730115)) (lf 15772442819) (lf 1116985075625295912))) (node (node (node (lf 2483101701) (lf 8412526037910170271784) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 16443441240) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1495239061920104516) (lf 2007267)) (node (node (lf 1433735) (lf 7527091336166825705524) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 96767761055776) (lf 26941055131661) (lf 26941055131661)) (lf 1744981) (lf 3195149)) (node (node (lf 10256632915856606773254) (lf 119859251167286) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134152566636692) (lf 1103503968992739416) (lf 134152566636692) (lf 134152566636692)) (lf 15101305045) (lf 3539285)) (node (node (lf 2080595991) (lf 1117024661466447984) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 972874283515314224) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1892455) (lf 1035927976698888203))) (node (node (node (lf 319495) (lf 8412634124301227360296) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 9127657480) (lf 127005875298467) (lf 127005875298467)) (lf 5436465223) (lf 16712130775)) (node (node (lf 11879456909) (lf 1035930180957028404) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 1103489671851704356) (lf 7449485359) (lf 7449485359)) (lf 48934106488855) (lf 3195163)) (node (node (lf 10805764233) (lf 8412679167994082541622) (lf 10805764233) (lf 10805764233)) (node (lf 450613) (lf 7674566187574735667212) (lf 450613) (lf 450613)) (lf 14967070935) (lf 3359079)) (node (node (lf 6509830175) (lf 8412724220483030745172) (lf 6509830175) (lf 6509830175)) (lf 1630279) (lf 66527500755045) (lf 1035951068658057312))) (node (node (node (lf 11342585993) (lf 1117012565630582824) (lf 11342585993) (lf 11342585993)) (node (lf 3288670217) (lf 1103503963892465676) (lf 3288670217) (lf 3288670217)) (lf 62128917192781) (lf 2105581)) (node (node (lf 14161191059) (lf 8486457135990288580660) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 1103492970789290026) (lf 62125695672361) (lf 62125695672361)) (lf 1777753) (lf 3506477)) (node (node (lf 120407060603027) (lf 8855473083357955145782) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 936830093333495828) (lf 855786745484361882) (lf 855786745484361882)) (lf 141302345490641) (lf 3449251)) (node (node (lf 11476967587) (lf 9150621006130030886998) (lf 11476967587) (lf 11476967587)) (lf 14027382921) (lf 129207784521898) (lf 7527082315773431414812)))) (node (node (node (node (lf 1204357) (lf 1117021360918298652) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 1117021365750136932) (lf 125905692565667) (lf 125905692565667)) (lf 129206509461699) (lf 62129454063665)) (node (node (lf 918820095555379332) (lf 1116994973712973868) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167038635) (lf 91269531746326) (lf 129205167038635) (lf 129205167038635)) (lf 132506252353681) (lf 3195139)) (node (node (lf 10537312389) (lf 8486529193584326639668) (lf 10537312389) (lf 10537312389)) (node (lf 12550856883) (lf 134703328641092) (lf 12550856883) (lf 12550856883)) (lf 122610245066907) (lf 3440973)) (node (node (lf 88521223397517) (lf 136354073100408) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 7969786163542802956324) (lf 14161584323) (lf 14161584323)) (lf 57731139018789) (lf 963869285364187188))) (node (node (node (lf 4630814725) (lf 9150395800859894513704) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 82472499068936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912724082829) (lf 2023635)) (node (node (lf 1695919) (lf 8264961099116549947444) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458380) (lf 1103496268653133856) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 186922681532436) (lf 3211535)) (node (node (lf 10671546515) (lf 1116994974384062518) (lf 10671546515) (lf 10671546515)) (node (lf 3691307031) (lf 134705073422430) (lf 3691307031) (lf 3691307031)) (lf 14832803997) (lf 3318163)) (node (node (lf 6375858207) (lf 1117012568046501964) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 972881980096708670) (lf 117111747289283) (lf 117111747289283)) (lf 61029808136231) (lf 136351925198968))) (node (node (node (lf 1368199) (lf 7896161319033439420456) (lf 1368199) (lf 1368199)) (node (lf 8486322021408760414342) (lf 87970325725196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7449731147) (lf 2023607)) (node (node (lf 14026940553) (lf 7822338320538517733428) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 1103500666968145956) (lf 7449468967) (lf 7449468967)) (lf 1540279456911376406) (lf 3522845)) (node (node (lf 14563844233) (lf 128657491673142) (lf 14563844233) (lf 14563844233)) (node (lf 8120623145) (lf 792710507210866700) (lf 8120623145) (lf 8120623145)) (lf 14967038111) (lf 3162479)) (node (node (lf 123705863954589) (lf 9150611997831264501844) (lf 123705863954589) (lf 123705863954589)) (lf 13893165251) (lf 66527500754985) (lf 128658296594534))) (node (node (node (lf 352267) (lf 8486529186987256873000) (lf 352267) (lf 352267)) (node (lf 97318121824421) (lf 1103466581033435156) (lf 97318121824421) (lf 97318121824421)) (lf 12396716473473078771728) (lf 1941725)) (node (node (lf 12013756563) (lf 981902378591240244) (lf 12013756563) (lf 12013756563)) (node (lf 97318524526761) (lf 1103496269726875696) (lf 97318524526761) (lf 97318524526761)) (lf 66526963769429) (lf 3506485)) (node (node (lf 120409073901723) (lf 9150666024534118629430) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 792716004769005590) (lf 12819325103) (lf 12819325103)) (lf 141302345375905) (lf 3187075)) (node (node (lf 12013854883) (lf 1117015867520909408) (lf 12013854883) (lf 12013854883)) (lf 14564237449) (lf 15906726061) (lf 1053941279320604700)))) (node (node (node (node (lf 1335431) (lf 9150359772062875484200) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 9150666050922397696102) (lf 125905692598437) (lf 125905692598437)) (lf 1053955576194228418) (lf 141303419117745)) (node (node (lf 385041) (lf 1117012565899018284) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 1103472078994309146) (lf 129205167022243) (lf 129205167022243)) (lf 14295916739) (lf 3514795)) (node (node (lf 14295408773) (lf 1053968768722321460) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 1103496271471706186) (lf 12550824083) (lf 12550824083)) (lf 999920078253867162) (lf 3178833)) (node (node (lf 990879889489084564) (lf 1035953271103864932) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235342531) (lf 7969786166841337839658) (lf 15235342531) (lf 15235342531)) (lf 130307497681061) (lf 128654941151284))) (node (node (node (lf 10000375941) (lf 8412535045109425029160) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1103486371437723656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8707854109071898132676) (lf 1728691)) (node (node (lf 5435957261) (lf 8855256909476329340980) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 134700912672800) (lf 97318390292621) (lf 97318390292621)) (lf 121510330671253) (lf 3195157)) (node (node (lf 14429708439) (lf 981901279213813814) (lf 14429708439) (lf 14429708439)) (node (lf 135802505322663) (lf 792708308187611144) (lf 135802505322663) (lf 135802505322663)) (lf 53332690001999) (lf 3514795)) (node (node (lf 14966595743) (lf 1117021364139524172) (lf 14966595743) (lf 14966595743)) (node (lf 15369609413) (lf 972886378143219782) (lf 15369609413) (lf 15369609413)) (lf 135805189808295) (lf 1035944469373550603))) (node (node (node (lf 1188959098322862084) (lf 8855392010868080934952) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 57727112241189) (lf 96766418878476) (lf 57727112241189) (lf 57727112241189)) (lf 14027448519) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 8412634130898297126964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 1103475378334548006) (lf 12819243183) (lf 12819243183)) (lf 118211661586583) (lf 3260709)) (node (node (lf 118757994446996) (lf 1053965470321606710) (lf 118757994446996) (lf 118757994446996)) (node (lf 991273) (lf 6125012668180596998164) (lf 991273) (lf 991273)) (lf 53332689952801) (lf 3408241)) (node (node (lf 123705863938193) (lf 9150666041026793046100) (lf 123705863938193) (lf 123705863938193)) (lf 15503843527) (lf 66528037642281) (lf 6641584557038233780252))) (node (node (node (lf 80999653353768227677749252) (lf 9150620980841263448104) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792726454291169416) (lf 1103475377126588436) (lf 792726454291169416) (lf 792726454291169416)) (lf 15101206735) (lf 17181884638)) (node (node (lf 46731190509587) (lf 1053959972629168180) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030833321) (lf 134701986414640) (lf 132503030833321) (lf 132503030833321)) (lf 15101272279) (lf 3440961)) (node (node (lf 981886983952629915) (lf 1080976073238118476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 860289795624386718) (lf 972859989864153110) (lf 860289795624386718) (lf 860289795624386718)) (lf 9445746396616225063072) (lf 819740903148535836)) (node (node (lf 8338730055520019054755) (lf 1117019166055792742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114362498449544) (lf 15906676941) (lf 8855256896282189807644))))) (node (node (node (node (node (lf 155659) (lf 1116994972639232028) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 9150612004428334268512) (lf 55528894308389) (lf 55528894308389)) (lf 12175202411205714526218) (lf 13503521126143398363182)) (node (node (lf 112710479126669) (lf 8412526040109193527340) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768365985928) (lf 1103496267847827476) (lf 96768365985928) (lf 96768365985928)) (lf 14027432081) (lf 2105593)) (node (node (lf 10182981059645083369476) (lf 128657491656756) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1080961229026328720) (lf 1103500668712976446) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101272277) (lf 3162439)) (node (node (lf 18143888236557) (lf 128657089052756) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926021586976) (lf 891797395594592282) (lf 175926021586976) (lf 175926021586976)) (lf 15772475619) (lf 1008898684568207400))) (node (node (node (lf 873787397950718084) (lf 7896017203845363302440) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 16443113520) (lf 125906229502117) (lf 125906229502117)) (lf 44535388921925) (lf 140753663295664)) (node (node (lf 1433745) (lf 1117021361992040492) (lf 1433745) (lf 1433745)) (node (lf 1053944579064422562) (lf 1103472079396962336) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14698569923) (lf 3293449)) (node (node (lf 117110136283269) (lf 9150666023434607001652) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751396) (lf 1103503968455868496) (lf 134152566751396) (lf 134152566751396)) (lf 14832853205) (lf 3424597)) (node (node (lf 2214846491) (lf 1080990366889279590) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 891809490222497840) (lf 55531042021443) (lf 55531042021443)) (lf 1099004218327990436) (lf 119858982346806))) (node (node (node (lf 13221798021) (lf 128655344074792) (lf 13221798021) (lf 13221798021)) (node (lf 127005338443943) (lf 118756383326216) (lf 127005338443943) (lf 127005338443943)) (lf 8707854109071898083468) (lf 2007221)) (node (node (lf 5436219409) (lf 119859251150900) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 1103475378200330276) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9003002018649834291348) (lf 3293463)) (node (node (lf 10805764245) (lf 9150539923744552026166) (lf 10805764245) (lf 10805764245)) (node (lf 1107986125593821334) (lf 7305604284502109274124) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101321431) (lf 3457381)) (node (node (lf 14966579351) (lf 1026940576035799124) (lf 14966579351) (lf 14966579351)) (lf 125908377247941) (lf 135255433986214) (lf 1117010363385823243))) (node (node (node (lf 11342520453) (lf 8855401018067335692328) (lf 11342520453) (lf 11342520453)) (node (lf 2751766537) (lf 1103496267310956556) (lf 2751766537) (lf 2751766537)) (lf 999913480378728646) (lf 136905708437720)) (node (node (lf 10134659219) (lf 981901279079596084) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 134701315325990) (lf 1450033) (lf 1450033)) (lf 9076770979996205891734) (lf 3326251)) (node (node (lf 10404098780955983101962) (lf 8855464076158700388406) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466155454618) (lf 792714905257377812) (lf 104466155454618) (lf 104466155454618)) (lf 1585320401054597152) (lf 3375481)) (node (node (lf 2885984291) (lf 8486529212276024311894) (lf 2885984291) (lf 2885984291)) (lf 14564253893) (lf 129758144512170) (lf 9150341751067296202780)))) (node (node (node (node (lf 548899) (lf 8486529180390187106332) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 1053968771943546980) (lf 99517145063587) (lf 99517145063587)) (lf 129206375243971) (lf 62129856913489)) (node (node (lf 112711552835717) (lf 9150404810258172526636) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361732267) (lf 134700107415572) (lf 129204361732267) (lf 129204361732267)) (lf 16175079633) (lf 17249018081)) (node (node (lf 99516339626131) (lf 1053965470187388980) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 1103500669115629636) (lf 12550840499) (lf 12550840499)) (lf 2040025) (lf 3342663)) (node (node (lf 1279039888305635340) (lf 1117010367815286870) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 936836690403262496) (lf 5033746499) (lf 5033746499)) (lf 15772442787) (lf 1035922479140667403))) (node (node (node (lf 4630585349) (lf 8486313014205142695976) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 2007144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1495239061920104460) (lf 2007251)) (node (node (lf 1695879) (lf 7822239241346715402292) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 1103489671583268896) (lf 24741897609229) (lf 24741897609229)) (lf 48933972254741) (lf 3244301)) (node (node (lf 10256777031044682629126) (lf 1008908583326974006) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 134704670769240) (lf 1499191) (lf 1499191)) (lf 15101305037) (lf 3359063)) (node (node (lf 6375596059) (lf 9150539935839179931724) (lf 6375596059) (lf 6375596059)) (node (lf 13758931139) (lf 891817186803892286) (lf 13758931139) (lf 13758931139)) (lf 61029942616135) (lf 128655075369014))) (node (node (node (lf 581639) (lf 8486421100596199784488) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 134699302109192) (lf 127005875364007) (lf 127005875364007)) (lf 6376005711) (lf 16712130743)) (node (node (lf 14026940557) (lf 128655344173108) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 1103490771363348516) (lf 3154468903) (lf 3154468903)) (lf 52232641372183) (lf 3391773)) (node (node (lf 14563942551) (lf 1053959972763385910) (lf 14563942551) (lf 14563942551)) (node (lf 8120623157) (lf 7969732107153134878732) (lf 8120623157) (lf 8120623157)) (lf 14967070927) (lf 3408231)) (node (node (lf 6509830173) (lf 8855446078252865290324) (lf 6509830173) (lf 6509830173)) (lf 12027664488512300269574) (lf 57731273498665) (lf 1035951066443415563))) (node (node (node (lf 1384585) (lf 8412724196293774934056) (lf 1384585) (lf 1384585)) (node (lf 7046832169) (lf 134699570495500) (lf 7046832169) (lf 7046832169)) (lf 62128917192721) (lf 2105565)) (node (node (lf 10403111059) (lf 1053958873117524020) (lf 10403111059) (lf 10403111059)) (node (lf 7583703085) (lf 1103496269324222506) (lf 7583703085) (lf 7583703085)) (lf 53332287348821) (lf 3522861)) (node (node (lf 120409073885339) (lf 9150620988537844842550) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 972858890352525332) (lf 1564735) (lf 1564735)) (lf 123710025113761) (lf 3473785)) (node (node (lf 12013838499) (lf 1080992567791583318) (lf 12013838499) (lf 12013838499)) (lf 14564253833) (lf 16175177963) (lf 7822230220953321111580)))) (node (node (node (node (lf 1335429) (lf 9150666010240467468316) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 9150666049822886068324) (lf 125906229436579) (lf 125906229436579)) (lf 129207314800843) (lf 1657386792662138928)) (node (node (lf 918828891648401540) (lf 9150503889449974857772) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082649251) (lf 1103489670912180246) (lf 102816082649251) (lf 102816082649251)) (lf 8855446076609906966672) (lf 3260675)) (node (node (lf 12147990677) (lf 1053967669210677300) (lf 12147990677) (lf 12147990677)) (node (lf 12282388643) (lf 1103500669249847366) (lf 12282388643) (lf 12282388643)) (lf 122610245001371) (lf 3457357)) (node (node (lf 86322065875085) (lf 1026943872825852000) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 792723701350400036) (lf 15235326147) (lf 15235326147)) (lf 195720049893444) (lf 1008905281637974068))) (node (node (node (lf 9463472261) (lf 837769597523771432) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 1103469878763061256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 112713566560397) (lf 2023603)) (node (node (lf 927837191354318982) (lf 8412535051706494795828) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351104630041640972) (lf 114359947362336) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1531272257522401300) (lf 3244303)) (node (node (lf 12282159251) (lf 1053954475205165110) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 16442572904) (lf 105015642841255) (lf 105015642841255)) (lf 14832738461) (lf 3408225)) (node (node (lf 10805829787) (lf 9150593979034708475980) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 104460987465790) (lf 125907840311491) (lf 125907840311491)) (lf 1612349146718330950) (lf 1035940071326973963))) (node (node (node (lf 1630343) (lf 8265096200508301541416) (lf 1630343) (lf 1630343)) (node (lf 8486322024707362447494) (lf 1103472078054785036) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7449731143) (lf 16577781975)) (node (node (lf 11879587985) (lf 7896125296833490157620) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 1103503965503078436) (lf 7449600047) (lf 7449600047)) (lf 119311441748119) (lf 3244321)) (node (node (lf 14563942537) (lf 1080983769551077430) (lf 14563942537) (lf 14563942537)) (node (lf 434217) (lf 882782499758440460) (lf 434217) (lf 434217)) (lf 8265145767599913156766) (lf 3285391)) (node (node (lf 15100813471) (lf 9150621005030519259220) (lf 15100813471) (lf 15100813471)) (lf 14430036163) (lf 66528037642341) (lf 128658296324107))) (node (node (node (lf 614411) (lf 8855464068462118993960) (lf 614411) (lf 614411)) (node (lf 92919941079177) (lf 1103469879568367636) (lf 92919941079177) (lf 92919941079177)) (lf 14027448525) (lf 140753864851676)) (node (node (lf 14161240211) (lf 8265105214304626065460) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 114361021104176) (lf 132503030849709) (lf 132503030849709)) (lf 123709622509781) (lf 3522869)) (node (node (lf 120409073868947) (lf 954875283671515212) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 855766399552307222) (lf 12819325087) (lf 12819325087)) (lf 9445746397716005191888) (lf 3219847)) (node (node (lf 15235080355) (lf 1035953273251348580) (lf 15235080355) (lf 15235080355)) (lf 14564335753) (lf 16175177957) (lf 9150395794262824747036)))) (node (node (node (node (lf 1597575) (lf 6715425583125804515368) (lf 1597575) (lf 1597575)) (node (lf 99517145063557) (lf 1117024664687673456) (lf 99517145063557) (lf 99517145063557)) (lf 1053962173398221003) (lf 140753663525072)) (node (node (lf 647185) (lf 9150593961442522431532) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 1103489671180615706) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295916691) (lf 3178761)) (node (node (lf 14295670933) (lf 8855473082258443518004) (lf 14295670933) (lf 14295670933)) (node (lf 6863008549520194945170) (lf 1103503968053215306) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 999920078253801626) (lf 3244369)) (node (node (lf 990879889489084556) (lf 128658162794596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161633475) (lf 891806191687614506) (lf 14161633475) (lf 14161633475)) (lf 125909316706469) (lf 128654940471307))) (node (node (node (lf 11074117765) (lf 8486322021404397453352) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1103489669972656136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8117504253868195217548) (lf 1108019663920054450)) (node (node (lf 2214731785) (lf 9150404814656219037748) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 10738270240) (lf 95119232770189) (lf 95119232770189)) (lf 9003002018649834406084) (lf 3277077)) (node (node (lf 14429905047) (lf 8265096208204882935862) (lf 14429905047) (lf 14429905047)) (node (lf 135801968320663) (lf 972852293282758664) (lf 135801968320663) (lf 135801968320663)) (lf 53332690001951) (lf 3539297)) (node (node (lf 10671579287) (lf 9150666036628746534988) (lf 10671579287) (lf 10671579287)) (node (lf 13758931077) (lf 108859033976902) (lf 13758931077) (lf 13758931077)) (lf 135255434215622) (lf 1117009264881107028))) (node (node (node (lf 9740061023700435124228) (lf 9150539916047970631720) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670247) (lf 1103486371706159116) (lf 3288670247) (lf 3288670247)) (lf 14966989007) (lf 8121032793)) (node (node (lf 1204243) (lf 1053954475070947380) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 1103489671985922086) (lf 11745452199) (lf 11745452199)) (lf 122609976533143) (lf 3162407)) (node (node (lf 118757323341960) (lf 8855446061760190873654) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015911276715) (lf 7305604288900155785236) (lf 105015911276715) (lf 105015911276715)) (lf 53332287299617) (lf 3441009)) (node (node (lf 15100813457) (lf 1117012568717590614) (lf 15100813457) (lf 15100813457)) (lf 15503909063) (lf 13282196226605860044900) (lf 6715371533333206204444))) (node (node (node (lf 81000833945388945089052676) (lf 1080992564704575528) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768366002340) (lf 96766955749396) (lf 96768366002340) (lf 96768366002340)) (lf 16174948559) (lf 17181884606)) (node (node (lf 46732801122323) (lf 8855401024664405458996) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833297) (lf 11812012080) (lf 132503030833297) (lf 132503030833297)) (lf 15101272279) (lf 3506497)) (node (node (lf 981886983818403986) (lf 1117004870257147980) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516145) (lf 82470754910230) (lf 516145) (lf 516145)) (lf 15504023779) (lf 1035913683047514123)) (node (node (lf 1351717) (lf 136355147104376) (lf 1351717) (lf 1351717)) (lf 118760544960648) (lf 15906676909) (lf 9150404801462079504412))))))
set_option maxRecDepth 524288 in
private def p23627 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9a65ac0e3006532ce02981c5016d32c61308062995f00a4215805d189201fa656c5f30bd532ae2f78ca98b02168a653c5ef0bd1320e0298c828c3b187430d8676994b00a402e456f8ade0782651c1c906f932861948232993f0b740e48c74993b13e424c81f699371a2433b410581ce0512019c0330642041264cc55f03a1325e5f88230992b17ac2c0858f046931de1c883e298b32fc411a4be187160f423bdc45d07c51de6329867c8eef0ef42d14775890a18a23b6c5f30ced1d8e01080f1065208d2372c0cf0dc91d6e2fa82c4872f0e5c1ca863e8eb31a1c33243498d16194c2a3867c86830d0431b83488eaf1a8c02d46ab80e21aaa001c04f000515d608d85748d6b113c35a41e9809e07a203ec07100f91d5606b8be08ea7015c63b440780e2316202dc04900b501860248060810301c4040428b80ea0a2a0b3c07302cd0f4602783d087a701dc20343cf809e0f3a11ec04f07a50136026823c825f012c0974131809604c2099c04b026504b6025812c80ff01c403f474588da10b2399c76d0e651cf63b687448e271de438946e98ef21ba2367c7790d9d1ace3ba86b28e071dd43aa47018e061c0237bc7030ded1bbe38186ee8dab1c0c36a473b8e7a1cea395c73d0e551c6639e87188ea31d8c3a847178ec61c5a3a3c7630e8d1d363bd874c8df31be43ad47218df21c8239ac7350eb11c1639a87528db31d5c36c46db8eee1c1234bc7770db5004634b80108477013411d4c3b81ca012c61d4c178a6a305a5fdc64117f519a6320866897cf19045f345a58c861692195c6470655094602a825084b3015412c425580aa0952129c05504a5095e02a825689831914260414580a605122d1c6430b4516ae32185aa8b4f190c2d345a98c8616a2263c645098d130e32284c2897f191425f44c58c8a1312194c64706510cb6323832c864f191c19346638c82198a5f9c64717e52f2602a8bc8992714bc648c68b0ced323e2c6802687c7015c1f14c8d8d121a0a645c48508791b2e3ba86ca9913008c1e54c87838631d2642c0210301320e0dc80b6990300941e54c7f826e03e263ec1eb046131ee1ef84e692af255c1a98a0098f3142c2be4c7781b6117405b4c7581b631ce22f80b68d571aac0404c71891e15f2637c0d3016d1afe3ab86be98db123c3144c6b8e0e1a7a634c50b0aed319e067809898cb033c049423b859e08ea631c2d9016d318617f80b6987f010404a40a1814230fc0974c5f80aa0b6c05b4c5d807e026a62dc487016d316601480809887112c0248c428d771aec0504c578082024a359c6b30141018e024806298ab1a8c378405d80920172629c049005e017235ac55d08e91a5600880a10d6a1a52387c6f90e1d1aae35580a098a300fc15f8c4f83da08b238ec0a108ea1c743594c4d808607ac116407d809202e403e4c4b814a0c0a03ec07d00ba312635186ae984f015461346b18e421be43584c47819a0b0418146b7819a0b0435b4c4583e60b7c153469d8d3a1caa613c2db184d1dae3b6876a8e4b1de43924c3d848a0d0a3b2c0cb18791b9621c80968d27032434946e38516028435a86e48dc31dd4371423f839202da0f4c1e90b6a08fa351c7650d451ab63bb86ac8dbf033c35bc03f01251aae35987750d551a6602080968d2700dc04940038dbe1b8434986990d3e1c34001405f8d6e0282001c00300bd1c263b2870898870e3c1e84c4188b602da35cc6b901411b0e3b286c2987f1b0c3b286b68d731ae4362812c8007000c1e84c3d833230aa360c7750d8130b602d80a1185a1a7a61dc1ad025930e63ba86de8d9b1ddc36647078eea1c1a35ac7770d6930de36087750d3d1af63bb86bc986b079c105c3210066082a619c6990dc130c61718346846f0b84151422f845e005c11b423b83d208ea617c0ef030130b63ba86b2985700f40494c2980aa0b8c613c1eb04a11d8602a82e303d6094a34dc69b0ec1309600c80250459308e344867e83ef19141dd8533097d07d60fa81f70c7d1a7634e8770984304fc1a34c1f822e199e3238666983b124c05b4667861a0ca2280c6410a02199a60dc64f1835221e1ac8886983719043334c1997e2009a60bc1d90232067260ac645093213ec29a81190981304e234861e98231914187811f0651303e2468624981b1b44393c76d0e4d302e324867e8c97190432586628e471c8c397c77b0e5d30261b3836906360a82603c02100461642602c2e1053d300e16f82a0980317cc294841108792ffe3b5876d0e712ff632185a30cea12fa5fdc6870cc507be0f781ed06d52fe61b3836b17ef07b45fac2e1054113a61cc84e88d1f11841cc84228cd31a3c33446c58eae1b125f9c30f064d02be057802697e307bc0f8863e97df118c2114bed81da12aa5f5c52f08852fa60de855697cf192c3334be58a5e111a5f1c0a301560782332c6410c9219925f0c30917bf02c40f04bdd81ae0c1a38ec7750e3915d60858213004d13a6230841a89c713a431a84e28ae315d42b886768adb15b42b4867697b70e4c2188bd988b6106a5ebc22b042e009a5eac5370ced2f4e0f9829e8e871de43a14bd18a5e19da5e7c63d0c6a09241a3447d88fa124405b49e381ee05ea4e7c6390c6a16fa4e1c9c3139e13c44f149c389e613d44e14bcd893a127c0134bcb85de18625e4c1f305be09625e3c2ef0565) (q (ReplayFast.packedGroup 6 0x9a6d4c4f51a7d300e0f98c029b4f02fc02d4cbd997a0df26d2c5f30b1a103c2f24da3860617ec1844da183d6096234ac295058506b603980e5035a1a523dccda10f7613cc3dc4da189ea13c43e04d9f8e4a1cdc2b34d9d8a2e05ea6cdc4ab0c7d1bfe39d86fe9b3314a42214d9780ae004c00e8cd7159d0d2e32d834a9b2b0b543554d7b82de35ea6c4c6551b11001e38587090d8a017c003812e9b1b15fc2d24b838c7218cc2734b4b839e1e022e3ccdf0d3d170e2e386330b852d1e5a38b8303122d2a5a3c18b030a2d1a635c6010122111a007c6511b190006007800118d5364e21283ca8db717dc2d143ad875a1b6c3504d918c9e361262acc5505e5363e295816f0339363602b80550b8d362e29586769b1301540298373062a0d2a6c3c64917f5361602a8053061a0d1a6c1c05700aa36062bf85c49aff335c163404d8bc616fa001c003009935f631c863d03f935ee18a83668eaf079416a804c88e311c43ab871e9af3006400f8025179a130a6bbc6890cf935d62c385be9ae70e4c20d47118caa19fa303c1f504a10f4e1e986070e6a1c42663c1b101c2331a695c4a319e30e8431f462781460e4c0228026897701141e584bb0801188e311866d0c4d13f627e85771a5611f227bc5470d1613dc2bb849919e213826b8c68b0cfd35be67c87689adb194433e4d6b893235a632d863e8ef70ffc3bd84029acf06ec6934d65882211126b1c57f0b45358632d84e09abf180404882c49abb0ecc1e28026991300546444d5b8082026a3afc73d0ebd356603782869aaf19446114d558e5612c26a9c5f70ced3546037815e9a9f14dc2214d4d8a1213026a5c06f0a060f7c1ff4d4980de0582379c7470de51c8e39184b29a8f1bdc3964d458052016a6a1c5470af13506014805d1892101a34ec69d096534fe33087691a7b1d0c2cc4d3b85be07cc1294d3985b607ac13a825283f307e40fd863e9a6f036c24b4d3582360cb21cdc4dd07360f8a699c0cd057a025a698c1c106c605e25cdc0d7037602da59ec0d7167706f405b426d85b20aec130c1ed053d097e12f8b3d04c22e6a12fc26f04be09b459d4d2f87ae009a695c0531a5534b62f685f3083534ae02b84e29a530b741be4d2785c202da692c5f30bcd10ee21d80970bf6125a050c04b0141348e02380269a431a2c33e4d1f8b12347632c863e9a37115c2d783d09a3306fc07781449a2f07041b182e106f934561b18c048617033404b43058616029c1824d138a6e02440d146698cd2344c41a85d91235344e2ee85d7105919a649388330bb62462286c50d0cd1344627784b29a1f045c1944d0d8a5a12fa685c64f0d1a198a684c4a10a39341e07481789a0b16041e085a29a07126c25f4d018bde19da67fc5f70c5133f6067809699f7149c24d84c099f31d0c2cb4cf78e4a12c267ac49b098933ae187832a99cf0c3c1944ce582de0682638c30d0f6d1f6e32d83448fb30f0426347d78d2231c23e9c06f02c51f3e24c84c08f930c3419547c38a0a12fa3dec3c70b511ede32d813f06891ece14a836a8f5b16042f247998a52104428d418f8a56063a3c5c06f08051dfe206851a8e27196c09f86e98a06139215bc65b027e13ec272418f82de147203bc077031e1f4a03bc2b70d161f3c3c587690ee21cec38987430d0e1f6c03b87c90a9a1f0c279853b0d121f642eb87d70ac233ac23487b718020e942cb42b58b0a160c013418f856e1a2c3e7878b0ed21b3c0c7877f0ee21cec37486870fb601dc3e4854d0f8613cc29d86890fb219bc336807100ea1584234846d0f6e0ef4223809105691e2e15b86870fb601dc3e4854d0f861a2c3e784f30d121f641a986610f5a17742eb83590f661e2c3e98cf50f3101de03b87c88f670c543d9471b89ea12cc25880fb074a068c22381cb08d2159a03bc2b70d161f3c33687d70e3618e4250849b0f861ef427780770f6e1c5620885e480ef0adc34487d90d161f3c336807700e211b46728715085d1c6e15b86890fb21a2c3e7866f00ee01c428d851d08221edc236842f0e361b540c78ce698c3126c28d41dd85ee31820eac1dd03aa02da673c7b302de1dfa3c7c12506550ad63c782ef05690ade3e482b70f9e150c673867c99eb08841934cf38a0a15da678c3e5097d1b4e14a85e6856f0adc36986770c8e19043cc83590fb5338614a83648da71b4c670877e8da7063c36987170f920adc03b80710a521edc675842f18261f62670c52b0f910ade15b8ce10fb133be0f682a0856f0adc6758cef0f6d33ae03b807119d50ade15b87d30be21f5a15bc71b0dde01c403a87d70bea1e3c15b81ff04121ecc5f9879899df17cc3eb4ced824a0cb2675c46d085d33a633d8366831f01cc038818e99cf19243ed865506a61eb20c7c1cf031d339639384b1074a0ea42d187d299c7125405b4ce18bde1f5a66fc07708aa1aca66ec0cb016d336e00a822c99b314a4290456f81b215ba635c3d118d6016a639c1bd01b231ca66bc6470c8608ca66ac5870bc9334e29881a299a300dc04a4ccf8a92150c05b801b02f53336250851a999706fc0778178999318042224cc7866604b2040c0e9036e064c0bc4031817a00c42158080998b05e40be80f70a35323e2c78c8e9987164431f4cc1987208ea65fc2dd060d32f632a867c99770e741cd863e99731a4430f4cb7861a) (ReplayFast.packedGroup 6 0x193c5fd4f1985de0e1c78c8f25178d3cb6377874a9e570eec76944e38aa60f6c2714f2988c6155a62dc47718b53c9e01284aa9e4b07fc5f94f2399760f8a790c3530f5137e678a8df89e3f34dc06d80b5060d128e2518bd69e3b194433f4f1b84422fca78cc36f0512378278bc4a31cb53c561878d0e9e2708842d34f11894618fa787c727096603ec1944df99b0e37e2786cef31e1701040d0464d878a169a280c64d0a013c262fe87769dff0ef421e4df99bf2249477f816f1bf23b246f64df99dfe05bc1ac8ec91bf13c1e231841c9e0b03ec7794eff9dfe24241a98c0311653c0e234853b0ac13c0623f861e9dff0d646018e649dfb15fc2d34efb87be38ca77cc5f71b193bde2168ef58e2e1ca2779c19d0342032c04b434b827e0d2a68ec6430afe3472778c2230b55207e1a9835d103d3bbe22f8409881210f2776cee106c93bae029805102bd305e29a8119182e1a640d04ee98bba175448f4ee79dc20d9a772c4991cb53b8e1e08ed29dc30c6c18e802698070c541b9865518053b7e2fe85a29dbb0d341ab88429cb339642224edb8446169a76cc66d0cfd3b5e05a85569dab18f431a83730689326e32185f719353b4e29a81190a12131a768c659049215fc2e04ecf86b23a02718c5fd1c613b365f8822c9d970c546014ec9862a0dcc1b34ec7862a0dcc1b2442f88da01ec2174ec5888e1a4c1fe4dad8ca236b2761c19302f53b062fb85aa9807300c1b24ebf8cb2162c31f4ebd86ba209a5fac36b17ea0d9a40dc20910353aee31d836499e7123c6794eb98b0a08442d24e538936394a75bc5f71ac53ad62c282150b493ace1a6888e9d6319646d64eaf8a4e126c023804309893ab62fb8e388d1b17dc3464e0f841222626aacd550e9137a67078de89d570ea467c4e8384923a0a754c35710d93a9e03784009d4b18ac31685be9d4718dc31d85be896f12dc3a44ea182ea0ddc28e86350d013a7e1ac87fe9d3b1a243324e9b8d123a3274cc6890c3d243627a890c9d2f19641a34e958d26100a28cc5190c7d38260b78e089d271284748c65b027e1392747c30105f202da601cc031ba53a36242861e99e30e7c6784e8b89e213d44f04e8986a62212346c68d0c3d3a1e346864a9d0b123c30f4e838cb2374a71bce37054139a601f80949c87390c73488f29c870d6472146f38de60c8a740c34d12c1399e2e686609c27384c1ac8e669cc339843fb4e7f85fa087416144b78e5612da73ec3591bd939ee1a689389cf30a1c668ccd1059139de1ab88529ceb0d744114e7388b6189270fcd5d0b45385625481770a3937ee22d841c9bdf1a247398e151bf637ba37ace1f0de939ce1b986550d0139c61d484b09cdf0e64230841c9cdb18f41b34e6b89e62732734c34d128d399e1ab88729ccb0d344ac4e63906a0d4445f4dd79bae1a02730c3570fcd397e1b281c102f530366068d109cbb14cc218845b097e127424d84229cb7194c31f4e598846116c2234e57821a31fa72ac56317ff2ffc3304e538a1207da728c3571105393e1ae88249c9b00641194e4b86a62592724c35312e1391e25180269c8b03ec6894e4386a622ba720c353116538fe0e980b69c7b09242e1471b8a6e1da43b887250e761c6a25ac4b51c771cac3a44e3987420e4c2d14e3785b2188271ac5d10cc138ce32b85be9c630ef46b14e2f843a1692716c3451c5706fc077817a9c530d344ba4e2786a622d2712c6510b7d388e1b986550d0938860e781909c3f1cac25a4e1d81b60c221b8c3710689386e32486870cf938660e788149c2f129431f4e158c9235da709c82b06ba244a708c34d12a5383e1ab8359110138361ae882c9c171a442bd4de99bd22492001c00302c1382628e8e078c5e19da6cfc4ef0202073c6cf8d109c0b04ac2694e038a5219da700c047088d37fe1ac8dfd869a25a26fdc3591bf30d344b94df786b2285a6fac35d106537ce3b486609be303a40944def924a37b61a988ba957722f41a989268abb073c0c6455b8aba156c2af8aba965b13d427789008abb2ae42ae8b2c9bd706dc0f04de986ba20c2238c0c308e10f4e22a83d28ec7039c3b14475818611d26bfc6711afd379e2508712999f070c6674de58056016a34ac5f50d2935962948d649ad719146b5443b819e10ea5cdc2dd1735350e3458d4298db1a4463647758bf21dd2657c0bd195d1ad606286b483d30b4c0f4407d805201f23e1c52d0f8537662958dd89bab149c6ea4d9d83863672635c53718d513de32984f69bc7172c2cc456f837a15ba203c0b9080d378618783648f5b17c43d64ddf8d1235b2605c68718152f4e16f8bd29bbb00fc11a4ddb816a1072000c5b5000137660b7851e99e719d43368cf29baf18dc1b24dd582de36ba6e9c3150685199628786649a1b19b433e45058a0a126c6864dd185b6095a6e7c021002a08ca6e6c1eb04a9372e32c83470c7617126e4c5810be21692696cd2d0bcd371e31e83469b8b0c3c1b34c2784ea309a001c10502c5000600080029b87194c250854d09c134262a68d089b831a2c3404dbf808604a2391cdbd09e21c8a4cec5d70ba22672507c5d70ba2283a6dec4f109a936ee29684c09b73033416083069b6f19646dac57f0b7d21361ae884c9b67275c1d489ba88eb157c23a4cd1819233426d8c1ed046136be24d851c9b5b18fc1cb8dab8b16))) (q (ReplayFast.packedGroup 6 0x1f062f88d048f43149c6d747939b0e1e4c1ac834d0f6236243da47938f261e441a98d870f411e4e6c487928f7703ec6c747a98b0e1b4a0c7c6370c6a05bc674818e8f2f14d46a647878a1233ea3a6c3c10db51c8e329805700a612843a64335866a1f0439187a90cb636147e4474d8a9a13aa19ac74d0f2e0cd43e687231f811d3619a87cd00ae015454a87bb0f510cd63e5874d0f5236443c3805500a20cd414147cb9b0e1f446c8878700aa01442e687cb1b961e5c11082829b971d343d48a959b0e0d3c3e8474d9b0e1f446c88787015a028c02a8051050a0a0c3a6830704323f123a6c0551b221e1c0288283050a004c00e82fd0e9a1d0411a474d9b0e36443c382211f8d1d0602a8053061a19541a347239b0e0d4c3e8433583fe1c8c6c387d11b221e1c19a834f0f2e08843e585990e821d1c3a6876f0b72133473347bb80a6372a391cd870fa23f147e58d870fa21c8c0a98fcd1e411c8e3918fcb09da2a546c387d11b221e1c02a805300a2056407d811f0f7612cc395877105060d4c33083250f5216cc1a386590f991c8e6c387d106a6361c3e887a90e463f147e6c05300a2056460f8be28e47361c3e880fb06b21e5c08f87230f753f2e029805102c2057c7e4811717c53f266c38fc78fa23f161ac8796952b01540298a948d3b1a743304fc38d121c427e0c7a90cb236127dfc6d3052a3aea6c8c35d06ae0d443e887971b221ea27dec66704653eee2f785e69edb1a242454cc9812233227b1c52b1ec5322e2998c8a8f7b17f43de4d658be6359275ac52b1ed9340e2ff8eb48d73149c68144f78a5a13da220c04b0d71001e0258006887f110433a843e9f7304c461bcc3700c13ede1ef8503080115ee34585250af5326e10c832692e3091c2e049559bbe355c64f8620929f3cdc6ab47af8b463ae46ae450d8a1a25cc1a487af0d160d74420850b00de000c0b0854b038a1a0a446c14506260ca23d7c7af1a42150c4aa47af8f5e19244b9888d129e25c41ae884103b6075c0ef8c8d0a9202dc17c894f12e215bc311496b8a0e36ea4a7c6350ca619244b9865112d617444a787690e8618dc1ae8359108222ec19381ff0442378c4b2488d8cf60dbc32489730ca225ac329862b0c6a3edc0e5868b0cee223464d8970911b1744446894f8cc213b44a783591b76047c45d488d8ba21da43b987430e0233cc44685ff0c02259449b8597074a0ea43e1894299e70bbc1c34c9b993617ec4b2888d0b9a3ee4679894e9f7334fc0ff820912662fcc45d4fb78a4a25527dac21917e515ee2a1857a9f67073c2b1494f928613c44a74edb80de04fc281815e9b070c6418b86591b0615fc7a18d5d1db63e0270bcf811c2d3ec609b83469f5f04fc748863d0fb53eb617c86229f570be43104ecf8192025a1dcc5830772168a157c0a503b20aba713cecf1c4d3ea61a082750b4a3e9e31d863306893e9612081fc8d9b1b343504fa38a7615e27d0c15505093c4632c85c482233b840884e77827a0582088c535179a04440134b4f8b0a2d3a68fc02702d63b9a642c65b1e212e7616382c905ee0a9a5cace7711c52e4e1168b5383d63d025a8c30d1a3d2d3e2fb85a48563321414f42af8302067a156c1c906cd0aae1558b9d16a60abc5ca42ab855a0aac1588b50855b2d3c1568b929f3f0e3c2da83d29edb05b47b64d69894235a27ccc0b51f313e7616c85e69f370b6414f4c4b8162312a181c2dd06053e6605483029f2f07b41524cdb8042336a7cac393004d04be070812e9f270e7c20d4f8d8c7a0ca2251c6431f1a190c70b84a29f2304fc7a087db1f1f0b8c1294f8d861a35a2088cf79022205ac07c814f03393e2e32c8f810c7d3e261ab88689c9f0d647274e178cb6385a40cc35910313e1e2d2863b064d3e1608780269f070c4418980269f030c5c7c046e580821b927c0c319004d3dfe0ca819702c53df61ac8ebc90430d641ae882082d305a408481d303353dee32d84a5063218fa7bcc535179a009c08884c09eef068c0d081d303013dd609d815a9ee702446a74f71827e0d0259cc117065909be31e834284c7217c1ab88f284bf097c139826f04c62ce27b7c0eb01da18fa71fc1d91c7d332629b8cc89edb12a428e4f6b903e398a76ec5810da717d43694e639dba398a40fc359103d3da6009801f00a2015c1e583fe9ecf11942004f6587ae100248fc5cd0bae247a7b1c16f0a413d86452820912413d7e104820710393d760ed857c83ab15dc2be854903a9338e2408ce29eb70dcc6ab4f598cb217027abcf45064d1f5e28587d69eab151c6ef4d438a6213fc0ed8d429ea722a410489269e9f01bc28584029e5b3cb415c464f8c9e3d3a7a8c48318f13d3e345866289170dd433f4479891611e405b4f4d89e627026a6c1191a9936ae2c48daa991717e41dd8c8a9e973afc0134f4982de0d9a3e7c2410f9d3d1e60a88ee8f9f01bc14144f989f21f3a7a2c20f043e009a7a1c659049216241ec85c490730d4c41c4f418cb6308279fc359121522de1a98359116d3cf61ac88ea9e773a044894e8986b23a22746c5f91d1939061ac8e409d3717e474d4f3980de0ffa714ce29124d3cde3448ddf0c42327c30f4e7b9cf6238a732ce6512113cd61b98eca9e631a2479848718b9a176c4384f338602124c3114f318bf22f5240dc20710353cbe1ef8e3c97f7) (q (ReplayFast.packedGroup 6 0x20c07d85d91db604f42e5866b0c8219c4323834d1f56249a09ec6410c86191c6fe891a810713b42ec834b00de021c32f8082810f18ac31783db09c2117c2004083869601bc27685d909fa03ec33986430c82191432384af13aa246c08088111c7e068c0ad813d0fc602dc1eb80cf010e020c1e58402895f0d2c03784ed0bb213f407d862b0c5e28a425783df09ca056c0de8641016e38fc7998970895f13b451483db07ae0f7c27e813d09be12bc05b8f3313c128a603784fd01f618b431586410c5e139c2708401027a117c3f18e331f8a25c227ec62b0c5e014c02b84e6895f18ac276862f09ca04f407d86730c8212bc2e580b709fa036406784930346205a27ec06f080619ac3208671016e13f45148e3f01ae18a440b4a298ce619040d180dd0602205a27ec6430cd619043228671008203341e58629010e205a257c62b09da18bc272813d01f619cc321866b0c8219144eb8813095e02dc27e8e3f0346020c0438a090ab6033c1e58b0c92e325c44f0c6410c8a191c4f085cb13ba040449349e18c82191432389d7020224824b8c8130b96205a3f1ce3f0ce6068c80d80b68bb30d2c27680fb0c8618b431586410c8a191c32f8901138a27ac3e28101101601bc0b185d913e6172c4f687e31c7e0f742df47e38c5a18ac4b845d98c8201bc0b187c50cd619c480f8fab1c7d173e17c824505090d2e3208645069612bc80787e28697190c3208671069621c42e7886910c613d42eb886113d2219a2e7c6430c8219c44f089eb0f8a173c2ec89ed129e27ca4f4c48f19712786321866b0ce213d42ee85db13c23a144f448718c8219143f1d00d13890d2e276900f069628a427a8871201e190c32387e3020220b480c85cd105d1f8e32187e10b9a40643f148718ce619ac7318f5d0c8621bc80c88709cc7190c32090190ba6123c438886e945313b4321866b0c8219c480c85d30c3e398c1f28a289cc718ac32086470c5e139c09f8e62a03f19ac3388f00a03b02dc809c4930c510d2e27690130cd619c41a5861f202140563398e3f016e03340d150118c8618b4315864120210d2e80785cf0bb6190c316862b0c820d2c808d0110ba50d2e07d86430c6219ac32086450ce2191c23f8493090a3da480c89210202204c80a80b70c42317c16e834b1cc54056315862f027a074c80a84e6a03318b43159010a027404c80c501b819e032420050198c82190c323901786ae246a80ac66b0ce2056c1f6861ea027403c27a85d50bba404c2ea86430cd6190433883df0ba6405430f50138c5e18ac27684e70c5a404c2df90158c8619043228fd5091e174a809c6730c8619ac3388401029a15f430f8a04a01f190c316862b0c821914809901513aa17544e9900f0b7d4056316862b0c8219142e785db2022275a809c6430c5a18ac320864510b2217c2e6885b20230f7c2df500f8c8619141ef89d2a01b190c32289c10bb62152805c6730cd61244804c1df0af9401e2fa90049fd70a5414e82308d1b17dc343868d1fd618826e8cdd10c4140162c385e6810b021416450038392155a800c39f0a26108a7ffcf6f004d3ff62348bca9d070dcc7414ffb99f237ca7fcc21d0bfe16927fbc533078e12fa70bce17004d255634485f712aa187a6ecc4111bb13fd632985550d013fce2fb861e855b070c1564ff18ca21702758cf811d61395e24d831502ee395a7f7c4991fdb196c09f84e69fd7386c64f8c0a9d9f1494298817a806f00dc7674cfd807e33f215bc499056d146628c836a9d9b161c7dd4b8b8bfa16aa5c4c0e901da14725c2c53509892d16339819c830b062c0c28b4496c710341d1426f8c6a09ba1bfcb8906fe2e2a039c07500e62e125b0c27703d60cec17182508003115c00043ad805e0e3421483ad0172016a5afc533098d2d762bb80d90af12d0e5af8b4296832d745a04b5f96c6061c5af4b5d96ba061c5b045d39422174c43c88830b9621f250ec879106a082440e42038406081448d4a119422287443b85d110e928762e685d710f528462ea85db0bba2842509c03b1d99174e50e8a170ba6284a50ec5cf0bb228727f4c27100c53f9e2c085f11f3a31d27f2c1f9053d3f8e0e0836319893f860fc8c049fbf03cc0a24fdd838605e27edc59f1f813f6601d8233045a17fc2d14c99818a32627ebc6b7057a07f216fc1f305be09427eaca0313a613d45094fd388c20e641f147cb8be21f2a2dcc5d10b713f462e685b89f9f104466c4fcd8a4a150c28e48ad86a60d644564fcb827e058262ac0c118aa016a7e4c047190208d27e3c44b08e53f1627084e7038e02dc249806d08013f0602382349f6f170c12380b69e433e0c013810b06513bd61f682849ce701bc7db4b53861a2d4c7c84e678bae34fa717c11f0a12130a6e5c1250ccd0e8631c851d0a420e847834daf88c6106a5a8c64716a1364629984469b13092432c85870b81361673985e4847f123411f4d4d844232da682c4190a3533a65e4827e9883011c7ca474589de1d1477a84b0985b014c77380ef004d2a564b7834d12411f46639845d09c11be614d828d1bf11b9e0db80d918811b360db8178800b184c06382d3089601cc00286f90c11001637386bb000a0a2a229c0491859038e01580e3030a02fc0b386cd00b90e3e229838f079d0a8e151829f03f617923e6c5f50b0238ba3e5c5810bcd) (ReplayFast.packedGroup 6 0x18b431585bf006a1b1c7ae8b3715322c64573832f009604b41c581e50b6a1b1403b80108d8f165436387578eae16c42d98b1a8eaf2ba42d78ae08d8f190c320864510ea3f5412e8ae48bbf0bf400a86470c86373c06f80230042191417b860d14723d74197813714663b9c5218a4b149e3f7451b81a9025a1b1c6198705091e12141e58a3f0b2a177c1298a3b0b6209743ab45df9496190c316862b0c8a16b42df85df07d60f7c5228e8b1cd627027eecf5d026e006c315863108fe3ee65cd83449f130d147b54ee788d23a162fd8e289ce713c44894e298cd6187a6f2c6a300b91ac63588472886b10d47374d7f804a00646bf4db9868e3daa304c2d30c1102860ba8dc4801b0284003800d079d33661b581c106c933060eb8578989310442f44c2181ea05e25c5c5ef1f3a18825a4cbb307022e3a5a3c5f713d127162bf8651138a16fa5a2c53103b61f5a5a1c3bd171528b62428d98944f11b42b349e589e212ca4f0c531192127163448eb70bee0f9430f497185a2110247fc60117a923ee1248284917b3444413c7250e6e3eca411c18916911fc65a38b4283a3061c0e847d38ca235d23e3c21916711de6086813909f6057a27ec023094e33647ee851a88a7114c1488eec88a7009c0bb8ee6880f0a5434a834b858e033404a427584320b0a0e6c54d0ef1040e5f98ce700863faa07fc5770cea187a068c4f30105021e07f835901fe0c84041864106ae09d456a80870a0621a2043c08701f603fc1ab840701a213f4080834b168a09d41908aa707022b2c0e082dd15a603140418ad50206190441187c70f8a4054224850b00de27940ac8a39039a0cec2298ac505aa2b6a13ac0d1010e03ec07f8357080e09d427ec6410c8a191c4e2882304c509d607d867302020d2c13a81a2869703ec320897110461f9a13ac6430c5618c432386b7058208bc6ee87d300de09d400e8159068604ec16e8db9202a0d2c4f040d1810e020c07d86410fe213f4281850b12e2279406889f308da26cc689889b05de289a203c0ff069a021c07d86410c8e254c3e98f6a81ff021c320864701fe101c48048238c5618c4610813f04f2056227ecaf9070a2ae207fc08301f6191c07f882306ba0d4c06884fd1179208e043840781f6190432387d3080d1fc655a838515e91f4e28187d281ff021c07d882702c6140c33586710fe2187c07f47f186a6191c458862b0c62021c1ae882301f6209c0ac88fb06860b740b1850b11ee04ec32188f900a6020c335867105062af40ff81cf1cce1fc447f8f01202923ee1a986471162190c47c8249067623ec2e68abd07022c22413c35d00de208e07d86410c8e209c203cf6b027e140c0ae42739892101a043c823010e190c31586310cd6190433886470c5228b44f9890113d63a141a68953198209cc4f64cc18b9628ba516c66b010e19c43148823010603ec3208647145a33042818b2515f2057c30a813f1c5106f60de88f2998301bc8084a2d8106140c597482386b2021c07d866b0ce2191c1ae8353104618a445ec8ff10663b6c45e482386b2021c04184fd0a062c9457c8615165d13f632186471efa23e40378287066307fc733427384920d1c0a6828481ff190c32388f90bae23fa068c66b0ce218a2043c08301fe0344281808682b7011c119408786422b545928b2f0c861904257808704f640642e9408782b613f459780d7148a021c1398b9b18be2c1c572833109fa291404380c31bca318c34f8cc115e1034607f808301a228b44118b2f1ce612bc75ec6430c8e3a4648f89150ba22462516c08301fe190432384af124e140c5978b250c1e2cca411c50301fd1e561d4882281ff190432380ff12023af412d86410c8e03fc4808a2d029e055c3ca8b291532292c070802b0186016c34f86c106a604c23cac6470f2a1904480864311f219c42eb85cd11fe253c47d4a2d8c8e1904480864311f2020c3358671165e175c30f88fe81ff020c320864506423a141ac89c501fe040c1a68953145a096c3158631029e055c1a3827515263ee451c4e858c8215161ac8f88837b0ea447140d181ae03ec281862b0c82191c3188f6b184201543db8545037a056c32086471ed6078409f80d102bd06f631586310c82191c31781d91ed604fc3db8c211d22139c17184650379398e3238e631d0a384c27a8f889d0b190432286471d0a2392807c0c301822bd2806c0e102613f164ea820710bd3e7e23185e49ebb19043238f6a9d0b2cb447b4e638c8219143238855138a0d6c4724e338abe384a4e0c6430c8a191c42a89c1040e23926fec6430c8a191c4e68857040e23a265cc2fd0ee910de21b83ca956310e461f4aa987ca2c4a514c10111c504be0d8812e8107020c51749e18ce619ac3208671131e38244ef49718c82191c4b8454593c218ac318862f09fa3a44610854505c602da4f0c6730cd6075c0e4857892e324043208645138a202e080880a8fc7154c6bb47b995622b045548f9f156504f627686410c8a02dc09e87b90f89176624a9008895f19ac338861e869719ac338845f0c3d06f671f80b703862d120adc62b0c5e06f40dc84e4827b13f480f80b6810717641a5862d0c56020c09e83df048e171209ec0fb0696176476d86410c8e04f432f8a94827b03ec1a585d91db6020c33586410ce2197c09e85cb02b63eac4ba415b8696)))) (q (q (ReplayFast.packedGroup 6 0x17605c8d408003007400082fd05ee017404e8a6714e6116422b8a6d1b2e31ca04ec05d013e0bf400880010036007415d8d7f055202fc6a0807d084a060c04e80e30ade04cc5918459163d04ce22a84291629038e58684291639017600e801b000201745338a73057617ec31685e714de18ac17b80e30ea6298c2df85af0faa039623f81dc81c718ac33581bb0cfd017615480b91a820bf400e801b057635fc024862d05ee17ec21280e314ce296c5308075005e29bc2f38a731bf60b4c532838d00ba1a7c38386b31a3606943a98a6281c7109417e801d00360aec6bf800100220bfc154860d017e0274071842915d62c54014805d0d3e1c0c30440e3805201c40248b1d15da2c8c169805d00fa1a7c0c186b3034a123c0f0409d8ce6191c317809d030601f205fc2bb0c5a17ec2f3409d883a3c1c21080b31bde05e428e401b803a000402482ff05ee17ec15482c714ae01c405c802900ba350403e869f03063b9c569801b0ade2b6c5668ad708521164568845b19062a4c0d986b305ae0b545658ac503760154693403188d238a2015c03d02510076773801d05820af456380010c5a0bdc2fd8ad30036179c56d82d300622b3c22b802a80630af433986310c5e00c200ec2c1057a0004339862d0c6218bc17f82f70bf6027404f80c315a6179c00e802b0063015c3a9843518e6336428d899280572b3456d8ad90c1a2b3c1c58d1b0b5e1c3439a860a803b190c3228041087202541e5847f003e38fa000c2fd05ee000405f80b9154e311c5294001806204cc321864505fa0bdc154800115a62c3462382bb008e299c6bf8d931a81000601880110c8a191c154800101c600745578a6100fa060c0c58dbf1505007617e82bb1afe190c32282a9008e0f2c212801d1a82294a00ec6430c8e0bf4023823303d6078c00e8645057635fc1e5842500220aa40728dbf1a82296c52c8a51059e00ac02e869f0dc20a2a072c6430c8a0bf46bf83cb084a19cc1548183033e01f452c80e50e3e1a8c65840e58c1a1ad42398a6d0892070c0ee40e38c8a191c5538acd14ae01f40c1818b14f2005e0228128800300c4321864505822b340208001072610da000c03105822b3402082bd158e01d417e8aa70092004432186450c8e0bdc3068ad10896038c02e802b14f204a40cb8091153a005c1e581a70722000435d82d315b50006567870f188616b4129800081c7112c34f86a90e0e1c8423a847315aa10941f38017159e310c56c85ad0b66094c562403182660bf417b82a90c1a00bc103803105822b4c02e86a30d521c7c071825d15a1038e17e82c115a60af400882f70c1a1c3c39086b515ae118c07180e5084a11cc2288ada81cb039456c40e38a2e038c54e40e5883613a420f802507122b3c7668253089a0f442d98ac481c7069c322864700ba038c34f86a514f21b2c36c803d0252060c64c816715aa03940a58a9280630aa417b82fd0266081c01783a50ce617ec30684470062299c52b82bb1afe017435487210d6a04d4536425d884e3f1a09ac62d14e6179c2288f0708e6109c532403180220aa40178031026a2b4a018c02f0c8a191c02e807d0d42060c0c586ad1b7e00c45434207805e2a9c55a8c4714a604d60188de50d5d04ce024862d0c560bf417b85fb0c1a006c0998aa7155e2b0462382bb005e294c6bf8aab0bce0b4c09a8ab9090a0fac6fd85bf156634e421487b8826b2b041698a53155e13b456086430c8a0aa4242847f1bf63da40ee8ab3034a115421486aa8267006c316862b05fa0bdc2fd82a9026a17042df805508ba07741f58133159a311c0f58cd714c2010c03e818b150504ce0d280490c5a00bc09982bd05822b1c2f38adb05a610d456885c700b904ce0178059026607ac6138cd700863dd2099c1a500aa0aa456a82c714ae0b7c02e807d065e1a7c0c386c1153a04ec6438a9315ae132c0994135809218b417e82f70bf604d402a8d3904a634ec01281e3158e179c56d82d300ea0aa4242847f1bf6077456881a508aa1b8a09ac01b05fa04d4103801d0026335a103c5fb0c5a0bf400d81350576179c17b8c471afe0124154860d090a11fc20e81dd034a081c5898b3714de2c84573802f085211546ca42078c82097458a8ae914e62c8c13283ad0852081c2e6885284bb0974103826515be296456e8ae305a60e3421483d284bb01242d88a5915ba2b8c65282d30b8d081e320864710fa056e1ac882e826b190c3228ad915b62b1456685b104ca21d442d84850752213a00dc6430c5a18ac32382fd05ee12141f285bf002e094c0ad800195b22b6c5678ac505aa099400040178c86191400b8c8080230bdc01082fd0c5618c400880e70c8e19047b5834704a60d1400d85fb1e6d004600880590c6218bc103813501f206dc0ac4207803607960ee847f1d0901de32086450c8e01dc0f284ef09e623ca0f2c0770c82191c7398dfc80ef190c32080771bfa13c4503820710e501de32186410c8a13bc2798fc4806b18ac31886410c8e36e2008c2fd05fe177c33582f70bf6187c32386431b9e006c010862d0c5618bc1f683f3091e11fc24283f70b7e02dc12981a5026a139c0088b13152e2c2c5668b0f15be1d5c266825d10c90046315862f09ce18b42df86470c86373c06f86410c8a004456c8a9315aa2b3c3ab84cd1faa21c41d489b08023) (q (ReplayFast.packedGroup 6 0x13a402643d18d123eaa1e7c7af1d720ad46ae8ef086e304ec18a8370875b18ec195438d8752165a1c5c57f0c990e26186811b06550bfe2c483e10b7d0b5e021803b02bd0b4e1868f4085a30c3464d42cf9152227c2368896857b118c59d42bb89062f92158c1c31e510a2e31a863d068909d6345800b0bb202da135c91d0ba2248a134c055032d0996294825d8c8e19da11dc3bb16bd082e1e084c30c721b6a103c5f1053a357465441f989e239c20f4c5f5052a17aa0f3c4111959024e04980a7019e300415041e58be618046fc41e38cde19b421e8c65088906de0db82b119ce03a476141c78c023dca0dac63b0c660d0a0d9c5ff043a36320d7c44f036a1aca0d2c66f0345066632c8344832f07ac03e400d89ae1002004c1f504a5001e22681a9099a001c004800c800f06a42668006832b11345f0418b8d46018a0c4c5810b51061e32a834482cf03d407b8134827b161c7f841358b7616f431f40ef863203bc19d8366826719f431985e4820f09e42e14007800e0f3a072c1f9054d038e0608fe881a31b24387823c817f144c6969000810706c4041409f81ae320a043c05118dd020e03a82d100bd01f61cb8d2280ef04ec1a240718caa018634483730cfd016e2fd82fd04e901262818d488067095c6d0828680633e043ed402b8cb6139200ec6891fe90006315863105fa00040158f5d00620d1c029801d146e06e40f240318056000400e8a3705fa3d74315863105fe0bdc02a8e8508fe320c7dc402b8c82191c17e8f6b00660074320864705fa012402d814d005629dc0188ab880b70124019862b0c6205741a2805103760792024c66b0bf60fdc30f403380a20074339862b0c621904323862f05fa05440a481550fae2ae47b58347068a00cc553807109ca139c1ed81c903b9007600e8e84806700ec01a401d80660074000862d0c560bf417b804907d616fc12b83f706760e0451e404980660fac019801d000218b4315863105fa0bdc2df8d3904ae0d1402a86430c5618bc64f86e907ee0fc45258a33148228e45248a3f04d2165426788628067007402a862d0c5618c417e82f700663a1402483ed08fe16fc0ee825706f60d12024c05505fa3d7409d80e48067072c0198160806b190c32381eb046500c60188e128067014c17e80011eba04ec0ee81cb0c82191c522802b08fe38cc521401d803a0bf402986410c8e3dac09d81e48063190432286470106034427782628057014c339866b0afa15e424081c703b9007617e8034802301d44b8400b8a9235da000c6470c8a004400e800b00560af4000864105fa0bfc17b82a91ed6099c018814f190606e409f8033030606540ed807115e22a2455181e7041632d435f86dc80671124133802d0ce619ac0f08559090215dc2328033187e109403084710d421a5c03b403380b20fea018c6470c823dac3158631068a0d1c0dd901f18bd00ae0cc802a8017002c33987d68017007415e8001005a016400886410c8a191c17e82ff055218347b582671c26002c015804902b2014c09d81dd089211fc03086a10d521af434b872100ee030c2398425187e073c53b8031155d002e17e86470c823dac197800104ce007415e802d00b20aa40c1805b001605640cb803315362a4461b8c3a8067099c0168a211b4e1a7c3608c3b1445002e133802d0296018434f86a118721af434b807d14fa082c005803280fb0cbc13381e70476082c53d8a7706760e04540407795de30d4543405b85fa191c3208e130002099c7b5801d057a00b402c86310cd60bdc7bf816106d6014c09d813f03ba01c455c8af100b60e045928b0718ea32f202dc32f0c5619ac061855b00b6119434f8c390cfe0cec5728b3303d22c5a038c64100ee398a024c6410c8e1f741ac87e68063190c323820b0642002c4168795020d007677385fb000207fc16380110c8a191c17e82ff05ee0aa400e8031010e04a40098045017e02e46a0807d194a1a7c0248d3100e2061c55e809f155d01c654f809f1549012605c8071009204cc5828ab501c606ac0c38aa11b3a2cac59382d708b21aca099c0b900e201240998429013e2c8455e8b371612116c0c382d70356318c55286b30386116459a409f8c861904323809e826701c45818b15155e06ac16b81870d662a7c22c8c87162102fe32186410c8e2984537809f84d6165443c809d86b220b2043c6730306067c03e8a6714a629bc13580870702297a043ca7314de18b4315866b03820d8c3a98cbd0b7e298c64385af0f1100c60a98147010e06ec018818303b601f45338a6b00ee11fc09e40318c8a191c0948013008a00c2043c62b0c6219043238f88806319cc33581bb1a4e07842408a670aee02e46a0846301c500762fd800103fe0b1c024801105fe0bdc154801d150e294403880b900fa329454781830d3e00c453b856f151611640438a75035e1acc16b82d5150229ec0dd805519c60782043c48f1bd500c60c18071030e29d46988a8103560b5c3598cdf08b22a146ce8a8a803b17ec00081ff058e0bf417f82a9003a016431586310c82191c7b5832104ce11fc3c18c6302763ee40ac401d8c8219143238a6700fa060c0c58189156a2a846f58321010e099c41a88250a1613c459240018bf600c4000401b808e0f2a000c2fd003a006c15d8d7f0c8619141548001008e0f2c212848514ce) (ReplayFast.packedGroup 6 0x14bc2fe84831dfd04e62e684f1032903f66ef84cf1aad030e1d484f51ff5017e3ce8d87124a0164491805f0186194c3f180fd0bee245c2ed85cd106224741ef8ddf0aaa3ccc7db40fd80b2248c06186530fc61a2402f8d87124a1e744a7891d0b9a175448b8831079e0f4425281390dd2155460e861e8187361c49280c30a76173c02c89231bd20d4c45d865501fa17ec79a88ce81fb017c02c89231b0e24943ce894f123a17342848917041604341e740c39b0e249402c89230d121afa02fc05912461a246c38925018623f436c890f09e6017c72a853b0d7d030e2818d87124a0d4c45d85d9120d017e0d7805f122e1b6448781cf0fea01644918d87124a1e7406185db0b9a20c448e8ddf129e355c29d85fb0b9e37e479783df057d030e36c890f035e23bc02f891701fa073c3fa80591246361c4928ffb074a0ea446f84850186233a0d7c6d9121e073c3fa8757120d017e36c890f039e1fd402f8ee311dd055e28487d880bf017c02c89230bee1b6448781cf0fea361c49284ad0b9e14ec48386890a563824467405f80b2248c34480fd02ae247402f87710e761b6448785f7035e14ec6098560835f194c6bb415780b2248c3ce895481fb1b6448781cf0fea361c49284f309ea3d1c47e405f80be361c49283531176016449185f70db2243c0e787f503961e742ea883100de0f3c084813702b1017e6c38661124901661358d87124a1b6448786cf11de13d448388cf0d3a03ec3b58abf0db2243c1358d87124a1b3c47784f50cc21dbc34d8059123a0b5434e88cf0ee21cec48380fb0ed6289c46f87690e4a12c41d2856708d2030c3fa80fd08de11ac2b1879b0f3e06bc281814f02ae23f429f805f0d46314c51a835308810b5617486050c2d06be23483a50cc21dcc380876f0ea21b1c1fd8a47079a314c2dc85b70d3e0b5430981af070d01666c3892504d61b6448786cf11de13d434e88cf0cc21dc439d890701f61dac3b487250962159c2d68059157e2cc40ab8a4c8ed71b6448781cb039e363c3fa426b8c1a361c49285d7122e1774418826b06a63b4445d46cf8c1a361c492879d0d9e09ac2ee85d71062245c2bf83c11dfa08441118bcd0a122ff2367c6cf11fa13ec64e89070a9a149c6e18e6f18c11b3e6c389250db2243c27986610ed21dc4367873b0f721fd43dd88df0ed6233a3ddc6d9121e361c49284f30cc21da436787710e761ee479587f48f731b644878d87124a13cc0e78fb30ace14ec23689070f42237c24d852702ca0eec26280fb0ab91ebe173878388d218623b5cd87124a1b6448784f30cc21dc439d846d0ac2241c29d8dd48e0f156c2e58e3b07191b7647f8df88d9717dc80946c18c86354a268c54f1aed065636584b0818731ac6fc40598186016448e8469074a1b644878c530ed61ebc34f88fd124a1c1c36084f3032a1ee428488ef0f76248c23688df0f061b743b3869d0e5e36f426880e10a7e0d4c09647bb874a1e7475b89170752237c2fc894e8f730e94234805908051ebe28784028ed7140c1ef83fa8b9f23bc47e86d9121e13d432e879d1bd20d4c45d87af0ac61cdc39c87250ed61ccc4f284b10cc2134c26880fb074a04ac1e6806f02b20ff406c87b90b9e121423f88df016e07e40dd89171f4e1b6a3dcc92304d6175c32c82491b02245a3d7c353117619746f486d9121e23bc0e581cf0fea1ebc49187b904d6175c76889168f7313d434e89070f76233a3d7c6d9121e073c3fa835311761ee43d786551aee153c48347b986a622ec32a8371119d1ebe3d7879d03ba17ec344865d1bd20d4c45d806f0b9e40723d7cdf9119d1e562498789880631dc20046dd8dba248a3c1ce350cc21b7448e475789361e5a3a9c11d0786130a39ac24d03f91c867ef810509811c7e1d884be8e1b04640b147038a16058a36cc6d90a86241a371c6551d920c541b98e2c8dc30dd41b446d98d161b6236ec5d71c62245a36cc6bf1c36249235fc6bf0cf91b2e71d85968d8f01bc6f446bf8caa37b235ec3790e211aee3048bc906c91ad655d834d06b225d2359c65709cd1abe790811b0ccd1ab62a886ad0a3e146c0e086350d091aae05b854f0d561ab633a866f02651aae28f851b198a18d431c8e230d0a345c2f646a999aa17b42fa8bd28d4b0ef436d46a18a6612fa34bccdb1b7d193614e81fc8c1705bc5fa4009868a0d1c17180088c130b8c12c44a3861a128a2f5c5f317a9177e1ab881c8bb3153474941898be206222e3c13f184a0b5c7c08b928b6b15346f345b18a9a12843cc45af8cce32dc08d8c7c8b2b06d42e0455b89de39c22acc63b06320c5c6ae86da89af0bf431042bf899e170a049c58103ce17f40c48d6503da00fc15f809282ff19442a4867c805700ac6b081431a5d05e60bc817f0386146a267c2e31945043e090810f1b5510fe06580988847111c2948423087d09e613c82528997067c01e819c8903010c01f81a088eb03b47234473861a2d447a5447187ae196c24c864507860fa47c087791e8207d4013445d81d205ea04ac03d0129116625484a717ad11562818c7a889f194c611444b9c4e3cea224c5f30e290a960128da5054910e62088ca6886f17e43448411026510d60108015046110a67968598884f07246ab441f8bea0a5416343f79d9e32421f6c5031e710f862fc869117a10f4e2f78cd51d9a))) (q (q (ReplayFast.packedGroup 6 0x3860f58277000a013c1f781551d460ca206fc6a9098503460be80f881930c341a240c79ae2155a062c04b0d5d02ee3458f1c812b18fc041c4a9094e009a03ac07512d20d7441e407586a60d4443c407380e60d441ae87fe80e71f7c1a987e6809f00ec119857f1fb1012e1cf8b5080230f640b38026800b001413b83f3007607ac0288011009609e46e68f8f0c462fec2e983b31f02061a026c4f109ea2182025c3e904ee00ec01a8051139e3a8c6d68277009607ac01d823300a2008c790404b87d20132008c3e904ee07ac01d8051029200446e68ea3009601362cf8e24809707ac65040119f7a04dc6ae400791060bbc40e400587e600440028b7b07e605345c78b6107022eca002c04b002200141fa827707e600ec01a81eb00a2188c02680071a763ef45fd859f07821f2c6ae8f7b026e2df45ba8b7f0c26287c4f784f113b1013600282771b9a0fd45f383e91d460ca47b5404b984e001c69c4011800a0fd41f4827707e604ac02682df184e30a46e689cf0d66012c5dd8b6b177e2e9c5cf8baf01c2114406381b106660042025c6230b5a012c03a844d00e6020c266823d0e1202545b28b67009e2da204ad00d025e2edc5d2861317ce27cc1aa886681072dbc6638bb480e7113436486c30e1e01cc266823c80eb2db45e18bb3178a1334097845701a1013600283f507d209dc1f9803b03d60144197807516da2f0c5dd84cd201a3ef436483b3077a1c3c1c78bc11f2a01346db87cb1bb6094a03ac32f000a0fd41f4827703d600ec028800704f234ec1298f8f016a3ef41d983bd0f96357420e80df00ea2efc5d38b9f175e114406381b1002101d603a8131025a13340d88bb480eb113402586c90d861c3c03984cd071e2e845d4804f176101ce0258bad17462ed4027c0c70105001e32c800507ea0fa413b803b1b6e288c2df8c7d0cea180431c858909820f2a002c27707e607ac01d8151009e001418c800701da3e3c5a44007800a03a406f802306fe01d40d4804f065e0fd41f4827703d600ec028812d0d861b5c0038bbd170e157c64c80bb03062d6434980c9012a15d41de8232800f037c0d480c501d20c6413b803b03d611340768d3b00e60952002c05103d609dc01d80351466013c01d827700a207ac620837f00ea06a40a883f507d20fcc31b8659067a066469d825301620b2c6ae8c7d04660aa451081171a0e2d24003800507061b12002cbbf173e2ee40028b86800f001c5d34075809e0dfc1c08277007600d40f5805100ea2ddc7c7833d066e01f4076c0ed02163474119407584ee00ec01a805101ce0ce419f8196809f0dfc13b83f507d20fcc0f582df184e0944614814905961c2c5bf8b7b16f22ddc48e8b7516e611440628613009e06ac03a871c8e171c2c5d38383175d1c2e3628383000f2eac0038bac8d8b2ecc0038bb486ff09dc0a886c5184e30a41bf46c587ea09dc0a88b9107d22e340a48b71099a0fcc5c7844d007600d40f580510d8a09e47c7837e8d8b0cbc2d68659047a1c2c362813101be28ce03e8d5d064a08ca511ca2304ee07ac01d8fbc944736dc2bf83e90b45066669c81490331288613b81eb007601446f08eed0466008c2c185ff0ff127960768dbe938712e45f640dd83be03724e0c9c3141a27cc27789dc9363090413e49718bea163c3adc2930bcd108614a875a846f086419640ef97a608dc1a1404d85be34ec32c8f81009a311421080ef12ab05dc4a7c4a901f124960e083611841248e6008f030f3124765be855f16f500e602880391ffd066e084819a922f128427244438c52110c06688fc921f1a2431048318bfe20c46818d5c8f1f18f424e849f1e8a1e3a25bc3a9096e0e32483c6370c76170247ec44318ae10f2477c2930b1e3e9246fc6550a86370246ec29303f91ef67fb86390f7922ee1208282909f0c6463f423b8a1208ea252c2930b1e07f222ac46d0c3103ae281813f02ba3f2c427806f0042129407584551f2121d61de86a28723126427c84fb0d8e1aa41c884be809304fc0244871880a3352432c1bb1fe9218e7c080270b1e35aa30bc21d05fa3b0467f86170591216e1ef86c6906320c42d141298046006409447f58cb61fd2427c13f02ba3f2c01c812890630ad411485aa8ff3340c70f47f589ce0a2c17181ae8fb73e043ed47eb91561fe4080892a8fc73a7c3f547dd841a086c01347db8cb630c401840b9817235123ecc63b0632387a3ebc3591c191eee72889268f73405c43c479f86b239d23cec90b039e1fca3cdc35911b91dce250854d1a12194c66584e48ed722b473d4763941a073c40b475386ae212a3a8cd4706451b766fb891881cb18dc318863d01c905e60bc85208d53043408e8026834f04dc75840bb834e02ea32bc5870d5117ae2f586dc88ab195c22a4007818a001a27ec40d09f91ba62f78d848b9f173c6ab46d98a121d4a132c60104c909e616d827885ff195c17f46cf83e23f6a363c4fb1fdd1afe285900a82ff1a2c0bf46a38be232a234fc6530fc506fe0df8c2e8c2f033c55846058bf62e720d6c04b0359173e0078f368b7300543b145b78a5e3d422b1c5291ddd14fe3448f0088d7154475044418bfe39fa174c3171d7d0afe7208e648563145c15841d18086306205dc0bb03a109ae16d8b3c84ab0954129832f05961102105c51717dd06be31a8dc6832b) (ReplayFast.packedGroup 6 0x83c1414135843e0e2205fc13d0fa6161c32b8bd307b2118409a80bf04f1245618686670aeb15d4193479386b224522a0c541122d06fe2978792833b14c40ed819d037e057253ccd7508c23352119c03f046529de03d8a548e171a242f7870b184529d62ab867c865f0b8419743358bde113c6118c8d0c6e18cc19a836694e7152c660470b8e160cba536d009016d29ae1aa8eca94cf0bd417d80b694cb029c5ef4a638ca21a122a9c553016d298629a8cfb0982297e24f8f768dcb046429a868b03b6141c0d1857d0dca059a3d7c7af18d5296e1bc80ba94b3058c0af81d30289295e16182c7019a0c22529c241004d021e13f8087050507561208234829b14c40ea4099819a0262007c00f029903b600780ec812b003c04a4011801e0042041c00f010504b6007812c8073003c01c40c5801e031206fc00f01bd0e46007839090c7003c43141d1801e07423c7c00f0f1d09ae007826a8fbb003c3ee46a9801e1aa2418c00f10611f6e00787da834f003c0d347f9801e1fe23ecc00f0fb1171e00785c68d5f003c3574a51801e3a3a238c00f08e1081e00782068ab3003c2ac4459801e116215ec00f057911d60078474949f003c6d5410f801e043a015c00f005511ce007847284eb003c13a407d801e01f2524c00f188100c6007803088a7003c2294a45801e3e2a15ac00f05691a36007868c9483003c7f34a3d801e3bb2373c00f0dcd1f4600787d09477003c79043cf801e0f3a51cc00f1a3d28de0078e3e8223003c0884a33801e3e52251c00f0945288e0078f789443003c7c14479801e11e24f7c00f19c527660078f80939f003c62d491d801e3d1247fc00f1dc121860078d5c907b003c6b3483b801e318a413c00f16791f7e0078b9a83bb003c0ee47d5801e33723e2c00f18e51efe0078c9e8aeb003c2ba47b5801e2f5a05bc00f016d11f6007847c804f003c01347b1801e2f323d5c5fb0b9d0f8632383e08f4f17bc2e747a58b1a3c5a3d1c36f070d1e4e300825c8f230c541b987b68f1b0fd4369478589e23c3a3c0c5430f310756007868b03a91aae00785f90d12104421c833d0efa1ab414781dd181e1aaa3bec5f9082210e422482a30c660b84611433d801e02d405480b306791db63448c8d0cfa18d431986550a3a345c7dd4139875204e23a0c385144d1c8e7558df28e3b07fc374c0fb0f910a9e31b863b0622308c6028fba847f1a2447f862b0002004c6af81ed047e0a9c170867e847f003c34488ff0002357c316862b0bf2308c374828f0c4a08fc33e470f8c020244163470b85c20a8c3648fe0865f329c1978fba885b11a42164133801e17bc344861f05fe04cc2f28c9f0c66308a384c0211e4d1b5e3e9813d09d2195a364c63501e219f2362c5870bd91b0e3288ed919a91ace14a8ebb03d1062604d8d5b007e06222decf9d019a0c1a2ddc5a506c63f3a2d2c5f3189115e63cc8dd90c72079a1bfc10106fd079e294841103ce3f8c28f45718ca60e3a2afc00f0106341401344cd8c660e3a22bc3f50c7d113629d8e04886f0d6402f43f5801e323a1f7c10b07050e7e0ef857a871f150c6904383801e3d5a1c0c5290ed90dfe41384b286ab003c1078f450b1a025219fc1e100050cf620b86aa866b0ac42f2432f8b1a36ba17fc5ef121d0bc62a1868b0af10bae2fa867685971534272419b82d6066a13cc5870bce19b46b640ad876a1a82055c00f02423e12051c0d705b20c2202bc24d1eb1015611385ff1f0d014e0928b8480a3149c67a401f84423722009c0910c020b22007c2cb06a60d641758791001e1df408b8ce70f45003e17582cb06a60d643c882f10f4a0d743c280ad0146015c02a805300a2007c0098183015613b4285833517c6073c0ac80fb09661cac39287710e6e19847d985670a7611a43d38283050a0ff4110821907961eac18385cd001e10dc3ea40ab85960d4c17583590f220bc40c1835d0f0a02ac051805300a209e2178c509023e3baa13cc16103c2191c02a805104f20a0a165cd870f26015402887410f620d443c68283050a0b9c17884ed0a12142c3df83350596339c3da42cb9b0e0b2c07d811709662d2c3968701070d0bc632380ab0146014c0288eeb02c2047c08b827903c10bae3a08792859702ac1b787b519ce371407d811702ca11743c087230f8a0b2c19a8c0d0ab90b2e05680a30d16333c341427980ae014400f801308020ffc24185710b420f2a13bc1251f1a2e1212ac5fb04b9094622486390f3108f62e5859683630a741b541ab808a3c2a0d4c7b30c761b4a0ccc6750bc9065e17080e4830f34ec6e940f781ee3bca0b3c535098d05363228f6f09720742098c58503d61692097c37b003904b63298f6d0d12113c30f86210cfa0ddc63a40f98d463faa078c51308c63e4a076c65b09ce2e0c31e803881c30bac17888a8809f17ec6364039990a385a01ac03506a60d44434403590760d744a94005800a09dc0f5803b00a200d40a48039009e0ca4078830d04a23c8405882ff028900e60a4827703d600ec0288dcd026e3ef415a8038806b001413b81eb006a37347c78fa71fb2195406440398cce3f6201ac00504ee07ac01d8051009e00d40a883291d460f647c1403580a200ec0f58277000a013c01a8039021636ac712403981c2057201ac1eb04ee00ec07080350b7a16ec1ec803902b9)) (q (ReplayFast.packedGroup 6 0x2dc31480d3001a00e42fb85ab02861a2409789cd0c521a7c05b80d30caa136a0a1c6550072190c2bf83df1ef6360412688611dfa001428183fe802f190c09f806f1db6140c0b084e302620f141d980310fb61f7c51b8d59002e167c7bd41318a0604fc271806f02c23b6c1a483ed08060f5c06c849716862af4157837b03c100361e281310c86050c15a8e5b09ba003226dc6db08060ff431c84db153916ae1bc8fc28b4f15346664585878201bc284877b0b0612745fe44c58b4e16ac31c85830b0a19d435484c4957b17f476f83cf026e3e9a55dc0830a352a8e2c085f11b921a8c5518eb9157329242f24ab5844608440134ab38b3a128a558c1530aed20ce0a481ae905f03a45fc443b905e174441942af8d46190c021810913b20ad40138d690b463b7c68186750876125c6fc82ae955f17fc3fc4a97952e168a555c25305b60b0a42ac0a7016a125a026c04d10a92a9e4f387b486730ce40af4aa59d8209ec1fe4aa38c8616047bd4aa19a76179a16cc2a105b2188a54fc861056a168a548c14315212a762ac864300112a6e2fb85ab169e218254cc3c10a120ee254bca91026e0ad24c0c98109e626121f4c3e9000a3602347cf6f02bd136634784d91d692a4e73482c487730ee42d186390b0a037a548c63b0c6604c2547c7b50b06128a098c347068a04c47c74a8b891a11ec05b4917815202cc0f048cd8caa0dec2a586808d23356c01b840281ff123c348850b1d4e1e2c63b846501fd21be00283fe813b3f4c7624039807202744248071133d21262f78a02813b00e4038884900720d642e6809d00de19544668647061a118433386af10de245a501c6550d12308c4fd861e90df04d4186864700de19540a5810b068a009c4fd839719760ff23c9c50919f6280c35c45d59c76166a25dc0830a4512be08f886f076235e20adc1dd0c51027601c815b0c4612bc3448e9b0caa3f0c30f82dd0bf6368c7cc80d31092027465b8667061a010c5a982311e46009425d415b807227ec545409d82b61e4c2ea809c82b717342ed815a95173f0c01c4a89804a00641184a878a123a9a3d0c7a108c62a12151c2a30bd12a1624d852702f203a4290481b903620a2541c58b00ad29f608f866693f70dec1bc89cc93ef044c1944849909227ec53e89f6909300e4424865d0b9e17bc6f449fb8cb227ec2e049f7849a19644fb85be94fb09341ec86ae939b11fc24980b690af3d344e6485590aa13cc42b4a7b82760d02536c43503a129ae1bc80b6897712ec1fe4a1985220b0a4fdc58b13ef1624357491f8f7e187a2b4c6910cea15a430f4113824e044a467c11b04610ed629983c9098212fc1da86a8879314cc24e87b10d520f24263487f8b1618e42c486a9098108ce1618233058921660eb81609093212401c404f85fa013a407c49b101d21266ab83791e662a046ef8d57039202da3f2c3df0cb604fc2818b830b7d1c360ed870c830714b40c1424f8a5e060e0bf8a5b140900e601c85cd0bae060c32e85d306b2247c75e8135061a27ec4d38a1917e6339c085865506a9060e3f288cf0cba0d6433481830cb200e42ed85d710fe093c42483731b8a2fcc6f080c91c5605dc081885919dd212601c85db0bae212243fc13d10fd22860b1878b097207423f2c0390bb6175c46788a10fc9019e12480670505233e32c824913ce3d0c0378283123a21ae6c48e830afb0d6446743db87b63a9a01cc65d0afa174c43580390a1601bc32a83590dba3af4186886f122f0e5c4fb486f80de118409a891710de009a507c06f13ce0a0c03e802713ef32ec1ff486f82163542089c113004d15f601c8a5b0d1621bc435857d14f521ae01c85d110d619541c789f690d700e452d868b0cb21774437857d071e21aa502c50b0d1629cc23e8a6c8afb142c32c82491e8601bc4f388fb05061f741838bdd123a12440b1878b0afa12f46df4a0387621aa226ac3cd025613522cac65905ba16524f3c3191f6121be43789e7183e24524f3c5d1183e1e4a450c65d183e2282437c03914b6053634585310a160534539847c817f0dcc6bd4039817e307c01c40bf817e245242cc647044a084c42c40bf8072307c05f480f8c8a3abc62c40bf94fa197405f88a0810f0d6447c4039810e00e450285dd10de17445018a831e7d00e601c8a7b0072021c1ac891917e6087c1688ce70c8e0c5408587e18caa0dcc53586e28073021c2ee85d100721f844078a830fe70d643f940398072021a4e9ca4f01291e8e5328bdc807300e43d189d290b3020c23947a399ce03ec32f85dd062a073c60888591e1e1b4437e87390aba159c0b286150f4637124e9c65d11430d643344039817e0b445f9821f041e2a0c01c477f894e1dfa01cc5d11142339c3238315039e304408589d3141e0fd401c89e70f0a1bac37e8f1895072fcc10f82d10c8e0c5432c8249068e16e41c18a4f108b32ec78840bf8ba23a0c3c9406795023d0c124865900ce01b44ec8343068e0de465940879342177442280bf14fa1964124830d068e0b441a1837906f62a040438f430b722472540c3dd1c79245e0378135122d29f61ac88ca817f268405f8a0e94f70d7443b4a11861a01bc09a8347122f118409b8026922b0d6448c40bf922e284432e87d307b20d643348647061a245405f4917934236244ce475182021d4425944618482) (ReplayFast.packedGroup 6 0x2882116c90b09ea23aa0c2c4f1129505c60068e7c82b318dc31d83d90b7d01de02a85da8023003407e80110bf6173c3448cb902b20bf42fd807700b5056607e8011094617ec2e788ec80ef2f2410c8076828705d4290401181fa050c02a8010828703f42fd85cf0bb503fe187857519cd03f60a180ff1bf203f4054853f0bf23b4c08c85090b4103f60ac8171092603f40a180ff1da6305463b8a8682e3050c07f85351da604643cb8f2b0eae1a646fc8a5e81ff05640a180fd01fe08b40b840ff89ee03fa0b8c14302b224340b880a9037105c600680fd028605640b8890c82d3194c0b44171982205c40dc406d860201b4019c033050905c6249806d0a1221943c44169816e32cc2aa84e482b31d340a1c143168e241a0a1c9070bee14fc34480fd028605641e783d1002a05c40b980b7012e05a20b9c3010d9505c62fb84850a6e2d0c1de87751dfe09ec552840309b23f4a0acc90702860034507881e8287241c2fb853f0d1205640b983cf1d720f441508143063a0ddc0b8836c82e7241c0ac800d103e20dc67341598d12241c2fb853f084605641e783d1004610743608539028612a42a881730a45056600680fd120e17dc3448dd10a7e108c32e8073103e13144aa84df106e0cac115821701362a7c01183e3060601ac36580d702b2332c3f885b3168206144118b808607137c2fb868906060fca41bc5f70236042c54d8217153d0fce2fb868907e6188235bc353106d0fce2fb86891896078430f867f0c661b6c1f883f30005137e34486530a061adc249806b0d96035c26f46b78bee1a24227830386061882211c5f7090a2d0c1de86a50eea1adc2c18422920f03f44838df91349137e200867d09be0582483c90d01fa241c0068a49061e01bc6738bf302162fe410783830d760a1417c861706ee294422e89cd0a9e119e20983d508cd292607e89a5948a17344d24a45801a392a432c06f0d12194c34f886514a219f414284cf089d219628188651ced215e7458856803b0ddc00e45db801a176a507cd0f12ab18ec1888313129f218436d49258a063d92486c0fd11db0034476409d8bf2121464e853307760274645474d920e1d341e08639001a38bc40f4907801a03f42edc65d0bb523b645b85cd11730d4c1ac88b8898b0d7426245db80ea00342e685db098920fe10b8bf902ee2a7a3fcc90d11d91e1e18e89548d2324940e08d070651059e0b385a18d32298213bc12504ee0ca41e183b11441048608c85090f2e127c52c410f821e087c10780aa81fb16840068df90d2203f2087c327065a048451040fd8b4237e4006865101fa241c2e0881f021e0ca2055ca2101560ca22d0c4370b423be475b83b3078a085c51d45a1886e00342d08ddf1aae072479986510d220c3c7b68bf319ce02dc5fc84d108b91a466ef8d57039203f41be85c305ba3bd47d641b980de047c284816302be06e40f04617861e2fcc67783648b47047c3c345a1886e16845f98ce7086a010c5278c7d1fe1168621b8647001a194407e85c1120e18e42c4832714da0ca22cec3dd0aad161616b823489f3142435c44dd939a188a26dcc670d2113161a9883e89471a242fd861688832a4c161443b99d211021f6c3d104b10b1606582c487732a1467d433b8a8624946e04337819e39a2145c4fb093214cc05686a909f100e60218ce68023207c006c03900221f04006415783d6094a0a0c0b11dad0036008800d0caa00e432181410782161428484c50492360c1118211141d05060088a7d002200e41e085090d720ee42ff81410cea055c0218c4f1d8e264a116c5f71531068e2d586890caa14b4466850704e90506008803907821312008c039002205042c085f11b921a8c7fc8eb90b02190c32a81a3063218fc09b83451daa30143e541a38be2160455c4141802200e46a68436826305041a240f3806e068a03bccd10501015e17d8069050d005e1bd80768023004432a8039002e015c2c085f11b921a8c1d98aa1154d015e01c80570c861954008830d002e03cc1158217012a307c371899281e708ac2ce859f152d034e69d8aaa80af32dc008401780220c3432a80391a3a005c2f88cd51b921a8c53c804b08b20ef420d4017802200e41868d1d196e116400b83731325005e00b86551db1005e01c8011061a347465b822b042e19540798a9e802304c40698039045a005c145837300ae15f42ff857f0b46340c1b986550c8633543e9813d1492004419d83371ede38c44a786d6845b04c40698057051608b40f5813d086d0a2e02b8039008e1a8c21b4017802e04c406940f381e60d1200bc05707da011c01c86430afe0ecc52285a1002e0a2c3fc401780ae0fb402380390c860ecc4ec865519b6005a1f6c0390afe195476c85a287bf00fc02181a2871728dc0d140578262015c069c35901a50abe50285491a41015e01c8dc90c8615fc77e838b07662914157837300ae020c4c942af8072190c2bf838b1dfa0ecc52289d9001a0abc255828b81e60a2a157c65515060252098c0390bee280a00bc2690685003601c8017001a0abc1e08130802f00e40068d4d055e00e400b800c855f00e40068689025e1a7c2d5814394a21b2c05b400d86b200e40a1800d01a60abc54784a315662a42157c143001a0d6465b80d39dd210ea006c1430caa00e42fb8689025e1a7c2d58559139a))))) (q (q (q (ReplayFast.packedGroup 6 0x11e21d8165008e06e415280530ca2161c260810f0b9200941cc88df180a1b0a0dcc43b02ca06e4267c6510b0e1704260c5870ca22f4c13c85e7099e3b620dcc43b02ca011c26081b889bf137c1a989670ba2258a26fc5d70b9a0d4c4b644c188761bf426f85b1064a148c1d6c661082234fc6b781ff074a30046b28c65007a0eb44204325930213c427a898c837310ec0b2804700a504962a686530ee619bc33e405389be0d4c4764047887605942d181b90a6a049467680530652011c19241b9887606e408f84fb065a083c26041b98a12047c03781b9014a160a26fc99d09bd1bf61a9892c8c0b265c7d988028af317bc34482ff0c3e3e6c0128bd8899b1a2432987a1099912ce25989828abb1a24266c70b0cf9079e2a184cd0f02079c412452386a624c21f9c97d1332262426f80c287b3150c29285230abd0e1e2f98c9282cb059419ac33506ee0dd42f78689127505961878d0f02c90d9e2c68651197616fa0b2c30f070e0dbc1b38ce701d20e0c323830f0f4a339c07d8bf303fe0dbc1b2828906ce059460883d906a6257c4a887fd128a15743c286d087b3191c18787a507b2181473343d9861e0d4c445894d12822f1c3c286ea870f191c18783ef0f4a30445f981ff06a606141c38e6712be25146d483d907e50e1e0c2830f12b6222c3fd896712820bbc0e78f0f0dfa0e1a1ecc3d90fa50e062bc8679070107ee41b81fb08bb2fd4150845c92f717e424283bb1b210a8605882a119b1049e1d484b50719044e0938112858332ec0578f228303020c28e409783023dda019ccd30582025c01b8032864b0c9410c890d86263ddc4868ef30303025c052818084b3096413f43a38b120e8c2df4033814e00ca06ac0d5092d25961cc810e854b043c2c682a5081d24de2c689368b8b16242e2495d80d2058a4aac06903be05824a5c1b7037615d21a5c34b0585250e27e847685b701bc6ac82db050505e631e831302f124fe48b888d81b21e223c7c2870f1e0a0a0ccc633126d05e60bc841908ed05e60cc8178908317cc2f244c1865218ec31e84c1108219d444685e48a47149470a44338a3a148c33a84330c3d044e3d881129277273430f42db85b60c1a486c30f14420a9448649378bde1792499c0230a4e10640bc492f8162029418343e387c60fea494ce670d3a271a486c63b081e28820dbc30f06ca0d9c14d8d19036e05821eec0b708fa0f74200440f881e32b246fc58d0bd913ae27589bc916b0ea44ee44eb93b6286c25b8a1489c313ac0a584e0857301ec15c488d808e0e4c51089f690833e3426144458a6611121d1c6350745208e1fa85e68b07199c41141d180862fc431f81d10b0608c2219c4331bf5208e446815e8bb7191c1878094808f0114023832c8b4f036424b44b78b9612da2a0c65b09fe04fc2a042758a5e0d7c32a85ab04e911e61b988de873f19541c7417f86be05fc52d8479073e02da286c655116910ee1a9850d06a6176c21d8e7d06ba208c420443b8bb60d4c4ae801112ca39f421d894309ea19843b485a71265176e1a9890d1cfa0d742ed490d86a6259473e8011126e25740618943182224ca483c48f0f1523b6495892f1262030c49448cd88da2f2a2d3c0111e4a34f221dc11f04750f7e2928c9085e3149417842cb8942194c165423f89ea159a0e3c4f10e45066e29485a6810b0bf421d401d812214dc2fc8653047e3cc434f8f6d003a00040428a371516357c1ef819b03da071a45ac6890d0102160ee8085016d16862bf85a0912719ec29141958bfa142c71883bd032a120c15d8fd30d260fea181c30311ca13cc47448659fa60fea0a2c5071b76058c0af849f03ae05123cac0a90f2920de1b58cd908b920ae01282fd0fba17ec50c40a38026028c38748258c6a37023d7cc2905be37820e3cc6b1466071a2aac7af0025095634482548aa715542a9482384422d0a3c7c2db04b118a64e6862880a71e3c02948058f620a446be47d1816a1f421f7c30f07dd165616d85948fe31a2c539470d8a0e1c3219dc63706751f0e2958ce4872b0e544e147a18d12073227ec52909f90d7e34588cc832f0d7c0cb44738c8e11ca203c5f5080d1d3645c8a948b8b0e8c31a85c4883b2a1420e80b31a0e1e8219dc63d06763f3238fc397079701141e546c1843e34d2089c1130f851a6634c865904923d0c50846998d821a62365c37706ea02da360c30f07de16241ec8e2488ef288423b469986a624ca302c3530309044e1e183b102261ec44b545dd912629c4402807b12f503de33a863f1ede03da26fc9a70b9a2682008c4370022177426f8353001a176e18588408b6716241ec83af094e2d8a2d0c651012911de51d802107050f6e281847707b50c2e11083270c760c4418988611e250b06160830a87df0fbc6734575800607140b044df8022175c52244d99d460f6451040118022003472444c5905613d44124185898a061449f44c589ea13cc49d44a38a121e2a211c8b509ea22ba1f9c00d12ce17344b6430389ea0c0627888f682e3073c513415982c6039c0b040fd8786010c26340ab8f62142426085090e3e1aa203bc68919710046008830102e201dc07e401181fa05c4008815901550c0607e815902e20bf410c805b188a09fa0acc1711e2a0042055c301044a084c687815901550c0607e832706223a8c30283d90116) (q (ReplayFast.packedGroup 6 0x87c02d80a10cea191c329866f0c7a05f4411405b8a5615342af401f808e191c00f86890bde362c02d82a705220c9a02dc05b1935007e00f80e500da00cc6c384c081cb011c2988647021e27842fa811701430ca4196821f121901b613b8047824a2fcc10f820f008e020c1108ce7061e191c0368e5b0ca61534050839d0b2102862a68653043e0c3c32381cd06a901b66c381d7008e04941878c9b17e63174110820f19ce00cc32380a118062fe415086bb02ee2474072810502ca06dc1ba806f00da0cfa0dbc12519ce011c0eb8bf3041e0c3c64d80a10542300c35d8bf902ee2474323803304423174072810502ca185c053806f067d05967d08a510a9e11fc23341058d12339c2928543064a1a0c1ba89ee81cb180c1fb806f036e03ec276815309d60392050c047024a2fcc10f820f07b20cd4092804717e6087c10783d903ae020c1878c9b19ce191c1f7810b0b1a10641d6835502ca0a240508d1511250286019812519ce0c3c64d8bf303fe088462e810500de011c05081b7800624fc19f410581f613b40a980e5020a0bea0b2c36b06c60d92082cbc70dd61cf439384891bc612da072c817137e0f844544047824a2fcc1078ce7043e03941878c9b008e1172072cd8701ca075c29c8675024a2fcc107830f1936339c22e88370dc60fbc037850b129616340db8105000605944aa883c81cb075c092830f193600cc6738bf3041e117407d82210c8e0e640728a0083af3044092417982920a0a092c1790066361c2818125132905e66c38033135605e408d833b05a2086464d85f50c6e0d2c147809d1b0e075a04ec689013a308a0ebc179023e00cc0eb830b0981075e19d85f5193618ec18881790216046c013816505a208641a58bc90c6e01bc285827d14ce075c2a585751b810cee6c3817907a20cec32a830d0216046c3238355196d0cee19d82a707060c9a19dc3d102f2047c019830b067613064d4898f12fe268c4d6899b0e0e262a25bc9ed13ae26ec2ad8a08891327ac4ea8d11140d105645a89be82f3361c0bc8033135505e66c383d1065a0ca410f863b02f10f460198994874327b44eb84ef14110a462ae8489082907360e68e14846f14ac0c7816f06d60e84148809481cb08dc4fe85cb13f1016e17e85fb00b60bfc1e880e486c70d8c2f644b385260d2a257c6090cfd11865ec861e882b18cc7dd43e18ec629da1d7cac3156e2ab43098a1e86fb152c1be43998d12340217dc897114a226425b88a2846f26d44fc81271395031e14f8c05016202d4063868482fb3f8433f417182fa07040e18680806700cc168821908760c9c11b81711b4a046c510417180660864193863d05a210ec2fa817119aa19443d4813d0fa629e436b89651cf20bec62f855114c635b4348866f0a3905c601982d104320c9c18881708333009c23a80e709c905c6037878e82cb10542f2403d880e00f420f409d994619f2019c0331a9a0272057c3971b350276019801f087500ce019809d0f4e1a6204ec165006601c40b28399013a31c4019869f0d1201243ef8774813b00cc1cc8165013a00cc1cc816502e20f842768c1f026a1214037878b08c21e241d7891702b202ba0b8c165033205c21cec39d09c10e660b28c1f03320594006839918ba177204ecdcb013910f61c28b90873332dc0b243259562382a0ccc0330bde280c0b2c033087617bc0cc89e902c90666019843b087a3a6c192820f0c8e15741cc8198891317bc1e88260887b00cc21d8bf3054e0c9a0ccc5ef0d1206642ae86250c663e6c7dd43838bde1a2430f820f0c8e0c941c1855d03320e6631989370af23eea1c1c689091211ec1c18fbb0c66308c801867c8707098460280b10aae3232192c325083224da192c21f041e28ea0ccc55d17b20662089cf9b05fd00ce0198325022613b4257432580660e640198655022613b460f8135087a0eb41c18325132510f6186810b087a0caa23bc65506f230f2192c033022613b41cf85d906490e0e0898033061a191c1c18bf319ce083c10f865506e63b246e9834501d209a46168cbb08ed0e0e019830d0c8e199c08584b30f4a0e0a259c033022604d465b820f0cce042c18686470caa0b04013807d07ea33c423b8343180a17b223bc4ed10dd10f609b89e7000a057a1f9c3f5004e33c42f24113806629f40198c1f0225073633781cc822700cc09a811319ce042c1d6cbf3061a191c3f041138066044c1ccc249027a1a621c3cc650879044e0898033001a37cc3a187251322166438e84b2822700cc1cf8113006605c60068df3001a1d0c4cf8599130e07fc374869c822700cc0068661001a1dc439d8113075a181429d82508227044c1f989a082271da43b8873b001a0c34089869d01f60cac0ff8d3d12f2265c0b8880282272614400817112ed011e32387a508ed00ce0198bf3041e339c0238113070e00cc1878bf3041e10ec023821f07b2191c1f787a506a613021c3c03317e6083c0238ce7022600cc5f9820f0876011c10f83d919ce03ec0ff830f0cba191c1f7836709be24a44ab4033808e10ec32384cf07320e1c019410f8a62150c75a810f004a00642af4033822e2ce40ed86c10065148e432843c898324f427889488733011c37e833b8a161a2c2a18525071e049466086351f9a34646838d5083730cec178838f0656014e31a80811f99) (ReplayFast.packedGroup 6 0xc141868e97027a02ec0a4825f108d001e0708006809700e40028117009602bc10980c50cae264a064c71f07fd02be01c8667021608941098655061a191c52788450621012e01c830d022e001432a801f0c8e012c12680bb023e042c08d8c7d019203140578bed19760e8a025c117000a00e432a830d0c8e02ec08f811b01922fb41ca804b19761712064c30d1a3a0412041c08308e5001601c801f000a02065a98cb680fb273c22340118d261d947e5400580721954186801f0c8e004408b876103d600140ab80c9016a04dc03e8f2307fe01560a58328802300e432a830d003e191c4f383470176046c0a581490022174c08b805504260b040724055807219541868347028e05240a5811b023e007c1828a89020a097c5f6839f02fa0602008c0390caa0c341a380bb028e05240a5811b023e279c00f864700aa0c1409c8081022e085c12f817d02aa0a940088181887a2eb20aac5f107e504e601c8655061a0d1c05d81490296046c08f89e70c8e045c10b80af05820ffa023c2b5008d02be2cf80ae81f3161c07c863e822f32dc01c4105803e191c64b41038caa0dec33f40ff891e0fea07cc27901e21b1206ac3791b8100ee24283fa8037007c5448231003600ec3bd40bb8cce00e60e6830f1a1e00d601a8653039a0c3c323803905be12842a68ce709c232ec07f4039806a194c0e6830f003e191c01c836b01f212840bb82dd03a22fca01cc0350ca60734187801f0c8e2fcc673804303da11d46d8863f03a216044174035839a0c3c3238117006a0c9c7a4816f0a56063c1b581ef0902025404181811ec619e42f185eb046e182a01ac0350876007c082403581aa045c0e6830f0c8e00d414a87b30bea0d940bb8381007208941034039807a33aa01ac0d5022e0734323803507020c2c6f0403581aa073408b830f003e191c01c85ef064a04e401a80bb060a174c19581d6806b007c0e680d5022e0c3c32380350177161c08181e2806b007c0e682fb0f5e035401c85ef02720c3c1928305086a07fc6738103008600d41fa825f02aa02ec2f6413981aa007c01c85ef060a19b408b82fb18ba150c6b685d302720b44195c0e115fd04e60e680390cda045c2a1801f01aa17bc6b6832505f61ebc18281ff19ce00d412f815102aa0bc201ac13900ea00d441c84f11ccd0c9660881cc8073073406a801f05f610d401c8207839a007c7f5882283c7194428c86c481ab045c0e6830f0c8e0bec113822b040e2fe40bb87b501aa14a42fe840d076e078c33b40d58c8e0734187811705f611641158227040e2fe40bb82b50c7e1ed421d801f0f5e0c9419586750bee0c1444080d506ca19ec28d84130d9601ac12f432b840e0bec113822b039a0c3c41f811681ab10ec1828cef10aa299406a83ae864b081c21d82fb044e073408b830f17f205dc3da864708b2007c3d7868b0a860f7c29285f70a360c14209832506ca1b2c5ae888104be0554673432597ee1a0a103c1cd0f960b74085820686271a24314411785be045c16e43118216046c013430b803e040c0e642df85ba03e40e6830f106e0a5421d89fe81f3073400f82dd01f20b7c43642fb97e6073216fc35112b103e618788370236042c21d829d003e2fcc07c88611b610b7667381cc85a30c1440e87e710a6001c03d8b54854f0a6c05b42a5860a097c440429197e2330a13bc99b131613bc4c7422189023bca05dcfd301760e4c110413990ee04e442842618ca235b477d867f0b7e07242ce409d8d12194c04e844e820b0414440409d813a0cbc33e42218796006c195421f86a225ba10cc58704310286050843a8433179c16f813c824b04944db420f9f9e18e4224413990ba219c09c887a83f727c450584ef13b5059610b8164839b007c0e6835d0d6d041621d810480a70bc4029838e83730d7441c408185e206e404084591f9907360e6884a83af217c441885310e621f443c870710d107361a88934836f13bc4a3419b874a1a8a0bec04d10e621a4277885e82f315bc30f4165856a253a09ac6890b021f2c5c58261169e0a7a092c4ef1365043e2fc8689090a18947cc8c4b0aae323416e8cbc820b0d444b940d59c32282a05dc3f907fe116c06a403393a20ea44db401f803e1944019830f0c8e3ed41f78d0f0d82339c012858906ce176c22e4033803e00cc343864a806700cc18683d1003e092432889e7026a191c05d8105041e274a082c30d003e09240bc8e968177007c124865113ce04d43e4820f1e86009a019c01f0066326c36084d881431a2c8038d6d01760a3c1be40338066007c26789aa803f361c050830f1936007c0508647020a1a242fc86770a523cc4187810f19ce117401283ee820b041478a80a0820b02847da81050ca60284187801f0c8e0fbc19487a51e2e34ac0cd81fa820b02841878d0f01420c3c64d810f020a02841878033024a0594194832701f607fc50a89db1436287c4f88a0b1bc638ec6884165821e0284187801f0a5e0fbc194802508ba150c3bf412598220282087c01f014236941f741059e36028601980a11355039603e83fe8143028400f87c70549005e32a80168143007c050811b12860f42050c01f00660cb410f8943132901b623b8655055d011e05785a8803f011c78a801e80b73d9c3c4401f9b0e00cc4d580470f8e011c08b8047003e0ca41888313065a))) (q (q (ReplayFast.packedGroup 6 0x1e9204ec09d0875037e00181ff0cba0d4c69f84ed0d160afc45585250a8611ac113409d8bde0272001c10f0006037c096801f109904b608780030f36037e32e800501be000c087812d028a0d6400688f912161e742798e550a76388c465412d821e000c0a28359120a11e446540e58c72039206fc0df196e007c087865d000601d206fc35900be0d64001810f025a05141ae80df1059055e0ee8312828b043c00188b6825b000c08788b706b20d7400688eb105a04b41168157022e0e942818144825b0d640878003116e1504482409d8f4204b404e415792161e741168213123103fe1208f4081bf1b1c24c8edb0db20f5c086886280131a2c0e84003801232dc00140098012000c00680df01fe0d643f688db11ae073c2798e550a76388c460414f948e053c55f40ff8012000c28185d900a1037e0048003073e01461ac88d88013000c65b8231000600341ac800900a2037c32280ff09e6195447a88c500be126c18a8e570db2115a0a2c6890f1627ec38840ff8c8a12b41ac865512060514464805f09360f0c18a8e5708ad037e06f80c309e6239206fc30111d10146001823100a214240068b3080a30034391835911d21fbc32a81cf042619840ab806100a100261ae83590462000c07f80df0012131206fc003046201bc0248a65122e037c00182310a060d6400685d91206030c47340ff80060d64006872301fe002472740ff8462000c037804914ca245c07f80df8d8e0adc0c383d7104e26c406f40ff8092072c00688e90426055c09780fe8013216c004424b9362009a118c00304621954345852d014d08de3458655014f0abc05381d08463000c1188cb7001a393c345872301c203ac0ef81d08463000c1ac83490443007c110839f11cd088600f800d0e4613c41cf88f483a30d7c32a867d0e22152453541658c8a126c17487928007000c40f865d0069000e21d865d003e000c04dc5d70b9a1ad43d388b880070d6400f865d0006112c3b580c31c8610ec1a987e3039e01bc0b286b5042613cc11584990ef21b641fa865303a2026c2fa803d09660c7a04dc65d003e112c3b583530fc6073c28481650d6a084c279822b09321b64236888501360bbc03d8a5d14d2295406b87d1092d059600f8d5905fa0264442807b14e1051647484f9120502862f786890266187c202842c800705941ac865d003e08c4283852d0d6a1dac27b87f10e4225540378145000603ec08e81cb044222e405082da84430d4c32e852d095a10ec3f180ab12e2221403d81910da21cf411e83a5044108c600f865d0d6a175c3b58e430e4613c4118822b86b208aa118c01f0ae23902115c3531161028621d803d0141089e2bb847d044b0dd43414221915e1414459416582ca10ea0c2c34f0309085e1048d3e84272ffc513405180a2230a103c06f0a160f72062c651018907be2c7864c83c7126c49941d78a16241a05dc58b017507463228ee4839b163420740ad893a02b20dfc74b0b35061e23886c6820b041462c41818f3e2e520bec3170fb105962f789e880a3230406188db075235ba020c15711c100f614a8407008200f400a80510da618ec72f87b282af244406188f08013191424c865b027e1b1c36c800907ae276206ec49100d603720aac4171bdd052e5198aba828f0de41228f7080ab0154069413d9efa13cc709413986e6114c37140df893213ec06f41358482237208fc65d1bd1046e32a8373030e3b1a08bccf71be5043e6e4810b809610da07fca511ab103e61738d5881df0d7402640e58d921792070ce4f09e23df2064c3b919f61ae41c9841c81770c5c39a40b9878a0ecc51c40af853a0442041c273017101062038041083d02060e180b680ab34ec1258a568097197400240478a4a147201dc9af00f6226201cc7cb0f5a0a7c05a8d72800b00e460f8004803708847bb803f012d001601c8655003e00141b98ec917e6339c3718ec71ba605dc0f5811b010634ea002c039000a1a2400d8a7d008e377c7aa854d0076015412a403b807632da023c0390036007c040401b80720c3400d80470cce042c08d83270426020c01c80050036011c333811f0096095434480559d1a14e2025c2550ad2377a023c005003600e408b803b938a0c3400f8a83119e0ca200dc039000a16ac344830d002e195400f86470036199c12a85fb023e042c08d8327044e055c10983470582052c0a48047009600ec13280c8807700e432a830d003e16ac0ab83470292052c08f86470a7200ec1ca83970521012e34480390caa0c3432381bf0e3e03fa023c31304da208a00dc039000a16ac18680170caa007c00d84d1022e055c1a18055016e27ec03587888037011c00280390caa007c3238117086a2a240258055015e12ac5f8810f003502be53e803880ab001408b80390caa0c3400f85ab02ae01541a3404b803e2a2421a8039061a1954323850b04ea157414881a30955011e01c8005008e195400f85ab02ae08ac4f38164808f001401c85ab003e012c01c87c90216047c1c485f70caa0c343238047026a03bc15a81fd0129011e01c8655061a191c023404b969e094a002c039000a1f940028039022e012c0578667042608940858082815f045c0028039003e02bc12680bb15121aba062c5871a4a03e205dc117015e00e4002824d00960c34323822b0b4102be01c8005003e) (ReplayFast.packedGroup 6 0x90465f82848147245c44681e0801f004c2c9822f00de14240218235004a07c43bd8655001d023e00181190a6a3b4c3cb87571e1a0ec41e186390c7a127c3d88097048207f40578df88027012c009408384ce020a026c645098e0ce41344013809a1f94009404d809a17ec2e78012809b0134009824f011d026e1dd80ab0806093402e408f809a023c7be8013001a19740c081c70306393a026c08f001a3df432e8e1309e619843b3872f0ed21c94009809b01aa03bc727804d0146391468840d58a6614240fb887f079209340d784d51e21026e047800d0cba0b7416d809b0005023e009805b8cb209244f38f430fba019a009c0130692016c7be8013011e076c06a868b0b6d0356009850b001a19740c081c71c9e04643ab811b0339034e12282f50509023e02d8013011e14bc11b408f8a163df4006865d0b26060400181c703f2393c29680fd01562764035c1eb0caa0abc1bc834280bb1a8441984c680b7004c02ac50b0caa1a2c1af82370cea19cc020847d0ada0352020c06f00b619f200ec52d0155004e0068041003a305402e82dd01d600740068041182a017416e85930026140c03540138c02004c38780d300aa065c7a0405d8082074c00ec0410b260174047801d01bd034e3db8f71062e034a075c601025e16ac34f86891516056a00ecc9d0039037e02e8041011e32742c986010a0603ac0358a65122e1d5402a82c91ee206ec3ea408f801a164c16e800309f601aa02ec08f0082037c02e80898a060f6c07582b702e2356202ec041011e047c06f800d0436109409f82a90a0601bc1ed8edb057a2cfc09489e500ba00c45ad808902d105c61358170823f010406f80eb14ca023c1ed84ed023e015c6ac855302e31f7c7d7411f8082023c2da86e301be0f6c15b824104723b6c09480fb01d62994276865b001a07fc10d89e503323fb43e283cd0f160e9408f86f50646231a08fcd3d0e9e3f444e4408f8b26010406f800d0006083410d808f027e196c27680eb1db60af409483cb03321f143c540df993a000c106821b01970e4429386c70dc60f5c0654041801a010432e8e131efa13cc06f811f1a7e07fc0e688208197009c3d880ca81bf197416e808f013737a42fa8ed30f2e0f0c31c875b0f61023e00181ff1a7d0106020843680ef17ec487404181f201dc047828f001a19843b4876f0d3601043008091013633e41d283310aa901061ac804080ef037c03b808f001a0a4207cc2fd05fd037e047828f001a0a4469f81ff01be073421b40df83fe003407c82a4811f023c068cf2b04c9032e18c8137021a005c068408f826a000c10d820d015619bc3d887930a1201bc32a86e302e210dc04784c3109e0ec43ee408f8cea1e4c2848645021a12f413c83fe80d704fc0fc82d7006227643b08f40803b140c09f85fb003a04bc2d5869f01d602dc0ee80cb00d60b240af8dcf1b7d01f638d8660809b196406f8371009a003472786610ed21c9425883a50c021b8c76383730b6614a41468453011e01f206fc00d01be10dc05d831703e61292077c0ef03fe0b7e0068d3e85b7197400682db000a0b7632e81811c26030c72742db94fa19740ff800d1efa384c2798d3e85a3196c27f813f179e151c272406584923a5c0b0806513b10b061bd8a7a83a73b6c024811503a60764281813f057a138c05b42bd8fb60f5c3fa409b86b2244438d88f08083003414786610ee21cec3b7869b0ed21c9404d80410e46079e46c80bf1181010602088d50e82079a15bc01f01d601bc1498f710fbe09f215ac35f0d16120c29786010a1616dc2bb81df0a921af415e87d517d5037e14786610ee21cec3b487430b2e10dc1d28359118e232427e892301be12a401342a786e6374a152c28f0cc21dbc34d87690e86165c21b83a506b2231c4688783180108861ac82208527196c00f8edb13ce36fa148c00303fe34fc147c359060509960378ed30a121e5c1e183b10c7218f424f8a230fba09040fe827d100a34cc1324135877613e43008533077601bc284823b097e02b408686390c7a0f243ee8241026a09f47eb8e58826302dc1bd813084f313a4160863b0bc909d629881db18f109ce00a816d02123bca132c5090232298212fc537011a380212ac23503da3252129c2350e120412074c63907ea05b47e74013812217cc29b80a30e1e004c689819f051e0a4c70e80e90612353c3138446841f05bc10742518a563ad42af4231816e273c204404d809a0d6c18141f9804a39320c3c1871471079e020845511a9026e47b88e903f2236a01ac65d006a079c2eb809b0cba3a6c35a41e78136197400281e70896094427a84f30462390a128c09b04a219740028e531c8109461a9865d000a390c128865d000a10ec04d8117074a089c72042518cba001412841e7813610ec0f3865d000a3902128c7eb0d3a24aa118cc9d045508b60808322844f10442f98c011aca033c12886ad0bd2153c15341cd8be60a5420f808f0112073451e86cb081617a20f4c6ab089218e431985bb1845061e14e8a3c828b30046b28487185504b669e88c70412224206fc08f077e359204ec41103d21acc31c85ba8137197400288ad06b210ec32e809b06a6207c21d800303fe197469e8d3f0eba037c225842309e61914115806f09321de436c83f5013a1ad42368bcb110a083436987dd063e)) (q (ReplayFast.packedGroup 6 0x37c2e5823d015a1d2439584b109de09dc1b989df1af6202c05440df9ec20e8406a409d803e23cc4eb823d0e961bbc4c589db1396027444c80d984120bbc15989db05121692065c06f00b623ec033859517ba07fc3f280cb003e06fc37b80d509da02a40b180fb064503566aa859a819736244ed409f8026010400f8003124e277404f80bb9db603ec047806b003e1bd404481ff064502b625a8596813f000c4ee89c109621ca43a380030b3600cc7a9401380822fec009809f000602ac1d4897f013626f2055c0030159027e5fd80410026016c00f8593015602ec0478edb009201ac2818917013d02ee00180ad0176032611e87490e5612c40fd809b04ed02ee00189bb141224844f6846d1b3e204c4fe80bf135102b64c5809b13b502ae0018bfb0065027e2d3806f0f1624941e54033935a026c50f40138082000c5fd80a30006007c5fd8013037a1054019809f1b66172c0558d3d1bc61d743a586ef015a226444d8707112d02b65e58bc708da0a24763897e815708241908899024e225a009cbfb0006004c051c13f0f22140c1658994802719545fd8003003e027c05183a11382172c11e87490e961d0c39d86ef0eba09dc1b986850a763b1c0098289015208245e340a992262cb447940a3814602a42cd87490e861cac3ae84b113a222644d789d705de11b42e5861881533d8411e87490e5612c470788f2814728344f989bf13ba3d4c2ea855a813f2fec036ce831b1226aa026c655054d012e09d88588083010400ec04b023a14b403683170039012e283896b0c6a18f41af8d2108ee152405b81df12b90106026811d021a028c0258041026a000c284806f0caa027c05380a9004a0ec4055866f02060ffc1ea8a7481530104026810d00de1aa43ee88ba814f14243c980c9004a04e204fc5091836027c04d81e31329028e04786c707ae009a04fc10d023a1aa43ee89d911dd0136020804b00b61424037815f02c604dc09d8a65122e027c0f080d9009a0ec41e187dd0495026e18a837319c101a610688ee80830104284806f03ee0eec31e801708ee273c20140658a660e1c22240418096164c32a850900de019403485ab0d12026c08e80a3014e010423f89cd13f604ec2868be902c1028e00f8793101e1f3a04dc06f013501a6032806f0a1219542c9801f0c8a028c08e80a700d208d4082802509721dea053c08f0195028e037850901373b6c051406580de1424322824915023d0c47d82c10b2a294469b8bdd0806058c03284b90786069a034c0691ab2090412286a9060e0ec406d84a2809b130c1cd83fa809703447958655023214d40258797093e1424037804d02c609bc0ec837302cd012e03787971da60a0c24f849d0786294a009c89f112e0b3c4548565070a1152007c0430469000e00780130b26000c169801f0b5d000e00780030f222082001c00f0692012c2c98013001e006c0478003027e00341ac80491db6140c532891701f60adc11c82490b6a026c3fc8791025a0a7c3a78fd1079a2e0c692805e81371a74473406b827e196c76d850302120454013847507ae139a001c5930026003c00d800d00d608bc16e8d430005023e18b80fe80d7004c2c9800f003604fc006804b000607fc69f84ed05ae0754149404b83a6003a00dcc9d093213ec60a8645027e196c00182d70209003e025806b001e0d641ae8655071e20a2007c06b00361974709800f06ba003400980e11c9e19843b4872509620e9432e8da91042206c1138de880d7003c32a806b0a5e1a2c053406b801e3a6c1ac805f001a004c00d8359051e19843b48d3f001e33e41d281ff0ece1cbc32a8051025a0c541b98e2311ea11341a240518be601bc2948411180235942438051048a08c409d837b1f4e2102028c27d019a16f465f81b48037003c0098051003614244bd848507763a5200dc01300a2003c006865d00363df4284823b077602b4035877b0d26054459884f31c2616dc33682ba80d7003c28481f70c6a0ed418b823b023a004c00d8593045e14cc12680bb1d2e0d0c170813b139e026a00dc013001e164c28483bb00de0ed405681f7048218e4137801b00d632fc13e81ed1a4a10da035c0a9090e0f8a00dc01b00cd01a613f8283029201a465f834080a33cac007c04b001e01ac006808f0caa0e3c1108050815f075c0378f4f11f612442ca8306812f1a2c35e814c811f19747be8181038e393a035c04b00d607fc14782de80d7000c1ac800d051e3fec0f383a911ce02fc461400f801e004c04780030a5a141c07e801d062e01aa047c52d03b60464079870c801f29f432280130b26003c284808f045e01bc04b8795015e10dc2f780a3008608d412a802503d63f4c3bd82851d4e12f430e40a382c6057c09d80a2815f142408c85351da6059c07e86cf076237e40578fba812f19640b283d3086d023e009800f0006046429a8ed30f2e1d5c1e18c17093e01c404b400f801e1974009859302ca006c0018067023214d476987970786305c31e849f0f62025c12681ef1bd1006e28486590c8a08bc03782491e8623ec4f38595060e2f7406d88a0801f1974009800d001e07fc001808f1da6384c7be83a509e63fea007c5090026003432e800f1732023c09e400f8a12004c2c9822f00de003c0af816319f616e409d80a30a6a3b4c0ec80fd00363f041d88df9030e) (ReplayFast.packedGroup 6 0x5c1a48006802f005c7688055000d005e0038349000e005c0158054802f007400340118d26026462e8286800f000c6c38011000e1f5c032801b0022001c6c380030fae019404680171c9e02347098f7d09e6003433087690e4a12c41d2835900061f5c02c88210b0217c402e804c802f001c0088d871c26000c3eb80651efa13cc00686610ede1a6c0448017119a0602032c5030b8e043a003cd870146001a02ecd631541001e0088d8700061ee4003801b813a37a2003cd8700221eec18280071c26006c131805d03020194035846d00061ee42a284ef1d5202fc57d8af713560fc435140659c2606040388305000e398403d81cf155a10fc52e405d80061ee402e806500d7242405f88d280cb000c3dc8ea900da37a202ec3bd04c60c14003805d1212024c6f4405d9cc2040453f8ea9028a37a200dcd87002201c4182800700061ee47718509002e39840c084db00f6297200bc5091dc60f042fe87bd047614cc7188cdb01fa3134032801700ba397429140178a1208ec1da811d03da208a008c01b0022190c00b808f027e01242818edb00d629945ee8d59044603b423a83d70e262ad43e28f7b0b3e1e2a00bc01701420046008801700063cfa008c0110037005c42484368023027c0088643011e04fc0a380490a063b6c5ee8d59044611d4076871307ae1f1455a878b0d9e3dea008c09f002e000c443801b011e04fc0a380490a063b6c035879109ea0a7c5ee858500220aaa04fc017013e02860508c030af9027e00b8003110e21ac0018915001a0d6447c82ef09e619843b7869b17961154234805f0f36027c79e8117074a300448240179b0e000c00b8a0701562a8c50540ab9b0e005c0018a070142282a00bc0170caa16ac34480ab0bee15640b983cf0a7e04c2055c0171b0e21240018a14802f005c6c380bb154602aa05dc003015f1e444d14017802e02846c380ab980626aa050c6430caa1a8c6e485810be20f1410883cf02fa025409b863f0f963b5406340179b0e000c50b80031b0e246c4f586550142275427789a3062a0dcc0268345048204dc4fc80bf1022073c080837f0912285429d87250e6e005c51389b8802f005c2948c01077e052a050cd870006268c02682410f2627e204fc50900de0eec1da85330be6148c18b8016813b1a24321865518461f2c33e87ad06f60dcc7f084630a26155a046c3591be902261ae881881070d6448240718bbe222200dc00300363cf2036c581089101a67b78ef28027361c00240039b0e00146c38013073e000c03689088027361c009859300d201b433488491bd101b61ab801300e201b40098d87000601c40418593045e3d7c1828007159101c600180131b0e212a036cf5b023501a6034806d0b5619542fd8c2306f601c434f815680e31954611837b0b5617ec03884d102ad01c632a8c2306f61a2433e85fb0aae117c74c406d9b0e01a4001806d00e2234a036c06900e201a40098d8700063d7c6f485ef0b2608bc32a86890b5619f41518995144a144468040698026000c6c3806d00d2020c469406d80d2361c009806d0107026c6f4406d8006004c6c3875280d3361c0018593002608bc0348927106a22241768205060a2e5a034cd870006164c009822f1ebe0c140038b9680cf1bcc6f14061862e01a2025c535024606ac5c24041877e02346b24013802601042c9802b06920152019c9270b962482015c50b00de012c00f865905a2016c47d8067015e16547e483bf040e05fc35f82528027004c020801f0b2600cc09f808f1db60124281806b0252245c15b81711ab20b5c4f28585005600c42fd867902f100ce009803300a30bf403b40338082004c0198e9b1a16007c0018051075206f444b8125041226d44bf8751017e2022028c00300a202a44718e710e521c5c050805e80a31954001805101aa018413b40518006082442488a68067000c02080131a161954030898a802f005c23b89ce80272fec04e83a500260104019808f0092140c0358917056e05c4028808f00d6007c76d81290a06012432d8d590f16086c2b7819880a3007c047806b0a0604fc2c98585011100ce0208013013a01b40018051015600cc4cd809b141500ce1d583a7003e00cc1d28003013e02ec04180590136234a05dc98f013627c2041c06f0006020c277806f1bc61d443a480bb0e5614dc0488cc918d6344422d80fb01a60e2a041c4ef0b960aa4212800303fe0c841008d110e521cb434d86d505aa155405d81cf06fe367c0c681910a7a11bc04181ad029e28d205dc8070136205204fc0031352026c50d40518006007c0208013013a0e940368033013e02ec06480591212234c0288c011aca02fc36f40c98b9601bc1d280c91bc634f43a5875d0dee08b4065889d112a02fc3f440cb85de2f2c2148caf149903260ff8209113a014445340bb92420e847b089fd13521d4405f8812813f007c479889913ae08246f1874b0dde03644e54033800627744e080330006249c7a98a01135a1d4405f881680db2fec001806c813b2fec0098041003e000c04f80cb013a02ec4898a090b96266c0568a0b020227d4107880c8177007c0208013013e000c065809d017603240478edb00d603ec04481ff096a166a064c00301920e8406a81ff1352073450d40bb803e0104001809d01be3b6c07d80bb1242172c05640df8006)))) (q (q (ReplayFast.packedGroup 6 0x34627a8216819f197400980bb000600d401780cf0172030c0358757014d033e001803500261974795806b0cba004c05d8003006a10ec01784f50cc21da43b78cf90d360e9406780a68177000c21d80130cba17342eb80bb0f4e0242067c0130552083c60080011ffa2342017c013005d02b603080ad1235032e01a80608193175c03840c785ee188205fc0030fc5010e0018042817b118c0aa40bb800622e2000c0010ef901ce00180728173000c45640af80063902056c0031bfd02ae2f78e988043008441540a98126249a053c003057d028e32185a0809b01346e44053805e361c489402f8cba0026001844a800b001428582f0800b001400481931f9a18d41c740098a4a150c0028b890d1600bc33e80530c6a0022017c5250a861a2c1c786350a363f340178577044a1b9a017c153000b000c1a4838f0c6a3f3468c85250a86386c002802f013f01bc027402f805e15cc0af402f8d1631a2014c029005e2d5a04ec09d111d00ee01d807b1451019603288be812f000c3b5404d8bde01343e540018d12000200ec68d009d000629485f9012e10e4000825d1bde1034105801c8003121404b84390bf200046fc85290885027600d8968803b007433b4097812e104429485f9013e0272050ca51009d027e28b86770c8e37ba04ec5f90002025c2088e37052e1034294809d0bf21544545861e813b381c21940978bf2380c2fc8a2d0c5e14a40a1809708f6123441d877481371904323804e812f18bc7b180010a5217e447e80cd0ee900062fc85290d1219dc0008774810b08740d980030109005e00b895881271974048c0030d69023e7cc8c4b107500ce7488032811b091c2e140438eb2010a044c649008d021e12b86510c0d020e18180a880ff02f4358807e80fb2a3433b407982de06a203ac0031c86007c0dc407180061d34038801f10f901c6001821e80db000c03a406b8006390a032c7ff0202251a030c003116d0176001822b1c222402019c0331235016e38285e080b3287402c82031ebe222202cc8790406228a02bc7ad09d236d202acc5103410146001881e809f000c7b5404d84da188201fc5f70d1200fc64684630d46187c3108d730aa2290201fc5f71c7200fa023c003008700147b5403f9e0e3232018c003006900660f680190bf2121412f802b0d4a160416c4019806200ac021803f009a1f0c00c8047006f1a2401b8132809b09b417f8f96806307b402386a3076621840268cfd092611fc01886f9017205ac4e6883d0392067c75a866f006e1eb2018c04d03da011c351886100621eb4337827317b501362fb8e988093000c3a640479bf23e5a01bc5ef08c100c61368f970bde1882015c1ed046a007c6d84017802e25d401581e8802f183403680170ffe00ae1078934802f25d420885f312d2001466a8017117e25bc24d85cb128e040405683a5044e24d200bc005117e17cc2088cd512de25d401583a500da17a44b4823d0e9624d437b8295111e006c00b832280573f3c3cc81c3082217cc2b18c011aca033c05b85e9053624d200ec63106d5006e1048205117e007c421401781f6040411d8946801315ac3668046800f0a840bd8bf48007004c00380030bfe190c00d80090006001c4188023002a340c00b401b8cb215fc6c68d63155e0fa400d83e71b6d006e09b868e802f19544ec8027026e279c7c78344801b0b1422040038012000c3eb801a8013001c006804f002e074c0044017800e003417e8009027e023c2818edb00de35640158129043636fc0188f33002d00360048349000e0074005801d001a19740048003011e013476d8049122a3cfc3cd802b039600dc27a8212809b0024047801d001a1974001828b1db63cfc01b80fb09ea1a7200ec0070012007409f85ff043a0f3c281806f00ae356400b8fa880571b1c1eb86a8803b000c00e80af001100762808008801708740874009801201440034009800e00242ff821d17f61f341e7810f1ff204dc0058fa6802f05640af81bb02120782005c37313550026003800900b60152004c00317f61b745fd801d002e000c004802b0015002600180088057000c0158037009a0034330879b0ede1dc4236869b0e7611541c2823e809b000c4dc891b08da367c40889f9017e268a01bcf3d13a900ae42b84ef13a9007600380d117f6005c0038003003a020c4fc401d89f21e4c1e18061014d005e00382b5000e2fec3008003002e0244795800900360034147807d1e79006e0018bfb142a000c5fd80070136268a00bc00717f6180400181350016002400b800d0fe60a3c79e86610ed21dc434e87250e760404258879d074a159c2348083180210da00bc91b102227546cf810108d2344439686d51c4201e44fc8d9908222852005c08713d5002679f8a06800f000c00e8007003601943eb4007800e00245a28017000600743eb810f19b6309400380090c8619541af85ab0016068c05b8697092a077c2bd84ab14261c0a004c01d002e3df400187d7001a001c285802b001214c477181db1c9e038434e866101f61d9c0b1815d0e5e00dc09581a51f46134a004c003003a005c3eb802b021e001c1828c5d01ba0022015c007003a005c00187d7090606543458274803b001c04b80070692001c00e8b470036001c00e83050d16065428584db01ba074200ec0070036000c32787b88037) (q (ReplayFast.packedGroup 6 0x146c068402f80da00bc01886e5000901b600980031d1101a60018eb2803b01b400f80ac8017002c00e40638016021a02ec00b0ab9016e00584cc80b3002c07b405780163f9202ac00b03e901260058cba8077002c33b402d801618fa014ce5301a1003e29480d08017002c3208647013d002e00580490cd619c4310400b8136012414280490c8619043388647001e00a42e98d3b005a2b64161800a805b012432186710c8e07ac02e402980920a1c00181eb00b2003e02a8a4b0092015c807800f0552026c02d805516522cdc12d82cd0c260bcc0c586f0801f026c121825b00b6015402b86730c8619ac32086450ce2191c0318b29166e0b342288613005a2b647e08ddd001e00a45898a6f088e01f462a842b00fe024c01d402d805a1904323861301520b34321864518aa08240028a1680c70154525405b80aa012457e405580aa012402d805715ea183c580405b80ae016c30886151655016e03185ad04e2191c071809300b61a9a031c0571486185402a40618b96032202bc057009219043238d59009d0176119822e80af015c02e81ff00c2191c32186410c8a0ffc27680ad01aa01aa030c04300ae017451f804915e6030403186a70e0a026c00183eb15520a1458781eb0cbe2c5430880cf00b101761f28ea50136000c024828503d6016202bc09b074a190c320864700ae02b4241800900821904323864500d6190c056809100920a140f58061166e172c0388d4b1d4a01741f584ef1665018632086470c8a01ac0488003009201646a58ea500ba0fac2778af90c222cba02cc62b0cd612ba02bc6430c82191432380ad00d60ea404b404981361914002804900b2015c31686711f3d0166024864100ae153c4ff40578c5619ac33e40558c82191c04840498c8201245288a670c8e015465f80db012228bc515860f14610156315866b0cfd012631586310cd619043228049000a1a0415685511329014619984d280930724339862f038214743208647014d00fe06b81e08017014402c40058216002c02a865d000a028c009803f001201ac048804909ea38d40cd87690e4a13d4258403f809a021408587cb0be2000c6c68e311ac607b402b83c510c2086410e803e80ab004c00180ca8017000c21d800b000a0104009887500c1008e18d81b080170154001843b010a17c40058023079d002e0268005000610ec005804100d2022c04480850c86160402a82230be22ad447f8f6f0c7e3bcc33780e4811700140208013021e0182044c0030876002c0b58055010a17c41e740698876004c76e806080730a542fa8069058e086c05c82950bea01a4163821b007101a604580b9007305ac3c6400b8026001402080610072000c21d85810be21c540268005000600e4005843b0be21604321852b021e179420c8055156a088c0b6806880ab004c028400b88761604321852b0026002c06e810f042a094404a854d063e1f2c3d682b11ede015201cc01300720214005805080730014020801300c2000c21d80130cba013c01c8dc8810b0014020808480eb004c0484005800a004c057404d803200de00280d0803b14c417540198c9200dc03a8013006e010403080130c92194400e8037003201343b486550876066c67b4019806e010432a843b0c92004c00c80858026018200cc091010a0062026ce35009100de05e80370c92195400b403781a200dc04486490caa02f44a38961127201344ba846d0ca6192432a89531b3e1ffc0c78934809b192432a8939013a25a4319804d12e5027632986490caa254c32880710b260ea42ad87070e5225d43a3859b126a07fc04e80210bf60bf40638258817b0d3401b404d9ff2006201bc6490ca201c400986530c66014c48088f3006e02a4026891b0e0e238c02f801308922422026c649006e004c054865301120074319805f11e6240402985f111a6372435183cf0eee084411183a511c61d1467b846d080a1cdc48485610a76013201bc649002602f406180371235030e009864911e6194c48080530c66017c2f785e5080a3a6c05588e3037a11a477b855a817b1a2404485fb09ad005e00b89728147006476e80d2810b19240098084803b192400e86530c92004c041865503090076329801301061954051834d0039028e32486530026020c32a8e80810b0214027404d82ee12ea022c6890c4219fc48f867c807f133c18e80a2806f004c00c805e803b06dc4a9401980321eb47568cab078e00dc29380c28033160436d80130f5a3ab43e585810d12038400e80451b9200646278ab513ca37c402682ff01be039c7e780bd14a209ec0b081bb007d00763d68ead003a1eb42c086891b921b6c7f980df009a0bfc55a843108b61e1c52881c5007d03862c086db07e202aa00ec0130039037e36d8bdb1fe50376114810e818b401433880c480870d44009835704b6000c06e88bf0a1e010a06ec25b00a103662138dde818f1a2406340d38d12013201cc2110b021a8c784803881a3004c6c380a6819f16b42f0408188be0202061c643073102ee47187f700f6222205cc7b3063a1e32020c65d000600d421d801301760024020805d182a01ac06180b90b62029a020c01300a219740378009000602ec21d80350992048403580c3017217cc0538041082203a42f2402f819e00bc009865d000602ec01a80d100d6305402e84f3042d) (ReplayFast.packedGroup 5 0x2e005809c80f3147c06840778a420342039c41101a101be20b80d080c71064068405d8a9e034202dc16f01a1016625380d080af14ac06840558a4a034200ac01500b1002e034800b01a10116236809e807f0004497801300fe02bc0e78099007e3c7c5a6402d8ca235b433f853b06de159437f8cf280170a540168695083e033403c800b1f7e0dd419e80b680170ddc005402d8da60a5431d858d06d605dc3ee8046804b01840388053015a11543af823c804301fc00f807280330d3405f400780860222000c00700060002003c021000e192400c40218d12198c0038019815601a2003c003004200640038689179202540228f6d095e009412b831b011a37e4003868900ae0dac33e8515005901160108019012a001c5e486890c6e015c1b283751399008600c80070bf6031c02286350c6e195403180210d7501162fd80448033015400c837700b601da02ace9d0032017402a82ff01621a2402b8cef0502011a02ec01906ee016e646861b008a18dc156405580320ddc05280b100aa186c0228c8d0c6e02041b6806f011d0156344866500a9015e1bb80b11812070c6eb405580320bfc1bb80b10d1230240e18dd7016233bc13f8046803300dc4e680b51eda0dd43298c8d0aae00641ba8c0b05f2011a00ccf6d006e00641ba82e5052e1e4a016c17b13c603d4603802c804b015425740019b0e011c03485ef017200940008633008900067dd81130bde179420b8fbb0d120a640008c8d0aa2294431440019f760a642f785e50002016c33d80f100ad016e01b8d770032149c3b64025817201a42f786891d36016c02e86331f76179405d802517b236bc20d8625191a02cc69440bb806e0a7c6028141191902e603480f9008d02860028086812b001c5e486891f7618cc2c784ae811b001c2fb8eb907d9013e2a680d0800f02540038d5701b2188c26e82e31dea0232003ce870f4e3a6c4e287ab1aae377c3df801301b200dc34480a104c218ec2c5804f14a2119454081071a520ff42008df9000e142464440a18026377c06c854f0141025674380468127004c04b404180860102036c34d012501a6001809500860d34036801f00bd00160028068802f001400b40af800a02ea032c00500c901c600280708037001400d40ad800a06f2053c0051201028e0028938813f0014471409d800a234a04dc00511e5025600289728127001449a408b800a223a044c0051095021e0028888810b001440e407f800a1fda03ec005106901b600288808083001442f40359d6a0342017c49b01a1002e0ba8368800b000c21d800b0cba00743e08004801700bc0018041087600d4345800a8063))) (q (q (ReplayFast.packedGroup 4 0x1b2006c01d006e17d40008013006a1ea4008801d002600040488097001211b400682e708aa1d743a18d3d071a07fc01e806a801b0a542fa800d08421a5419b8af7070a2ada00ac015007237e200fc09b003e0102013c013009e003a00ac0150be200d2012c189000602440048019069a00140e7803105de29543d18a5c8047010c0294007803e001a00ac035007237e433a801500b600bc265805f009a343402e8a36802b009401c8df9006a008c2c3803f018a194414e8015004e01243e94025807237e401a86750cda18dc33f88ff06c20162011c039004a00ac011830f00b60daa011c025007237e411a805b004500960008035007237e4017867517e6024401c8071006e00fc00e803b008a027c1778024808b082402d8f0500cd010e02280a8807f079401a403b807200ec00f80a0807700e40218084806b00e46fc805b00ae008c01d8059007e01bc02f804b0069017e37c86e0807f015c02d803f00ee19e4736405980b2018c03b404b946e132a01ac187004e19e401a402f8a6a016c01780770046012c0318110807301a401c8046807f016c02b80788063022c03d80a280230184048400f806e0044007805f00e617cc01886390bc90046029800b010e027c057804300fa000405482ef08da00fc0088a5c80ff00fc57b8c6714b9) (ReplayFast.packedGroup 3 0x21d42698cf3003a00cc1998003003634f2008c0070016027401380a7009a021c007853b0df61cc4679800300ca0144041868b0a9201542458a04801b001c007853b009a027401380a7001a014c04188bc801b0014345852f09160aba004c013039e00dc0294007800600540368015000e0272002c013002200dc00a800d0002004c0028087015202bc029802305de01fa002c0370026002400a801300320034002802b0126009400e8209039e01ec034846d05de0ae421486ed00c21c64016842f0cda21c2012c069006e0054006800100260092006c00d00d100ae00980010121003602387cd00260034008c09d0006)) (q (ReplayFast.packedGroup 1 0xc1a68016800f007c0038021002601a400380010016003c043853b001a00142f98027014e0024008803700e6014c0418cd51f661ce439f87330e02) (ReplayFast.packedGroup 0 0x1b0e000401480048003000403a8007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23627 : (runProg 6 (evenMask 217) (s23627,get4 s23627 0) p23627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h61 h64 h69 h76 h94 h96 h100 h116 h119 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s23627 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4969 u29 29),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R Z5835 u45 45),Z873,Z873⟩,(R (R u100 Z1869 100) u116 116),(R u126 Z2818 126)⟩,⟨⟨Z270,(R Z5188 u53 53),Z270,Z270⟩,⟨(R Z1019 u116 116),Z6134,(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2064,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z459,Z5388,Z459,Z459⟩,⟨Z1227,(R Z6530 u119 119),Z1227,Z1227⟩,(R u100 Z2276 100),Z3619⟩,⟨⟨(R Z651 u69 69),(R Z5542 u29 29),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7294,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u121 Z2538 121),Z4114⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5074 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,(R u61 Z5887 61),Z905,Z905⟩,(R Z1922 u69 69),(R (R Z2926 u116 116) u119 119)⟩,⟨⟨(R u7 Z317 7),Z5298,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1072 u69 69),Z6274,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u121 Z2121 121),Z3352⟩,⟨⟨Z483,Z5410,Z483,Z483⟩,⟨(R u28 Z1302 28),(R Z6666 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2346 u125 125),Z3696⟩,⟨⟨(R Z703 u94 94),(R Z5574 u29 29),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),(R Z7676 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2605,Z4306⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5098 u53 53),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z945,Z6002,Z945,Z945⟩,Z1973,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z340 7),(R Z5329 u29 29),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,(R Z6346 u119 119),Z1114,Z1114⟩,Z2185,Z3422⟩,⟨⟨Z531,Z5467,Z531,Z531⟩,⟨(R Z1388 u92 92),Z6888,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2428,Z3775⟩,⟨⟨(R u71 Z745 71),Z5755,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1752 100),(R Z7835 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2661 u116 116) u119 119),Z4594⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5158,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u28 Z978 28),Z6070,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u71 Z2016 71),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z389 1),Z5370,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z6422,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2236,Z3505⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5492,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1485,Z7069,Z1485,Z1485⟩,(R (R Z2475 u46 46) u64 64),Z3829⟩,⟨⟨(R Z808 u96 96),Z5796,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1805,(R Z2691 u36 36),Z4915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5010,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,Z5845,Z882,Z882⟩,Z1899,(R (R Z2849 u53 53) u63 63)⟩,⟨⟨Z289,Z5206,Z289,Z289⟩,⟨Z1023,Z6154,Z1023,Z1023⟩,Z2070,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u76 Z467 76),(R Z5395 u45 45),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1233 u96 96),(R Z6594 u116 116),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u100 (R u76 Z2283 76) 100),Z3645⟩,⟨⟨Z657,(R Z5548 u29 29),Z657,Z657⟩,⟨Z1659,(R Z7442 u116 116),Z1659,Z1659⟩,(R u121 Z2547 121),Z4170⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5080 u45 45),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R u61 Z5923 61),Z909,Z909⟩,Z1931,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z322 71),Z5310,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,Z6298,Z1076,Z1076⟩,(R u121 Z2128 121),Z3359⟩,⟨⟨Z491,(R Z5420 u29 29),Z491,Z491⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6682 u116 116),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u126 Z2382 126),Z3712⟩,⟨⟨(R u7 Z710 7),(R Z5579 u29 29),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,(R Z7721 u116 116),Z1729,Z1729⟩,Z2611,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5112 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z6018,Z952,Z952⟩,Z1977,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z361 71),(R Z5333 u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R u61 Z6359 61),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2189,Z3430⟩,⟨⟨(R u76 Z574 76),(R Z5473 u45 45),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1392 u92 92),Z6933,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u127 Z2435 127),Z3782⟩,⟨⟨(R u71 Z751 71),(R Z5763 u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1756,(R Z2665 u119 119),(R Z4631 u45 45)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5163,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z985 28),(R u61 Z6083 61),(R u28 Z985 28),(R u28 Z985 28)⟩,Z2030,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u65 Z418 65),Z5375,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1191 32),(R Z6446 u119 119),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2240,Z3528⟩,⟨⟨Z626,Z5497,Z626,Z626⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7143 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2482,Z3859⟩,⟨⟨(R u1 Z823 1),Z5804,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z1848 100),(R (R Z2769 u119 119) u125 125),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5045,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,Z5854,Z894,Z894⟩,Z1905,Z2885⟩,⟨⟨Z293,(R (R Z5227 u29 29) u45 45),Z293,Z293⟩,⟨Z1054,Z6174,Z1054,Z1054⟩,(R u100 Z2074 100),(R u126 Z3304 126)⟩,⟨⟨Z473,Z5400,Z473,Z473⟩,⟨(R u121 Z1270 121),Z6618,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2323,Z3668⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5560 u29 29) u45 45),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z7484 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2556,Z4254⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5084 u53 53),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z913,(R (R u61 Z5951 61) u119 119),Z913,Z913⟩,Z1951,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z330 71),Z5318,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,Z6322,Z1088,Z1088⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3380⟩,⟨⟨(R Z517 u12 12),(R Z5425 u29 29),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1346 28),(R (R u61 Z6695 61) u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2390 126),Z3718⟩,⟨⟨(R u7 Z722 7),Z5720,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1740 100),(R Z7785 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2620,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5145,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,Z6030,Z964,Z964⟩,(R u7 Z1987 7),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z365 71),(R Z5337 u29 29),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z6378,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2210 u41 41) u59 59),Z3454⟩,⟨⟨(R u76 Z583 76),Z5478,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6978,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u127 Z2443 127),Z3789⟩,⟨⟨(R Z780 u12 12),Z5772,(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z1788 u36 36),Z2671,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5173,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z989,(R (R u61 Z6095 61) u116 116),Z989,Z989⟩,(R Z2052 u36 36),(R u126 Z3204 126)⟩,⟨⟨(R u65 Z427 65),Z5379,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1200 32),Z6478,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2245,Z3547⟩,⟨⟨Z637,(R Z5503 u53 53),Z637,Z637⟩,⟨Z1591,(R Z7200 u116 116),Z1591,Z1591⟩,Z2495,Z3863⟩,⟨⟨(R u65 Z847 65),(R Z5812 u53 53),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u100 Z1855 100),(R u126 Z2803 126),Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5057,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,(R Z5863 u53 53),Z901,Z901⟩,Z1914,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R Z297 u69 69),Z5275,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1062,(R Z6226 u116 116),Z1062,Z1062⟩,(R u121 Z2112 121),Z3326⟩,⟨⟨(R u76 Z479 76),Z5405,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1277 121),(R Z6646 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2339,Z3677⟩,⟨⟨Z689,(R Z5569 u29 29),Z689,Z689⟩,⟨(R u65 Z1698 65),(R Z7562 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),Z4295⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5974,Z917,Z917⟩,Z1963,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z335 7),Z5322,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6334,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2171,Z3386⟩,⟨⟨(R u76 Z523 76),Z5462,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1381,Z6807,Z1381,Z1381⟩,Z2396,Z3760⟩,⟨⟨(R u71 Z736 71),Z5741,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R Z7821 u116 116),Z1746,Z1746⟩,(R (R Z2637 u49 49) u59 59),Z4554⟩⟩,⟨⟨⟨Z141,Z5151,Z141,Z141⟩,⟨Z969,Z6050,Z969,Z969⟩,(R u7 Z1997 7),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z369 71),(R Z5365 u45 45),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R Z6394 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2220,Z3472⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5486 u45 45),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z7020 u116 116),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2454,Z3824⟩,⟨⟨(R u76 Z795 76),(R Z5783 u53 53),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u100 Z1794 100),Z2679,Z4699⟩⟩,⟨⟨⟨Z247,Z5181,Z247,Z247⟩,⟨Z1002,Z6114,Z1002,Z1002⟩,Z2058,(R u127 Z3247 127)⟩,⟨⟨Z436,Z5384,Z436,Z436⟩,⟨Z1215,Z6518,Z1215,Z1215⟩,(R u100 Z2270 100),Z3613⟩,⟨⟨(R Z646 u69 69),(R Z5536 u29 29),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u127 Z1597 127),(R Z7276 u116 116),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2503,Z3875⟩,⟨⟨(R u65 Z854 65),(R Z5826 u45 45),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R u100 Z1865 100) u116 116),(R u126 Z2812 126),(R Z4952 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4973 u29 29),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,Z5838,Z875,Z875⟩,(R (R u100 Z1870 100) u116 116),Z2821⟩,⟨⟨Z284,Z5190,Z284,Z284⟩,⟨(R (R Z1020 u92 92) u116 116),Z6138,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u100 Z2067 100),(R u127 (R (R Z3261 u119 119) u125 125) 127)⟩,⟨⟨Z460,(R Z5390 u45 45),Z460,Z460⟩,⟨(R Z1229 u96 96),Z6570,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u100 (R u76 Z2277 76) 100),Z3620⟩,⟨⟨Z652,(R (R Z5543 u29 29) u45 45),Z652,Z652⟩,⟨(R u32 Z1614 32),Z7300,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u121 Z2541 121),Z4126⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5077,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,(R u61 Z5891 61),Z906,Z906⟩,(R Z1923 u69 69),(R (R Z2927 u116 116) u119 119)⟩,⟨⟨(R u71 Z319 71),Z5301,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1073 u69 69),Z6278,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u121 Z2123 121),Z3353⟩,⟨⟨Z484,(R Z5412 u53 53),Z484,Z484⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),(R Z6670 u119 119),(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩,(R Z2347 u125 125),Z3707⟩,⟨⟨(R Z704 u94 94),(R Z5575 u29 29),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1706,(R Z7683 u116 116),Z1706,Z1706⟩,(R Z2607 u116 116),(R Z4314 u29 29)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z947,Z6010,Z947,Z947⟩,Z1974,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z341 7),(R Z5330 u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),(R (R u61 Z6347 61) u119 119),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2186,Z3425⟩,⟨⟨Z535,(R Z5469 u53 53),Z535,Z535⟩,⟨(R Z1389 u92 92),Z6894,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u127 Z2430 127),Z3776⟩,⟨⟨(R u71 Z746 71),Z5758,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1753 100),(R Z7844 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2662 u116 116) u119 119),Z4603⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5159,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u28 Z979 28),Z6074,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u71 Z2018 71),(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u1 Z392 1),Z5371,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z6426,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2237,Z3517⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5494,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1487,Z7075,Z1487,Z1487⟩,(R (R Z2477 u46 46) u64 64),Z3830⟩,⟨⟨Z811,Z5799,Z811,Z811⟩,Z1817,Z2764,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5027,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,(R Z5848 u53 53),Z885,Z885⟩,Z1900,(R Z2850 u63 63)⟩,⟨⟨Z290,Z5216,Z290,Z290⟩,⟨(R Z1046 u53 53),Z6158,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2071,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u76 Z469 76),Z5397,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1234 u96 96),Z6602,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u100 (R u76 Z2286 76) 100),Z3647⟩,⟨⟨Z663,(R Z5549 u29 29),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z7459 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2548 121),Z4171⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5081,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R u61 Z5935 61),Z910,Z910⟩,Z1937,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z327 71),(R Z5313 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,Z6302,Z1077,Z1077⟩,Z2131,Z3372⟩,⟨⟨Z493,(R Z5421 u29 29),Z493,Z493⟩,⟨(R Z1339 u94 94),(R Z6686 u119 119),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 Z2384 126),Z3713⟩,⟨⟨(R u7 Z713 7),(R (R Z5582 u29 29) u53 53),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1732,(R Z7725 u116 116),Z1732,Z1732⟩,(R Z2612 u116 116),Z4346⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5113 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R Z6022 u116 116),Z954,Z954⟩,(R u7 Z1981 7),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z362 71),(R Z5334 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,Z6366,Z1129,Z1129⟩,Z2196,Z3441⟩,⟨⟨(R u76 Z576 76),Z5474,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1393,Z6939,Z1393,Z1393⟩,(R u127 Z2437 127),Z3783⟩,⟨⟨Z758,(R Z5766 u45 45),Z758,Z758⟩,Z1763,Z2667,Z4650⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5166 u45 45),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z986,Z6086,Z986,Z986⟩,Z2038,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z421 65),Z5376,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1193 32),Z6462,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2241,Z3530⟩,⟨⟨Z631,(R Z5499 u53 53),Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7156 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2487,Z3860⟩,⟨⟨(R u65 Z840 65),Z5805,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z1849 100),(R Z2770 u125 125),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5049,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,Z5855,Z895,Z895⟩,Z1908,Z2888⟩,⟨⟨(R Z294 u69 69),(R (R Z5231 u29 29) u53 53),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1056,Z6178,Z1056,Z1056⟩,(R u100 Z2075 100),Z3318⟩,⟨⟨Z476,Z5401,Z476,Z476⟩,⟨(R u121 Z1271 121),(R Z6622 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2332,Z3672⟩,⟨⟨Z679,(R (R (R Z5562 u29 29) u45 45) u53 53),Z679,Z679⟩,⟨(R u65 Z1692 65),Z7508,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2560,(R Z4258 u29 29)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5085,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z914,Z5962,Z914,Z914⟩,Z1952,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z331 71),(R Z5319 u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6326,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3382⟩,⟨⟨(R Z518 u12 12),(R (R Z5427 u29 29) u53 53),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1347 28),(R Z6698 u119 119),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2391 126),Z3719⟩,⟨⟨(R u7 Z723 7),Z5723,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1741 100),(R Z7789 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2623,(R Z4403 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5146,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z966,Z6042,Z966,Z966⟩,(R u7 Z1990 7),(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u71 Z366 71),(R Z5338 u29 29),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z6382,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2212 u41 41) u59 59),Z3455⟩,⟨⟨(R u76 Z585 76),Z5479,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6988,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u127 Z2444 127),Z3799⟩,⟨⟨(R u76 Z785 76),Z5774,(R u76 Z785 76),(R u76 Z785 76)⟩,(R Z1790 u36 36),Z2673,Z4675⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5176,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z990 28),(R Z6098 u119 119),(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2053 u36 36),(R u126 Z3205 126)⟩,⟨⟨(R u65 Z428 65),Z5380,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1205,Z6502,Z1205,Z1205⟩,Z2248,Z3568⟩,⟨⟨Z638,(R Z5504 u53 53),Z638,Z638⟩,⟨(R u127 Z1592 127),(R Z7236 u116 116),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2498,Z3864⟩,⟨⟨(R u65 Z849 65),Z5814,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z1857 100),(R u126 Z2806 126),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5065 u45 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,(R Z5864 u53 53),Z902,Z902⟩,(R Z1919 u69 69),Z2920⟩,⟨⟨(R Z298 u69 69),Z5283,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1064,Z6234,Z1064,Z1064⟩,(R u121 Z2115 121),Z3335⟩,⟨⟨(R u76 Z480 76),Z5406,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1279 121),(R Z6650 u119 119),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2342 u125 125),Z3679⟩,⟨⟨(R Z699 u94 94),(R Z5570 u29 29),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1700 65),(R Z7586 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z4297 u53 53)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5093,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,Z5978,Z938,Z938⟩,Z1966,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z336 7),(R Z5323 u53 53),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z6338,Z1103,Z1103⟩,Z2177,Z3390⟩,⟨⟨(R u76 Z525 76),Z5464,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1384,(R Z6816 u116 116),Z1384,Z1384⟩,Z2401,Z3762⟩,⟨⟨(R u71 Z739 71),Z5745,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1749 100),(R Z7825 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2655,Z4562⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5152,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z970,Z6054,Z970,Z970⟩,(R u71 Z2007 71),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z370 71),Z5366,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z6398 u119 119),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2224,Z3489⟩,⟨⟨(R u76 Z594 76),Z5488,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1409 28),(R Z7032 u116 116),(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2459,Z3825⟩,⟨⟨(R u76 Z797 76),(R Z5784 u53 53),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u100 Z1796 100),Z2681,Z4703⟩⟩,⟨⟨⟨Z267,Z5184,Z267,Z267⟩,⟨Z1008,Z6118,Z1008,Z1008⟩,Z2059,(R u127 Z3256 127)⟩,⟨⟨Z440,Z5385,Z440,Z440⟩,⟨Z1220,(R u61 Z6519 61),Z1220,Z1220⟩,(R u76 Z2272 76),Z3615⟩,⟨⟨(R Z647 u69 69),(R (R Z5538 u29 29) u53 53),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u127 Z1598 127),(R Z7285 u116 116),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2504,Z3881⟩,⟨⟨(R u65 Z856 65),(R Z5829 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u100 Z1866 100),(R u126 Z2813 126),Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4975 u29 29) u53 53),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z877,Z5840,Z877,Z877⟩,Z1871,Z2832⟩,⟨⟨Z287,Z5193,Z287,Z287⟩,⟨(R (R Z1021 u92 92) u116 116),Z6146,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u100 Z2068 100),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R Z461 u12 12),(R Z5391 u45 45),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1230 u96 96),Z6582,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u100 Z2279 100),Z3633⟩,⟨⟨Z653,(R Z5544 u29 29),Z653,Z653⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7341 u116 116),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u121 Z2542 121),Z4130⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5078,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R u61 Z5899 61),Z907,Z907⟩,Z1924,(R Z2928 u119 119)⟩,⟨⟨(R u71 Z320 71),Z5305,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1074 u69 69),(R Z6286 u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u121 Z2125 121),Z3355⟩,⟨⟨Z485,(R Z5413 u53 53),Z485,Z485⟩,⟨Z1322,Z6674,Z1322,Z1322⟩,(R u126 Z2377 126),Z3708⟩,⟨⟨Z705,(R (R Z5577 u29 29) u53 53),Z705,Z705⟩,⟨Z1712,(R Z7703 u116 116),Z1712,Z1712⟩,(R Z2608 u116 116),Z4330⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5109 u29 29),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z948,Z6014,Z948,Z948⟩,Z1975,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z343 7),(R Z5331 u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),Z6350,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2187,Z3427⟩,⟨⟨Z545,Z5470,Z545,Z545⟩,⟨(R Z1390 u92 92),Z6919,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2432,Z3778⟩,⟨⟨(R u71 Z748 71),Z5759,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1754 100),(R (R Z7848 u116 116) u119 119),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2663 u116 116),Z4614⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5160,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z980,Z6078,Z980,Z980⟩,(R u71 Z2021 71),(R Z3120 u92 92)⟩,⟨⟨(R u1 Z398 1),Z5373,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1177 u119 119),Z6434,(R Z1177 u119 119),(R Z1177 u119 119)⟩,Z2238,Z3519⟩,⟨⟨Z599,(R Z5495 u53 53),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7116 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2478 u46 46) u64 64),Z3854⟩,⟨⟨(R u1 Z814 1),Z5800,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u100 Z1845 100),(R (R Z2766 u119 119) u125 125),Z4918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5040,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z891,Z5850,Z891,Z891⟩,Z1902,Z2878⟩,⟨⟨Z291,(R Z5218 u53 53),Z291,Z291⟩,⟨Z1051,(R Z6162 u116 116),Z1051,Z1051⟩,Z2072,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z470 76),Z5398,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1265 121),Z6610,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u76 Z2287 76),Z3649⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5552 u29 29),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z7472 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2550 121),Z4182⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5082,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z911,(R u61 Z5939 61),Z911,Z911⟩,(R (R Z1945 u46 46) u54 54),(R u121 Z2951 121)⟩,⟨⟨(R u71 Z328 71),Z5316,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,(R u61 Z6307 61),Z1079,Z1079⟩,Z2136,Z3373⟩,⟨⟨(R Z514 u12 12),(R (R Z5423 u29 29) u45 45),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6690,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u126 Z2386 126),Z3715⟩,⟨⟨(R u7 Z716 7),(R Z5584 u29 29),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),(R Z7728 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2613,Z4351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5142,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R (R u61 Z6023 61) u116 116),Z958,Z958⟩,(R u7 Z1984 7),(R u121 Z3047 121)⟩,⟨⟨(R u71 Z363 71),(R Z5335 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z6370,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2198,Z3443⟩,⟨⟨(R u76 Z577 76),Z5475,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6941,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u127 Z2439 127),Z3784⟩,⟨⟨(R u32 Z768 32),Z5768,(R u32 Z768 32),(R u32 Z768 32)⟩,Z1765,Z2668,Z4654⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5170 u45 45),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z987 28),Z6090,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2044,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z422 65),Z5377,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,Z6470,Z1195,Z1195⟩,Z2242,Z3533⟩,⟨⟨Z632,Z5500,Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z7165 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2488,Z3861⟩,⟨⟨(R u65 Z843 65),Z5809,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u100 Z1851 100),(R (R Z2771 u119 119) u125 125),Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5052 u53 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R Z5858 u53 53),Z897,Z897⟩,Z1909,Z2897⟩,⟨⟨(R Z295 u69 69),(R Z5233 u29 29),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1058,(R u61 Z6183 61),Z1058,Z1058⟩,Z2076,Z3319⟩,⟨⟨(R u76 Z477 76),Z5403,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1274 121),(R Z6626 u119 119),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2334,Z3674⟩,⟨⟨Z680,(R (R Z5564 u29 29) u45 45),Z680,Z680⟩,⟨(R u65 Z1694 65),Z7518,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2576,Z4278⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5086,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R u61 Z5963 61),Z915,Z915⟩,Z1954,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z332 71),Z5320,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6330,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3384⟩,⟨⟨(R u76 Z520 76),(R Z5429 u29 29),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u28 Z1349 28),(R Z6702 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2393 126),Z3756⟩,⟨⟨(R u7 Z725 7),(R Z5730 u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z7792 u116 116),Z1743,Z1743⟩,Z2632,(R Z4414 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5148,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z967,(R u61 Z6043 61),Z967,Z967⟩,(R u7 Z1993 7),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z367 71),Z5363,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z6386,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2213 u41 41) u59 59),Z3458⟩,⟨⟨(R u76 Z587 76),(R (R Z5484 u45 45) u53 53),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1403 28),(R Z6990 u116 116),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u127 Z2446 127),Z3818⟩,⟨⟨Z788,Z5777,Z788,Z788⟩,(R u100 Z1792 100),Z2675,(R Z4694 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5178,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z997,Z6106,Z997,Z997⟩,(R Z2055 u36 36),(R u126 Z3207 126)⟩,⟨⟨(R u65 Z430 65),(R Z5382 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1209,Z6514,Z1209,Z1209⟩,Z2254,Z3569⟩,⟨⟨Z641,Z5506,Z641,Z641⟩,⟨(R u127 Z1594 127),(R Z7246 u116 116),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2500,Z3866⟩,⟨⟨(R u65 Z851 65),(R Z5821 u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u100 Z1859 100),(R u126 Z2807 126),(R Z4948 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5071,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z5866,Z903,Z903⟩,(R Z1920 u69 69),Z2924⟩,⟨⟨(R u7 Z305 7),(R Z5290 u45 45),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,Z6238,Z1067,Z1067⟩,(R u121 Z2117 121),Z3337⟩,⟨⟨(R u76 Z481 76),(R Z5408 u53 53),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1280 121),Z6654,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2344 u125 125),Z3689⟩,⟨⟨(R Z701 u94 94),(R Z5572 u29 29),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1701 65),Z7639,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2593,(R Z4298 u53 53)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5096,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,Z5994,Z940,Z940⟩,Z1971,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z338 7),Z5324,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R Z6342 u116 116),Z1105,Z1105⟩,Z2180,Z3413⟩,⟨⟨(R u76 Z526 76),(R Z5465 u45 45),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1385,(R Z6837 u116 116),Z1385,Z1385⟩,Z2406,Z3763⟩,⟨⟨(R u71 Z740 71),(R Z5748 u53 53),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1750 100),(R Z7828 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2659,Z4571⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5154,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z974,(R u61 Z6059 61),Z974,Z974⟩,(R u71 Z2010 71),Z3071⟩,⟨⟨Z386,Z5367,Z386,Z386⟩,⟨(R u71 Z1163 71),Z6402,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2230,Z3493⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5490 u53 53),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7055,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2463,Z3827⟩,⟨⟨Z799,Z5786,Z799,Z799⟩,(R u100 Z1797 100),Z2684,Z4905⟩⟩,⟨⟨⟨Z268,Z5185,Z268,Z268⟩,⟨(R Z1017 u92 92),Z6122,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u100 Z2061 100),(R u127 (R (R Z3258 u119 119) u125 125) 127)⟩,⟨⟨Z447,(R Z5386 u53 53),Z447,Z447⟩,⟨Z1221,(R Z6526 u116 116),Z1221,Z1221⟩,(R u100 Z2273 100),Z3616⟩,⟨⟨(R Z649 u69 69),(R Z5539 u29 29),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1600 u96 96),(R Z7288 u116 116),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2506,Z4062⟩,⟨⟨Z859,(R Z5830 u45 45),Z859,Z859⟩,(R (R u100 Z1867 100) u116 116),(R u126 Z2815 126),Z4963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4977 u29 29),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,Z5841,Z879,Z879⟩,(R Z1894 u53 53),(R Z2848 u53 53)⟩,⟨⟨Z288,Z5202,Z288,Z288⟩,⟨(R (R Z1022 u92 92) u116 116),Z6150,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u100 Z2069 100),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z464 u12 12),(R (R Z5393 u45 45) u53 53),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1232 u96 96),Z6586,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u76 Z2281 76),Z3642⟩,⟨⟨Z654,(R (R Z5547 u29 29) u53 53),Z654,Z654⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7381 u116 116),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u121 Z2544 121),Z4162⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5079,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z908,(R u61 Z5911 61),Z908,Z908⟩,Z1925,(R (R Z2929 u116 116) u119 119)⟩,⟨⟨(R u71 Z321 71),(R Z5308 u53 53),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1075 u69 69),Z6294,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u121 Z2126 121),Z3357⟩,⟨⟨Z486,Z5415,Z486,Z486⟩,⟨(R (R Z1336 u92 92) u94 94),Z6678,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u126 Z2380 126),Z3710⟩,⟨⟨(R u7 Z707 7),(R Z5578 u29 29),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R Z7716 u116 116),Z1720,Z1720⟩,(R Z2610 u116 116),(R Z4338 u45 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5111 u29 29) u53 53),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z950,(R u61 Z6015 61),Z950,Z950⟩,Z1976,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z5332 u29 29) u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),Z6354,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2188,Z3428⟩,⟨⟨(R u76 Z573 76),Z5471,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1391 u92 92),Z6925,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u127 Z2433 127),Z3780⟩,⟨⟨(R u71 Z749 71),(R Z5762 u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1755,(R (R Z2664 u116 116) u119 119),Z4615⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5162,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u28 Z984 28),Z6082,(R u28 Z984 28),(R u28 Z984 28)⟩,(R Z2024 u119 119),(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u65 Z415 65),(R Z5374 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z6442 u116 116),Z1182,Z1182⟩,Z2239,Z3525⟩,⟨⟨(R Z621 u45 45),Z5496,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7126 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z3858⟩,⟨⟨(R u1 Z817 1),Z5802,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z1846 100),(R (R Z2767 u119 119) u125 125),Z4919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5042,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,(R Z5853 u53 53),Z892,Z892⟩,Z1903,Z2884⟩,⟨⟨Z292,Z5220,Z292,Z292⟩,⟨Z1053,(R Z6166 u119 119),Z1053,Z1053⟩,(R u100 Z2073 100),(R u126 Z3302 126)⟩,⟨⟨Z472,(R Z5399 u53 53),Z472,Z472⟩,⟨(R u121 Z1268 121),Z6614,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 (R u76 Z2288 76) 100),Z3651⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5557 u29 29),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z7481 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2551 121),Z4235⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z912,(R (R u61 Z5947 61) u116 116),Z912,Z912⟩,(R (R Z1948 u46 46) u54 54),(R u121 Z2952 121)⟩,⟨⟨(R u71 Z329 71),Z5317,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,Z6318,Z1082,Z1082⟩,Z2151,Z3375⟩,⟨⟨(R Z515 u12 12),(R Z5424 u29 29),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R Z6694 u116 116),Z1341,Z1341⟩,(R u126 Z2388 126),Z3716⟩,⟨⟨(R u7 Z720 7),Z5715,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1739 100),(R Z7780 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2619,(R Z4354 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5143,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R Z6026 u119 119),Z961,Z961⟩,(R u7 Z1986 7),(R u121 Z3048 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z5336 u29 29) u53 53),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z6374,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2207,Z3452⟩,⟨⟨(R u76 Z579 76),(R Z5477 u53 53),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1398 28),Z6955,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u127 Z2441 127),Z3786⟩,⟨⟨(R u32 Z774 32),Z5771,(R u32 Z774 32),(R u32 Z774 32)⟩,(R Z1787 u36 36),Z2670,Z4655⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z5172,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u28 Z988 28),(R Z6094 u116 116),(R u28 Z988 28),(R u28 Z988 28)⟩,Z2050,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z424 65),(R Z5378 u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1197 32),Z6474,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2243,Z3534⟩,⟨⟨Z635,Z5501,Z635,Z635⟩,⟨Z1553,(R Z7168 u116 116),Z1553,Z1553⟩,Z2489,Z3862⟩,⟨⟨(R u65 Z845 65),(R Z5811 u53 53),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u100 Z1853 100),(R u126 Z2800 126),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5054,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z5860,Z899,Z899⟩,Z1911,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R Z296 u69 69),Z5266,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1060,Z6202,Z1060,Z1060⟩,Z2080,Z3323⟩,⟨⟨(R u76 Z478 76),(R Z5404 u53 53),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1276 121),Z6638,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2336,Z3675⟩,⟨⟨Z683,(R Z5566 u29 29),Z683,Z683⟩,⟨(R u65 Z1695 65),(R Z7520 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),Z4286⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5088 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z916,Z5970,Z916,Z916⟩,Z1957,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5321,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u61 Z6331 61),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2162 u46 46) u58 58),Z3385⟩,⟨⟨(R u76 Z522 76),(R Z5460 u53 53),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,(R (R Z6710 u116 116) u119 119),Z1378,Z1378⟩,(R u126 Z2394 126),Z3759⟩,⟨⟨(R u71 Z733 71),Z5736,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,(R (R Z7796 u116 116) u119 119),Z1744,Z1744⟩,(R (R Z2634 u49 49) u59 59),Z4535⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5150,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z968,Z6046,Z968,Z968⟩,(R u7 Z1996 7),(R u121 Z3058 121)⟩,⟨⟨(R u71 Z368 71),Z5364,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z6390,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2219,Z3471⟩,⟨⟨(R u76 Z590 76),(R Z5485 u45 45),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z7014 u116 116),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2449,Z3823⟩,⟨⟨(R u76 Z791 76),Z5781,(R u76 Z791 76),(R u76 Z791 76)⟩,(R u100 Z1793 100),Z2677,(R Z4695 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5180,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z999,Z6110,Z999,Z999⟩,(R u100 Z2057 100),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u65 Z431 65),Z5383,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,(R u61 Z6515 61),Z1212,Z1212⟩,Z2269,Z3570⟩,⟨⟨Z644,(R Z5532 u29 29),Z644,Z644⟩,⟨(R u127 Z1595 127),(R Z7263 u116 116),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2501,Z3868⟩,⟨⟨(R u65 Z853 65),(R Z5823 u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u100 Z1862 100),(R u126 Z2809 126),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5073,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R Z5869 u53 53),Z904,Z904⟩,(R Z1921 u69 69),(R (R Z2925 u116 116) u119 119)⟩,⟨⟨(R u7 Z306 7),Z5296,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),Z6262,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2119 121),Z3351⟩,⟨⟨(R u76 Z482 76),Z5409,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1282,Z6662,Z1282,Z1282⟩,(R Z2345 u125 125),Z3691⟩,⟨⟨(R Z702 u94 94),(R (R Z5573 u29 29) u53 53),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1703 65),(R Z7671 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2596,(R Z4299 u53 53)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5097,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z5998,Z943,Z943⟩,Z1972,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z339 7),Z5325,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R (R u61 Z6343 61) u116 116),Z1108,Z1108⟩,Z2183,Z3417⟩,⟨⟨(R u76 Z529 76),Z5466,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1387,(R Z6879 u116 116),Z1387,Z1387⟩,Z2408,Z3764⟩,⟨⟨(R u71 Z742 71),Z5750,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1751 100),(R (R Z7832 u116 116) u119 119),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z2660 u116 116) u119 119),Z4582⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5155,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z975 28),Z6066,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u71 Z2012 71),(R u28 Z3091 28)⟩,⟨⟨Z387,(R Z5369 u53 53),Z387,Z387⟩,⟨(R u71 Z1167 71),Z6418,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2233,Z3498⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5491,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1484,Z7061,Z1484,Z1484⟩,Z2472,Z3828⟩,⟨⟨(R u76 Z802 76),(R Z5794 u45 45),(R u76 Z802 76),(R u76 Z802 76)⟩,(R u100 Z1799 100),(R Z2687 u36 36),Z4906⟩⟩,⟨⟨⟨Z269,(R Z5187 u53 53),Z269,Z269⟩,⟨(R (R Z1018 u92 92) u116 116),(R u61 Z6127 61),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u100 Z2062 100),(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩,⟨⟨Z450,Z5387,Z450,Z450⟩,⟨Z1224,(R (R u61 Z6527 61) u116 116),Z1224,Z1224⟩,(R u76 Z2275 76),Z3618⟩,⟨⟨(R Z650 u69 69),(R Z5540 u29 29),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z7292 u116 116) u119 119),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u121 Z2535 121),Z4103⟩,⟨⟨Z864,(R (R Z5833 u45 45) u53 53),Z864,Z864⟩,(R (R u100 Z1868 100) u116 116),(R u126 Z2816 126),Z4964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23627 ok23627)
