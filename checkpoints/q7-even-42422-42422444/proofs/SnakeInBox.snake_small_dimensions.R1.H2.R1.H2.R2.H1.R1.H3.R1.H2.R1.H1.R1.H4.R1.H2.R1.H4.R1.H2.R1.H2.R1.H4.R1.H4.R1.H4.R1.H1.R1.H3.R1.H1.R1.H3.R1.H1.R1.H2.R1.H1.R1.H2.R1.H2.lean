import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32031 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954848888547098652) (lf 155653) (lf 155653)) (node (lf 126455515504774) (lf 981896881838440524) (lf 126455515504774) (lf 126455515504774)) (node (lf 981897982156300482) (lf 138000521101360) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 3490077) (lf 7305739396888977145876) (lf 3490077) (lf 3490077))) (node (node (lf 614411) (lf 131954281644076) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1080981572004003916) (lf 4228259887) (lf 4228259887)) (node (lf 1098995421161226388) (lf 7231799291609604079624) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3539285) (lf 738675003700281370) (lf 3539285) (lf 3539285))) (node (node (lf 14161240211) (lf 8043735278220454035508) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1130496974085505032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1099008066820014244) (lf 8781505937789120135176) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 963864884028997643) (lf 855774096133701668) (lf 963864884028997643) (lf 963864884028997643))) (node (node (lf 18143888236565) (lf 981902372551442486) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 1130496975293464602) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2007219) (lf 747674510937079820) (lf 2007219) (lf 2007219)) (node (lf 1035937872303685643) (lf 909834882237677636) (lf 1035937872303685643) (lf 1035937872303685643)))) (node (node (node (lf 1204363) (lf 7527172387765978988572) (lf 1204363) (lf 1204363)) (node (lf 7046733833) (lf 1035947773948379226) (lf 7046733833) (lf 7046733833)) (node (lf 129756131049668) (lf 1103512763341062206) (lf 129756131049668) (lf 129756131049668)) (node (lf 3506477) (lf 81370840432660) (lf 3506477) (lf 3506477))) (node (node (lf 112711552966797) (lf 1080980470344876076) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 981901274113589332) (lf 16040452263) (lf 16040452263)) (node (lf 1761481) (lf 792708304429383688) (lf 1761481) (lf 1761481)) (node (lf 3506533) (lf 7305676349792728727578) (lf 3506533) (lf 3506533))) (node (node (lf 954848892909928580) (lf 8486529193584326639668) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 1130488178260787212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108016365720846502) (lf 666609712812425228) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 98963160465419) (lf 7231979452087373643814) (lf 98963160465419) (lf 98963160465419))) (node (node (lf 4228112411) (lf 16644964406) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 138001057775648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023543) (lf 909804097522712588) (lf 2023543) (lf 2023543)) (lf 116555346771979))) (node (node (node (lf 4630814725) (lf 1117010365801742364) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 918844282260521032) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 5682227753418909384712) (lf 16040714439) (lf 16040714439)) (node (lf 3391803) (lf 6125057705276382412822) (lf 3391803) (lf 3391803))) (node (node (lf 1695879) (lf 963869282075590708) (lf 1695879) (lf 1695879)) (node (lf 1080969475564863632) (lf 1035945569153761366) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1126020317460381850) (lf 8781388844198808289288) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424627) (lf 855785088431357984) (lf 3424627) (lf 3424627))) (node (node (lf 3825393685) (lf 131953878057014) (lf 3825393685) (lf 3825393685)) (node (lf 106115691405471) (lf 137998641659924) (lf 106115691405471) (lf 106115691405471)) (node (lf 16175177901) (lf 6493929530858903093260) (lf 16175177901) (lf 16175177901)) (node (lf 16643440651) (lf 909820590197129258) (lf 16643440651) (lf 16643440651))) (node (node (lf 15235063971) (lf 900822187169611834) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1130512369127571492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007277) (lf 6789095454835348815892) (lf 2007277) (lf 2007277)) (lf 1035953265466703883))) (node (node (node (lf 1237127) (lf 1116991675177533484) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 1080983770758856776) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 6124985639985762959368) (lf 14295916739) (lf 14295916739)) (node (lf 3342663) (lf 7231916392896497319958) (lf 3342663) (lf 3342663))) (node (node (lf 9731940489) (lf 7527172400960118521908) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112755220) (lf 1117019166726733924) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15504007363) (lf 6789194527430081380360) (lf 15504007363) (lf 15504007363)) (node (lf 810733704162213916) (lf 747687705076613156) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 85232590831888008332066826) (lf 1035937872303685686) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 1103472078725873686) (lf 5033746499) (lf 5033746499)) (node (lf 131407076245678) (lf 8781343810401557757964) (lf 131407076245678) (lf 131407076245678)) (node (lf 125357211287563) (lf 891813888269008952) (lf 125357211287563) (lf 125357211287563))) (node (node (lf 125906229502117) (lf 1035930175990972474) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 137999850209318) (lf 13490512069) (lf 13490512069)) (node (lf 3260685) (lf 6493992585651732906004) (lf 3260685) (lf 3260685)) (lf 6641602571436743295004)))) (node (node (node (node (lf 548883) (lf 136349911269404) (lf 548883) (lf 548883)) (node (lf 2617548809) (lf 981901279884951636) (lf 2617548809) (lf 2617548809)) (node (lf 981896882577490058) (lf 1103486374658949176) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3277089) (lf 7231979442191768993812) (lf 3277089) (lf 3277089))) (node (node (lf 1663115) (lf 7896107278036934131756) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1117018065604477004) (lf 7449468971) (lf 7449468971)) (node (lf 12618104419007622332438) (lf 675614717875765256) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3473751) (lf 828746997589868570) (lf 3473751) (lf 3473751))) (node (node (lf 5704491029) (lf 1080980470881746996) (lf 5704491029) (lf 5704491029)) (node (lf 3825655861) (lf 1130504670667014152) (lf 3825655861) (lf 3825655861)) (node (lf 57731273252903) (lf 882780300735184904) (lf 57731273252903) (lf 57731273252903)) (node (lf 136350984929291) (lf 1071946878650482724) (lf 136350984929291) (lf 136350984929291))) (node (node (lf 1279038238836817932) (lf 1035947767908483126) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 1130511268944838682) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023603) (lf 765688909446594572) (lf 2023603) (lf 2023603)) (node (lf 131954818244680) (lf 1071965570348154950) (lf 131954818244680) (lf 131954818244680)))) (node (node (node (lf 1597587) (lf 8486403079600620503068) (lf 1597587) (lf 1597587)) (node (lf 7046897673) (lf 125357211336804) (lf 7046897673) (lf 7046897673)) (node (lf 129756131000460) (lf 1130514570432561222) (lf 129756131000460) (lf 129756131000460)) (node (lf 3375413) (lf 738672804677025814) (lf 3375413) (lf 3375413))) (node (node (lf 7527046286980976582794) (lf 1080981569856520236) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369121227842879504) (lf 1080990368634028116) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 2040021) (lf 891787497707929608) (lf 2040021) (lf 2040021)) (node (lf 3359083) (lf 828752495148040224) (lf 3359083) (lf 3359083))) (node (node (lf 954862087519248516) (lf 1035926877456089140) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015911276699) (lf 1130496974353940492) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076870067985174806694) (lf 6493920523659648335884) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 136351522578484) (lf 8781505954281794551846) (lf 136351522578484) (lf 136351522578484))) (node (node (lf 1302683) (lf 981890284366020666) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 138002265882656) (lf 1630279) (lf 1630279)) (node (lf 7986798679) (lf 6051207677487115059220) (lf 7986798679) (lf 7986798679)) (lf 136353670062164))) (node (node (node (lf 13221568645) (lf 1035913683316555804) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 8043735289215570313288) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 6272523563778688778248) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3522875) (lf 7231862349700968775702) (lf 3522875) (lf 3522875))) (node (node (lf 7600842271574581133446) (lf 98963160481844) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 136353804009558) (lf 3959873587) (lf 3959873587)) (node (lf 1761487) (lf 7010510420318724866056) (lf 1761487) (lf 1761487)) (node (lf 3449251) (lf 1071957873766367264) (lf 3449251) (lf 3449251))) (node (node (lf 2214764553) (lf 117660629778486) (lf 2214764553) (lf 2214764553)) (node (lf 864796144299262110) (lf 1130496974890811412) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1080994217999302828) (lf 7453160222693544607756) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 963872584167505978) (lf 855780693203468336) (lf 963872584167505978) (lf 963872584167505978))) (node (node (lf 12013887651) (lf 918836585679126586) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1130534359360454692) (lf 1646665) (lf 1646665)) (node (lf 3187075) (lf 693635711844433940) (lf 3187075) (lf 3187075)) (lf 136354743484427))) (node (node (node (lf 139273) (lf 981879282806997036) (lf 139273) (lf 139273)) (node (lf 97318390243469) (lf 1117018065336041544) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 7231790284410349322248) (lf 14430134419) (lf 14430134419)) (node (lf 3457357) (lf 828744801788035094) (lf 3457357) (lf 3457357))) (node (node (lf 1204243) (lf 8412616116499787612212) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 136355549855846) (lf 101716973625493) (lf 101716973625493)) (node (lf 57731139018789) (lf 8781442887394336833544) (lf 57731139018789) (lf 57731139018789)) (node (lf 105563585478667) (lf 765702103586127908) (lf 105563585478667) (lf 105563585478667))) (node (node (lf 102815008792731) (lf 954875276826345526) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 1130500273559961622) (lf 15235326147) (lf 15235326147)) (node (lf 132507124990128) (lf 855760899175350284) (lf 132507124990128) (lf 132507124990128)) (node (lf 12886040682) (lf 1071957873766563896) (lf 12886040682) (lf 12886040682))) (node (node (lf 1026919682631049378) (lf 136351924961338) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 110514207752328) (lf 1130507971483648042) (lf 110514207752328) (lf 110514207752328)) (node (lf 3211535) (lf 738671708118220820) (lf 3211535) (lf 3211535)) (lf 1080958479038251036)))) (node (node (node (node (lf 1138821) (lf 8043618171436002656284) (lf 1138821) (lf 1138821)) (node (lf 7046832167) (lf 136353670496340) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921869) (lf 1130512370469748792) (lf 44535388921869) (lf 44535388921869)) (node (lf 3309863) (lf 7305793440084505690132) (lf 3309863) (lf 3309863))) (node (node (lf 81000833945388945089052676) (lf 1117002670293975084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 136355549642828) (lf 11879702699) (lf 11879702699)) (node (lf 1761479) (lf 6272586614173472079880) (lf 1761479) (lf 1761479)) (node (lf 3473755) (lf 84667764310042) (lf 3473755) (lf 3473755))) (node (node (lf 99516339626131) (lf 8486466143189543338036) (lf 99516339626131) (lf 99516339626131)) (node (lf 12886417588) (lf 1130514566271811592) (lf 12886417588) (lf 12886417588)) (node (lf 108203214755541699262988326) (lf 891787499989942280) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 900818890580885556) (lf 792724800862027814) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 10537353356) (lf 1035953265466703926) (lf 10537353356) (lf 10537353356)) (node (lf 117111478853765) (lf 137999044902938) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859795) (lf 8781442889593360089100) (lf 1859795) (lf 1859795)) (lf 1026932871938015243))) (node (node (node (lf 872488965) (lf 918820093004709916) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 16107700330) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 138002265931850) (lf 7449747535) (lf 7449747535)) (node (lf 3506485) (lf 828744798566613014) (lf 3506485) (lf 3506485))) (node (node (lf 1302673) (lf 1117018063456993324) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 136355549708372) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 6272631650169745866760) (lf 1794139) (lf 1794139)) (node (lf 3506539) (lf 828753594659684384) (lf 3506539) (lf 3506539))) (node (node (lf 5838921751) (lf 136351522308148) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 1103492968776024076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258185) (lf 7305577262904345001996) (lf 7047258185) (lf 7047258185)) (node (lf 116557561364534) (lf 1071947978162110502) (lf 116557561364534) (lf 116557561364534))) (node (node (lf 1297054836638056464) (lf 131954281758778) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 98531217821735768226848774) (lf 1130494776941264932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712130775) (lf 6789077440436839301140) (lf 16712130775) (lf 16712130775)) (lf 1035945571368353878))) (node (node (node (lf 11074183301) (lf 136349911695388) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1117009269242888264) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 6272640665065582018582) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 837768493851426868) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1035947768177016922) (lf 12550824099) (lf 12550824099)) (node (lf 119861130412190) (lf 8781397851398063046664) (lf 119861130412190) (lf 119861130412190)) (node (lf 3359103) (lf 909834881834975264) (lf 3359103) (lf 3359103))) (node (node (lf 1261038683465875464) (lf 12885770294) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 106115624272048) (lf 1130507970007253012) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449927759) (lf 6125012663782550487052) (lf 7449927759) (lf 7449927759)) (node (lf 102263641948218) (lf 7305766438277950718008) (lf 102263641948218) (lf 102263641948218))) (node (node (lf 3557138469) (lf 8043744288718243676218) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874311) (lf 1103483074916057126) (lf 57729796874311) (lf 57729796874311)) (node (lf 3318163) (lf 828743699054985236) (lf 3318163) (lf 3318163)) (lf 131956831207435))) (node (node (node (lf 900799099506311300) (lf 864793394579718188) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 136352864485448) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681647172) (lf 5682272789415183171592) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211601) (lf 7453367393773962166294) (lf 3211601) (lf 3211601))) (node (node (lf 10134659219) (lf 1117002670830846004) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 1130484879457419272) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1603338648727093284) (lf 828737103596027912) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 981870486713761803) (lf 8781442902787499622436) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 120409073901723) (lf 112157300195382) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 1130512368188047382) (lf 14161633475) (lf 14161633475)) (node (lf 811091) (lf 7010501415318493364236) (lf 811091) (lf 811091)) (node (lf 918844280247222283) (lf 882809987549134910) (lf 918844280247222283) (lf 918844280247222283))) (node (node (lf 1026919682631049348) (lf 963880284305670216) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979639883) (lf 138000118448170) (lf 58829979639883) (lf 58829979639883)) (node (lf 3326223) (lf 7010510426915794632724) (lf 3326223) (lf 3326223)) (lf 7379508363183486566428)))) (node (node (node (node (lf 1138823) (lf 954868684588482588) (lf 1138823) (lf 1138823)) (node (lf 3288637449) (lf 117660629942358) (lf 3288637449) (lf 3288637449)) (node (lf 130305886871749) (lf 1130512370872401982) (lf 130305886871749) (lf 130305886871749)) (node (lf 3309867) (lf 891794095449096212) (lf 3309867) (lf 3309867))) (node (node (lf 112710479126669) (lf 1117004869317263404) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 1080981572540874836) (lf 11745452199) (lf 11745452199)) (node (lf 14430036119) (lf 7305604282303086018568) (lf 14430036119) (lf 14430036119)) (node (lf 3375461) (lf 6789149501329412243482) (lf 3375461) (lf 3375461))) (node (node (lf 117108525670533) (lf 8412697181293080428596) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644571321) (lf 1130534357481406472) (lf 16644571321) (lf 16644571321)) (node (lf 135805726941351) (lf 74773770665992) (lf 135805726941351) (lf 135805726941351)) (node (lf 963869282075574283) (lf 7453313359374526644262) (lf 963869282075574283) (lf 963869282075574283))) (node (node (lf 2214846491) (lf 131956831207478) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 137999849668640) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040053) (lf 828739302619283468) (lf 2040053) (lf 2040053)) (lf 136353132675083))) (node (node (node (lf 1409392645) (lf 1080980469271134236) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 7896125307828606435400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 138004682096720) (lf 13893198023) (lf 13893198023)) (node (lf 3424567) (lf 909809593067241494) (lf 3424567) (lf 3424567))) (node (node (lf 1433739) (lf 136350985437228) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 1117012568717344854) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558295504352788506) (lf 7231862342004387381256) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342703) (lf 909820588183601184) (lf 3342703) (lf 3342703))) (node (node (lf 117657878806662) (lf 918836583665713206) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564735) (lf 1103464382010146836) (lf 1564735) (lf 1564735)) (node (lf 1630363545428901930) (lf 8781316788803793485836) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 9060565046) (lf 7453313361573549899818) (lf 9060565046) (lf 9060565046))) (node (node (lf 2886000675) (lf 7896107285733515526202) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 1130504672546062372) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905708437688) (lf 675621314945531924) (lf 136905708437688) (lf 136905708437688)) (lf 136354072313863))) (node (node (node (lf 188423) (lf 7379508371979579588652) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 1080981571735568456) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5704933395) (lf 5534689829625983565832) (lf 5704933395) (lf 5704933395)) (node (lf 3162439) (lf 6494019608349008805910) (lf 3162439) (lf 3162439))) (node (node (lf 5435957257) (lf 981890283963367476) (lf 5435957257) (lf 5435957257)) (node (lf 1387139475112869924) (lf 136354072445018) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 7181492323) (lf 7305676339897124077576) (lf 7181492323) (lf 7181492323)) (node (lf 3473791) (lf 6979977248) (lf 3473791) (lf 3473791))) (node (node (lf 50029725442067) (lf 954873077803057206) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953518256) (lf 137998642053140) (lf 12953518256) (lf 12953518256)) (node (lf 131957436235982) (lf 7231817308207136849932) (lf 131957436235982) (lf 131957436235982)) (node (lf 109964048785480) (lf 7453367412465659838520) (lf 109964048785480) (lf 109964048785480))) (node (node (lf 99517413499043) (lf 981886980462428218) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120437257) (lf 1130512369261789222) (lf 44535120437257) (lf 44535120437257)) (node (lf 3547567) (lf 81369229426708) (lf 3547567) (lf 3547567)) (lf 16643866635))) (node (node (node (lf 1138699) (lf 918839888643194924) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 1080980472492359756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 186922681532436) (lf 6272568599774962565128) (lf 186922681532436) (lf 186922681532436)) (node (lf 3391829) (lf 891795196571336726) (lf 3391829) (lf 3391829))) (node (node (lf 10403111059) (lf 8412634130898297126964) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 1103472077786349576) (lf 34638307680295) (lf 34638307680295)) (node (lf 1099008066820260036) (lf 7305766411889671651336) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 136349911056395) (lf 828752498369429540) (lf 136349911056395) (lf 136349911056395))) (node (node (lf 8043618172539944263818) (lf 981901273039798326) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 46734412161093) (lf 1130534358420930582) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023669) (lf 6494001588452941152268) (lf 2023669) (lf 2023669)) (node (lf 963880280480464968) (lf 1071961172301643838) (lf 963880280480464968) (lf 963880280480464968))) (node (node (lf 88859811120685952352403462) (lf 109964048547912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 1130504673351368752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3522841) (lf 7453250299084138692628) (lf 3522841) (lf 3522841)) (lf 1116991674103791644))))) (node (node (node (node (node (lf 548869) (lf 1035913683047727132) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 1026932878112227404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 134701986414640) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3522845) (lf 828743700665794580) (lf 3522845) (lf 3522845))) (node (node (lf 1155211) (lf 136352328155180) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1117010369022967884) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (node (lf 3359063) (lf 747682203089240090) (lf 3359063) (lf 3359063))) (node (node (lf 7748434236364146507923) (lf 8412670159695316156468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 1103478674856214536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (node (lf 1035922479140667403) (lf 8781505953182282924068) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 18143888236557) (lf 1026938369496236086) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 1130500273828397082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056439) (lf 8781397853597086302220) (lf 2056439) (lf 2056439)) (node (lf 1035937874786959432) (lf 107759119499332) (lf 1035937874786959432) (lf 1035937874786959432)))) (node (node (node (lf 1335435) (lf 7822320292945868685340) (lf 1335435) (lf 1335435)) (node (lf 3825606665) (lf 119859653197914) (lf 3825606665) (lf 3825606665)) (node (lf 112713499443340) (lf 1130534361105285182) (lf 112713499443340) (lf 112713499443340)) (node (lf 3522861) (lf 1071938082557460500) (lf 3522861) (lf 3522861))) (node (node (lf 6346382602072256233604) (lf 1117009267363840044) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 1080983771564163156) (lf 16040583343) (lf 16040583343)) (node (lf 2040023) (lf 828737101985218568) (lf 2040023) (lf 2040023)) (node (lf 3539301) (lf 7453250302382673575962) (lf 3539301) (lf 3539301))) (node (node (lf 954862087519248530) (lf 1026919678201331764) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414164371814629402) (lf 137998104789004) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1071983720075411622) (lf 6051198665889813790732) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 131953475354635) (lf 7305766428382346068006) (lf 131953475354635) (lf 131953475354635))) (node (node (lf 4228112407) (lf 900825491073204282) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 138001460477984) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974951) (lf 8781559983183671934988) (lf 974951) (lf 974951)) (lf 131955623100427))) (node (node (node (lf 9463472261) (lf 1117012564825030684) (lf 9463472261) (lf 9463472261)) (node (lf 837765199746654346) (lf 1080976074177347656) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1958095) (lf 630578716770140168) (lf 1958095) (lf 1958095)) (node (lf 3440955) (lf 6272631657866327261206) (lf 3440955) (lf 3440955))) (node (node (lf 1433759) (lf 981883680853508148) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 1080990368768245846) (lf 1466419) (lf 1466419)) (node (lf 1794263) (lf 6272640657369000624136) (lf 1794263) (lf 1794263)) (node (lf 3506547) (lf 882806686598234144) (lf 3506547) (lf 3506547))) (node (node (lf 2214780937) (lf 136351924568118) (lf 2214780937) (lf 2214780937)) (node (lf 864796144299262110) (lf 1103472078591655956) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15906676941) (lf 6789077436038792790028) (lf 15906676941) (lf 15906676941)) (node (lf 16644137014) (lf 7010591507102250238000) (lf 16644137014) (lf 16644137014))) (node (node (lf 11476983971) (lf 1080973874214535226) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 1130514568150859812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16779215084) (lf 7010456383720266088468) (lf 16779215084) (lf 16779215084)) (lf 1035953267949748324))) (node (node (node (lf 1368199) (lf 105564659433516) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1117012567777820744) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 6493920521460625080328) (lf 14295916691) (lf 14295916691)) (node (lf 3490121) (lf 7010591492808599076886) (lf 3490121) (lf 3490121))) (node (node (lf 11879456909) (lf 7822320306140008218676) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 136354743533668) (lf 101716973740197) (lf 101716973740197)) (node (lf 15504007331) (lf 7010555456314998652936) (lf 15504007331) (lf 15504007331)) (node (lf 85765531074571) (lf 8781397866791225835556) (lf 85765531074571) (lf 85765531074571))) (node (node (lf 85232590957989897477251082) (lf 109958276907062) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 1130493676490096662) (lf 13356277955) (lf 13356277955)) (node (lf 132507192107185) (lf 738667307118886924) (lf 132507192107185) (lf 132507192107185)) (node (lf 126456722931723) (lf 8781541992974418231352) (lf 126456722931723) (lf 126456722931723))) (node (node (lf 125905692565637) (lf 1080990366889197626) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 1130534359494672422) (lf 110514274869385) (lf 110514274869385)) (node (lf 3293453) (lf 6789140490831622602772) (lf 3293453) (lf 3293453)) (lf 7379472334386467536924)))) (node (node (node (node (lf 548899) (lf 864793393505976348) (lf 548899) (lf 548899)) (node (lf 7046750245) (lf 1026937276158738516) (lf 7046750245) (lf 7046750245)) (node (lf 981897982089117834) (lf 1130507972423172152) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3326241) (lf 7305766418486741418004) (lf 3326241) (lf 3326241))) (node (node (lf 1155085) (lf 8412616112101741101100) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1080990368097157196) (lf 4228243495) (lf 4228243495)) (node (lf 1761491) (lf 8781325793804024987656) (lf 1761491) (lf 1761491)) (node (lf 3490135) (lf 855768595756744730) (lf 3490135) (lf 3490135))) (node (node (lf 5704425477) (lf 1117009267900710964) (lf 5704425477) (lf 5704425477)) (node (lf 466999) (lf 1130507969201946632) (lf 466999) (lf 466999)) (node (lf 61029808136231) (lf 8781532959386884407304) (lf 61029808136231) (lf 61029808136231)) (node (lf 136350985707564) (lf 6789167522324991524902) (lf 136350985707564) (lf 136350985707564))) (node (node (lf 86322065875085) (lf 119853881704502) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 1130512368456482842) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056419) (lf 7010555458514021908492) (lf 2056419) (lf 2056419)) (node (lf 136352864723016) (lf 130849266532432) (lf 136352864723016) (lf 136352864723016)))) (node (node (node (lf 1597603) (lf 900805694495195164) (lf 1597603) (lf 1597603)) (node (lf 10920940896786848186376) (lf 136354744238180) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1695823) (lf 138001997496390) (lf 1695823) (lf 1695823)) (node (lf 3391797) (lf 747680004065984534) (lf 3391797) (lf 3391797))) (node (node (lf 7527046286980775231620) (lf 1117010366875484204) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 1117019165652992084) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711852233) (lf 74772159660040) (lf 16711852233) (lf 16711852233)) (node (lf 3391851) (lf 882795691481792544) (lf 3391851) (lf 3391851))) (node (node (lf 1237015) (lf 1080990366486544436) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 1130500272888872972) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273498697) (lf 6789068428839538032652) (lf 57731273498697) (lf 57731273498697)) (node (lf 102263909990454) (lf 7453376409769309945894) (lf 102263909990454) (lf 102263909990454))) (node (node (lf 12819095703) (lf 1026926280639807546) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 16844980256) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798647) (lf 6124994653782087483412) (lf 7986798647) (lf 7986798647)) (lf 981902372551442443))) (node (node (node (lf 10000375941) (lf 1080990364875931676) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 8412670170690432434248) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010252525584) (lf 6493884492663606050824) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3244351) (lf 7453223278585886048278) (lf 3244351) (lf 3244351))) (node (node (lf 1187857) (lf 131953475371060) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 136355549724758) (lf 12550840499) (lf 12550840499)) (node (lf 1761439) (lf 7305658325498614562824) (lf 1761439) (lf 1761439)) (node (lf 3187075) (lf 882809985133166624) (lf 3187075) (lf 3187075))) (node (node (lf 3825475605) (lf 119859653066806) (lf 3825475605) (lf 3825475605)) (node (lf 105565935485086) (lf 1130500273425743892) (lf 105565935485086) (lf 105565935485086)) (node (lf 1957999) (lf 675616915288408076) (lf 1957999) (lf 1957999)) (node (lf 981886982408585274) (lf 8781505959779352690736) (lf 981886982408585274) (lf 981886982408585274))) (node (node (lf 15235113123) (lf 1117004870256787514) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 1130496976098770982) (lf 44535120453701) (lf 44535120453701)) (node (lf 3195139) (lf 738671705165398036) (lf 3195139) (lf 3195139)) (lf 136354743804004))) (node (node (node (lf 598025) (lf 1026915279751790636) (lf 598025) (lf 598025)) (node (lf 130304007577765) (lf 1080990367828721736) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 7305577260705321746440) (lf 14698569923) (lf 14698569923)) (node (lf 3490125) (lf 8781478923887937257494) (lf 3490125) (lf 3490125))) (node (node (lf 1543675923) (lf 8486403092794760036404) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 16644964458) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1603338648727339076) (lf 7010591485112017682440) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 918820090991050763) (lf 7010555471708161441828) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 102814874558611) (lf 963882476215304246) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 1103483073842315286) (lf 13624729795) (lf 13624729795)) (node (lf 16175186096) (lf 882782497342226444) (lf 16175186096) (lf 16175186096)) (node (lf 16644571271) (lf 1071957873766760504) (lf 16644571271) (lf 16644571271))) (node (node (lf 1026915284114751620) (lf 136355549495354) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1130511270018580522) (lf 1663051) (lf 1663051)) (node (lf 3244303) (lf 738671709728833556) (lf 3244303) (lf 3244303)) (lf 1116987276057215004)))) (node (node (node (node (lf 1204357) (lf 837755299711893532) (lf 1204357) (lf 1204357)) (node (lf 3825524745) (lf 981902379396579414) (lf 3825524745) (lf 3825524745)) (node (lf 42336231399437) (lf 134702523088952) (lf 42336231399437) (lf 42336231399437)) (node (lf 3457321) (lf 7453367392674450538516) (lf 3457321) (lf 3457321))) (node (node (lf 81000834017446539126980612) (lf 8412634126500250615852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8043744303011894837332) (lf 11879702695) (lf 11879702695)) (node (lf 2023639) (lf 6493947543058389352456) (lf 2023639) (lf 2023639)) (node (lf 3490139) (lf 6272631660065350516762) (lf 3490139) (lf 3490139))) (node (node (lf 117108525670547) (lf 963869283418030132) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261812) (lf 137997836746760) (lf 136352328261812) (lf 136352328261812)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599)) (node (lf 918833285130780683) (lf 7010591501604692099110) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 86321998758028) (lf 125351439925302) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907571875973) (lf 1130534358689366042) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859763) (lf 7010591487311040937996) (lf 1859763) (lf 1859763)) (lf 1035940071326973963))) (node (node (node (lf 1409359877) (lf 1117004868243521564) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 16644571242) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 138002266128458) (lf 5302214727) (lf 5302214727)) (node (lf 3522869) (lf 855766396733489174) (lf 3522869) (lf 3522869))) (node (node (lf 1433745) (lf 1080990365949673516) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 8412697199984778100822) (lf 132504104607917) (lf 132504104607917)) (node (lf 190221619183690) (lf 6493992579054663139336) (lf 190221619183690) (lf 190221619183690)) (node (lf 3539307) (lf 855775192826560544) (lf 3539307) (lf 3539307))) (node (node (lf 84023517546408279781031942) (lf 136355549446196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998013082) (lf 1130514566540247052) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 61030076604459) (lf 7453151215494289850380) (lf 61030076604459) (lf 61030076604459)) (node (lf 117657073008694) (lf 7010555475006696325162) (lf 117657073008694) (lf 117657073008694))) (node (node (lf 1335331) (lf 136352328269882) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1130496975964553252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781975) (lf 7010438369321756573716) (lf 16577781975) (lf 16577781975)) (lf 136353804247126))) (node (node (node (lf 13221666949) (lf 136355549249564) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 8412679177889687191624) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839167571) (lf 630578719991365640) (lf 5839167571) (lf 5839167571)) (node (lf 3178821) (lf 6789149499130388987926) (lf 3178821) (lf 3178821))) (node (node (lf 5435957261) (lf 1116994974249336884) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 1080990369036681306) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 6494019600652427411464) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 107757508788256) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 16107700278) (lf 1269787) (lf 1269787)) (node (lf 12953567416) (lf 1103489670777962516) (lf 12953567416) (lf 12953567416)) (node (lf 13503516619794991923246) (lf 6272586616372495335436) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 102263910383674) (lf 855785089639366712) (lf 102263910383674) (lf 102263910383674))) (node (node (lf 6778363941) (lf 963872581952913466) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453641) (lf 1130504672680280102) (lf 44535120453641) (lf 44535120453641)) (node (lf 3350935) (lf 855765297221861396) (lf 3350935) (lf 3350935)) (lf 136354877718539))) (node (node (node (lf 109960357789828) (lf 7379535393577343860780) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907620) (lf 136355549610056) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 186922681647124) (lf 675614713043927048) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244369) (lf 882787995705966614) (lf 3244369) (lf 3244369))) (node (node (lf 10403094675) (lf 7822338320538517733428) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 1130485978969063432) (lf 34638441930791) (lf 34638441930791)) (node (lf 130307497681061) (lf 828737105206640648) (lf 130307497681061) (lf 130307497681061)) (node (lf 1035913685531148316) (lf 7010591500505180471332) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 120409073868947) (lf 131955086164022) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 1130514567211335702) (lf 15235375299) (lf 15235375299)) (node (lf 811059) (lf 7231862344203410636812) (lf 811059) (lf 811059)) (node (lf 918844284475113544) (lf 891817185193279550) (lf 918844284475113544) (lf 918844284475113544))) (node (node (lf 1368103) (lf 981894682815184968) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 138000118644778) (lf 58829979607107) (lf 58829979607107)) (node (lf 3227927) (lf 7453232284685629177876) (lf 3227927) (lf 3227927)) (lf 8043591149838238384156)))) (node (node (node (node (lf 1204359) (lf 981890282352754716) (lf 1204359) (lf 1204359)) (node (lf 7046832165) (lf 131955758202966) (lf 7046832165) (lf 7046832165)) (node (lf 112713566560397) (lf 1130514569895690302) (lf 112713566560397) (lf 112713566560397)) (node (lf 3375405) (lf 891794097059708948) (lf 3375405) (lf 3375405))) (node (node (lf 112711552868493) (lf 7896161321232462676012) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 1117010369559838804) (lf 12819226795) (lf 12819226795)) (node (lf 14430036119) (lf 7453178234893030866952) (lf 14430036119) (lf 14430036119)) (node (lf 3391845) (lf 7453232287984164061210) (lf 3391845) (lf 3391845))) (node (node (lf 117110136348821) (lf 981883681927544884) (lf 117110136348821) (lf 117110136348821)) (node (lf 136352328261812) (lf 1103463281961631756) (lf 136352328261812) (lf 136352328261812)) (node (lf 131407143297191) (lf 1071931485487693832) (lf 131407143297191) (lf 131407143297191)) (node (lf 963869285632622644) (lf 828753596270444582) (lf 963869285632622644) (lf 963869285632622644))) (node (node (lf 2214846487) (lf 136354877718582) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 138000118136864) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007269) (lf 8781478918390379118604) (lf 2007269) (lf 2007269)) (lf 136353133191244))) (node (node (node (lf 2483134469) (lf 1117009266290098204) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 8043699260418551283784) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695947) (lf 134706147213416) (lf 1695947) (lf 1695947)) (node (lf 3506487) (lf 82468741054486) (lf 3506487) (lf 3506487))) (node (node (lf 1695883) (lf 136355549380652) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880044) (lf 8486529212276024311894) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698569931) (lf 7305649318299359805448) (lf 14698569931) (lf 14698569931)) (node (lf 3482023) (lf 1071950177184858144) (lf 3482023) (lf 3482023))) (node (node (lf 117658348609670) (lf 981886979388424246) (lf 117658348609670) (lf 117658348609670)) (node (lf 4228341815) (lf 1130485979774369812) (lf 4228341815) (lf 4228341815)) (node (lf 1630361895557480490) (lf 6051207673089068548108) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 9329000502) (lf 828755795293700138) (lf 9329000502) (lf 9329000502))) (node (node (lf 11208532131) (lf 8043681238323460374586) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1130507971080994852) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056411) (lf 6051225691885624573972) (lf 2056411) (lf 2056411)) (lf 136354072682586))) (node (node (node (lf 319495) (lf 7822230229749414133804) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 1117010368754532424) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107619411) (lf 5682263782215928414216) (lf 6107619411) (lf 6107619411)) (node (lf 3211591) (lf 7231889371298733047830) (lf 3211591) (lf 3211591))) (node (node (lf 3288604689) (lf 1026926280237154356) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112869908) (lf 136355549757530) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15504023779) (lf 7453250292487068925960) (lf 15504023779) (lf 15504023779)) (node (lf 3539327) (lf 6494001601647080685604) (lf 3539327) (lf 3539327))) (node (node (lf 50031738724379) (lf 963880277192015926) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1130534358286712852) (lf 1597507) (lf 1597507)) (node (lf 131957436235950) (lf 7305604284502109274124) (lf 131957436235950) (lf 131957436235950)) (node (lf 109964048269323) (lf 882806687403638840) (lf 109964048269323) (lf 109964048269323))) (node (node (lf 125905692565667) (lf 1080983769819332666) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 1130514568285077542) (lf 57729259970569) (lf 57729259970569)) (node (lf 3178765) (lf 81370840039444) (lf 3178765) (lf 3178765)) (lf 16644137066))) (node (node (node (lf 106507) (lf 954868685662224428) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1117009269511323724) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 6493929528659879837704) (lf 14295916741) (lf 14295916741)) (node (lf 3424597) (lf 8781541974282720559126) (lf 3424597) (lf 3424597))) (node (node (lf 12013723795) (lf 918833287144243252) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1130493675550572552) (lf 34638307581975) (lf 34638307581975)) (node (lf 1099008066820260004) (lf 7453340364479616499720) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 136349911965724) (lf 8781478931584518651940) (lf 136349911965724) (lf 136349911965724))) (node (node (lf 8043618171440365453450) (lf 116555346772022) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55530505183301) (lf 137999044313114) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056437) (lf 6789149493632830849036) (lf 2056437) (lf 2056437)) (node (lf 963880280748900424) (lf 7453376426261984362564) (lf 963880280748900424) (lf 963880280748900424))) (node (node (lf 95668720124038) (lf 131954818678856) (lf 95668720124038) (lf 95668720124038)) (node (lf 99740291233317385788735498) (lf 1130507971886301232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3195163) (lf 792714905257377812) (lf 3195163) (lf 3195163)) (lf 105563585691676))))) (node (node (node (node (node (lf 548875) (lf 85769020948508) (lf 548875) (lf 548875)) (node (lf 3288653861) (lf 136353133625420) (lf 3288653861) (lf 3288653861)) (node (lf 927853687049044106) (lf 138000521297968) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3178785) (lf 828743702276407316) (lf 3178785) (lf 3178785))) (node (node (lf 1269899) (lf 7527172396562072010796) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1117012568046256204) (lf 3154468903) (lf 3154468903)) (node (lf 1540295949585891398) (lf 7453160220494521352200) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3408215) (lf 765696601867157530) (lf 3408215) (lf 3408215))) (node (node (lf 1220629) (lf 8486457135990288580660) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1130500272620437512) (lf 1515577) (lf 1515577)) (node (lf 61029942616135) (lf 7453367386077380771848) (lf 61029942616135) (lf 61029942616135)) (node (lf 94565113888779) (lf 882795693897973796) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 15944730714125) (lf 136353803845686) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 1130504671874973722) (lf 117111478853827) (lf 117111478853827)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651)) (node (lf 109958276907019) (lf 8781560015069509140550) (lf 109958276907019) (lf 109958276907019)))) (node (node (node (lf 1597579) (lf 7896107269240841109532) (lf 1597579) (lf 1597579)) (node (lf 7046897713) (lf 131956026638426) (lf 7046897713) (lf 7046897713)) (node (lf 129756131049612) (lf 1130512371275055172) (lf 129756131049612) (lf 129756131049612)) (node (lf 3309873) (lf 6051225692985136201750) (lf 3309873) (lf 3309873))) (node (node (lf 7526974222789667537028) (lf 8043744281021662281772) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 1117012568583127124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711868617) (lf 855758700152094728) (lf 16711868617) (lf 16711868617)) (node (lf 3359079) (lf 765696604417376282) (lf 3359079) (lf 3359079))) (node (node (lf 954862087049461892) (lf 1080989266974900276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414162721943142426) (lf 1130493675819008012) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108012517094375590) (lf 6124985642184786214924) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 136351522545716) (lf 855775194034716710) (lf 136351522545716) (lf 136351522545716))) (node (node (lf 10671579287) (lf 954868686601748538) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 138001863180320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974935) (lf 5682272796012252938260) (lf 974935) (lf 974935)) (lf 136353670029396))) (node (node (node (lf 10000343173) (lf 1080989265364287516) (lf 10000343173) (lf 10000343173)) (node (lf 837764100167843978) (lf 1117004871196311624) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535523156041) (lf 6051162634893771505672) (lf 44535523156041) (lf 44535523156041)) (node (lf 3473723) (lf 6493992586751244533782) (lf 3473723) (lf 3473723))) (node (node (lf 1695903) (lf 1026919677798301748) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 1117019165787209814) (lf 3691421747) (lf 3691421747)) (node (lf 1794255) (lf 6494001586253917896712) (lf 1794255) (lf 1794255)) (node (lf 3539315) (lf 101160438923296) (lf 3539315) (lf 3539315))) (node (node (lf 3825475607) (lf 109964048269366) (lf 3825475607) (lf 3825475607)) (node (lf 105565935583406) (lf 1130493676355878932) (lf 105565935583406) (lf 105565935583406)) (node (lf 15906676909) (lf 7010438364923710062604) (lf 15906676909) (lf 15906676909)) (node (lf 900822189384204346) (lf 7453313364872084783152) (lf 900822189384204346) (lf 900822189384204346))) (node (node (lf 12013854883) (lf 1117002671233499194) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 137999715794980) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909375) (lf 7231817312605183361044) (lf 909375) (lf 909375)) (lf 125351439925259))) (node (node (node (lf 1630343) (lf 900814488306368556) (lf 1630343) (lf 1630343)) (node (lf 130303739125925) (lf 1026930673317609544) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698602707) (lf 6789068426640514777096) (lf 14698602707) (lf 14698602707)) (node (lf 3195211) (lf 7231952421693516349462) (lf 3195211) (lf 3195211))) (node (node (lf 11879456905) (lf 7896107282434980642868) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740181) (lf 136355549839460) (lf 101716973740181) (lf 101716973740181)) (node (lf 1035953273856082082) (lf 7453277314084833198088) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 837755301926486044) (lf 6789167521225479897124) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 85232590957989897410068490) (lf 131954817695798) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 1130494776001740822) (lf 13624713411) (lf 13624713411)) (node (lf 16175186156) (lf 747674506507845644) (lf 16175186156) (lf 16175186156)) (node (lf 126456723234918) (lf 909828285167910968) (lf 126456723234918) (lf 126456723234918))) (node (node (lf 125906229436549) (lf 1117019163908161594) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 1130500274902138922) (lf 13490512009) (lf 13490512009)) (node (lf 3326221) (lf 7010501419716539875348) (lf 3326221) (lf 3326221)) (lf 7822194192156302082076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379535384781250838556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606695) (lf 1035944475413495892) (lf 3825606695) (lf 3825606695)) (node (lf 1679437) (lf 1103489673193881656) (lf 1679437) (lf 1679437)) (node (lf 3227943) (lf 855765298430066708) (lf 3227943) (lf 3227943))) (node (node (lf 42334217805837) (lf 8486403088396713525292) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 1117019165116121164) (lf 7449468967) (lf 7449468967)) (node (lf 14430134471) (lf 693629111553441800) (lf 14430134471) (lf 14430134471)) (node (lf 3359067) (lf 882790193923620890) (lf 3359067) (lf 3359067))) (node (node (lf 5704687637) (lf 8043744285419708792884) (lf 5704687637) (lf 5704687637)) (node (lf 466997) (lf 1130511267736879112) (lf 466997) (lf 466997)) (node (lf 108203214782563847118798918) (lf 7453376393276635529224) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 98965375074356) (lf 765703203097755686) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 86321998758028) (lf 131956025802806) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182403) (lf 1130514567479771162) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056403) (lf 7453277316283856453644) (lf 2056403) (lf 2056403)) (lf 136352864755784))) (node (node (node (lf 7158066364012550996100) (lf 1080973872201269276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 131956831944806) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 138001997692998) (lf 5436465227) (lf 5436465227)) (node (lf 3424565) (lf 765694402843901974) (lf 3424565) (lf 3424565))) (node (node (lf 81605370723245044590002182) (lf 1117012565898772524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 131955623280724) (lf 132503030849709) (lf 132503030849709)) (node (lf 2040009) (lf 74773770272776) (lf 2040009) (lf 2040009)) (node (lf 3441003) (lf 90166933094432) (lf 3441003) (lf 3441003))) (node (node (lf 3691175955) (lf 1117019163505508404) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 1130507969470382092) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274597) (lf 7010429357724455305228) (lf 7047274597) (lf 7047274597)) (node (lf 109960223064118) (lf 909818391173873702) (lf 109960223064118) (lf 109960223064118))) (node (node (lf 1302679) (lf 1035933479894564922) (lf 1302679) (lf 1302679)) (node (lf 98530627489893313900199942) (lf 16845176864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986667575) (lf 6272568606372032331796) (lf 7986667575) (lf 7986667575)) (lf 981902375839809622))) (node (node (node (lf 11074117765) (lf 1117019161894895644) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 8486457146985404858440) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513254010252492816) (lf 7010393326728413020168) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3277119) (lf 738672807629848598) (lf 3277119) (lf 3277119))) (node (node (lf 1140957193) (lf 136351521882164) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 8486529214475047567450) (lf 12148170915) (lf 12148170915)) (node (lf 14698602703) (lf 7453232278088559411208) (lf 14698602703) (lf 14698602703)) (node (lf 3219847) (lf 104460584468512) (lf 3219847) (lf 3219847))) (node (node (lf 3825377289) (lf 125357211287606) (lf 3825377289) (lf 3825377289)) (node (lf 105015844126878) (lf 1103483073708097556) (lf 105015844126878) (lf 105015844126878)) (node (lf 7449960551) (lf 675616916899020812) (lf 7449960551) (lf 7449960551)) (node (lf 981886982677020730) (lf 1071953475720249392) (lf 981886982677020730) (lf 981886982677020730))) (node (node (lf 8338730055520019054755) (lf 954865382698156090) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 1103478676869480486) (lf 57729259987013) (lf 57729259987013)) (node (lf 3227907) (lf 747678904554356756) (lf 3227907) (lf 3227907)) (lf 126450951569419))) (node (node (node (lf 79174032212100) (lf 131952938500140) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577741) (lf 1117019164847685704) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 666607517010395144) (lf 14698569875) (lf 14698569875)) (node (lf 3539277) (lf 855766399552307222) (lf 3539277) (lf 3539277))) (node (node (lf 1812111379) (lf 900818888634728500) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 1130480481410842632) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1603338648727339044) (lf 7231952413996934955016) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 954848888546885643) (lf 7453277329477995986980) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 120407060603027) (lf 981896874993221686) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 1130504671606538262) (lf 14161600707) (lf 14161600707)) (node (lf 16175169712) (lf 891789696731185164) (lf 16175169712) (lf 16175169712)) (node (lf 16644571147) (lf 7305793463174249873470) (lf 16644571147) (lf 16644571147))) (node (node (lf 1026919682161262724) (lf 918844288031883336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 50032947060803) (lf 1130512369530224682) (lf 50032947060803) (lf 50032947060803)) (node (lf 3260687) (lf 6494001592850987663380) (lf 3260687) (lf 3260687)) (lf 810733698457960476)))) (node (node (node (node (lf 1335429) (lf 1116994972638724124) (lf 1335429) (lf 1335429)) (node (lf 7046897703) (lf 1026938375670366294) (lf 7046897703) (lf 7046897703)) (node (lf 44535388872717) (lf 138001057972280) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195179) (lf 882786896194338836) (lf 3195179) (lf 3195179))) (node (node (lf 86321394720901) (lf 8486421102795223040044) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819243183) (lf 8486466160781729382484) (lf 12819243183) (lf 12819243183)) (node (lf 1761431) (lf 7010456377123196321800) (lf 1761431) (lf 1761431)) (node (lf 3318163) (lf 7010501423015074758682) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283283) (lf 1080981570393391156) (lf 117110136283283) (lf 117110136283283)) (node (lf 136352328261812) (lf 134699302060040) (lf 136352328261812) (lf 136352328261812)) (node (lf 127008828350631) (lf 909801896888844296) (lf 127008828350631) (lf 127008828350631)) (node (lf 954862082686615563) (lf 7231952430489609371686) (lf 954862082686615563) (lf 954862082686615563))) (node (node (lf 10537304204) (lf 131956696973366) (lf 10537304204) (lf 10537304204)) (node (lf 125908377247941) (lf 134701180551200) (lf 125908377247941) (lf 125908377247941)) (node (lf 1728691) (lf 7231952416195958210572) (lf 1728691) (lf 1728691)) (lf 112157300195339))) (node (node (node (lf 2483101701) (lf 8043735265026314502172) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 16644964544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 1130534361910591562) (lf 7449731147) (lf 7449731147)) (node (lf 3359031) (lf 882787994900365334) (lf 3359031) (lf 3359031))) (node (node (lf 1695889) (lf 1117019162968637484) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 981902373625217110) (lf 132503030833297) (lf 132503030833297)) (node (lf 190221619183642) (lf 6789140484234552836104) (lf 190221619183642) (lf 190221619183642)) (node (lf 3285391) (lf 909818389160312864) (lf 3285391) (lf 3285391))) (node (node (lf 86871553228934) (lf 105565598990390) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126002723126591642) (lf 137998105182220) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1630363545429098570) (lf 666609716033650700) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 119856096297014) (lf 7453277332776530870314) (lf 119856096297014) (lf 119856096297014))) (node (node (lf 2617548835) (lf 7527172404258653405242) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 1103478676735262756) (lf 127007486189767) (lf 127007486189767)) (node (lf 136356019618006) (lf 7305586274501646270484) (lf 136356019618006) (lf 136356019618006)) (lf 136353804279894))) (node (node (node (lf 13221798021) (lf 810742494550982700) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 8486466154184659615816) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 630578721601978376) (lf 6107603027) (lf 6107603027)) (node (lf 3227973) (lf 7305658333195195957270) (lf 3227973) (lf 3227973))) (node (node (lf 2214731785) (lf 900825490670551092) (lf 2214731785) (lf 2214731785)) (node (lf 837768498751226002) (lf 1117019166055645274) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6913040483) (lf 7010528434717234380808) (lf 6913040483) (lf 6913040483)) (node (lf 3408255) (lf 107759119400992) (lf 3408255) (lf 3408255))) (node (node (lf 32437673631771) (lf 16644571190) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953567408) (lf 1130512368053829652) (lf 12953567408) (lf 12953567408)) (node (lf 132507192058063) (lf 6789095450437302304780) (lf 132507192058063) (lf 132507192058063)) (node (lf 136351924568075) (lf 855785091249979448) (lf 136351924568075) (lf 136351924568075))) (node (node (lf 6778429477) (lf 1117010367815008314) (lf 6778429477) (lf 6778429477)) (node (lf 57729259986953) (lf 1130507971215212582) (lf 57729259986953) (lf 57729259986953)) (node (lf 3449251) (lf 882786895388737556) (lf 3449251) (lf 3449251)) (lf 136354878021734))) (node (node (node (lf 109960827576454) (lf 1116994973712465964) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062946280693907596) (lf 7896161338824648720460) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531270608053633044) (lf 6051207670890045292552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3342673) (lf 882787997316579350) (lf 3342673) (lf 3342673))) (node (node (lf 12013707411) (lf 7896125296833490157620) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 1130488177992351752) (lf 34638441930775) (lf 34638441930775)) (node (lf 125909316706469) (lf 8781478916191355863048) (lf 125909316706469) (lf 125909316706469)) (node (lf 85769020735495) (lf 7453313358275015016484) (lf 85769020735495) (lf 85769020735495))) (node (node (lf 6862900449933387776138) (lf 136353132675126) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8338874188302428700867) (lf 137998776270870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 679987) (lf 7453223273088327909388) (lf 679987) (lf 679987)) (node (lf 954873081225707592) (lf 891817186803892286) (lf 954873081225707592) (lf 954873081225707592))) (node (node (lf 3691307043) (lf 1026930679088971848) (lf 3691307043) (lf 3691307043)) (node (lf 99739700883462732043010058) (lf 1130534359763107882) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3408153) (lf 747678908983590932) (lf 3408153) (lf 3408153)) (lf 8412526031313100505116)))) (node (node (node (node (lf 1335431) (lf 105563586117660) (lf 1335431) (lf 1335431)) (node (lf 3825508361) (lf 136353804714070) (lf 3825508361) (lf 3825508361)) (node (lf 130305886871693) (lf 138001460625470) (lf 130305886871693) (lf 130305886871693)) (node (lf 3440941) (lf 909808493958610964) (lf 3440941) (lf 3440941))) (node (node (lf 95118293049477) (lf 8043735273822407524396) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 8412697198885266473044) (lf 16040452267) (lf 16040452267)) (node (lf 1761493) (lf 738665108095631368) (lf 1761493) (lf 1761493)) (node (lf 3424613) (lf 6494019610548032061466) (lf 3424613) (lf 3424613))) (node (node (lf 117110136283269) (lf 1080983769416679476) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 1130484879725854732) (lf 1531963) (lf 1531963)) (node (lf 135805189808295) (lf 5534689831825006821388) (lf 135805189808295) (lf 135805189808295)) (node (lf 981883684142137396) (lf 828753597881057318) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 4228128799) (lf 16106995766) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167502018) (lf 138000520839200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007253) (lf 7231979437793722482700) (lf 2007253) (lf 2007253)) (lf 963886877818667092))) (node (node (node (lf 4630618117) (lf 8043744272225569259548) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649251) (lf 8412634141893413404744) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 138004682096744) (lf 16040714443) (lf 16040714443)) (node (lf 3522871) (lf 82470351667222) (lf 3522871) (lf 3522871))) (node (node (lf 1302663) (lf 900818886352879668) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 1080989269256601686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569883) (lf 7453223270889304653832) (lf 14698569883) (lf 14698569883)) (node (lf 3359091) (lf 855780690384781344) (lf 3359091) (lf 3359091))) (node (node (lf 2214780949) (lf 1035930175722176566) (lf 2214780949) (lf 2214780949)) (node (lf 11732412989545260630046) (lf 1130488178797658132) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16175177957) (lf 6124994649384040972300) (lf 16175177957) (lf 16175177957)) (node (lf 16107233334) (lf 7231979454286396899370) (lf 16107233334) (lf 16107233334))) (node (node (lf 11476967587) (lf 8412616119798322495546) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1103489671851704356) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056379) (lf 6125012668180596998164) (lf 2056379) (lf 2056379)) (lf 136354072313867))) (node (node (node (lf 581639) (lf 810742498040643628) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 8412697192288196706376) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 666607513789169672) (lf 14430150867) (lf 14430150867)) (node (lf 3227975) (lf 8781415873493153955862) (lf 3227975) (lf 3227975))) (node (node (lf 5436088337) (lf 105565196730420) (lf 5436088337) (lf 5436088337)) (node (lf 11363446580124630417428) (lf 1035953265735155812) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15369789635) (lf 765686710423339016) (lf 15369789635) (lf 15369789635)) (node (lf 774704900767711243) (lf 6789149506826970382372) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 50031738740763) (lf 981894675969933366) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 1130488178931875862) (lf 4765294659) (lf 4765294659)) (node (lf 131957436039342) (lf 7453178237092054122508) (lf 131957436039342) (lf 131957436039342)) (node (lf 116561118134283) (lf 882806689014251576) (lf 116561118134283) (lf 116561118134283))) (node (node (lf 125906229436579) (lf 1117012566838296634) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874249) (lf 137999850012710) (lf 57729796874249) (lf 57729796874249)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149)) (lf 16644964363))) (node (node (node (lf 221195) (lf 981890283426496556) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 8043744298613848326220) (lf 3288719403) (lf 3288719403)) (node (lf 14295916693) (lf 6789077433839769534472) (lf 14295916693) (lf 14295916693)) (node (lf 3473749) (lf 909809593470238742) (lf 3473749) (lf 3473749))) (node (node (lf 14161207443) (lf 1117004869854134324) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161703) (lf 1103473177297993736) (lf 65425170161703) (lf 65425170161703)) (node (lf 1099004218327990436) (lf 855758701360300040) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 810742494416699403) (lf 7231979450987862016036) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 8043618172539877081226) (lf 131955623100470) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 1130493676758532122) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007267) (lf 7010510422517748121612) (lf 2007267) (lf 2007267)) (node (lf 1026930672914726923) (lf 891820483728162884) (lf 1026930672914726923) (lf 1026930672914726923))) (node (node (lf 1035923583015338118) (lf 136352865189960) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 1130512369932877872) (lf 120410416455883) (lf 120410416455883)) (node (lf 3277083) (lf 7010591491709087449108) (lf 3277083) (lf 3277083)) (lf 900805692213346332))))) (node (node (node (node (node (lf 286739) (lf 131951864758300) (lf 286739) (lf 286739)) (node (lf 3825524773) (lf 963886881375436884) (lf 3825524773) (lf 3825524773)) (node (lf 981897982156300426) (lf 1130534360165761072) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3211553) (lf 8781478922788425629716) (lf 3211553) (lf 3211553))) (node (node (lf 1400971) (lf 7822320301741961707564) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1080989268585513036) (lf 4228243499) (lf 4228243499)) (node (lf 1540295949585891350) (lf 675614716265152520) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3424599) (lf 792718200034033690) (lf 3424599) (lf 3424599))) (node (node (lf 3557007381) (lf 954862084163272756) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 1103483072902791176) (lf 3825655861) (lf 3825655861)) (node (lf 61029942616103) (lf 882780299124572168) (lf 61029942616103) (lf 61029942616103)) (node (lf 131952938418187) (lf 891802893152731172) (lf 131952938418187) (lf 131952938418187))) (node (node (lf 18143888187405) (lf 1026940568519524406) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 1130507970409906202) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023635) (lf 765688907835981836) (lf 2023635) (lf 2023635)) (node (lf 131954817695755) (lf 108858631127110) (lf 131954817695755) (lf 131954817695755)))) (node (node (node (lf 1335443) (lf 8412616103305648078876) (lf 1335443) (lf 1335443)) (node (lf 7046832137) (lf 136354073149530) (lf 7046832137) (lf 7046832137)) (node (lf 1062962225558880396) (lf 138001863278660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3326257) (lf 7010456384819777716246) (lf 3326257) (lf 3326257))) (node (node (lf 7527046280383705464964) (lf 8412679162496524402732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1117018066141347924) (lf 1450033) (lf 1450033)) (node (lf 1745097) (lf 882780298318970888) (lf 1745097) (lf 1745097)) (node (lf 3457383) (lf 747687700647411744) (lf 3457383) (lf 3457383))) (node (node (lf 7822230220957683957892) (lf 1117018063993864244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276715) (lf 1130494775330652172) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108016365720617126) (lf 6272559594774731063308) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 136351521865739) (lf 855775195645329446) (lf 136351521865739) (lf 136351521865739))) (node (node (lf 12819095707) (lf 963875885856505914) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 138001997414432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974903) (lf 675621310113693716) (lf 974903) (lf 974903)) (lf 136353669611531))) (node (node (node (lf 11074084997) (lf 1117018062383251484) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 7896161336625625464904) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396576851988690042896) (lf 6124949611188743929864) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3506491) (lf 6789140491931134230550) (lf 3506491) (lf 3506491))) (node (node (lf 1695919) (lf 1035926877187260468) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 131955757498454) (lf 3959857203) (lf 3959857203)) (node (lf 1794207) (lf 6789149491433807593480) (lf 1794207) (lf 1794207)) (node (lf 3252619) (lf 101162049536032) (lf 3252619) (lf 3252619))) (node (node (lf 3825393673) (lf 116561118134326) (lf 3825393673) (lf 3825393673)) (node (lf 105565935583390) (lf 1130494775867523092) (lf 105565935583390) (lf 105565935583390)) (node (lf 15906480301) (lf 7231799293808627335180) (lf 15906480301) (lf 15906480301)) (node (lf 954865384912748602) (lf 828759095439196208) (lf 954865384912748602) (lf 954865384912748602))) (node (node (lf 15235080355) (lf 8486421110491804434490) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 134701181108260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 210014640652350) (lf 7305604288900155785236) (lf 210014640652350) (lf 210014640652350)) (lf 131956696973323))) (node (node (node (lf 1122313) (lf 954857684640120876) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 1080989268317077576) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 7010429355525432049672) (lf 14430134467) (lf 14430134467)) (node (lf 3375437) (lf 828744800177422358) (lf 3375437) (lf 3375437))) (node (node (lf 96766755176584) (lf 8043681235024925491252) (lf 96766755176584) (lf 96766755176584)) (node (lf 99517816152213) (lf 136354877751398) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876069) (lf 792708308187611144) (lf 1876069) (lf 1876069)) (node (lf 105563585478663) (lf 7453250307880231714852) (lf 105563585478663) (lf 105563585478663))) (node (node (lf 87421711769747) (lf 136352864206902) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161584323) (lf 1130496975025029142) (lf 14161584323) (lf 14161584323)) (node (lf 132507124990128) (lf 828739301008474124) (lf 132507124990128) (lf 132507124990128)) (node (lf 12886007914) (lf 101162049732664) (lf 12886007914) (lf 12886007914))) (node (node (lf 810742502000967812) (lf 131953878450234) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490495625) (lf 1130504672948715562) (lf 13490495625) (lf 13490495625)) (node (lf 3162383) (lf 7231862348601457147924) (lf 3162383) (lf 3162383)) (lf 8412490002516081475612)))) (node (node (node (node (lf 1106053) (lf 7527109337371195686940) (lf 1106053) (lf 1106053)) (node (lf 3288653833) (lf 131955623985236) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921925) (lf 1103490772705525816) (lf 44535388921925) (lf 44535388921925)) (node (lf 3260711) (lf 855765300040679444) (lf 3260711) (lf 3260711))) (node (node (lf 80999653353768227677749252) (lf 1080973873275011116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 136353132920908) (lf 7449600047) (lf 7449600047)) (node (lf 14430134423) (lf 6051225685288554807304) (lf 14430134423) (lf 14430134423)) (node (lf 3440987) (lf 891797393312579610) (lf 3440987) (lf 3440987))) (node (node (lf 46732801187861) (lf 8412679166894570913844) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 1130512367248523272) (lf 136902151184565) (lf 136902151184565)) (node (lf 108203214782563847118798886) (lf 891787498379329544) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 837768496066019380) (lf 6789194543922755797030) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 10537353364) (lf 136354072313910) (lf 10537353364) (lf 10537353364)) (node (lf 125907840344261) (lf 137999044706330) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056371) (lf 792710507210866700) (lf 2056371) (lf 2056371)) (lf 963882476215304203))) (node (node (node (lf 1089541) (lf 1117002669220233244) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 136354878455910) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 1130534361642156102) (lf 5436465223) (lf 5436465223)) (node (lf 3473717) (lf 792716001010778134) (lf 3473717) (lf 3473717))) (node (node (lf 1187979) (lf 1080989266438029356) (lf 1187979) (lf 1187979)) (node (lf 132504104607919) (lf 136353669791828) (lf 132504104607919) (lf 132504104607919)) (node (lf 136353804878024) (lf 6125057697579801018376) (lf 136353804878024) (lf 136353804878024)) (node (lf 3457387) (lf 792724797103849504) (lf 3457387) (lf 3457387))) (node (node (lf 3691241495) (lf 131953475797044) (lf 3691241495) (lf 3691241495)) (node (lf 1126004372998078634) (lf 1130512367516958732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274569) (lf 7231790286609372577804) (lf 7047274569) (lf 7047274569)) (node (lf 116553870131211) (lf 8781559997477323096102) (lf 116553870131211) (lf 116553870131211))) (node (node (lf 1564831) (lf 105565599383610) (lf 1564831) (lf 1564831)) (node (lf 98531217785703672605851654) (lf 138004682096672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130791) (lf 6493929535256949604372) (lf 16712130791) (lf 16712130791)) (lf 1026938369496236043))) (node (node (node (lf 13221601413) (lf 131951865184284) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1080980472223924296) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010118275088) (lf 7231754255613330292744) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3350935) (lf 738672809240461334) (lf 3350935) (lf 3350935))) (node (node (lf 2214731789) (lf 7379535397975390371892) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 1117018066544001114) (lf 12148170899) (lf 12148170899)) (node (lf 14698602655) (lf 747672311913824264) (lf 14698602655) (lf 14698602655)) (node (lf 3416479) (lf 891820483057057824) (lf 3416479) (lf 3416479))) (node (node (lf 3825475593) (lf 126456722931766) (lf 3825475593) (lf 3825475593)) (node (lf 106115691389105) (lf 1130504671472320532) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449960527) (lf 6051225687487578062860) (lf 7449960527) (lf 7449960527)) (node (lf 1035930178205564986) (lf 7231979461982978293816) (lf 1035930178205564986) (lf 1035930178205564986))) (node (node (lf 1351717) (lf 1117009268303364154) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1130500274633703462) (lf 40136939708425) (lf 40136939708425)) (node (lf 3252619) (lf 792714901499150356) (lf 3252619) (lf 3252619)) (lf 126453166194790))) (node (node (node (lf 900799099506311300) (lf 136350985011244) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 131954817974344) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 666607518621007880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178833) (lf 7305793441184017317910) (lf 3178833) (lf 3178833))) (node (node (lf 1812127763) (lf 1080973873811882036) (lf 1812127763) (lf 1812127763)) (node (lf 1098977826827436180) (lf 1103463281693196296) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1603336999258325028) (lf 7305739390291907379208) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 954848892238331932) (lf 792723701350400036) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 120409073885339) (lf 1026932871938015286) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 1130507970141470742) (lf 15235342531) (lf 15235342531)) (node (lf 974931) (lf 76971182915596) (lf 974931) (lf 974931)) (node (lf 16644571275) (lf 882809985938522174) (lf 16644571275) (lf 16644571275))) (node (node (lf 8412526040113556504708) (lf 954873085050912840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 1130514568553513002) (lf 58829979623499) (lf 58829979623499)) (node (lf 3293455) (lf 6789149498030877360148) (lf 3293455) (lf 3293455)) (lf 864790094971043868)))) (node (node (node (node (lf 1597573) (lf 900825489059938332) (lf 1597573) (lf 1597573)) (node (lf 7046750217) (lf 1035945574925123670) (lf 7046750217) (lf 7046750217)) (node (lf 1495237412451287052) (lf 134702523285560) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3260715) (lf 882786897804951572) (lf 3260715) (lf 3260715))) (node (node (lf 95118293082253) (lf 1080976072298299436) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 963886875604074580) (lf 16040468655) (lf 16040468655)) (node (lf 16577650887) (lf 7231817306008113594376) (lf 16577650887) (lf 16577650887)) (node (lf 3514795) (lf 6272640667264605274138) (lf 3514795) (lf 3514795))) (node (node (lf 99516339626117) (lf 1117010367412355124) (lf 99516339626117) (lf 99516339626117)) (node (lf 16644513972) (lf 137997836943368) (lf 16644513972) (lf 16644513972)) (node (lf 135805726941383) (lf 909801898499457032) (lf 135805726941383) (lf 135805726941383)) (node (lf 954862086377865268) (lf 7305739406784581795878) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 1302559) (lf 136354743484470) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 137999715434528) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224480056518695862450) (lf 7453313345080875483148) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 131955086163979))) (node (node (node (lf 4630585349) (lf 8412670146501176623132) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 7822338331533634011208) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 16845176912) (lf 7449731143) (lf 7449731143)) (node (lf 3408183) (lf 891795194289324054) (lf 3408183) (lf 3408183))) (node (node (lf 1302667) (lf 131952938926124) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 1080983771698380886) (lf 132504104607889) (lf 132504104607889)) (node (lf 190221619118106) (lf 7010501413119470108680) (lf 190221619118106) (lf 190221619118106)) (node (lf 3309935) (lf 91266444738592) (lf 3309935) (lf 3309935))) (node (node (lf 963857191810515078) (lf 900822184887795766) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9224227823600260169882) (lf 1130534357749841932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1630363545429098538) (lf 666609717644263436) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 126453166161974) (lf 792726999885283370) (lf 126453166161974) (lf 126453166161974))) (node (node (lf 2885984291) (lf 7822320309438543102010) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 1103483074781839396) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712130745) (lf 675621313334919188) (lf 16712130745) (lf 16712130745)) (lf 1035947767908483083))) (node (node (node (lf 73735) (lf 864790096044785708) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 963880278534307912) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5704933443) (lf 8781280757807751200776) (lf 5704933443) (lf 5704933443)) (node (lf 3342661) (lf 747680008495218710) (lf 3342661) (lf 3342661))) (node (node (lf 3288473609) (lf 963875885453852724) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 131956025933914) (lf 1482805) (lf 1482805)) (node (lf 7181475939) (lf 7231889363602151653384) (lf 7181475939) (lf 7181475939)) (node (lf 3441023) (lf 108857020432416) (lf 3441023) (lf 3441023))) (node (node (lf 32437539397651) (lf 918844280247222326) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115624272048) (lf 1130514567077117972) (lf 106115624272048) (lf 106115624272048)) (node (lf 132507192058031) (lf 7010456379322219577356) (lf 132507192058031) (lf 132507192058031)) (node (lf 136351925231674) (lf 7305793459875714990136) (lf 136351925231674) (lf 136351925231674))) (node (node (lf 55528894341157) (lf 8486484160886587736122) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 1130511269750145062) (lf 57729796874309) (lf 57729796874309)) (node (lf 3514795) (lf 891794094777696276) (lf 3514795) (lf 3514795)) (lf 16106995723))) (node (node (node (lf 109960827576452) (lf 900825490133680172) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062944631225090188) (lf 8043735291414593568844) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531270608053633044) (lf 6124994647185017716744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3375445) (lf 891795194960723990) (lf 3375445) (lf 3375445))) (node (node (lf 14161191059) (lf 8043699249423435006004) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 137997836353544) (lf 31339772698647) (lf 31339772698647)) (node (lf 130307497435301) (lf 7231979435594699227144) (lf 130307497435301) (lf 130307497435301)) (node (lf 136349911056391) (lf 828752496758816804) (lf 136349911056391) (lf 136349911056391))) (node (node (lf 8043492070650799079562) (lf 963886874261880886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 137998776467478) (lf 1613893) (lf 1613893)) (node (lf 1666396739890462770) (lf 738667311682322444) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 954873077803057163) (lf 104460584615998) (lf 954873077803057163) (lf 954873077803057163))) (node (node (lf 6912663591) (lf 1035937878343729224) (lf 6912663591) (lf 6912663591)) (node (lf 99740291179273090748661770) (lf 1103483075587145776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3490073) (lf 6494019607249497178132) (lf 3490073) (lf 3490073)) (lf 1080962877084827676)))) (node (node (node (node (lf 1597575) (lf 136352328024092) (lf 1597575) (lf 1597575)) (node (lf 7046897701) (lf 1026940574693621850) (lf 7046897701) (lf 7046897701)) (node (lf 130305886822541) (lf 138001460822078) (lf 130305886822541) (lf 130305886822541)) (node (lf 3457325) (lf 8781559987581718446100) (lf 3457325) (lf 3457325))) (node (node (lf 112711552835717) (lf 8412670155297269645356) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 8486484175180238897236) (lf 12819226791) (lf 12819226791)) (node (lf 16711868629) (lf 747672307484590088) (lf 16711868629) (lf 16711868629)) (node (lf 3457381) (lf 7231889373497756303386) (lf 3457381) (lf 3457381))) (node (node (lf 810733704834072708) (lf 1117012566435643444) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638576050203) (lf 1130485979237498892) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720846534) (lf 5682263784414951669772) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1026919677798285323) (lf 8781478932684030279718) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 2080595991) (lf 16643866678) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 134702522892320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007221) (lf 855760901994168332) (lf 2007221) (lf 2007221)) (lf 1035944469373550603))) (node (node (node (lf 4630683653) (lf 1080981568782778396) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 8486421118188385828936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695943) (lf 5460866824533992112136) (lf 1695943) (lf 1695943)) (node (lf 3359035) (lf 1071939182068498454) (lf 3359035) (lf 3359035))) (node (node (lf 1433735) (lf 954862082686631988) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 1117018066275565654) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698504347) (lf 738665112659066888) (lf 14698504347) (lf 14698504347)) (node (lf 3391859) (lf 96764002959392) (lf 3391859) (lf 3391859))) (node (node (lf 1543675913) (lf 102261695397942) (lf 1543675913) (lf 1543675913)) (node (lf 106115691405487) (lf 134700106776596) (lf 106115691405487) (lf 106115691405487)) (node (lf 16175177933) (lf 6272568601973985820684) (lf 16175177933) (lf 16175177933)) (node (lf 16644104246) (lf 855777394668585002) (lf 16644104246) (lf 16644104246))) (node (node (lf 12013838499) (lf 8486403096093294919738) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 1130511269615927332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056429) (lf 6272586620770541846548) (lf 2056429) (lf 2056429)) (lf 136354072715354))) (node (node (node (lf 1122439) (lf 1080962878158569516) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 981894677043822664) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 6051198663690790535176) (lf 14698586323) (lf 14698586323)) (node (lf 3293511) (lf 7010555464011580047382) (lf 3293511) (lf 3293511))) (node (node (lf 5436219409) (lf 136352328220724) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 1080990369707769956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15369789603) (lf 8781415865796572561416) (lf 15369789603) (lf 15369789603)) (node (lf 810733698323546123) (lf 7010510435711887654948) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 85231410240267290920763402) (lf 1026930672914726966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 137998775877654) (lf 5033730115) (lf 5033730115)) (node (lf 1080995317645164718) (lf 693631313797922828) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 117660629778443) (lf 891813886658396216) (lf 117660629778443) (lf 117660629778443))) (node (node (lf 99517413499013) (lf 1117018064396517434) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532530700077006856) (lf 134701315325990) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3244301) (lf 6272631656766815633428) (lf 3244301) (lf 3244301)) (lf 16644964491))) (node (node (node (lf 352267) (lf 1026926279700283436) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8412679180088710447180) (lf 3288719399) (lf 3288719399)) (node (lf 14295802005) (lf 7010438362724686807048) (lf 14295802005) (lf 14295802005)) (node (lf 3490133) (lf 82470352060438) (lf 3490133) (lf 3490133))) (node (node (lf 12013756563) (lf 7896161325630509187124) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1130494775062216712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003074083391570215076) (lf 855758702970912776) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 918828887084204043) (lf 7305766427282834440228) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 1286173) (lf 136353669611574) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 1130494776270176282) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007251) (lf 7453232280287582666764) (lf 2007251) (lf 2007251)) (node (lf 1026930675532202056) (lf 891820485338775620) (lf 1026930675532202056) (lf 1026930675532202056))) (node (node (lf 126455045701766) (lf 963882483328925772) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410282221763) (lf 1130514568956166192) (lf 120410282221763) (lf 120410282221763)) (node (lf 3440925) (lf 7231952420594004721684) (lf 3440925) (lf 3440925)) (lf 918820090991263772))))))
set_option maxRecDepth 524288 in
private def p32031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc8135011816202dc8084b21a15242cc58e8181164142ce0c38183167942a65a08b7b030a2c8a851c56d0ab9428609e8af0a00301848005091a1522e6a459c1af1165422e17481e6916722cc815c2a3205522ce2a890b10c1e065c7fa80f3002602142dd85bd02f2017c459460f80be065c8208013026a183a844c2c7212d22ce81481948c1f422c5ae819916bd17260cb8b9b0332066c5c088b716cd1546153802e83e3016c2f6860f015a15440fc402fa04a173c02d82832142036c85990b91166020405685e70b92176c848802f0086011c024903b03e242241028b25177e104c0495089a14642245945091a166410602f9040916742cc02f90250b9e016c14185bb11663edc85b83e500ea01cc07080471666424403d905a9167017c2e79049204a16fc2dd858b0b0614a42b488b3217602242058407002e0d948148428a177084461948b380be16fc2dd80b5017601b400b8043008e012481d84290812424445950b9886210d421b8c2b216f16ec85acfb7186142ce2e790b1841e084458b50af82862dca856c14316e142ae2dd8bef1f6e2fb2854c14316cd42862e790252142083c57b50a78372142c0fc5091a1222f0a852c205041e2bea851c251049a2eca850c05f00b60a0c850806d01c240ec5918bab03e201ec82d824d17354286023909d840a2e5a830c1ab20c1426e0a48af4a0c3018424a813a8deb16ec5888fb7161d173e8128283209216f484d90610b9e01840d5834d0172031c14d8bcb026a22dc5bf8b99033217cc2dd802901e2102c5a3818f17b6060429986f50c0b02b42f385c90c0a06c22e7d04920c2426c5b285cf03362e62830c5bd00f201f403f8b7f1796069c830509b8196035c57f805f2139173e8248b6500b240942f98283015a17ac2e7865d173201642f98143027a2bfc5a3805f008a01cc1f283e71f422f645eb80b1016a2f841ae909b0a0a0eca84fc53317b517ce2dd8435086e2f6c7db8bd88267016405685f30265427606b80d115fe407c593509b8b76426624184d0a12f0b647f58322a12b1b4c31f50938a0e142c61650918492092c0f88beea11f03141a6508d8b763edc615508b8336067c5bd508984962c92843cbdb0a1630a2842c6cd0bb9420e2dd8b7f171a142c7db8b8aa103126c615507f89362cba83ec4ed204715dc8118698a0f7013405150798d9a185224dc43f093541de0cc818320eb02b404890738bce1b2c2ed507180c201bc837c043008a064a330c435086e30a22e9c661015a174c2f8506d8bd602b2835c0ad075e17ac834c6c70cb9419e02d805d17b141965fe90638a160d841d9449b8b76126a830cff50536417e01382468937126c268505d8b7610d421b901597fe3edc5fe48b7810a4052459c8b30a9a22da82dc0df08621742312c62508622c4a82cc06d008a011c5a25057808a01b2828ca310a9a28b22f9c5f30d8e17aa312c28320a2174605685ef0552174431250558a662dca829c07d00fe2e02828c0df01ae2c4a827c29f209b018c0fd45fd8d6a17f2825c29f2055412614f90438b7a410a823c5bd069e0d12822c295208706bc1a65041a01601b281fc6cd0bf540ee2df85bd04ea09e4043829b207540f613c903b837a091a81cc6cb0cb140de36685e8a06b16f42dd9033810a05e2809d0130306020c59b50318b7a0d14817c34d052a0d62816c0b1057140ae2de834ca05303840365027834e3fd2812c5bd035e40341a680b3053e0a545f18c07041e081458c8bc9008e01b2811c6d30d7907c62de808703e140860448faca03f010c03646ab8d9e1aaa80ec0f10269406e2de9019852a0d3280ac5bd0b7640520f8c29b048507a60f4801503e1405e1f38ffea02b03e40be501382fe06040c18b5b166e404602580a2a01f30bc7db8c34a01b16f405e80bf0699402e2de9009816202cc1a6500780c6401614f9003837607ea800c1ab02693ffe02f80729ffb16fc2c5857b008e012427f4ffb802e3fe601581e69fef039415e4ff58b7a16ec1a3c08502f90d161a380c3068918f62de82a30ac203141a445d98bb218f27f5cfeb0c7d3fce0e281c70b2d18ae367862a9fe316a41d584849fdf3ec40164fed809a07aa31ac6d30c693fae36986289fd311542394fe782620c02360c6c10aed3f962ff867b8d9219ea2fbc5990b71175e2eb85f69fc716642d785b9069e15aa323c4b506461a4c34b86469fc319dc346c6d30d193f7e34784b48bab1a1c25985d50d1d3f7625a85770d1e1b243604fdb890a3f6633b86838da61a0a7ebc10705b53f562de833106660b441204fd385b617fc316c6c90c593f461aa8fcf856e0abc0644fcd88b612d27e5c1cb053a09027e4c09903213f1e09884869f8b162c2be85c29f870a641204fc188a611c27dfc01300520e7a7dec1bf037a0cd27ddc331066a021c0de829b04813ee602f80e500d93ede044843906d6102a7dac11f004e07b219ac5bd06693ece16582ea9f6306fc0e085969f5f019421c83be9f5b10ec2054fab8aca15b47d4c2971f4f110c0644fa581ee11ba7d1c42d08953e8602f806c9f3f017c7cec0e500e13e6e365866e8abf0a5c2af4f9983ca07740164f978b1a15fc2e1469b8d9e1a6a7cac5470b853e4e1f784b88da31b4c3684f91820205da7c7c5910b0e149428f82a103f53e3623084630059080e0e182990405) (ReplayFast.packedGroup 6 0x2f2286bc561180d4356143827d17f5433e28d8560a183050c5cc50bd851e2fd285cc1431751426e0a18baea12f2ea47db8ba6972f2e6c5a08b96975b03545d6507b82862e8a839c5bd20b30a548595037801a02b481b85caa0af0a5c2ae5041852e1582806d00d17252d060de8b408ed301843b4500d863e2fd2802c40b17fd19563638654a00706f413a4ffd810616f412f82429f3b41cc0564f9b8bd202b25fcc0ad089a3e6c2f34b85852e15925b6cbe5063e2fea5a7c08702f12d062de808704ba091259ec0f1200128a618f815e93a7018c36d49cd80fe08d23b3c7670159264e2aa89298b7e1592402cff501e6065239cc291048d05e62de81788c831b3c32046199fea03cc45b90bd167605245af45e380be433a17ac6190d2a178a179c08301c609a483d417983860a64123402f805e0bcc19d802f21960ce4494835502f20bd40c788051642038c59e82f31326426a0bcc02f21960ce4494835505ea0bcc2dd85bd010a0cec39c81a902f2065407189cd132642f457849cd805e0bcc17a8929027a1ce60d488b716760214865833906aa1ce42dd85bd02f23fd40ca801301c601b487341fb852607ea309c6bb0c2524a601782f3067624a24c9c7390af6163c2c6806d008e01247fe82ef0902264c464897b03aa04345a249298e760bd401782f30e72432c19c85bb0b7a0d545bd8b41116e2d7c09f8af701ca01b446ec013008606540bd42f58c1e0bd23b3c6b50bd91ce619d873885eb00bc865833905ea2d743b38af500be011403688d181ca0d523b3c14316f51d4605880bd20ad0bd603088d085e716f43a882f505e62d743b388d181e21da60d681348ecf0bd41798b5d167a06b42de87510ece273424e813a8ecf16f40c7810910250bce30785bd05e612a44f442f3916e0bd459d85bd127e00bc4e6876905e61d9c08688d08ecf0bd45b685bd005e1d9c86547698b7a273445b82f516761d4401790cb067215ec2c78b65021a234417786db06a90bd601785bd21960ce417a83530ecf0c3c4f446db8526400a17ac5bd127e04c44e9802f05f60bd43a890cb06721b6c5c2831716f60d540a18af5094a039403a46db8c1e1b6c2de893f0262274c3a88b47169e0c5c1aa8b410526050c0fd8af1002a12947ce46db8b7a234449f813113a604344e6849f0c7f0c5c1a9402f805e437a307c0f30b7306a47fa402f805e16f42dc88d1127e0c2c1a2860f0c7e069c1a6829f052a1b6c3b4892917f208145dc46db8b7a00bc49f85b9061623441a287510c1e43a431fc5bd167a063c08388128c1f42a45c290470c1d16e62de802f127e15ec2c785b905d60bb431f8b870ed226ba31fc5bd0ea21d4c87145b98b7a00bc3a8875321ca43ac2bd858f05de16f4017893f0ea20d148749040805f16f42dc873912a218fc80586db069e1d9c45b90a9034e409c1a68013054601b486b90bd15ee066c09e802f18c51d9e4a8834f0c1f410c14f82a30c1e173a36dc63f0b721ce42bd858f0db6232417582ed21c20144854900521722dfc5c182131f722bd236dc63f061a2db486a8ba08c7f16e486090d90b7218fc464900d0ecd18fe18285b90af6162c2df82c7064618fc369862905b2073c0ea84fb132516e62de82c90b72073c36d834514520c1482c909711b9416651490d9201b0ba486e4a298616302a36dc5b90db61da41a9492986162f4a3b4d00d06b240c414a81a703562e145ae82f720062dfa36dc5bd0db640341a78769069a0a7c15185cf0c1e42a4874460f9706083c57a860f005d1da636d900d201616e40e781a703562dec5ae813d0286416457a46db8db616e486c8b8712522fec5d18a29010a16ec2de817d0ed205e2514c1cf017a02c486d814320b22c2a3b4c027002603cc3b481e692530a9c1aa46db8b720ba436d90ea8ed309a40ca46db8b720ba480690e90db5173e2e78bce8db70ba482045b98af6163c2dc82eb05de1b6c3b390a9069e2df45c1821b17211d9e2c7857b05de16ec2de8b8717760214079817b1fea045c05e80b100da2c2c1108c1e8db70c642de830f068a1da43b390e3170d16e62bd858b0b7e16f418585b9068a23745dd81d509f628a22dcc5a7059215ec2c585bf0db60c8c31f86430da61b24314863905b20bfc0ea820b040a16e427d8ae28b7315ec2c185b9183e0d3c60246db8b4e0b242c585830646190c32486c90ca218e436d82ff03e607dc49485c70a961482875d0dd21b143a645b85bd069e069c813900b069a004c151806d21ae04bc85e802f1609435e5af90d721cf05245795041970e2cf45bd814915ea011c82050e5820a438c5c3900b21ae2dec0a1905715e9438e2dd85bd01e642a40bd8ff521b2045c0588ba300da050c58550e18af6163c6058b8521520bb286fd0d9170e02142dd85bd035205f407990dd96a2436e09e8ba2a1b32e1c45b8b6ea1af435c0d588b7026a03c459e50d796ba42a459d4b6d96da22dc5c246798d9e19e286ac145027a2e148548b4ea1a70b1c16d50d1858e0c8a867c0e520ad43361238be8a19716f44d7833b12a143262df8568a18f0b1c16c50c5983610d461150c3810a16f41228243004e030c7fa50c186a6254245bc1a5116d42fe164833b064542f60a1813f168142ee5c08533171942e65bf820d170942de0a18b00916722cc2e782a3208542ce0d3834ca153)) (q (ReplayFast.packedGroup 6 0x436c883413389a203bc17d84830265448e1e98c38a1b72fd4043817917c6082486d4bf3888644a45a782a1219e2fb4897912317e619641ea86cb0cde11345f851298b7606dc22184d1224244ac8948491225f44b4614842d185544b6219842f186144ae140828b179d44a60db9121034201f402b80ad0bd61b1c32e9123224e16ec22184d10906068403e849b22522f2c88e8b66a25316fc14e90a2a24f2f64892c20f17f9448e2dd81b708861344241805720aa0d841d983ad0a060f4c2b0829d17e144862dd8443223f13442c58583052e15842488524a23b03bc17d8132a23716fc2de85690a9a279a87fd0ff2201446628289e0a22f14a488ac50b13c13ff61488ffca20b06dc80d43eda20a023c1f6815982b20032889c0ad0bce1b2c33790c0a22302d415f510f97b214145f0510d86ca442e071842898474094611510997c6441e1078c068403018c10051058062024a881c34d183543ce216805706c243ca880c05721e70f4c1d750ef966609d4876c24d21d943a62418136a1cb038c2b650d785460d3284dc5bd010e0a74123802b0b7610f4205507b8a4a158282ac5bd17de021c0bc829d048e2f6c0de901184122f0a36dd0cf185506de0db81f181aa03645d541b783e206a406280c30b761b6c0db8b8b1f6e433c86b4a29863e05920dbca290db606a40f88b4f20a6065c06280c300ae16ec2de81af035a2cec87281b720aa3edc808907b0bf61b342f4909b015941ee0b0816301de0c7c5b741b7a1ca06b40d78a290db616ec2de9011036e41ec7db909ba15a431418f89d90a9e426a83dcc2f0cc22e96218908c836f404487280c3018a07c436d81af167606b45148ba503522d3c82981970162015c2dd80ad0bd21b342fd86150cca42bc0db8fb721d203bc0b2831f20f543a65b78b7300160fea0dbcc19063e06da872c0c3018a07c48679054a15f2ebc6119013063e09240b28007046942462f880ac94531b6c0f880c5018616ec0d781ad167628a482a8fb7219e42b40a19090a15b2de421a8b72a0ab06b48564b3b96760a1c1448c19219e308a59dcb4f17d22fb48678ba094532cec0d681af0db606a40f88b4f20a6065c06280c300ae16ec05685e90d9a17ec30a8a291f6e433c80890af02be001c077823920aa2de2857d011035e0c7c8778ba2a02307c45a790f3173528a65b88bed183203bc5144b3b835a2cec874901121232e5c5d750118db640442188435211a42ba808d00f085a30e22e6c6c70b992cee0d681af03e22d3c8748b3b16ab2e848804b3b835a43a40ad817f0db62e940d481f1169e414c0cb80b1016e015c2dd80ad0bd21b342fd86150cca42440db8fb716762ebc3678ba9001614cc1fb8237081a023412480a916452cee0ad817f035a2e940d481f1169e414c0c0818302862cec58f82f321c906de0bf8ba70302060c5aa8b2f05e640440db8bc0a12307c45a79090a15b1b6c85650e983e21b6c06280c3219e42b68568ba6a01f16ec8074c2da19e30b48748c2aa2032fa41448c22a1cb2d9c58f8b63202206de0db90e48db71b6c0f883a9018602f42c585830a3e080287fc503040143f600a81fca1af07c45a781a9217b00bc85d8b9287f714cc1fd4ba1850e42f236dc6db085e06b487e8baa8db7031406185610a0607c40d48b4f20a6065c05b80570b762e8436d8bf3186e0a1c1e980ad21ae17ac22486c7081a197420383af06c230ca87ec14316e91b6e02b80b7018a065c0f88b4f0352414c06185610a062e841ea90d7174a02f422682210db62f1286bc5bb0ce619d4363864f0cba17c41d780ad06b60d84143840b17dd2e8686b8ba1174543ee60283b097432e9482381ab1742051c5af50d7835e43ba802c3af180b1964365866f08992e965d28c0517f606ac5ce814316d130165d280c5018616fc602905d2146301a602c1f1174a03140618c0517fa433c1f9c5c5180d002e143831f0012002c0b283f3047130160d481f1169e414c5d28be5050e065c02b80ad0bd61b1c32e80c5016e16ec60283d521ae0ebc1ad83612009435e06280c30a06141486b4ba5818a030c5d290f9a1e2157285bc5d307612e9685b81f120922e8c0f88b4f209243ac85b81a920a6065c02b85bd175e2e5c05685eb16f62e6c1aa86c7063e26bc32e8533172e031405b80570b7615345d48fb708162e9c1ad8365075e0f3c5d250b783e243c48248355169e16f487c89b1146208bc85b50f983e22d3c06280c321e2157482490eb06aa06a40cb805720a616f42e889b11462153c8068c228cc319846178433186943de0d68b6ea1eb179c05650f383e22d3c85bc067035a42dc5b350f18b7e15b2877c1ad02862dba876c31f10e143ae86a828117d143a61ee844ca1830f4c2265097a12e0a341478bd4a12f2f8c1458c2283e307c40d68b65042e2dda5d6cb790b76162c2c185bd0472278430a85290d9a3edc2f48b73086a02b20f8c143218207c48744b978b7610d421b9096867b092412141f18352085c5c882170412083c17d828b032e0314061805700fa2e745d68b9703720c7c19e864b0c9a1b1c35a860d03e207e486e8baea1d3050c367c1af17451afe36786bf0aed439e0dc831f21cb092411a50e38b7616f44a5833b1351438610782171809437e18f833ca19b030c05b85bd036606e486650dd8a06158286dcbf51682) (ReplayFast.packedGroup 6 0x134424180570766142c5ee440182f20ea401a8ba5184610dc2dd81b709a2120c03e805707a6449420091370a1644d414480ad03322e6289bc057006a16ec0db84d1090605e41d48ba518460f4c8945135875216ec2de90870a1602242058bcb00561ce2894c43721f5100621b83a90b76179c2f586cb0d8e19bc32e8447075a0ec4206835b0802421a892c3d302f20ea401a8ba5184610dc2dd81b709a2120c02b89e386c230141d6403582f210fc01a8c1913c62ff48248c15841e2f624f1c1b7018e16f40bc843f006a30641a4834f174e053c608403582f200d460e89e3180241245f3c20f17b9278e0db80c70b7a05e401a8c1d06920d3c5d589c9829e305201ac1790876031c0db85bd220627240bc8443184600d42df85bd0a6615944f349c9885601f40bc8443184600d414480570bbb0574889403582f200d45a7904917d100d622185bf006a15a40bc8c23087610fc215858b0b0614a42ee89c902ba446c2de89e2939344d44e3c283051a2f3a2eecbe50b93083c5e54035818e05e40db85bd006a2d3c1a68be8806b05e42218c23087610fc21580c7017601f40db80570b16160c29485dd1392271c01a8ffd17960a3489485c90ba500d601a81991645271e2df808b082210944e349c98b7a2fbc8438c1b04860d2415989e2938f16f44e4854d138d17760bc842b018e01f40db85bd02ba056c89285dd006a3ff45f48349069e2e6c0a78be6806b05e42218c23087610ac5948035164d44960bc8443184610ec2158bef17b600d614680348bbb00c420880910bba1b343388bd6a22f14cc49f508d887e30aa0bcc1f102f1309e0318293019108de6188c390a6608da5d2c58b0b0644ea11bc3a90b16160c2de911717b905e60db823707d610ec0bc8c27174a442c8468fa38b7e10c4884900e974b16ec21d8fb7036e2f645d28fa322492e961f58ba4984f05e40db8237087616fc21b842f18720564150910b2145056621d81b71f4605620bcc5bb036e08dc21d84d109060224205836506b6101c2068fb702f20a1c0d0807d00ae02b42f385eb0d961b1c337865d184e309484683d9088d442e04485bb08160d9400f84070b7e0a4c88580c8a25b447424a8b70984f015c5eb83ad079e309a11bc1b70b7608dc21584d1225a44dc2488c28a19f0a84867513782f208dc896842b063e10d421683f1226e448c15086daa26f16f40db842b22823e8c89b8be305f624fa8a0c3390b7a0d544d74fa38b16160c14b85612266149211bc5c5046e05e4143807d0342015c05685e70d9619bc0db85bb21fa13442419123185a44f47d1911d1852126c5b94c2d854230b2891c5bb036e43f489184d09f4705e4143807d0342015c05685e90d9a185418f913d037208e41f78fa2a10342045ba5137985e126c5bc511d834201f488e4fa380ae02b42f386cb0cde3e8c89b513985f61caa89bc217186d448e2488c2ea1fb10fc2218c2ea1830f4c61842378b8a16fc86090fd046e30d422191098542428a11bc179050e01f40d08057015a17ac363865d0bd21b3430a85fb036e16ec0058237018e0a84268848322460eb287ed0c1226e05e4143807d0342015c05685eb0d8e19742f486cd0c2a17ec2f386cb0cde0c7c005910902b305645ee50c182f20a1c03e81a100ae02b42f386cb0cde44e41498237218230c211bc06302f20a1c03e81a100ae02b42f586c70cba17a436686150bf6179c365866f063e06dc2dd85bd0016441c1e990f317ae0eb4281840d07de104424190fd0ea608dc2688249016a110c0538b36a2730ea42c58583227230d4221913b852e41ea89cc179050e01f40d08057015a17ac363865d0bd21b3430a85fb0bce1b2c337831f001644248838297187144260db80570b760f4c5eb83ad07de120c11c84d10372110c5f15107836e015c2dd90b909a2120c1d985030ac230e285cc44318712f5e1e9844682f3068403e90b907d605e45eb909b220e2e965d2900ea20f10dc2178c3897af0fac855842f17e105e62dd81b708761344241808908160d941ad802b1f6e0ce402b85bd220e05e484d8247212e0a4405685eb0d8e1974884912700ae0eb41d983cf0a162f5a883c5bb08760224205836506b6101c20683eb21562fac89d83cf0cb21b2c337844717e142e60db8bf3220e44e43308435093642e48565139a20e0a3c0d0807d036e015c2dd80ad0bce1b2c3379139169e44fc8988beca27f2d3c8608bf0a27706dc02b85bb09a2120c1d683d317e144e6883828f034204cc01a9139227644f60db85bb22622f6289dc1b70b7644c48925139851e068489ad135226f2f6c1078bfea26b01f402b80ad0bd61b1c32e81b70b760d8489a8bcf226e031c2688483075a0f4c5ee5137810e16f412381bd04322ec289ac057015a17ac363865d0a1643cc0acc20f180100d6043807d00ae02b40db85bd05222d047fe8243048e09240d98159226600d461451338b7644c621f83ed8922134201ac5e90d9a172c2f386cb0bb601f402b8bc1165e00d41f6415980fa015c05685e90d9a172c2f386cb0bb644c401a820917b62c9c1b08158a26317a436685cb0bce1b2c2ed807d00ae2f0c5928361006205660ac808e82670a3c03e81a100ae02b42f586c70cba06dc2dd8bef179644a45f6849b087e04cc5b351298a1643cc5f8510797e62fd4043817917c6))) (q (q (ReplayFast.packedGroup 6 0x41ec0db85bb001206842688483139100261e98133001205e418f874b841e2f520bcc0030b7e15b436d400980fa015c00190d5015a17ac363865d0bd21b342fd822d006a06dc2dd85bd16da1d2c0b280e9001203bc1d690e916d104ce0018179026644ac13f8bd4826705e41fd807d00ae02b42e4909b053a43740994179800605e45fd43fb800600d42dd85bf07f62d3c22190490ad2271c0d08c2317d210ec4f1cc1b0a662b5a4e3c3fb169e110c82485f196aa17c236dc0350b7616f44ed43fb8752000c01a858b0b0616fc22185690a520fec332c1a1184617ce2dd8ad70a9a2b4a1fdc00308860fec2f8c07d00ae444a1fdd097138e40920bcc3d3000601f402b912b17f1000e0db800302f20fec2f881b7226630aa2f8c3fb085610cc8858c3087f710ac2178431085a403c867910b185105e60018293036e278c0018293036e16f41a681790be6000c149908d0db62f5c60e417980060a4c0db85bd069a17cc0018293169e00d403e81b700ae2cec2f88b55015a17a42f586cd0d8e199432e8c1d1452442c0bc90c106c20fec88345f180ae15845f88503183a17c461b828707aa41aa59dc003169e01f402b844316aa02b42f486cd0cca17cc001803500fa05e421d90b907f630c22f9c003052606dc4f18003052606dc2de834d0be6000c149807d036e015c5d58b3b015a179c365866f185a2f5c8998c1897af2d3c01a81b70b7616f4268912322162f0418f89d90a6644cc6144bc189222fb25d5c5f300062d3c01a807d036e015c1e98bab16aa02b42f486cd0cca28a45f48c2307f6442c60d4a298bd61b1c32e85e90d9a17ec001803500fa06dc02b85bb09a2120c1d68179001228a25d5c003165f0f4c0db80570b7613442418baa8be7000c14981b70b7a0d342f943fb86c20fea2f9c5f3165e10fc60c4b2f80062d3c22185f3006a16ec2df85bd14420c7c2b289da944310fc5f645f380060a4c0db85f313c706844f145f380062d3c2218b55006a01f402b80ad0bd21b3433285f3184610ec60d8361184917ce0018b4f08862d5403e8057015a17ac363865d0bd21b342fd829300c600d40bc831f02ca002487f41798bce1b2c337913e826717ac363865d0bd21b342fd90f3220205e460d4003836e16f480c8003183a000c01a81b70b7604cc8908a2118563edc24d90ad224617cc17d854f1315288621b8c3882670684001807d036e015c0999121212e02b42f586c70cba30e4892913d000604cc0d0807d00ae06dc8909097015a17ac363865d187244942dd84d1090644748404133806a16ec2c585830b7a02ec063843f088610ec85c908d17ba30c4294850b15a214cc0998a2115a6100615982428007000c215842f086210b4200900e8007000c5ea81b70b762cbc26884010906440c1e98c0500152cbe01a807d087e110c21d8c191846306c285836121e6309432d83f98d9a1992001c1b7000610bc218842d2242403a001c1b70b76000c2689121212e12441fc49d7810e0a4406443f98b7606dc2688483224201f40d08057015a17ac363865d001644b45ec43b18112101a005c05707a60ec2001c1a1006a01f402b843f088610ec84b80ad0bce17a436586cd0cde19940018bd917b62f8c1b0911f17ad000e03e81a100ae02b42f486cd0cca18542f386cb0bb610ec21f80c7017600d42de800b07a643f46148bc107f20fd42998003165d002e03e81a100ae02b42f486cd0cca18542fd85830886162c21f85290876030401a89d718522f0400583f493af01f40d08057015a17ac363865d0bd21b342fd8035036e16ec2de9011063e05944eb80e9001203bc28583ad21d22de2808c07d0342015c05685eb0d8e197486d81330a162d048799010a253038c06451278b7a021c12190e7856a0322612c3fb07ea2fa42088ffd16592cbe5f68ffd04862cbc124809297830a2c05a80bb00fa10342078411184a2cbc7fe804f17da439c053400b834201f40058bed04122d045e0511f87f6104482acbcb1ffa2c9a80dc50918790ec61d483ad07620d6c1b0913b210e30d2144cb2d1ffa2fa20bcc1a1006a01f4004836102ca0c7c82a403583e200d48248178806b0a242dd81b7006a13440bc901b0922449a88dc5bf22130a8c8514179851216ec0db803509a205e4881c491183110062dd81b7223d0a260bc82890802412460e507b8b7e4422200c289080200d40bc807d00ae41ec6118437224a271c32e86c70bd602b40cc8b9d041e2e622eec3a90bb941ee14483a9006a05e42c58583183a0a8c83d45f186b60d8489d8c308bbb162c2c1907a851310042dd81b7006a1344241817900fa015c21783d30bba2d3c5d58c2320922fa4144844d0ce619d4363864f0cba17c41d880ad02ba446a5d5c2a1226917761e9842f080216ec0db803509a2120c0bc807d00ae272461189c70bba446c89449c987a6015c89a82a317aa083c5fd440182f210044e449e38b7a06641a68ba2939330745d59047139110062008293036e00d488581790b7a440c02b80350b7606dc268848307a610bc4f1514181c6309a89ac42f0ac243ee28190fa88030ea401a817900fa015c5d28c23086e100489a91250cba1b1c2f580ad03322eaa892c437075216ec0db84d10906015c892835b06c244ec84390c1076144ee2dd91378112102a89ac28d17b9449621b85bb036e) (ReplayFast.packedGroup 6 0x2606a83fb220a000e00180090be1002e2158433219e3062004c009000600cc06c8b4f006e0564005819d05f222dc5bd400b8b763edc04483eb000606dc02b85bd00d2002c5c590ab01ae05f403f802908161024215840d015a30ac2f386cb0cde112a034c5bb011206dc2de8069000606dc02b85bb1706414c5c980d7086e02b42f586c70cba10ec89d835b06ca2e241e790990759056621e907a81b3002401985bb011206dc2de83fb00d305f40148fac806700cc0ac8b4f00d216ec2de8085036e05f407988b70ba600cc0ac8b4f00d216ec2de8085036e05f407988b7000600bc5a780d882b300241fd85bb0b7a02140db817d01e622dc0ac820f03e10fee0018b83041e2dfa06cc38107f614cc06c438193c62de217ecbff17ca14cc60340d5836e1862019c009088641ec221803301aa021445b81b70b7616f40be80f303e2110c2dd81b70066035404288b70b7a05f4079820f001205665b4813f1695035600181b70b760fb45c540338886002483d844302b222dc17c800901aa16ec2de8085036e05f407985dd053a00cc2e942f9834606745af40d581aa035c5ce403386c210cc040912b0b7616f404281b702fa03cc45b8057015a17a436685cb0b9200cc0f8cb65027e2d1a019c5bb0b7a02140db817d01e603a402b81b9001a00cc1078b4a82b300240018b83044e2e4201bd0d521d62f92004c003036e16ec2de8009170e436404285ce801305640db85bb0b7e002401b8b4f052607c40348089080e102c8868c26806f002400181b70b7616f401b82f901123edc2058b8b005205f217cc03702b200240db82f903e20a442dd85bd010a06dc0be80f3116e0bf42e985bb0b7a02140db817d01e622dc001802f0a661b6a17ec5bb0b7a02140db817d01e622dc4ed42f9800606dc8998b8a806f056484b8009000606dc02b85bb0b7a1344241866507d60224203840b081a00ac014835b06ca3fd45c48b9316fe420c01b83cf086e0ecc32c865b0cbe1b2c36686950ca6172c308838307021ce4001802f09ae015c8298b810372429c006821704120bf417c845920f919960db81590c32000c5bf874b00d107c62dd85bd03e101a600190bc8013002406380bb000600bc0db85bb0b7a42e421d8b8f186205f42998027048e2fc2004c009018e02ec001802f036e43f4899843b00d214cc6144009818e030405d8159000600bc0db85bb0b7a271c45b817d004e03cc1238ba10cca07f4281843b14520022332c5bd018e02ec2dd81b702fa009c12380f3116e000c017843b0cca28a60d18b7916e6278e2998b668ccb2e84001802f00122724332850b13b72de406cc13f16b5002606c842b0012174e2e98b7293932fd42858bca938f000c0178b93138e2d3c4e449c780062e4c0178b7f138e272621d90ba938f000c3a5cb4104122df236dc3fb16cd17ce1458bca8be343645c385bb0b7a02140db85cf82fa03cc09f8b5082b30a5c00181b70b7616f42218159171e07c6042903502fa006c07985cf019105662218003036e16ec2de81f102b2433c5c58085206a05f461380f30b9d07c60f8844307522cbc5d245d3827e2d5a2e7c0e30329172645b8b670b7616f404281b702fa03cc1fdc13f169105660db912080d3000c0db85bb0b7a2e2c5f6905f02f900d65f78b411785002602b80810ba643ca003cbd5184616ec2c585830a5230642858ad0800701a42e785c9000600d42dd85bd0be2001c18f83551351001e0038159001216ec8628c231f6e10dc61541598be2001c2158009000600d40db85bb0b7a307483d831f17ba05641fd908082b3000c003842b20f6002421981591861173e00380090b7630e421b8435216a30aa0bcd05d180d001e00185cf000e17cc82481788be71724003c009183a17c40038003006a0c7c2de85bb0b7e15a44ed45f18be22d3c5f48003006a0d548714007801217cc03e80570b9e000c2f88b4f21d602b42f486cd0c2a17ec36d8c1d0012000c01a807d0b7616f418f874d02ca058c00380ed02fe08d4124824d04962d6459a8bc520f6014405a80a28db72d3c5f84665a13e2f8a2f9c1a103322e8a2f8c5cf00122f9a2e7c009000630022e4c1b7205500260018035036e16ec2de8009085610bc218842d201e3e8c88d800b0b9e3edc24d8c1b17b617245f945cf885e30522e4cb73063e0fee17d893a801716ec80a40098006002c004904907f605e610785ce8013000c2df800b0ad2002401a81b70b7616f40bc85c9169e17c44ed831f178213422e4c3fb0012083c89e4179800616fc0058569001200d40bc8b4f0b9217c62dd8c2318322fa47db89e28b932d3c00185bf001615a40048035087e16ec2de8bed063e276a0bcc0030b7e002c2b48009006a10fc2c5858302f230ba1fdc00300122ff421f81b70b760fb2005c1b70b7a435c001800b0267110c83d400b8012002c3a580030b7e15b409980090016110c2ae829d0b91002e0018bfd0882433c8708bce8013000c01a858b0b0616fc1d480090ad2002c824902502f314a42f9400b800616fc004856907f60f4c01a81b700ae16ec00581a1184613442f9848321f5002e004800b169e17c2099c31f0db5002e00185bf001215a41fd83a9006a01f402b858b0b06425c294800b0cca02b2005c1b70b7617ac363865d2132002a004c3fb000616fc884800307f6)) (q (ReplayFast.packedGroup 6 0x6cc0708043088606de268806f80be01ba0d9cbef17fe16fc2de90ee82fb000c01b8b0482bf068403e85bb17ca2ca45cd818301a205760d8881d103618241f88766825717b405640378086017c814400d8002003402f85bb006e0384021844309a201be250806e81b310b405680df01ba2e7201bc5bb088600d626884950255003689581a100fa000c57f8b1316022c1402d80df085a02b42f686b50c9a068400185bb0886134486f82fb092a2bca000c00117222dfc0018af50416001c5be4009983a306c2df8b2d084a06442088183106100060008c1f17aa000c585820b1776001e0238fb8800300240008bdb01b22dcc17d8007001a30ca003cc350b16160c2de831f127e1534290893c800316f400080c3016e00d4123802b048609247fe8b410b060024003807d032e031405e858b02ba14841f283c0806b000406c80090b7e16f4095856503660c7c01b85bf0aca16f45f18b7905f62502004c001032e031406185610a0600245ed8c3300b60a2c0d68b7305f600340dc81f90c1a1b1c32590de801b082c01a400980020314061855d016202f405b80030b7e16f406c800916823ff41218247084a0acc00a8191001a101c0368afe801b438c006815b0ff5002606c8001000e01f40cb80b1017a02dc00185bf001204ac0d9831f036e2d9457f8bdd173201640778043085a037405685e90d9a17ec0af817f02fa02920dbc0b1017a000c0db82fb203e2bca0dbc1b900b6030c06285610a06065c2dd85bf0b7a003449f893b03f210841f88611009e1a542f780ad00ee0f8c7cf41b3816202f4001901f160104ae2df85bd084a06440d9831f001a06dc17d8bdd173204ac59341b78b7a2d7c5ba812b163d06ce5f88b9b17962ca45b3841103060bec3ff412b83061044407400d8b7616f449f893b07de24e2003c07d0002065c0629067174a198484b81b318362f546118c19219a0d840958b6f01de001c2998be905122d045dd803b001a172c36685e9015a033c36740078b062f540628ba51846306428580031616162c29485bd000e27840ad88490ea2063a095c12b21ed06ce2c18001018a2e942c58529018602dc2de81b317b630d484381ad07f506ce00080c5174a160c2c5852920ce01f406180b70b7a036420081b7045a2d047fe8243048e064412481b305f2101c5ec8b65173241545d8836101de060c01d80cf001a07c4047440785f62d8c1058b7685f30be4887909305f316ec2de893d1312056c40141b78b06162c29485bd036e0be45ec8bcb17c20c7c29991188803160c2c585290b7616f45f18b79185e0bec61e8509127a2624806815b1ffa064440143fb96e60bec49e831f17de253c200899885f30bec17c831f16cd06de2de8159033f0c7c88b40d9835a00060008003033e2bd2000c0010006067c585400180fa03642de8001010e0a4412182491ffa2d040d0819f00060574588419f8002021c2de8291033e091a0aec003163210d457f805b02b9067e072819e81b316f400080870522091c00181b7016a03640cf8af481b300040db8441016a16f40438291048e000c06c819f161506de2de80870522091c00e91270ab9036603e80d90002021c14885bd048609247fe8b4120ce44bc0db8ba5016a16f40438291033e091a0f8c5cd0bbd06de001815d1621067e00e8163802a01b20aec00315fe2c4c57d8aed051600ec20880d31f3a024a000c58b0b0616f400080d9217a06840cf8c1b17aa2fa46118b6f093614cc2948c19000e142c0ae89e081b3058c5c381a301b22d720b1c1a1033e03645b740018b7644c40db9121217a160c001858b0b7a14a40008b0b18362f5460c8c2300be0394285853302c6001a000c5832242162c29481b7217a00042de831f03e22f6c5b98c35210e0bec49e41f1836e448485e80010012414c0f842f98b7a0bec5b88b79070244520f8c31f03e20be42e28be285f3419c0dc82fb16e22d7c5ba8b790702142c06e8bac83e3160c2c585290b7a24fc49e853317c6406c61741b7a24205645f4417d88420f8c03841598b8a2fd2000c0d9217a00040ac416393c2056c424906f00d905662dd849509a100de29989e6800303640008c1b0b8a30d2000c58301b2162c829803702b2126c2949067085602d400485bd00022f5460c80d518460d8428580ad0a6617ac00389e10d8e056c32e8849075e0f248384001a0ce10ac05a812b0b7616f418f817d000227642998baf01ba02b42f486cd0bf61854857816282fb08dc8404001863e419c2e2842b016a01845f18baf0372037405685e90d9a17ec30a8235047209241f7901302be0004076907716b62cdc025902882b3000c2c585830b7a2bfc5858b1116320c7c299849b0a52445458740d98886126c5d240d7986203745d440d5983a03745d1407780062bdc06e8b12806f2fbc01b8bf5086a2f2c02d800316020394030800920a62e6c03b80d5015a033c80f8b2881ab2fd421a8bcb00b616ec2f586c70cba126c2688bed09060d844e483b280ef2e6c5f78bf5086a2f2c02d800900ee02b406e8bf080ef2fd421a8bcb00b6000c58080e50bd61b1c32e8a2106c227245f883af07920f2c5f58069809201da01bc00316020394030829708862e942b080c90022008403783b7026d00ce021902880130024143828517a900262f98be88007000c00481b72095) (q (ReplayFast.packedGroup 6 0x1a1a306c6c90c711826364869c8c0b1b2c87a46038ca21922300c6510c6517ee32886228bf3194430145f38ca217e22f8c6970d2517be34b868a8bdb1a5c33f45eb8d2e19aa2f4c6970cc5179e34b86008bbf1aec35745dd8d761a9a2e9c6bb0cd1174635d869e89fb1b4c27e45cf8da61aa22e6c6d30d49172e32786b88b93193c33a45b98c9e195a2bbc6950d6d153e35a86088a031b142bb44ff8d8615da27ec6bd0aed07ee03181fa89f7021c7e544f9810e3f0a201c089080502ae04180aa814f020c05344c18b3613ea177c59f05dd101604484048813022420441ff80c607fa0fec06303f9091e0438246847f021c11f4241810e0902121c087048509160438244866316f4198449b8b7613021e0c065078104d603081348277018409d407580be01d2052c0830149028e04180a28153020c054413980c204e209bc061026d12062cd84f888b3166c280442b8b3613f2213c59b09fd102e2ce848080e3017c03842ed8b3e0bb2178c59f05e10bae2cf82ea866f16f419b43338b7a0cca197c5bd065d101e0428f9082ef02140bb4175810a05d20bdc08502f50f0e03283c2878b01941e243bf80ca0efa005c3eb001500ce04380328803000c37a43fb8b3e3eca1f9c36b1f5d0fc60238f9e8407018c10143c780062c621c0c00316250cf60018b1085fb000c58742f980062c32152c00316110a260018b04846f000c580423580062bfa0fcc00315f507c60018af6836f000c57941b380062bc20cfc00315e905f60018b0a82f3000c58b415d80c240720acc62f02671aec30f40d78a86170a06ac01b00520f02036c065078d00d60018af316120bdc57f400b80020a5482140018002002c45b800315e62bdc30790a0801700d4006805f00da40a4058800a806b03cc3a88ff4806716f439c400d808a02142dd85bd11b9002e0ca90348013009c2dc400180122e340008b4f217a00d45c58433170e2e041439053171e2e441e88b7b00ba067406e8bf88013003460d8001169e2fa40058133184614cc5d180031616018c0198008801b002c1aa8001169e16fc2de800d17de0c7c099815c80e706ec0f5400d8002002c1aa800d169e03540ac831f01ae018c03685bb016202d426884a100e5035e2dd85bf0b7a0114021906f00922c84213881110260fbc40740d58002002c099400d969e04cc0f8400b81aa00040058003001a2c2a06ac00100160354006c5bf0aca003206ac0030b8a2c62005c0010526110c01a85610a06035c60d800b183a035460c8c1f00ba0d841e8900481af000401a8b4f20a606840bc8bef1862035c6148c33050e017421783d117f105e60008035169e414c14984430ac2140c0d0817902c70394031816303f505e60018b0100ee2c4c5878b17050e10b402e836107a241aa01ac441219d003600380e505262d3c03185bf057a407c13b4001801a00045c18b7f04222e42006c00d00020d5401a8c230b16160c2df85670a42414201acbfb17aa00d41068c0a82bf0a742b040ad80be011c038403588860d542df80350186428a01ac5bb09a2128c18c400d801a000489581a100fa16f41aa8035016e030c0568bdb17fe30d45d4805b01b606b45b990cb05f624d418f854f17de0cf42e840ad806a030c05b800106aa00342de81ad015a090c06c826302be2e6484e8b9c82bf0924871912b034201f41f980db21960fc40af8b6500b217420afc05b0ba102b61aa912b0b7a057c0568b9917362ebc5af82fb033d02b687181a100fa036c86583f10702016405685ed0d6a19342e281a117c62fd417d90de82bf16f417e8b6d135d00d60008355001a44ac0d0807d000616ec01a8b1117b62ffc61a805b02be06cc5ff8ba901b601f45998191030620742a7860482bf0d542df85bd17de0c7c0aec569136100d60008355001a00d40af815d02f2000c01b8af682f344ac00185bb02f22bfc02180e1036e2f8c2c585830b7e10fc2b4852920a105e60d0807d0b7605e40be81b3808603840db805b010e16f406382430492098c82d8205178905f60d0807d01b6016c21a80ad0bd61b1c32e80030b7605f42688483223a2bcc24d9063161d05f604380030b7a031c12182490c4905e600185bb1632010c07081b7010e16f4063824304c608145e4415da256068403e85bb0322036406384d1090605745cc8baf172e2c8c02d80d1015a44742f58b5f0d8e126c32e9063174d05760d0807d01b605e459381830dce05720bcc1a100fa016c0ae8183166e10d488e80ad163e17ac83f86c706c2142c32e83b282bb16ec0ae415fa2562f3c5ce8179180e05f402d81a100fa16ec59580cf015a17ac363865d01b2031c2688483223a2da424d906481b3021c2df85bd207a090a01ac00106aa00342c585830b7e0a940f8805f006a020c07080c9087e15a429480d9063e16f44d840d9a0a22fd201ac001001a0d541f985bf0b7a09d40c8815f03660004006835507e606440af85bb006a06e402d831f2256068403e843f03f21b342f480d9046e30aa0fcc31f00fa18542e28235049a2cda0afd12b1796016c0af41f1800616f458c8b010a660c7c4d7400d8002003414e81f1018a43e20f8c5bf010e0a742de8243048e06f413c801d0006110c06480e1160a000c8528afe801b003406280c30aba000487841b3a1da2c9a006c001001a000c58885bb06aa) (ReplayFast.packedGroup 6 0x2e3e011904c970f0dfc0e98d7297070a9c12d4b7b8ade02e405b834d06a52de627f8b778bda11c25bac53d0b852d2e6e88dc1030634aa2b7c56f16951cc629f873096bf13b45acc5d10c5d2d1e041808705662d623d6c2c51fad1e7616282da8e9b372c0c18d228d6b02bc35a47499b3e093c7804747849e092c6c54735854e0ce41aa47339ae2093477547318112020c212472b83a61c7626b84ec8e370d341aa4717817202dc044870f869a00022b7cb5b0add1c3626b822f0a6d1bbe1f784b28dcb02240428b5e8adf12a418783050dc215bc395870d0e620b1c16d86310bda11cc5b8873308aa130c39a46e18dc2042408387168dc31b8408686ee8adf15bc0108011061e047c18286bd010e02143a386ef0e2e0b2416d86290c6a1c6c261879d0b5a04c438e83008adf0084008830f023e02e4011904d015e3e8418286bd016e021c042870f0dca1b8416482db0c5218c431a85ed0e9215bc6308c5905f60d34633456f8592050c38e83010ade11ca3a4cdcd18ba369c17d820f1ba60d3c6e7470f80420044187811f060a1af45a3870f058a0b6c31885ed010602143d681310e92130c7f4874c968f0084008830f023e2d1c38d47ad9b4a34740c18da68e371af4182830f0172008c82684a30592021c042871b05b618a45ba871d02620bec3d6815b1b791c766d6831f1b491c6e042871d0e36056c0988da496eb0b2431a90950646056c3d68b738b5a3f9a5a3c30f060a02240428b47093611441648b6f16ce1c6a5b8c45308e52d2e3ab86bd16962d6c37d815b0f7e1d0c0448085168e126c3da845108be1ea45b7c5ad026204245b6c4871fb211ca5b4c4d7045e0fbc29d4b6788e62d9616d8b638c021a025afc45f09352d2e5a58b5b0df52d76174831696b7020c042819096970c145ad8b5d16be073c844872905d21f6c1178b4a96bf2d745ad80b90046413405780830022021c0428fa116be353c74a8e251d26323c126834f02863a1a5afc087010a1f6c1178c9104123a5a5aec33b0e852d6e3a1870b067602bc0418011010e02145ad82750a821f7a5adc34f1c4e3e84745814319291af605b86bc96b3150413a4b578bbe19125aac5d109d52d460e9879e9697020c04380851aa63a140c38dbe966f02e405782bc966b2cdc59a8dd3030a35a259bcb371d152d262cf85c2968f0224042846509352d0631c83009677061c0c08d5e966f370c0c38d56966b06040c18d2c965f013c05341c98392072c2cb4b2d8b2e072c19a4b2b837607f2593c0e304be029a591c4190b85088e1488240841b083467382131e210836112820d0446333a58fc4d709dd2c6602a8696962f03bc064808506692c4e208840f1a5d2c4633d86ac961f39e473d85071ca90bd612682f4939b014409242f5811e0bd44e640ef810e0a6c06440eb81d603bc68f4b0d81fe0d1a585cc8b0a663212584c05500592c1621b8505075d2c0606380b503fa005403841a5834a03e409b4aff89221f4e21f83c48fa309b4160c0e3014d0aee16080b305751f3605081948f6f110c2af479f89aa13b23c0c5cd0d3104a60798174824704a400981228e071f4c3c087b700fa020425487030f3d1f0614d834a8f27131420247818b761f4c2cc808100f61f442e1853d0f9a14fc3e086b10f2617ac20b837b095a1e0257dc6090d592bde2dd85c28e071c0c25c4af58a7a15b21d3c4df03b613021cec39d002e0e9a20dc04f08360d941cf4af38c020b62578c593084d1c0e34887030fa12bb6165833495a319e434d84eb0ae211c2514c45f081528860f082ee93cf173c30d49e3872a109a4f0c67b0c85276e26f802c93b301f404084b908aa2726347867b08e5271e1c784289363046420549af89be13740164989855a439a4a0c11b05dd24fe0998644927b043c0c449398bf6096249ac2b306a92376159856890930b1c1924813837a09023b1c08100fe2072381c5df0f9a204c3b187028f9b020403f853d0f821f3440ec4d70a75204e03f807b0266095c153856c8ec71d8c2a0808100fe0acc2b4854b0a721f3225cc4550971204614d832b2165200e1b183e1077d1ffe1d8913706ca10a23b3d0850cb51d4602180a48e9702d4059855c8e730a5434f82bc8deb03fc16581748dcf069409a46db83d207ac16682ec8127034c01e841501251b4e24c81388a27144c28b85968d9f12c426846cd89ca165a365c36f06da165a364c367073d1b1e30886c58d1e12ca361c29505711b0622a84b28d7b008409a46bb80c206ac06446b98b92113235bc0131f411ad60088fa08d5f150413b46a986820322353c1af0d291a96090812901ea0baa1d6c35d07591a7e29f85c28d3b03c409b469786ce0e8a34ac2a31f4d1a4e21f83be8d170b1c1904687882a024233fc0b301620d2233ac363073d19be01583a08cd73ec40f546698b32170a332c02703dd198e058834c8cc33ec40f7465d89fa18a232cc5090caf0d741d7465185460d2a327c5ef09fd19361b183a286cf0da41b385968c9709bc2e1464985b20bfc31cc6350c5118ce0228fa08c4b011c7d046238516447230fc0511f6918662de8fba8c2b0144845409380f6024a0b0c07d02c1059603e8164875f01741d7408f80f6023a1fbc08107ed0eb602e83ac876701741d943f581020fd2048c07b012108e603f82388c231b24360460f8d92))))) (q (q (q (ReplayFast.packedGroup 6 0x103403e808101c202ac383818b0cd9148e37e86ff0efa13e429c84d30a7a1e1c29181e90f45148e03e807b010235740d484f91afe158c1488da11b460904283801d03961c0c4eb843f0a451e8e03d80810f2f35d46bf82051b191e56221829d01911e1e27c86ff081a029c00a8043009a012c12082910cd91c1e3838e9a8cdb020433687078e0e32f41078eec8e0f08141048ce48cdb37cc75a8149199914e637e84d30a7a1bfc3be840d00fa01ec03f843b080a0ec4015801706e60dac25f81ef0a72354c74980a70fa2038474e8219192114e603e807b09f2091412080b305360a7405383311ac2356c6a885890a53142c294870289a71bfc3be840d0e0e1524040807b00fe1f743c386670cda173c2fd85390a7609642a584d309b2073c38185af0856147c3c8c43f0922200a3c3c7dd010201ec20b84a90f460de425687868efb020403d85450a821f1c3b186b10bd6105c1bf837b0f46129c3c347058fae1504382477783ae0962391c1bb20991c7e25684a90efa0dfc3bb46ff8dfe14f42a187968dff1bfc3c8853f0f8d1bfe03d807f0e3e1bfc29f87d70e0e1c863b181d712721aca37fc71f00f601fc37f81d70f2a09644f387628e3f15042a387968e2704345b846fd8e461c8429e871f0ec61ac42f5808100f614fc38984170a821bf403f86b30bf63e4427482589f23150437e853d0e3e1c843b186ad0c121caa5a8c52d16a13df614982009daf009c00981ec9da706ec0ff4ecf8b261492761c2cb06613afe1bf8b1e9d5f0f4c6e04e97866a097430c44bd95560dfc5464101820212f234ac05f01c21a523a8c0e10ea13a560de81ea9d1f06a40944d8b89c600b26a5c335069913e60e184f8808301041eb84e907051f9e6a587e103aa1f9a6a5c1d103a61fd22adc2b90a820afa2acc559018e156a5fcc28101be2fe260ec04f0145018603a8fff016a005c1df400380c2017c0018c1d1a96321a60ecd8b000601841e98c1c9a8f115423840039a8e000c747813f00be32aa747c13d0005351e001813d1b160f4c6a34e8b897e05da6bfc07b010235fa742c3cf1f0537066e083d907b63e1a6c5c0031d1604146c58e849d17000c0a48e849d0f061c0678090995332a46414e8580be01940308c83000632a609e8ca89cf716442054e6580ca017c73d8e651a0539ee6d88d0907963462732cd0f07ae344272ac27f1ca936c61e88db09cab0a146694dc19b823df2718c53d1789389e0a18e749c4b19e423a4dfb87a231ba6e1c6811b4f18041704d5782f2170a68ac1d705c213c65ac84f0801f15042e140039aae000c6e1800f079234541e5805f1bf6342423f8da69bf7017c0bc805f162a170a6cfc00b067934566ab80031b86003c02f8d1898a734542098c52801f0f2402f801f001e0f441e68d070702367a6e1c0031aae0f24032805f003e003c17e8d0f1b860f5c6cf8d029b87000c02f80651a21000e00183cf07b201940308e7702863b5a001c0031aad37061ee8f7e9b4f007c00783a30a860e7a6cfc47f1b4d000e00183c9003e003c6cf847f07460e7c6dfc59b01ad367e03280611b6e0f4c6cf8e6e9b6f39cc0a18ed29b4f0e8c1cf85431b4d355e6ab80651c32019402f8c6b07ba386a6abcd5707a60f547104d5780be355c6364db1879a341a6d6c4db098130b66168cce9b4f006c0078b490249149e29385850a45369673281431d8535b66d28e8f030a35b26d2c1870302356a6cfc1431d9d362e03280611c6e04fc6eb43f586c20fd2646cc4318ba30fc0c18c5a9887362c62181851919362e0c38181188135a60eb84f09abf14fc2024d5780ca017c63783d118d52e9e2d68453174e11d26a5c06500c2017c64483d11905351e032805f195a0f446544ce78a7a120264ac4531fe130d61598358825f018402f8c34825b04bc0969036991f15142e14c39821a11e261acc31186a30e4645cc65028a316261cc06100be052c61bc13d18f930d60308c3100be31cc62e8141194530c6618814f028605246d84c31986237440a38da6986304fc0a68e30985f321c09e8c6c985b08146734c2b82de063a614c62b05b5309617d8ecc9847050c0a48db6983b0f5473f4c1b842232ca60ccc9f0422328260ac217044e3aba603c25d0571301608690d30c6217b45b84c019bf6318c10b8dec97ff2d8c8694af18a8a078457882ea97fb151422c4bfb89b614925facfa1002a41325f9c499026d2f960218be497e3012480b4bed88820f025f5cebf041e3ada201c0b5016615820b0c365080503b6076818502c112f625e834685eb3fcc826427d84fa0bd25f4c3730b2d2f9e07a8015059a047a5f2c0e100e12f8e0c8819501e60d1a348c5df0d212f862e7862897bb0fac29a483797ba041c086883697bb1fd4084890280c7018c0fe802301912f6e2de85c297b301147ff4bd786fa11e433e86810ba21804277857305b92f561be8bcf89ae13aa5e5d0250546156a5e4c191031e012c0534bc589b612025e0c5eb0d412eee167811505dd2ec62a380a104e90e1e1c3839300592ebe02780aa975b3c2c78c85331e3d2bce26b84ed15e61a8a5d5c6990b5607dc2e6850e9753020c043854503c209da5d3c6770d06121a5d1c131172d2e860848b70973b18243214b9b83a613c25ccc10508e52e5e5cb8d4b081e351a5cbc411082639ca5c8c5af0bed) (ReplayFast.packedGroup 6 0x42765ac8b1e96ef427425a4a139b462c7a500ca01142644541bf845316ee3afa8a6c2cb02360c3c17646c5a27a1b12852c3ef2149433601390cca29713f434c871ca29310fc293514786fa2de28a2c131174d450e1628309021a0b6a89fc45120fd44f616285ad0c2144d60a9818e87bf14c403583df173544ce18785f6a263069409c802705a6421a332c0510cc944be0eb837b163d2c465889122a25b0ddc27749838b4a169c4c1512b8b4a169c460512781160642892c53f0cd1448e26b8536a243075c12c815905c12cb62de8b2d210d447e2fd86a2a23b0ffc86550ab82de0b2c86e90ab0f81107620e8190a23726c41c490caa22f0c2c45e450f83ee143a84ed09d090d1a463488534979f11dc6d18bcea093075c81e45e986fa0434184911687bf1a842f483de97270fbc1bf8d47172619f40a985df20920cd288cc3670741445e0eb87c4a22b074c43e510f8b7a421c19a8027221d444e2b6800707d1443e015846f039143de00a802721ed43f6165830f21f94436162845516cd442e0c7819100960492884c2a105e9441e0868b64a20b114c5bc44fb8b7a13ea881c3390e09440607e8138a1ff10ec1d850fd8c320baa87dc68d09693ce63468f38a1f3045c0f282eea1ef04940c750f593022294879c2c503a24172877c7c101622f223e0c3350f820cc21c9c393085540a60869028a1db06ec29250eb88761012871c4db21c53d162d98f44a1d306f411150e789b610aa871c3b71f4d438629e8dac9f2714f422c4f45876e149279cc4551f2509f600a802b073d00ee7a28d971e7200ec13e4711816e42aa11ec0030e21073600e81cd047a032286fc3bf0a4d43760428023210d436e14890d981c60af286ac3310666021c86550cf810a021c19950cd82d6421a865c2d105a600b2862c0850106064a860c0c7016a0af285ec30712a913ee19784fb0b2d42ee2cd8b74a1730e541b28404a16b166c2de82d109be165a829c22d20a542ce29e8668a15f149429090ad88820efa855c0c3035e3f526aec5431ab9429e2cd854317b5429622d84b2a1470b64850c62b0d09427e1b28408a13b183c347509b8096028a84cc54117b5425e5ac879ea12700a400b811ea11b012c845c0e30145421e19a833105360902841c59d210314fc5ed507f8c5a182416f907f09dd3f4e162810706123f4c0c45035a06a2c7a83fc377020a102a83ec43d0ad541ee22f907780aa014420550718a7a1592837c5890a4923762a088dca0d72ddc5e7506786fa2f545bbcb770d41410e1bf9042a0cb114c55c465f8b1217da2bbc5770cbd418e1bf837d1481417e0868472a0bb0c1c16c505b8056090282ac0b5018e0ae2829c153066541462bc857d0a3d3e765c28f9ca097152c2b55049845a20725b2cb6508f1410e0878fcb163d41067da86a0969f14c478249db89b215345a7439988b213041cc89da8eeb000c3ba503d858a0b6281acb5905c12e165c2856ca06741042b6502b8116096a814cb650e252f0620b8bc109dd40962a58534a03f105c5e08bcea03b18b416c901b860a17da80bc04d01554056153856a97d30dc45f45013860e1f127f5c0c7016a3faa808c08d082d403e2a58564a01b075c0468258a00b180416f47a38f4609027f5c2b916fd3f9e02680a49faf2d6416f4fcb8d421a8c30085ed1f760b7a7e1c01701493eee2ba84769f6b17b423c4fb38b322f6a7d7c1d50f3d3eb61bf8fc09f4f16cc28f4fa386d610e42024f9f8b362f6a7cec43d0ac13e460a984b69e8311542298ab29e6b0a8c2b44eb98c122c7a75ac0c506953a76014913693630e5c4d8478b80061e2a74dc291048d3a4e0138029048e031c89b4d61818603146b04e878052005c0924df986362eda6f9cfeb0d1536c623b8da38bda1a826bfc1cb037a13026b0c247005644da6aec38f1789356e21e855c96232c442394ce589b632f62d7851e992315345354c158a9a2aa25f5c02d05a611a62348596972711545c584b8971b370c23b4b8b9fc211c25c0c5790b852dfe21e85688f470a443d14b6f90923fac8634b4f8756143249cc37d1f811f5e1cc81e3084d1f1e429810f15611f166e184788f470a742b347a183860a64123479781e6049a3c3c29d0ab909f6068827c8e8f30545f547338e8e1cca3c2c59306611a5604186948d0f0f546d840d381a61a1a3bec45316dd1c5e29f856c8e1f07140ff470780723a1a328c1af0ca11b9e07c86e68a5301f42dd8081171a3edc5c5807f17022d3c5bf909b1726162c2c18528817f16ec2de817b005240cc0629137034e000205ec5bd017e02f400f85bb018244dc387470585960cba080c1a902011c0e2de87168dff107413385eb8a4617ac053466d809a07ba310c3b1080a117c1b2840a8bd7005400b8241018e101229cc07d00fe2122291c0b3016a0904015840489a71bf437f808100f601fc26987d70e0a14f43e281d704b218842f5841706fe0dec3d0878509561f62269c6fd0dfe1df4269853d0a72148c0f4808100fe01ec6c286ff081a3b9c33687d11e82010c1108cda8cdb01fc0408ee700f6361437f877d081a3cd433680e10432336a336c07b00fe02046c2807d1d4602a4053818b00863ae46fc814919b5148e29c86fd0dfe1df4040807b09f2148c0598241002a06f433680e31b4235fc1058d748cdb020403d87970dfe)) (q (ReplayFast.packedGroup 6 0x23d40858b93113229141be81d30181042e00e84b7094623d42618a63099e28ec54287b90f7a1eec456889b09ae43742de81cd0916124c26487110b3e2d245968549131e3f3c8b385a706aa0c1419c833f06562c5c0e9853107be01ac065915720d62b442228105021615d422b8637032a0bfc18080e11caa07d409648f58942007244dc4c31135239e2a485c29137226c51344cf803a12dc25190cd14f62abc2618aa507de124426484a10ed20ec41ce8a5106f63dec7688e711f020f4c09e8d0517b2384a25bc01d0946133c25b8aaf1262219e45c81d7094229c40868a2d133d12de26784b709ae0734433489d95b629cc1be80c10bd322ec0eb8932839b073486684a12216054c44e88ad123e263c2f48a62913b115425a868f0cf6351c1be896708ca23c2433c7a5039a43742648711156214fc7e78ff10ad20d5404c86a68bd7073456c84550916124c2508b2d14e2054c85544cf896e167c84081cd15622b6c2cf908108aa122c24984a1165a054c25a868f0cf6351c1be8a72896f28cc44184cf142228d429f85bd1692289c46f81d7094203041be89fc8183284c6a3401d803a12dc43385eb01822b2456c8ad3133d03063448b9306fe22b40608ab88d132a145418ad312e917ae433801d096e16f40b79087066a063c0c88015020a17ac24d84510afe170c87b854908e61a2433b8ac9133e1a0c2d28fc690cf007425b8867153622740a9816f154a45b4897489d94f6228c54d86190662421c19a818f03220d0400a802b12fe1a742f583a50262074c7248e4d081e392a433ca1110ce289c519889b97262812433c16f098e1f02344c16f1622152c0c88b270ad512de4ff8a0102a605bc25b81e9095a0e74238860f08aa1a248318b8a8d1311542568b930d1223d44b58307058a2d9a344c45522e9183e344886714ea226c47f89770c1e291a433c45b113a12d4347860910ce2c7c0e9885a913b116c25a868f10ce23cc1bd88e288e3227451d84711236297c0ea8b4e88e311c44528a7d121a075c75f8b5921e911c651d845308e241ac33e85d1163e075429888e6913b29dc550889d120225e4524860f83ae0b141839170896f27fc2de86690a9228040d2816f02a60c3c1ac82ed05d60d4c2b189d3020a073c7f185f7095a1f4c2d0898b096e11544e484b4896f1a243078a75148e0dec25b460f88b63f7c304860f163e1c7424283cd0a5a29324c5ca0914762a7c55a914513152a7e8208b1e94132a4c4bc8a9f149204c41d58b0e9403421c87e90f693ff27fc877816f02a612b4511868920c6351c33b868d1f9a28624ffd0ef02de054c50084ad1412281c5c989fe9413116c5048b9322e9282622d8b77128d28065008a088a1b0dfc060c45308e219f42e881d31d7d007686e850d003a45e45cc853f0e221344060843b084a14fc38880991f551c460b48710973300745cc910f95962ac456989a0973345e456d4ad388a616b40988b77090e054c342818f0cf22e6200ed0dd146a14fc00e8ff101321dac88790dd066206bc7d5401d82de2b4c00e9086a26716942d38984a21f05a47d54ff18a7e1ffe212843b0ffd2b4e0b78331066a3f2426284c701dd2a5e1878352945b0c245eb450da19a2b4c51684ad1552054c286868912f711548558a5716ee258a344ca971fc225ea286cad3145a43345548153095a16f4892850d08aa1a242d7913306fa41ac2958ac316ee2662554d0fd22151a262868455096216648878153215644ca286c4d71532293c2d2845b22de16bc60a8aa90a560eac7f8850d0bba1a228b7ca9908b625f42588599221e054c5bb514b89ae075c162914aa26729645bb89649fc3116c5bb4a2d8b7a44945168a3095af3f8425a4a2d95a616f48928ad708aa44cc2d784ad13f645bc516513395ae115425885bd224a16648878153095a27ec855c37d17172e2c25a4ad78b7a44945074ad38b7a44948559179226616bc2568ad715462adc5698a6108a645ba8bdc0b509a144ce551898d156e44cc8a7891ca2f305bc198833f068245da855c5bd215644945125177a1ba05bc8438fc9003a131406450aba19a05bc855910aa25f2ddc4bf496986fa2912433c4d70c1244f44338969225e25628bac4b50d1e19ec6a3837d16ee255a5cdc37b173545ce162917186f642725cdc531173528ee1bf8a3aa2df0df4295906a94770df451d516d88aa116c54d475980061d627f6c1bd1fd945ae27c8704a2d3022c0ca511ba236102a84ed09d05b13f5e0eb8fd7163d459e7e783589f231a3c356853b045a3e4419a51658b66165c6c5c4e11b15458e0b78330a2c30e24205515f80aa0e8489fc02b03d5182e2e4860a899f05bc267512d8c1218b417082d9020a15cc896840a839b43740b78619210e0cd427c81cc8daf1b5436b913f0d7d457685e88de899f133c3e0515b83aa247a25bcb1f07de1a6434684b6899b0d2c151829f0a4d119616285a70c2107360b78335039600ac198834108ca133424d81cd1f9210128acc53f0851455e1bf90411d7d40ae2398471020a13a4815819496230b2c30c833505de08b40828b1096ef16b45bb515596c611da87dd0fb0c51197632e82dea047408c75f4b7782622dda8a9c37f06fa290a8a8caad114225f452781d7058a0c2416c862f0ba214c438e514f858a0c2481451159b463afa5b3c10d16cd) (ReplayFast.packedGroup 6 0x2840f0864b1f7e0004813910a93173e64440898a92d725ac2b6498b82220bb24bdc1d1218d25de07e85968c9f14f43278af512d7038c5c282b892d30f441ee8cee9237122c2498fb091eb13042c982ea915313042c984dd09be0bbc44ec1110059226e18c82ea91030b34167802c8e230e3438848678c7a170a3c9c4030ad1193e32782690f26106c83e90b88f7715842b547b9854207f23c9c59b0a7a193c13487258b86159c31ec63d00011c4608d86888daf0a942e146a993660cec4aa416782ce063a344cbbb05de0b34016466d82360bc2327c53d0c1f166c26085eb8b16170a291ccf31e8e083c78e44b799d637f40a48ec0883b0c2c4aa420d934a0cec4a340f7841a08a41128215198903d607a80f70b2d0c5618a8f0f042e338218ac211044e331a161c33f0d5107d62d98520825b204c382403b89e20b6200ec03b0b7a00742ce85c3083a04b42a484a7093a12a418683150b2a0b0c0fa84b711722b644cf8ac903ae169c30744b7896e148c2f5864e83eb12a4186849d2262129c5ad816f185611145e48191023211fc7d182b701c207d419c868903ae0b6431486350cda267c5b98ac88cdb44cc336468991562264448837b0d1204c443746899ce632041e98e6e8cdb135c0eb86d72096171a18ac3150cda22e456c899f1592075c2d382c50c1d19b626b84b70a46193c0eb85eb058a25d41f7837b09de18247c8464f915622642ea886e8bd744cc0eb82d9213a18a41bd86831506042c4ba452394b6259c2ea8a44896f2a14456898f14c6075c8b9412d89521274253859d21021e2c29182c30bd612dc082864f060a04b456c899f1592169c08590a105b504b60968ada8c9f12dc2f5849d16b60d4c1a08688825b44cc26b82db0c5204b45654523895212748bc852311722b644cf8ac903ae169c16283090c1f428c0854523895216748408adb09ae12a424e859d210244cc4d08acb058a042c22d864e883b00ec2de801d0b3a170c20e860f0a922d6c253849d095244c449888610e4a245c46688f111fa04c41bd85d5123e117c0b78c2b062a13142228bc903221c4423f82d11f9e148c3368e491cc2092c72d45d58b5a116c1f785d50215183e2ce9081095224ca2f5c595136205bc2f54535879e0542222c16f09350c5622f816f210e00ac3c9849a807700742ce8535210212a420e849d094e457401d859505860c54222840b06ee30ac46f860f02a61ee484e8a328f73075c45588ad1fc221ba307c3330c1e064a222c31500760074254849d094e1e2c2ce8535210204642228b5b03ea05a4344c4d1087610fc344444582de1b940fa4315807600742ce853521021ee41948bc88077107400e84a922ba0c5424e91310b3a14d484084a70076063c0b4816f08a206542228be508e100ee20e801d0952457424e847d00760cc4197816902de237c228912d0d5a28cc27c822d003a16742de912309a2152c063843f0a4e09042da81c88077007420e84a922ba0c542ce853521020c74877816902de0cac1a580c7052a0a8c14f83b1007628ca0fac19103ea3f523dcc0b301620d2a362c8b503ae24b22f5c5950dca447424d4535803a12a451a403b82fe062c0f485350bd600ea344c5930b2a046423f83752195183e0278b2f074202cc82d45eba2b60fbc0e988988a6b3b9477d85331de906d61b183c280773c640da803a89ff135c29a44b78b2a431488d4471996a391c0a18ea888a3075446f441d803a16f424e82cb02360bbc30c815302d205bc20e914d16921144841844488a306542a4841f0816114456589a116ee2b6a22bc52b15d111160ca804d032a45ec053441d803a0b2c08d82ed039b12a418c410b88b63f1a00ec01d0586160416982cb021607348408445083a115c23888b9151e2b644cf81d706fe351c340860120b911c626b847108aa12dc25084cf01822de40eb85a710dd133e1bf8968896f115426b84b722662de225bc37f0d1111c64568a85131e075c1bf83072139115e47e8931119a247c1bf84d708aa169c5bc444591462abc53d890b12fe075c26b841d154a0fbc22284a114a20dec7eb8bc1020a45a2222ca9b22da1b1220ec16f2215073600e810b0b0216f40e688e683eb02cc05341cd859607345588aeb0986128444e41cd8b020b0c2ca85bd0b862ac40fa8aeb09ae44cc56d916d09fa13fc33b85f108e604140c781530969042e251810b095a0e7416582d3039a442c0f4815302de11c43078455096a1a3c33d905e86030c442fb41cd821612b41ce82cb05a60b0c88581e902a605bc238860f0602115426b912b1fb9042e251858121020b2c169810b039a2aa42568153065205bc1a98305155a0c044bd8a5f03aa0f7e0868bd68603244c4648ad3123507360858581210228c2085c58121020b2c16982c302162aa42568153065205bc1a98355060a0a9c0e6830107be115420e88a916ee21b220ec5890586075c80e82d90c3a18bc31885d10bda40ac38e43df83aa42741be8a608603247448a8ad3119507368a889088217160484082cb0586042c18083df095a073444081d701820df44fd43df923a12b444089f306fa04347eb43018b7a19a42ca81f582de107424d41cd88aa135c48a88ef119616b48a3412d88b613f2085c5812102283a00ec01d0946133c0858a330bd6219c2cf89308217133c00e84b70946))) (q (q (ReplayFast.packedGroup 6 0x35460c381811aa1371e7a885091e2526b64d6833b129d0a7614e82469ad735ac79585051e5d35ae28485071f0935666ac8185030235aa6accd59030e3a326c0cd811a61359e6b38d249b7b005c0384db59b8a060c6ea4d819bae060c6e34d679b7a060c6e64d559ace06046aa486b83a2074c493485590aa23140e8886a90ab07540e98854990f2b942968ae898e314c45724c5b8f961c2c0eb8728971f2e3c0644b23841e360230fc2e906b103b623f80ec8c0f0a8c2ae444b85d2187a11fc38d0a91066601283a082c3072411f40ed9b6a3fcc62d813d1bf612742ce87911916033c64381b7190610bc076819918e2058464284110e0e17942e4844a82c32c8c21d84bf02c103b601c80cf0362181c81f9085012210342088c850876058425884bf01da31c2825c027027137ee0a48db5893a316c25384a9209637ec3c88c8b1b6937ee7f98c5b094e12a482587911bf5412e0458195105d36e60a18db8a06712c40bb502b817e067a62dcff30b3a129c254847f2056316c539902d8a8214fc448808d1489316e7f9879108fe12740c1818718b606946da8dfb98d637ec636502b830e06cc2e14db58286308c1e98db49c1f004c7074c5b9b8e37241e98c5a86470b241914ff993ae1c1418b4daf835205d2645c1ad0275318e0a58c8a83c736bc0f18c62991730c46454ff38092129c7ff4ff180fe01f46a94e0f80520e826f8c04907ce01c22dcc4150e0e01042dc85e49bcb37c46f2820b1c1d3fae02381ed03ce151424041c383860a648264fe38e46011c0598fa081fb3b9410080fd018604d27f0c04502493f7e21c836b00d93f761108c608abf0a5c888855e8aef0d9487543b38a0a0ecc2bb85529faf15041394fd581e204e27e3c2a104013e7e0d5813a985304346144f9185861c144eb8350912b043c3ce46c38d862262216c42d089121e602a81ee8d8712a42568879110a14bc2988895112e1b0c4494e258d0a0ddc7124f818cbe0baa43cc89910f22e447c0487991320c3c43c4f81912a14bc44c84ad11093dee27083bd0a490dce2c8849b06e643aa730c4d70ba2177c73084ec9e8f16ec5a44f4380aa284a77dc50b0a0e3d8277ac53f0a8e0aea776c18b02ed3b9e2b185c29dcb3fcc0ff4daf8292050c6d74ed183aa4272732ce651b823abc3438e849d5304fc09e8cac8d570b1c27e469b8d361aac3cf8e61a246073c11682728f7316742cb847d05dd146e28d87b88faf151c3eb49e38a86278a34ac1af0d290e9e2a283a69cb70ac415580c89cab15145ed4e4d80a63efc0904e4b808a01c26bfc45b02b612d2670c053073d328e819856498f7030c062855c98cb0214044849a986f0a842b34be181c2029a5c5c4dd071a120233fc9f70a9a27e20f1c149027a31ea0edc45508ed044e089867f03c607840ed8b8a8e230e6c38848b7881200020f1c8b722ba22dc18d867f022614f42cd81db1716078c7ff86d697af06540c880f313992e4e0298124971714f413b8d7f0559262e016816b21a90ab613b8279055a091a392c1e5131519fe08988b70e4a0c145c9853d0b362f6c2e1858f0b7602f487c82ed05d63ffc08881dd0cfe00045c58a1308512e4e45b915d0e4919fe33f88b284a708bc12947258a7a1c94718859b02262e4a5cccc31194630dc6324b9397b628b42e147258b3614f45ed88b702261c94214842507163fac89d8b49110628cc46f8a2f136613642a6822f12f62f8429b47258e4a14f42cd8af6916722cc14447258a7a22dc5c5859b17b6170c000867f0e492e2e1d8905508352dfe1c68461081511a62d9846896f30214043833496ef35d4776824d1dcd2d9e201856a942702245094b4f835e0cc2593c2891166000258bc0af01720ae2588c11102da064a587c52703ea0fca121c291048520162e1880503211b0e29e86c295a30a4411f4ab5845e0c82361ce310d8636b2554c0491ffd2a867a18d9304a23bca54fc0c320591b0e02a8ff9073d19fe33f86c294eb14f426048b7822614f42cd85c30322065445b90a91269034e01e80d2916f166c2e1858b17b628b445b842694bf06f412248b78322065445b90a90c2a0d4a526c30b14930c344664a3b85960bb2518c1a7068d28b605e8191032a021445b80f32152014c0008a1386ca00b2504c5930981280620484dd06ca109a4d2c2b304f1044e29e859b0106044c4d281db1402170c05e84af099613247e7835521ae15a2500c53d0b36046c2e1858d0b1e102c87c82ef072a078487280a6934b14f44d2860e93ff162c26049a5809a2694182811317ca14f42cd85c30b7630d41ac81e7005640846cf479381c61e4a4e4c2b304e60d544d8c29b048d26965f2853d0b36170c18b82a4916f00ac01385bb068e409c06285eba2760002089c1db02262f9429e859b0bd6170c2c58427116e044417481f1054a1da40a281b6916f06cc0f8818f116e04f40db464f816245ea2f5c1130a7a166c32785eb084d193e32781130a7a01340f384df090125ae15185608c9f14f42cd80a10c9e170c2dd8409068a0002433d16d20ca2a92327c0a1022638c45f2853d0b361374213826304d2170c2dd82370836219c19e83c70a6628ca20dcb7f0761076e29e8f9e8227013c041853d0b36193c6d6896b012e076c134864b0836159c05e8993071a155c01680c90226059a20dc41b0b36) (ReplayFast.packedGroup 6 0x394034473b81ca01d2398c01500560e8a385c11b21891bce22a810908e51abe04180870d5d1b96008802303d91a465768b7a89670fbc34884b28d6b14fc2b24649842e089c6f641578e0602e40578156857316bc80d41ef849e09346f04019803202ec01281ef094612b41df41ef80320ae43ef86b503de1c2c398879b010e1f6c041808516b61bec04686490eae08bc6a9815b0dca1efa324c0b900462de42c485930c9107be3ef87310f361ad438580870fb6006404480830022008c5ad86fb011a1b943df83ef1b0a2cc4117875715da2f6c29e856318b607bc5bb46e58e621e6c5ad86fb011a0ea40448083010e1b942618c650f521ed42ca85a516f21d5c1178d871b0a103c79546b58d6a1f7a324d04d0a410ae605d87d50fbe14b43e582338a7a328a118c5890b26147a0f3cec10286398a0acc5ad02622d02018c3d51b81006615c80190061055e2ad866882ab1d346dd40799ac63a040c28dca803301e400c80890046021465881550eca3e3c24d41558a0614b429780bb01721584256877f20e21e2203ccb7b003202dc05d80af01722e3c00880870046021457690cf1a9616242fb834f00f2079c066c217044e088476d407995da020c0088087004609c43a981ec80632d6c15c8217044208a4018875715da1ca4867874306720b142d3864880631f6c15c8229042e02e4011904d0061015e4bd815904a500c618e86fb057200c42b7876e8063015c044808300f2021c0428f191af63a6478b8f0b019a00c40aa815708660d841188233206d1ad65a3876e876714246894337830a359215cc3b3057202ec05c80b7003202bc5c78bfb161616bc19b874485731bcc1d986b5017202bc00880870046021415e82b90a7a2dec576833503ce282235ac6f30d6a021c042873b16f6433c19a834f0f8616242fb87d48e770ecc5d486b5017602e43b783010e7615843e1912e8de71ad437947859ada36023a9c083010e1e12379cc1b0f620ecc05d8083010a25ac3e1912f0ea62d6c10886f31896324c0c18ca098371ec405c8023209a2c2e05c80b7010e02143c18d4a8f9f320c3e78c450496312a3e7c24d049e32ca3d8cc990ede0ecc35a8c990f621d943e1c0b90176158401181fd0f8644c23d8c0bb017233943d8853d0ab91f0e28487528f63136c2d785250e4636b23c2c54504e91e0e2c48ece866f021c04283370f0a41ba3a2c0b9016e0d3464c876e87671ad41d947379992082c65b46bd983632ba1d9c7450f8602dc010801100461d4c28487d50e6e1e0c3e786bd15da04d40f683b30262082c63a46bd817202dc1a686bc8f0702e405d85608ea702e405d85610172008c0fe8089199a021c6268cd10a0a1f3a3a7cb0b18f10ece2848089004a004404387b1094a127c3c183a3079a335c6828d0b050a10cc1b0853307651cee2c480b9004607f405b8087010a352c19b86bd0e761f3c3a985090676332235ec6bd0172008c0fe80bb010e15846208c49189a142439b833b0e9d3136661853319a1312666a85331a01310605c802303fa022467d8c85199a35ac17d87368e8b02e405b8087010a1d1462085891a9531063a280b9016e021c0428c410b26352a620c0b900464134292478d88fe0e8a3a2c7c30e8a1e323b9d069075d1d166268cb10dca1d1462080870112336c0418c49004a004425683a30ee6335a620ccb10dca022404180250022021418f8c41193612b41d18c970ee7108c34387728e8b32c43728089004a00440438085095a0e8c24d85950d0e0cdc3a24cb1817602dc25184d0989b022467d8083189a009400884ad09520e8c3438cf708461dce20987729933433c5bd478d8f961f7c298905d0f192bb6043808515d9320e6248cb104a2334a3e1c7c319061f6c0438cd9011234342998d130f9602ec05c855d0e6241743cd914d0f1a0dec6814c838b5e17dc2d780b9010e008c042904d0a4a164c64183350add320e05c8023209a332c0428c99010e336405b8021066a04d41a18c8319f20c7c89c47c3a28e1f0a8a6c02500221e6c1d283ef0dca1efa82ec02500221cc482e83e8a28f02ec05c80230ac207f4898cd130a0e332a3e1c7d50f8602dc01085310f06129409b87b1190604c439b512f810e33640448d0d1a2614cc3ed8ce50f9d0e662a18398a1ab150c2404e7b8a8219a24f1c3951cf6278a6d7cdaf093505ce016817321a944b613b80e3014939562cd8e54a1fb166c2cf90fca23f096c88f84eea257001c1ac511d92160dfc47e511b8b022de45bd510b984e148287ec26903d143de18d8c16a07313240644653a072194a87ac5990b3a167c52888f121df043c417464d8092193286ec83b021a1fe2370c1050b3a167c37050d7821a23c2370d0c50dc1433616390b9845e0c92287c5ab0a1d42ae7e38f7d0acd428e2ce85c289770a7c803904d038a0baa1b8c371097644da07ac0f500593a3e747849a8cdf005433750a1809602aa83ec29f05e941ae015904ca0cb0b3417550638a8a07846d6505f8a8a13025a7c1a9169d3c460fb82c905fd30b67888c2d197d3c46788820f04123bba788cee104323c4282ec3a5094e0e8282dc59f06353f6e24782f49f0b167457b4be180862f82797c5eb06ca0002795cfc11d13114c7ed4dfb86760b2419046078886181a6aacdfb1aaa06147444e8d8a8611626fdc1871aa9)) (q (ReplayFast.packedGroup 6 0x4ac699867306c21dca074cd370166039469480e91a4a086c3918d2281d334dc05a80b3003203a200dcd370032006c69281c5016602d407441c59a6e006c0028d390032017c0cb80591f5234a206ec1651a62001469c8d370032065c13f8d351a66037421783d106c20ebc8348673088e37c4589401b800a3f1c69c40059a6e006402f801b000a140c28385051a4a34c41018d271a6a037421881c51a46011c0dd8b2b005a02cc1ad836306d6071c6978d3307921ed20e2cd37000a141469885071a4a140c10280b3038a07f2102cd37000a140c2828d311a6a141c69282031a4e00640cb81c707920f8c69782050872309c10d8d28838f01c45808b0a800b34d40b28d311a6e0014694873b02ca34c469b80051a520f4406e83e71a5e068c8348673050e071a0b2c43f1a6e006402f801b163a2c6c1428d290422086c1128d251a4634ac02381bb005a0d8c1b6836f1fd60b8c0b242859a6e00640cb80e5184e2d2c692427f887a0a5c58441b9808e3ffa0d1c42f0796195a095c42f0c4e113202dc01b032e2dec690401b825634c45a6805b1a3a004c00d8d291a42050c7dc8c3e8037006c02cc6b91a49006e690827f03720a64693807f00360a4c694856700b6347414f8d2d0346004c0a18059187e2fe47ff42398962193a0dcc02703fd04ae009812b187e0f947ff412b8a32016e02d812b1a520a4c6928b4b051630fa0b2c27b03fd04ae0958c3f044e34da095c05b01661ada07cc4b1226d016e02d90611a59016e02d844304fe34940108d3701d3065c10882171a522c2461f405b80b6037469a405b9a7203e468f81a1067209fc692805b00fa03ec00d80e90052009c1428d2703720c7c14682390a6634cc2a9812b0bfa05942589020851b01f400d80e90c2e41e42fe8f9b02ca10dc21a84b11a623edc69942858662091a13dc5150a3a165a00dc01b04f609fe013904c803709ec00d8021004e065c692828d04fe0a1469c8d291a4e0d7c12089890ab90d7e692828d088634e2102c4311a661ec4102853306be0fda143cd2f1a620d74217805d01120f2406e81970876172c69c8d2107d2017c0728b09184e275c14a8d251a4e34b4285819d0ee60a1a2e5c43b032e0a5c58483e8840b03740e3cd330f6210b20cbc5cb187e065c69881c71a4a02c41f280ad0e76348c1028d2881bb037469043ad837a0974120428b842e34da0d6c3cb0759065e0cb81ad1a39065e69a842f038e349402d81971a4203740d781a91a5a347c145807d20da41a40a18c3f17320f241f38d370cb234ba5ccc0b100e92e3e0e482468b9706b428ccb991a41071e0e385cb187d071e5c780c3163a2c6c0e38d390402037c28c8fda971f030c82680b1002a3e846908b99187d172e05880c317e9071e69b854b0186085c6928b8f1a3a413410080df038e12647d34553886234d2036c44100d903ae0d5813681bf412c82640598a0634d414c8d2700fe0a4c69482a11a72016413d80c70186037c21890911f36172c81f85530a6634cc26884b1097e347c075831f02c92fe6241850307920edc698805d216d2e660a18d1c92ef04dc07d8976971f050c6904b7b828604d468e4b7787ca039a584c05f01ca0322140c19d05021812143c07f050e41b2582c3671611189e1e58d2f0092189a0e2cb1b163a005401581c7038a0f9443883bf016a01c2226c0df08990dc621d83708d73084469b462787923ffa2b3c0db1a410aa629f8566800b10bc02e83d10422086c6928d23200e3484696819d05522c140028bf88553189c10d8d231a42084469290071a5a067406f828305520924217805d20d241b403f84f91a4d189e1e880df085e1ae43134b4d885e34d25a5cd370416001c6914b4780a204824d5cd55169525364a6833b135521c624b848d0b2d218e431833b10e12cc60588fa090b7216c127824b1a81216e69d824d1c891f96508881f021e237a3f0c85b0fca04343f0485b820e042442d44b388b612ca591cda5029e051c71a4a09962638523d8c7b11c3a104c69a47b1882a103c69947578b32167c159831b0eae28245cf47578f620acc3b287570b3a167c7f082b316462cc42cc859f22ba2dac09e8b4c96631d5c3b44b238b32416a585c017078128262cc859f056645723d8c7b10b32167c159831b22ba088460b47d580aa0e923e1c5990b3e0c6c8ae8bb68f6b103c3df853307ef19c41fc83f68f630acc3da87b08f7f103c21647b58eae0acc2cc859f0f6a053c6fc47b58b3a167c0a489cd0efd1ec62cc859f063645745cf476f81061b9413b47578b32167c159831b0b3e1664159915d0ede1d5c0788b6b0f37050c5cf47578ede0acc2cf85990ead1dfe2cc859f063645745a6476f80260ad41598fa10ecb16642cf831b22ba2c1a3abc31b22ba2e7c0a48b4c843f087c77c8f1d041233ca10fc21f042e082c65a421f9dba0884663421d843a3b841148cae843b087410f8cce8a470cd40d3832e862b0c542918c4b0422311a291c217044e35e218acd8f1646315207bc0f7062a148a3a3c747183232b23a9c20b042e33023a6c74d0d7b1af4753821719391d3671e8c251d6d1af6110820b193d1926600864918de083c6fa40ff81fe05d2324c64904223182066cc2d0e9a033435e474d985a086c110820b19891d166188b9918c631740a08c728e870f4c1e58d0880d3) (q (ReplayFast.packedGroup 6 0xc3bc8453032e1cb409885ad025e08f60828b6c832f12a40018759061e128c25687790eea1cb40cb823c8e7f1e2c032805f0942129c3d987a507d2114c1bb8fc10cee1a0c2d2848702621cfa35ec6bd1d5a32b41048eb6862b1d1c0c383149a4316542054d1f814e063268ec10d1f760b6a689c0a10a8e09e2686c5450cd1342e08d8d05881616541764b23964633b2680cb2319020514653476b8a822d223acc76b095a1d6267dc45f080d0cb62cb832d02c133d667a8ae10a6229b267ac52f0a5a29a23a1c7431a323a147c34cdb9e1a084c66e4cd98b2616242c785950a4a4424118429b80aa1b6a07dc29b01f5335e21c86528e873abc3a18d1099ab16142154beb816a029a31cc59b0b7a42d45f541558c720c0a03cc07902a9334e669818503063762669c005030235ba638c5c10ac901e603c81870302353a329cc7114e50e0e1d1839f0a8636b20d1c415007a0f2c1ae81a30ca60e0a664c1c30e09331603f807b01023612661c10922ad2e5e7c6840a88db0a84826446b8b76165c236846b00592c065cb8b011a92105473e4cb388861342658c1ad0ece024a3cac0870f290ca60d3832901fd03d602f804501e907be0f78004995f0d1486587c0993706ac1a98a9e993315b421280e31839325e0d4843b1fea00a489d4c938b12164c2904c1d884a30742104c8fa12618825ffcbff0bed0666008819886930d2414a8f34990b008408f480b90160cec3fd4bff860a2ffc7f44b63a1ba0424083890a945b376c7548e3c86d70b1c1b549c79bfa3b0409e8e628f4311e45b18c0681f716242c0858f0b2a2e3a075c0fb01d50a762c985890b1e16540e487a1053a1482242c45b0909055e18781568e870f443a144e78b7a28b2219c543138d0076273801c87eb10cc1fa41ad885e06b2641c5471e8d097e12f90da98f3098c7f6427f811209fa639c0832281319629f842098c70acc7eb4c338b663dea4d2c54113492e9603d8ff0875316ec2218ba51f6e00040058297186600641d48401035e2c2262ecff501e602fc05e8085005217ac0ca8295225127262a089c8855b1504156410b8b4a042a62dc36306da102a625c0511fdd312625f9020988f0a7c1004c458a82428a288c5310b5a0eac26a81f70a2116ae2d58f10988306f414e421d8a820acc10e89a4987f16bc6728bfb1b5a0a843914c318266096a5aac09701cd24e60a9849a9263136c5fd851f05422e62497c2c916e5248e14b8b989227151c8514907820a44d242ec85d125d23ee2a38bda91db135428748c986fe23247d6485d9262128c42e48c996aa19f242ec913095212b448388ed08a62174464867712723f0449183771c6123262d28683090e04c4464485d90ba15942218ca290bb14f429f8541124623ec42e8c31122624c425688ed0952241c49c867d0ba22e6a618c4a3126130b6574854d15d5079e0f38cea984f3b24735814319e92fe60e881d312492d5e089838f19cd275e23f89d68f1b014c3c648499092216c69f487397f221944398b5710b20b14082830921a618a431a8c2586762dca439c873111e2d5c2cc8c25210230647c9801d1115309625481229837080414f832e9833014c23f8fbf0249301e16382de98030754296909705c12fe6251888897eb3ac47298143198d2c6e2ec8b1a96af21dc5a5c30f1f011afe16486be8e9710bc224421d83d207b42a09002840f08741034651888606bc0c880850ca206540798b5716961d2c2cf859d0c0e3f3c7f080e69733110c2ae474b96ae2d2c15181af0322065407990a9010a110c1a6816f065213444b58bdb0b661d2c245859694f3454c527837b14f12d5e0c881af0546110c5ab834d09462dee0b784d096af06bc15184430f1612845a6c4d102de0d324b5c44312d51d2e6c5874b008a158c0734b4b96b61a9a58ec49519152066083810d10312c6e26a85a90a0100ee163803a96270e3c746435f88760d7a585cd0708223412580cb971ce1275e0298e8707452126045885b1c86094472c4839861625123fbc6cb077d1ed600a802702411dce013802b04fa0e641d1475381e6064235cc8e106fe238a34bc1170222362a32fc0530d2d196617489cc8caf043c3e246278322012c0c746178a6e2d5c19045fd8a823e122e5c9af03c207f20bbc0f302ed159e02580a48aa7197c176451d8d960f0a10fc59f0bee0b8c2cb421d843e085410e451994e6115e22b8ae4840f087c10e8213040e32fa28ac02b0489142e013801303d513ae4d7842a889b11347988f090412346a226c75319a20884771435b822e0d6a223c37f1da110e62a082b30ad910de44082ee87ef10ac2c982ee876f0dfc2754397872e102a1c9c4db07250dae0ea8af286c30edc5fd435f86ca44da1adc1df00b50a6614c8109021a1fda14cc839020e2422146c28d106a041c480428d821204343f940dd81ba363c6bb824b1b110a2e429810712650a1e0d48346850b166c647422585660d42102c2cf022228820fec545084d071e1178dfa838b054c4244197858a40a20b2c1df023a0bba095c5bd214503a60798eec81bb037479b824f1ddd0376128824d1dd1016e16582ee80b30a44603401b8386274c13b4005800a016c61f40058036140c074800501ba34a2002cd3501d2006c28181651a62001469c8d370032017c0cb842f07a2016415080c9087a) (ReplayFast.packedGroup 6 0x9da021c043008a065269bc2c31a7d1dce5768d36850300543b940db81b60a020b9d0cf02e5172e5d485ca8e4b1c947a14fc780a61a927ddcfd502720b3c17647118e161c4204fc09f00a610a27d5cf7519fe0f3c7b84f9d87e60002732c59505ca3e72731ce631cca10121d2c05307493ea62cf81652231000e17480029f4f16547ced161072f0b343d9839711013e6e19d892e8ea71d4c0ca4f9983ba358a7c8c36108da438a7c7c2c921713e3614a90d88d0f046c05e840b03ca1a1a741c16f0f8134a676082c184d20b021b6c02b06da34a26b3cf9f06a50e4e0f283929aa316542c482f51925302e6058c09001d33662cf8bda82e305c42ca8b4e82e305c424d496b8b02336219bcd671aa20cdc74146ef9a6215aa1c3c38719cd0e464b5856a86531154377405f805600a400b81eb00bd04a619481a702520bb21c2c11b1a160bb41c8838511013dee0d783529eb308441294f4385d60bc408b88809e6f1e2c44082ec9e6b02cc05880b51e570d346a74b4785d60bb42858b469e23030c1208eec9ac70b346b14f0da1da34a2776c3410e093b8e00b80a29dc315c42774edd858a2d921b0c5b306c12d960878b649a57031c826468783ba34aa31fc3390c7d11762ce845c806300c43438d0307ae343a4b4c96919e20f547af4edb81e61f02768c8b306a931ee63d834c9d9f054c893412d81860d040964ea79aaa148227ac59b09ea3a9a764c38b21a93b06026805103292fee26d8bfb06c642ba75cc10d1b861c4a498c93121cd3ade00c842b07ee137426f87b29d5f030c742c0b1057924c63c8893098871e141ea83d1188631b231ec53d0b361ad438b8e851f3a0acc31e869e9d0b1c5c15986b50b3638c4870855507161a7c74285ea9cb3396400043e387c63f8c5fd406d80da1592753c47b0b2d3a3e0dc8aa908b13a1629e85bd22760d2457a842504d22a7a5eec6b50a7e2f7464c4d278b7a349a740c5bd00c92f762a58bdc9cfb00ac00b81ea9ce3004c0534e658876398e22f8e8e9cb71a9c2b54e599b3e22ca721c5c10ad937e60d28ec29bb7167c84c916a8f6704743d94da59cce050c6784d6f84e6376c13a4c4f8eae2a7a330c45f0cc12d066d290d28f67045401646618b3a16ec83d866088cf119c6a9461181e6048212bca7312ce27f4721882f138a0b2419d85a714d2095c3088a630bfa12744488a5b02621ecc4788309168241223d9c9c504ae20bc3088a630bfa224422f85bb169240b4538822f1bf6191409985df1bf20962308c2c90676056c24e8a5b08b6191a12bc82f05920cec528825711e21ecc30888911ade0b7c31490950d1608bc538461184ae23c4184861114c616ec2a085c30afe095c47882c9067622543149095217e1a2c0a9822d0936318c1f581cf189e29c212bc61114c616ec164833b16921dac816889114e208bc26b8dfb0c2e19142a58133202a095a308c2c90b4e056c22a90bf0c86184426b8a709c8727f453989c514d238d472183169c8b11548aa90d29c870c144b3833b1c86294408d849d031e296c0a9892f0c6e190485f4e4394e2135c18282c90676169c72186430c1a1844497845514b6130c5314e4394e242fc6fd8153045a08bc0c7889105d2318a71ec53f1e8d38d61ac904506a5387605081909bf3073c40e8bbb07d636ba6f6c9450676268a647cc8f21d5376e02681ec9b9704c411381509b8307dc51f4c4f85b218bc2ef8c4f11b924e61f589389b77434c22d8da582b643ea22ec45d1aa53666117881c9b2f0b8c5824463881604bc231846103be07640164d959c1e2c126c7c19518a7013c3e84c5183a2074c474441196021de40a38d8f081f3144208840f1b2931467ac84151b2d1de63bc8c53081e10546284d8f9b323d942098f5a9b170c3488b4d89852e0d526c3ca3106a9360618b83589af33ae43214d6f9ade23c26bbc0e3057d35be0eb88909adb2f940ca4d6b834e063a6b2c1f71be9358e3da82ee972f038c054400380062e5a3cac0030f2911ae001846a8c73000c31c4c4b8006312a657c003195d13ae00184ea886f000c21b45cb8006172a3b9c0030ee535560018d8a9aa7000c8b2469780061a5a6a7c0031fa12c160018b049a93000c7a14d41800640e20b9c00302e526be00189ae9a7f000c7fc4d398006396a69bc0031f21262e001898a9153000c4544a138006284a392c0030e490b0e00182c29103000c440471180061c42344c0030d1134d600191669a67000c865439980060e621c3c003070d03be00180ee9313000c4c446a780061a9a698c0031f9d34be0018faa9a5b000c7cc40c980060322016c003005934ae0018f8c9a53000c7c74d27801e0072692c5471691348e47d801c9a430dfc4104c4f8a9613fa5b6c5470cd12c2e15b856c93c3368c5b8432382b61bcc4f0832291eb151c0508276913b02ac5d7804b0815133e52884cf14d1047e16982cb023d1ece8778a508f4b0dfc4f7478d8a8610a23c5c003022e22723bccb0b189d1dd6644814f1c791d660a3814519591cfe0f0854511e91cf62a18b48832f14fc851412f9a420bba05ec11b1a422502032c53f1691017e09082ee803f04246d54003800612b439f40038e7a02f485d819700060c14032805f003e04bc3c68e648e7b1cf418580028e5b023412d419780060c2c39640038e7e128c25684a90eea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ee6c48cc6806b03ec11f8229006a11fc36d82ed0b1e42ea01ac23f01f608a46828bad05ce045408e8c550d223eec2cf84a908fa0e3401a821306b100d685d803512cd084e157881322b231540f58257038216f46258ee7042616d21c6c38d06a222cc85d8e7d006242b42b5438d871a39f485d82f90702002c1e58400871b34f462a8d9f1dce00c466683c2854742ec1c68179003234b211fc0fb04520a8c02a847f05da1a442c78881072e08fc5a442a38452341423e84a901f62eb41738c551a9a0774151840f14e510461858966881f1f4c01842a381f61dcc1148d4d0f1a3eec682811d0b3e136c24085bf0b2e355c1098517081e356c14b82a306a1103e1ba873f166e03da109cb0f0822084c4cc840f1489355e2cf80fb1a9a136c24085bf155a00c41f9851304262baa3b9c241048a02cc06180c70ee5353632981791692152421183f3173133462df848098fb0a5415e4bad85e60d621d9ce3707652d2e018841104262eb46fc8c7d12c110462088a408db7015423f86da81f708a466882eb07f60bc42c780fb050a2d2c12b847f15fe00c207dccd105d60b3407d83590b26162415581fb0f071e0c8574cd1845233440f0859f095233d40bc85c304d60d6269ec3f3006132466488a6e8e7f220439f4cd186b207842cf82b304d62e443298d568a0f3904728824f1a79141628285070a123d8a282cf170a0a3c7a665ce7f1cea10546a643b38766332c2828cd09c6f1dd40a781471c6e14247154df9984e3bec5fa4dc1816602c415b871a9b133c5c1e98f1a9a2f3e7c6fc4cdd8062095a114c229169612ba66dc2af069e09041974ca383f6413c1aa405f85ca014c02f83a2844b014c1d140fb98c6089407d82ea845306e4114830f095d08a61148fbb0e8908a611482e905ce30d41a98b471d9214f42578b91158e328a666c5270aca14f421f81eb00560efa656c3f31b3d0ece28383b2989701447d88597189613740f54c7d884626642078dc08eeb1d643ba4229895e0c3c7c084af061e08a42fb85891fae2d1a114c1df095e0c3c2cf85f70b06162411482ec98f710a41d84c5593a6401c1a84c4d8746349489f4c158052005c090478399261e0c1dd855c973300c4539474384ba43a2114c12101e61d0a109c21304511d0e2e183591d2e09ac74242298e0608543a142138452084c66d8f310a663cb23a7c2a318f51d0e6268ccc806300c43a142f78e9e051417b8c9e95e3014c02a82f08e07345c66e85331a3515be576856e825316442c38f0c81bf30b42264003825212a45788be70b3e037c00181790e862d241cd812f023a0b943e990e70e860fcc0bc847d0a2609ec22680cd0e0609840358d170a663372381c5492116108a1cdc2e90816316c2c3859107860efc85780c70e45000e00c86531d6e07740f2800281bf2f9c1cd858d0b06162c2c780bf02f20e04381847f0ca60f44177838d05fa34b41e183bf215e040c06380de873726745a4847f17320e341cd84f70d112e665f3847f08f62d242cf865317320bbc02d858912d615bc7728e650a92305413680cc982b03b461685591f120f4c7c54b9997ce2d2460a8b991a4a09bc135819901ce0d5435390070a4d2e6602a80730a4e181c6c48b98982b0b8c60a8d250b6a3ea260ac05508f6167c0f585b51f6103b665680ed18a92f9e5ec81b9155204ba5eac38105f20f2c17e4af192d220fc4ce8aad955a2bc41ee83d719d92bc667983d91eb926761b18692872f11fc1c483968d131a2402d856e93333da47b285331e7525a65ec81b905e1212e4e981fb05d62f9c178483f92d233cc7b383d31ec11cfe3d982ec825304a42574613821208aa094c129105a259452c877d149d04a65788129107e04243098abd0a6208aa309c30f0e7d08ae1be904117a904a61878fbb0252201c0988b910ab2212c2a68e6a82532bc41878fbb174219f43098a9706b204a414a87b517b241345fa822b17221564613850700d63a6c4cc422b861e0d6415384531f76419c0358c7d045604c40e7899507f626747424af195320c3c7dd897d02622e442ac8c151cd52b1e063908e82532a5c0948358909f213c2568aea825328ec178812905e626aa427c84f15d52ab67b38cf107b63d6a4cecaf103c23f1c178484f894612a44ce8aad158e29bc4278453026211cc7f5c6810be63f6e03581508e7f1cfc7ebcec91d0b0d641a99019052a3a127e8c5bb050932be1ca8686975315c423b450f89b21534287476f8a82021c3b747a586f61e92566c1f71599262e4c58caf00592dfe5bf812f07361a2221bc1d9086d05965d481e102ca28845bf839b11010e661938d2d07310e5e1cb82ec85371c9414d4fcf83aa40f274dc13118f91c96685870b071a1c9213bc2771d3609e27cccbe517b20652764cf9905960fec51d908703ca1842657c16b1ad632ba664d0071991347e2dd876a853719b408d829b1a15215e0ea81d310ad22a62538bd8909f042442744898096184223ac475091113065d485450982164c4544535821204343f844758a6a11d2454d0f91151172e09d81a51faa02c468f41678272059c09d41659776172c0fe859302c90e5e2ca8396890b1694242429d8b020a72140c02305010e6619383988e231c44343c70b0d0d0e1638583848f5b0c243d6432789ba3b2207dc32701f534fe2df82790066) (ReplayFast.packedGroup 6 0x335c17d816500050bee12b805b0e0a3b0c52289670ace070c3738ccb0e9a0e340a182fa862b0c3c001831502ca29ca1b2c29305e90c56001816502f6000c1878257059612746b18cda8453159486041a789961324698407980f232320bdc22902f605e41448355200e084411a417b82f61cf40d342f785ee28b20d3c17b04520ba4171856f061e000c2cf849d1a4a069c28584910926246c582803085ef05246dc41c9839231ba0d3c25719920bda0bdc22900061274171856f061e167c1aa839703ca07740f08ed106d22bd40bd86e72002421c0148fbf14e62b1c1e0803082f708a41cb81e10b3e000c18782e305d20d5480381e501563b442b781dd06d22bd424e8a7302f6125c3648315034e1b6c644417b8b3e000c11482e3072e07840f280ab1da215bc0ee8369061e0ba41aa900715ea29cc073849d00623efc26484c3058605ec1cc4315862a0d921ccc399062a20ba1ccc27b18860d921cbc22906aa401c1748003093a0c3c1ce83970872194c17b8031093209ea1cbc22905d20d54803856f061e142c80b9001072e194c13d439786aa15ac07386a6834f069c08a8ea907b231ba17bc64914a20424417427b8c921d1c17b827a862b0c54324439190e214921c4c1dd06d3136c1a643658a5e2132151c785191a0f3c6ac80050546060c6e2434d88d2119c01643378f62282470942f785ee04fc0a48e2b041e38ba17bc2f71b9e083c6e642f783c6050c1078daa854737541e78dd684f704f4644423f83fe0332114c2291ac60bda114c49d0005084e01483a2834f34646118ed882cb124401841159daa389c684403587f60d32001c0351f32000a01ac00302ca0c3c1ac8353006a28ec82c818e806b000c1098b5b02220e64001803502ca084c187822906a60d6414a811504d2436208ac003006a0594109830f04520d644e98fbb06a60a541d682e70322069c8548d250ca22e441a68aff22ee0074268843b047e324408a8c26847f20fc08ac77507662b7408a899084530c3c1a98359052a2d6c7a183fb005626c447a90591f920af2109c00302ca0c3c109835905e234a40ca42138006045c0b2830f06a60d6414a80350b3e08a41608191034e2014135834d02de084a114c30f06a60d641fd82eb0b1e19a43e8905903210596001859f02ca2d6c1ac8353095e046c6858195031e2bc483985c3072e1f420b2c003095e05946578003095e15bc0b28e651282046c3e6818f032a00d42cf865302f2170c20f840b073600c4080801d14d1059600184af023606542b782290d0e05945bf81e5014e13dc05880b51f0a1342114c003095e046c0ca856f006a167c32981790b8608a4027866f0fa2328c066864b22bd08a608d80bd1452118c760864f014d04be27b85c2820710ac1fb84df09ba1e2a076c11705d213aa01ac03501da0c3c081853d025b17dc2c18668820700d400180ed061e2bc4081839d07460d6489283651b3d040e187870b023619b41cb82ed22be163c73d40ed800612bc08d81950226013c08183a106c603b2081c11b031e1c2c0cb8389072e1f3400481eb0d1103b608d818f0226167c70780ed22be003c813893481db044c08d8195009e0e841b4866f194625042c7858921461f441aa8525072100d601a80ed061e2e443e940ed87e6000c257870b023602f462d8c6508c606547608beb077d00d62cf8003006a0c3c5c88b5b06b20d4c61a82b7055e3eec10086a7035e34d4818843b158e1a7c16583fb14761864195818b169500d600184af02261c2c08d80bd0816065423185870b1a16442308ec1032e2d2403987d1215e0e441aa400384522f9c01a8229000604b407682e905c611ec097853d072a0a8c85d8f85213e02fc0008f9f020504be114812d01da0154001843922be01cc0cb871707521ad2076c12d000600d42b7830f045211fc177805b16fe0b3473289c904ae04bc67a8baf01d904be4b58363066d04b600180350ade0c3c114812f05d20b8c20584630b1a118409690bb06ea095a0e4cea9191104be11480350ade000c11f830f0b3e04bc08e82e508fa09ec12b85bd2106426405583bb098e1bbc2da8ee5019a0d3c66d81c9065d1bbe2de859f0ade1bbc1a78ee71a62376c8a446ef8ad615542ab80e701910eee2cf8003213200d4172830f109600ac37785b50d260eea377c84b0b7a167c0e48b2d1dda05da1ddc5bd0b3e0eec1a78ee71bb6149a1ddc3550ad60d042aa84d084f7000c1dd843904f50eee2dd8229025e11f401a82e5000615bc2cf8031081e0dd4263851307761bba13dc27b06eb1a4c018427b806a000c2cf82291a7a1ecc2078bbb0b3e04bc015884b048a213c08e80ab08fa0b9409c856f047e0c3c6aa83750a2609ec2b5834f0e0614c439f4703871a01ac17d87790e0625c2096c619025a33ea425c2cb210e3c440bb423f909608fa427cb27069e0002425c53d09be109a3d9c69f18ca0fcc5ea423f8a7a109c2c984dd047d000e00180350ee70c3c53943378b2616244b590af1a56200a076c06b01d901e603c8209066d1cfe544806b0ef11b6e73f83d91ce90e367808f27041233fa17dcc8905f6333a17bcca3019908fe3d982ee8427193c15e4003806a0c14001884e806b25a401a411585ee051c0a78e391c5a14cc71f4035822a00d41034115806a0bac2ca858f0b12167c425907d06a1)) (q (ReplayFast.packedGroup 6 0x2df40c28831045e203a408c43b191d20161f38d6c865b430c196428d82fe0a323e0d0fd0b85018e00880628f7706440ca80f314610ef65ad84c507791ee6408819089131c141a784888f6f152c73046638166198a244c27109120cd2331c66306a91dd65d790a1015228a43ba47b396b235a23d8cb9716ce02a21afc04b06bd1e2e8708930823304640ca47799ce22f8a3bac49d0c9d1dce3928a288ea32804000474f856626945f280cc8e9b043c8aa88948e9330c4317473f8a8a27fc1424725a126398a2b3c3691bda0eac4d6435f86be159c05982468e37088c1a7832e8e2312840014063816e02bc05c80bb00c63e84066470395122b3c1f78ae2880f421c23384068ddf1d4401846db87163a32366cfb10d990b0602682c08d0f129c00144f58e221c9434382e309e91a461f78bc08d130e943ea82ee8cdb265c3be8abe8c4707fc76990648aa322ac0468a82870f07741c345079d5a393c0a18cbe89d704c40fb8506870f26bc1c3401f83ee04c400f44df9aaa1ee2267cfe517410cfe19f84ce825f04bc5484397872e2b8a265c8a314f6023441d44c19ab236d4002449789de2c7c26a8ae68927308c617446188aa11820f1c1e31b9e328409f8e2e891704f4640447d828636a223dc1ef1bbd11a624e8a1088cf030c120852288c729c452283ef14c511861bf8db1076d117637387c103560cc21e0c81307750ef626380c887770cbc291834a866f0cdc3bc813f1601089623f8224877333fc7b883d91eed0ece7048cf702923b2a1d4c3a91f5505360a68c67029e374a0a6c14d029632921d6c8231a42209a1d4c3a919ee0f547b643a987b60f3467c439b8e923cfa112cc1504490e664e38399029605146d943999ba60504719439793be08bc458438d87b60f747b7438988aa2aba127cf3d1dfa093c6ce4315818e3ad217bc31505ee3db41eb8f72862b3dd418a8f7686d3252419d89a686bf44b4139433f867e2a9c1bc837d15110cfe1bd837d14f50c561e58f7085ef0f441e68f6e83cf079c17b814f028a31fa17bce33028e3292173c6e7167a0cc2157cc2d179504be1bf8ab081db1dd46798ec7028639a2001c00303722f6403a805b016602c4072871a81ab06e45ec82ee80bf2e3c13840359cea0f2c73c400380be000c1a98035099640c201ac0d50006127402f835306b2128c5ad859f0b8606bc01a8d2501da0a141358d3907f60ee409740358b3e2d6c1ac81a706a60a5415e80e3032a1d4c2458493006a0b9c62540ed9e8607640ef8f3681ab017c06a83531ef640c206ac05f06b2035485d80d5056603b4001805f093a0d4c5a382cb05ce406464d874481db017c06a8353055e3dec01a40d580be0d6407680d50b3e065e13585c281ab017c1ac80d500be0bb416782f7052a0af405881350e890356076869100be000c1738051218212745a3873d032e3934251849d1732035409040ed80be0d6402f80ec85ef017c1a9427b8b7616fc0008f2f18f509761be8cec832f167c1c4412f873a3372076c2eb040e0b340fd40e7877a25aa02fc00309060c3c2b7805f01ce16fc2dd80ed025e05ec1a7800102fa0fac200838100ee2c7426584c90ffe325c21781b718e6067c311823482f707c408885bd06aa0a243a78550825f16f40898f3504ae124426584c917aa34c479786a7219103b607385bb0b7a017c187800321fe00041a781f105121274076874f0aa204460cd8b1d036d03b62de811304ae0e742488bd481cf017c18780030b3e039c24e8b490e7a03b424884930062107c0ca82e50cbd03b612b8d2314d1039e001856f00be039c076859f0b86122c24984cb022206540c787d11d8204ba088c59f0222045c17289af0b2d05960f084c081db039c02f859f01da0e742e1811b1b1d03b6187859f000615bc07381a70b860d3c47382610e0a0592073c05f0006167c07380ed06aa170c0d784f702f604bc0c7417b8b3e000c24e811705ca124c36440ed81ce017c001859f01da0d542e1818f1ad604bc17184f30916124c2cb412f80b60bbc2618b0c81db017c073856f022203b2073c00305ee0c3c001859f06aa2c74245849320fa039c329827b05d20332073c30f00060d542cf848b09261324248800f19ba017c2b780030b3e0b2c19f82c3165a039c0b580951aa61eea02fc30f02f60d3c02f85bb000204bc1af858b19a104be00085bb1f6e16f412b835f17a9037e17c83cd02f1017e097873d025e34942cf812f01be0c3c001869f093a194c02f8b1d0391037e097873d025e3494097817b0006037c1798e7d0846130c81040df861e000c06f805b02cb059412b40df800605ec1a7812f0ade0c3c172908d0846124401882570e0a3b0c0e1829101e6037c6b1822281bf065c08e8d5b08ba037a114ca2103c2164c82f412f845209742cf812f04520bec12e856f061e42ec5bf82ef1ac6162465189310ab2037a17dc47f1c9908a612e822903c22ff2114c25d02f615bc001859f05f60b8c0f281dd06d20c5424b88710d9613cc1e08bed04510c5612e90bb00621dca17dc25d02f610ac7c990e709ba43047be83c1006232443db844c84bb000c12e82f7893a0e7212ec17b069e0c3c00182fb05d20c5412e8cd70e0a095c018849903930bdc0e4431585f6000c0b2817b069e0c3c12b8a730e0a0abc40942fb82f60c54187834f0562) (ReplayFast.packedGroup 6 0xfac0be85670801007e05c80af162e1abc15f4019803e008409c80111ffe00640e480030632007c174815700c5007e00183190952007c03c82e905c6029406b8003063201642db859f001e063c2858e7d02de11bc3664059814a01e40018319003e035c17482e30b3e16dc007818f1cfa0404366401f80060c64254859f00f20b8c00183190b6e14740dc80a501ae1a7c1ce803101ae029403c8003063216dc1118d1705d20b8c001859f0d3e092c1ce81b90b3e1a7c769800300b2007a125cc791fce02cc1dd40598b3e092c06380b5087a0eec02c856a84971a7c5f48404844701e417482e3014a035c00183190b3e16dc111805506ce44941d042238952167c28e81b90006088c125876b0a15092e00183450b3e1a7c6f681b91da604e43b590170766078c1d68a9f02ea2cd203cc003063212a403c4223868a0ea44d6820d06d225341d5837d0a563dfa03cc0a5044601e405280d70b3e1a7c1ce840e82cb150401b8075056a09e206ec945134627bc40b832313e501e603c876b014901e606b80030632029403c912502c901e605280dd00f20bbc3878f990006167c0668ee70cfe113203cc0a500060c6406e84a90446167c1778d630d3e1c3c3d8807884471cec0ffcb6700e901e6167813900b6000c0668a9f15a21bd403c40dd80060c6406b80a505ca2f6443981ff224a045c33480030446070c7be8201188e02cc38280a71bda03743e78733044e3cca111c0030b3e033454f87d1044637b41a2824307361cdc10b82211dbd088e6938e8312be294c52e8a3d0baa29920ffc87309522c3c3d887b503fe2c3c0018bd9019a084c6f6834515a2093c30589f48427088c1dd82950e0903f6171859f03b216dc7ca8d94814b029406b80fd00060c64109859f0b8612a411fc39d083e0652109c59f05ca046c2db865e82cb12a41ce40fd814a059417480fd00060c64334826f032903f606b80a502ca0ba40dc800301f905960018f9902ca084c02d82ef059e04e43e984588427059400183190b3e0b942db851d1f3200c20b2cf9904260bbc387816484270b947cc80030ab2324422681c31efa311c1978ded1ef23c0c10d8f4a8207141c79f824b1e91029606b8103045202945548225039a0bec0fec0130425040e05280d7039a0e7408180551899040e5548003050207fc066855f020503f676982bb0a1604e40f140a581ae02942258c8b0b3e06e4769800301fa065c0f140fd83723b4c22e40a5839a000c0fe805b014a00dc03a80611ffe02cc0588013068605d407e82f70982202a114c52f0a622b7a07ecded045102960e681fd00b6000c18c85b70b3e08fc052843701fa1c3c28e8458814b016c001859f1a4a0bbc2ca82cf027211641e283c3018e02d400b82bf014a017a22cc3450752072429789ac886f000c15d80cc85f704e40e4423f80b6000c6f6834502ca08040ff80b301860054013802b02ea10dc0518229966a20b20fec003063216dc2cf82e517b21ed428e81ff006205920e6c003039905962ac81039922113206bc003063242cc0818aa900060c6406b85b702ca36fc27a82bb04fa3efc0ff8b4b0199035e08181dd0452040c00183190b6e167c25481fd03ca0b8c06b86c883fb000c15d8aa9050208fa0eec59f01ae0bea081c003063211640fe81dd09d6040c6df86691da607942e5853d08bb0aec0f141dd88b2000c18c859f0b6e13ac1fb82e316ea167c28e803103b9101e40583a883bb12a46488559000607f415d83f71da607741a28ded1ef23ca41088f4a83bb07f41fb859f01ae405c0ee81e51da6000c22e83c1018e101c26e8405003d101e2cf821f08d6101a22cc2e917b2000c18c859f0b6e11642158f930a8a164415d8ee5019907f651081e10b2607f2275cbd903722aa41fb41e383c607243248747044e084409e8c76803f0cdc4ab8821146e28fc00f8a38827f3764655813f1c7501e603c87fd1052209427587e29697167c6cb4b45878a0f0c05a8dbc93a7274c1e14b3d990e05e259dc1a503211e162ac83c6898313043c283cb19a63a446698b3b1b912cde7ec8fe8965b0c3447e4b25861a249a587d159211a1c5a586c1b7028a07c2582c045040d2bc62e2912295bb21440878aae94632aac087884c945b32fc39d8eee94130c344994a0183aa074c42c414f829e32740a38e2884a300140f782511bed27fe1828d00829f05140a78c7493a7424c62d49c98c5e18a4099909504b63b3c86849c782a606424d7c10d045523ce1be88f2920f445441f40998a7e02643ff460b8f4a27b21a5cb4f069504463158641120d01de00183c90b3e103429f8e3d0d3e1ffc01b838103e201dc08881b10c16113a30fc59f0b762bdc325826b0c3e06524d3c0a10a8e3494273842893333a741a34991a05e0d4a4b8c583170124e605081910a8e12fc2124931862e305a48dc01d062e38d2483d0d3120e4342476c64b17ad1de65e48779068d239e1538716910324e440e48798a961ad2438c5e70311213e33788789097135c42e435f86be09da41fc37f08ed20c60e98258904f041c68a480f8a9623722c6c52d11d910de00a843687db0c1c7e74245890644ca023c5bb1f6e000421f81af07d900367d08043006e011c00a8d3f0b1e0114177858d0092102c5a287e10b7a09145d98bbf0b76005c2df842908122f0c5928413001a))) (q (q (ReplayFast.packedGroup 6 0x256c47281d514ae089446e8889209218bc3148133212a071c4dc85bd003a209480a825b011a449451c4225860e256a111c723018e200a0efca5b029716bc00c85f6826b0c640018316808301040ef831906aa01040ef83170bc60c6400380e51f4201240b180031bca04f40a581351dfa082c79041358082077c18c83170006178c0b1800705de0f944b580e51f4201241fb8de5027a052c01b81351dfe082c791414b9cda1284027413586ba04d42848edf1afa16e4792413595c213a46b88187032a2132020c1df0082052c20e835701ca3e84022813507ca2fc401b83991c1200147068e0b0dce013c59a848301a61d9c0d6413597b201d47ff81350731010601b8d93019e2fc47a98f4f082a01041cc8dfd0e0e17942e4822500ea3ffc0dc80b101ca004c5508222844b0f9403c8f5080833d4c01b8d9317e23d3c20a8bd9008a0f241f28fa11eaa3d44059842f06ba01e433990690caa0ebc02085031b8e2cac7794223826e2fcc2418cb11ea1077e0ef81dd073212b45ec421f832a06440798fe08427215c46d81d110fd077e25684a300ea0064468831083bb013c25280751ffe04d605880130269073675e82111d6507062c782ee82eb227c0e8890280db01b41f4415794be16f485d8ec11d29035e117825313ce448a05cc0d71f8a055c05c8b571341055e0ab854701421ffa0abc9390b7636fc05cc99710de02e44bf81570b3e246a0abc1d31a4626844cf89430d3e14fc11785bb131e1ffc060808b06ee0964210861b07d6173c40e4119871e044a081c3f3036a108205cc0b90b3a0644081878d0846265c69181a9087612fc4cc4103817203f623f8194817302e406bc53f134102e601b80b9017b129c24e8019062d02e62ce86d70b3a0c142e18073963a01ca052c04d0c9607aa03cc3cb0e9501ce58682a4809f04e409d8013166100b62cf83670d11007e061801e80473a0c268401f81620afa00cc003063200642d7801f0b7a162c1a2800107e632f4292843d054241ac89d401f80060c6400c85af003e008c01684f509b602e4081402d803e000c18c8023218a006403c802d218a16bc171804f00aa03f40f580730382035a027c40b0b2202e2016c941017a2eec166896b06c600b4027811880f3007c00183190046431400c807905c602942d78cc901ae138c27085910006167c4c5835b08ce0f0406387f701bb133427d8526814b000c1a2859f063200642d7807905c62c640dc801f0046431405c8167014a07340ee40a581ba19a42c885af0b3e055c69280a482af13840dc854903be09bc6aa8b1108120cdc52140dd8b2216bc2cf800f014b3b043354079803e000c18c80190b5e167c17785950b2625ac03c8363215e02941df407980f2008c00183190032007c02d8f9905de0b341a280dd02ae05d20eec3b9071a33f41eb8cf682eb05d40e6c94d041a01ac298837d1a11055e03181fb20ae324a06ec2ef059a16542d7859f02ae0374066415783f63b9c64940798046000c18c8019003e016c1a280790006016c6f682ef12d616547cc85af0b3e055c1b2817582ea3c047a4821919fd05d60ee8ce304423baa0abcc93019a110482b407985de16542d7859f00f20d9406ec2f5054215aa03cc2ef1f32167c6498ee70199008e00183190032008c05c84db095201e205cc2e30b5e167c10f80d702521c8c06387f680f3008c1718003063200642d7859f1632008c1718003063200642d7859f023a006400183190b5e007c01182e300f201640dc803080f3167c094859709c2000c03c8cc90a4e155c3b583c080f3167c34f8597000601e405c8af706e6347c2858daf02ea03146af40798372000c03c86ef05461b9c0ab40b99bda0372011c1cd0045029606382f480f30d142034023803e0064011806112d60bba011c01900f225ac3c8801f00b601e416785950032000c18c896b07e636bc09c82cd020602e4052802300060fcc10983f3084610fc3278ee3077d084e15d80cd209a02cc05481c9066e14c450140239a4a006400f8079014a016c4b582cd053a084c0668271209a02cc0638022842707ec4918c92814b016c167859512d60fcc6d782cd0ed6000c21f84d101862a7c0524157868a0ea40e485311299040e2d783f717f60a0482682a1018e200c67240b9803e006403c800300b637b4167859512d60fcc6d780dc80f3007c17740239f860efa00fc0030632006417282e91faa008c5ec81170236167c2d7801f0172165c1b6838300f204740184079800616bc08b866917b2007c06a80791bda0d142cf80b90b2e040c08ec43f0fed040e08d836d1f4a16bc05c81c317b232f4150811d10e6040c0ab81dd8436089c65b41579d7a397c0a18ce2823b1dac262855c8173167c2c8869701720bd203cc59f1dea0d943e88078803f000c06b8697003e033206bc59f0b2e0db485740d583860eec14f870480f304040c8402397b20ba4001831900f2008c05c904d02ae033203cc2e905ca000c18c80190b5e035403c8bbb023a137a03cc22500f230545ec837481ab0ba40ee90e680f3000c4fd80791ac62f6406a80cd08da15aa06ac0030ed6084a03ccd6317b201e42b58557014b41340664079982a358c00181fb00f215042b1905521bd01e60018ded0b3e2bdc06e4063818e444202cc00313f5006600180190b1e03542de83450002) (ReplayFast.packedGroup 6 0xbf2034c32100e201a405980d904e90c862dd858b0b0605e472c83eb1f6e44dc2008381087a0f442b2851f19220f1a184c5450b3602847ca858b09ce1202181c5bd1ac23fd205cca2f15d210e405c899b060624b4162830915c21b1457384d7064628c419082df151a18bc2ef8bdd15d10c8e573830306122b8436288b5133624b405c8337094e29b424e8ac506862b5419189e52106146461685590b6a1984784434389ae16b422d913d22961ab45ee8456866f0c245708ae709ae0c0c36288b501722134546808d066e2b541f78bc106f6129c5364337916a02e44268a8d011a0c245708ae709ae0c0c362899b125a0b1424e845f158a227483f861d0b6a403412d8661054e322c098885a864310345558a31097a0b7c7e58631063f13bc2f68ba886132b9c1848ad513360c0c49680b9109a22d41ae89e502b63e3c19b8642861316ec1ad430380060c0c2508ac48607266c05c884d0d0e1df455540b995ce0c2408288b5017224b43438aab0006167c4cd84a1158a2dc433b909515d2071c18189e4861302e4496899b116a0c841858a8d0006063c2508ac515ce175456a816f13ca0bee16481c70676190c3068b72817322d418480b90c52425445a8ae7063e0bec4f2430986860d8c56282d715c2266c16288b50612412431486350c7e2dca1b1c2d706862b8436288b506c60d9431785d1092d0d96879899a86c7127425e4343916a0d0c57388b50c860bec4f2835d8b7a0d6e85d8ae88687266c19bc62d21e50c8e45a822f125a0b1422f84d70d8a41fc32186ad11023e3a181cbdb0a7a0c0a190c17f00ee2ba205cd0f301710bee163822f219a0c840a9833905f508764d28ec104390c7e8538303803a2b8217dc35506a6063c082819101160c1415382fb056622d40e8831e85f70d541a9818f0bc604140c880e30116189c18282a705f622d4053830315c2075c18fc74905c10c0e8538dbf13ca067c7fe831f046d0bee1aa818f0bc60644134826d0c1e2b846438b3d03aa2f1c2e142f58b36109c2df859685cb23b40f4423f93ae08fa171c2e30fe2042447142e38a6a041c41142cf860e245a144c47f172500d614482cf006a39fa167c3cd07a239ca144ce791cee0f5c737425184a211ea06fc6a701061942019c1e9178e00be015886b03aa2182015c86b1161002e017801701ce00a401580331b3e002c50980df080100ce00b80e700660a248588234806700bc00b80e70b7600a4015904f00023edc5098bd4805f016400b80e70b0600bc15285f7082100be171801701ce16f401582f5046a00bc17282ce805f005c073802b05c60bd411a85bb0b16160c2de90f1208e00cc6cf800b02fa08dc7db84011bda0c7c2928509056600bc117888c85eb16fc0fd8c3720990b962c5858303e608446198525195a0a22171c01701ce05e2167c93703ee26fa073c5bd17ca01c405a900904f5009601280e706990ad61848966854320e4140c0031b1505566f990d280b329cc02c882d13f6000c4778965058a055414087ad049f18a431a8b73044501664fd859900b2299c1278d231386128c094896505920a8471a42a3835e2642150c00311de055402c8a67060a05641f6424f93f6259402c8a6714de135c00188ef0b4e0b14251805914ce04a42548a4f14f244120aac05914ce16644b2833b138616f40aa824f1a461524334424f94de0164533896513f6000c4778155111e075c16285a7105a093c26b810f05be18a427e845304450a7622d86c682ab05544b2833b138627ec19c832f05a20164533800311de0fb431785dd0b8a1634535835519460aac2c9858909461e0a0aac05914ce25944fd800311de0fb431785df045a2bc4537405982aa0164477415582aa0a06184896482ab12a45278155094604a44b282c5185218dc5b9833906a627ea0aac1550447128c0944155844629ac4b285a700b223bc18281310502223c16281f702aa43ca140c9650262088c53585a700b223bc1628305050207dc18142818a8a088c53589650b4e016447782c50b32176453784d90a02116c57b8a608447259402c88ef060a16bc11190e7094604a45fd81f30b4e0b1409883030c6e30a412742238946016411185451ff609be26d85af215e1c8c06382a1077e3392111c1cf0b5e136c02c88ef178a30fc1bb805506c609bc11190ae84df1e2424f848d149e18e408687a11385093e2548a4e8497000c4fe41298252239400189f083bf0cec2d5412994b2077c529853d0b3604a452a895b049642ac0fb8e8f046a003a125c1df14a629644ad82c50a7a166c0948a551112295c5ed84d90a9a26e411782258676185a0efc12914aa135452b81d50a5a13b434c85cd0a1e256a094ca5914ae077c0948a5314b627c40a582b30952239438b8a4703aa28e4086915683bf04a4529824b0a9622240ef88e503ae256c1628a5b044a412431785df14b2295c84e84ff06ee0fac63284a91472111c523412994b2092c2ab8e3102520e9c826824f17f504a64ad90e1039e295c44481291372071c322813304a60a9c57a41298496438471880550aaa136c2cd877b0b7a09bc1c5812884df092c8708e3100aa155c137839f06c63fec4b58003078109be2de90e11c620154125853d0aaa136c2cd877b171604a669983bf0252165c127c5af14b5092e52c907103be29644f88a5314b6)) (q (ReplayFast.packedGroup 6 0xc4c103409b8a7e2bdc29f84250afe1114044853f21ca3072044c53f0b7602240b885c30eae03bc13c827301361e542b440ef811214fc2dd85c32176320c0778263084903be3ab85810ede14fc13a832f01361a9c2b440898a7e16ec25f83fd0112170c2c08757169e0cc419a80ef013604ea044c3ff07fa12fc044853f004e004c1698173169e0cd40778989013609e42dd90bb19063b5a09dc53f04ea09e48ac823b1a9103f67ea8166809309d40c8823b011d00d61fd8a3b0c3203cc02440238046128c526802309461c4420e4023860a00d40c68fbb00460bc489587448047008c07e813b061626140c3897f174219dc3418035060a1ed40c98147028a066c0ce912b0eb2085464f419d960a1a920cdc30503f6413c1a8419392fe114c1228486830f061c0c6c30b01fa29220c3c687006904ee185880881fb00d401184ad00060c2c07e830d0fd903f618284a9006a12b4001830b01b62e44140802302460c3446388c10a5e0eac0358e1b168a31ba06dc109020e22fa01ac023060a107425684a90bee16bc2d0830b107225244a387fb129e00d45d0867d0bba276c4a840358a5e253a011c03501b6008c20e40db806a0c141a9835916b60a540d780c91612038c0ca81910ea6030c250871109220a841448030818706bc5a64035816a036c256807501b60c142fb80c306a6031c2c18669016a156c06d83050bee16bc0618353018e162401a83bb040603da01ac0db060a17dc2d780c3018a128c09d80b5018e03f40c383050bee16bc2c284ad09462d147258805006a0a820c3c20101ed00d61828353006202b4725842b006905ae89290b3073903f606d830501860d4c06280b5018e02ec2ad8d2f057d036e182841d06a60d64822841d099210fc182835908860d4c05a85bd01fa129c06d859f16920b2c17584bb225609ac29383e90e7216d427b802c81b710741828359088603f40b588dd01b505ae21f8443016a43040b58c71210105ae2538bc902d6061c1f48b2f051206520c3cbe1043d03f62de80b5060a000c21f84c9095e1674851818705420d64070807504da03f401841878b7a349c85d8b2481870c142cc84a3095a12a418a8ac70bee0c841ac8bdb000616f43e98141018642cc7be82e5040d05065f2821e81870a84001830506b200c411f85452181008e182814100460a8c1a2402382820c142fb858909462de4011834106b20b0c26880e302de0642011c34b0186008a0a0c3050bee1624251814122c60cc40b484d08283128c6458305094612b425485f706420f140a0830506a61d140f3810506d226b41068ded08a632547128030828312b45ec818c806b00d417b8141135a25342958186831b12b46b641879c42386c1e588051c2d060e0fb803882ef136c2408803187d01b657a80070a7a339c889836f00d9017671890e109b6160c72c83e300b90486050819311e9047e5e28dad187e015433a40ff978a0f8461f40fb845e0b2411240eb81d603ec68d82191e1103ee113821b198103ae7a68ce904423bc2070c35918fa0d4a06dc30b1341034e557810910a1032e0e68ecc812302cc14b910a811f0cac4d84079801e2f8202ecaf507e229d2024c123024201441fd403980723ac201ec0f1051100e601c803d198e0124729813d0c6637ba024c03d198e00e435b8768807b019c1874039835a00f47588079016203846bd80390306061c74c8def01fe011408f403980723c5478d80e102ee35ea01ec0391e2a01e401e8eb101d63c6c065817f035a03846bd80d30bc2153c0d8403980f200f475880eb01f63c6c06581c5198e039407080491e1e35ec03d879107ce3c5c02e842f033606741268def031a00e4048808f0bb6036c3028f130506194478f424d87ce2f620ceceb1038a331c02480e11af6066c1f3879100f2164c2c480fb1e3a149441484030a09066e03c80b102fe060c0c38e991bde1bd423f879681d706740cd8f1301d6394a0e2c067035b00f403c85930b1202c45e88bd312ee2fd2048c0790b2616242ca80b317a20924126832c807b0d0c01e84911e2d00f60e28f1501c235ec01e8f1b082a120c0d6865b07f242140484343892a2fd2196c32d1e150716758835717e2331a0bbc41501f6032c06985e50b92113a048c0e11af63ac43838def019602c4048834302fe060c25881771d3101e678d80cb038a3c5c1ad8d7b1d620d7478a8415007a01e4339867120d20fe484281ad0686120c11c435d97e20c3a1a1c0cb01621c1c04883f506850d6e070830e86af12540a18e5281b70ce406d83570eb50c3e758830f198d07160e28d7b01c2038c07b41c58f223c5424880fb1e36032c20a835d1e1e039466381c506c63c7c1ad8fdf0f7e3c621b1c43108910d6e78a8f1b082a03ec0658bd117a6144c1b8842d1e3107167588671210a0d6c0e2435d81162f4c5e880b5092203ec1538b770fa61fdc02c85170ad50d6e03380b117ea126434e43439bde0d0c78c40fb9e3603ec78e83d70f223c5207dc3c91e3603ec78b83cb15523c521a1c17f03063a640798e8a861f2fd40a484951faa37ba0e2c7071bdd04b6187812c8327064c11681c4866f357408943239a2631045d843218b5e16cc257420980d236fa06ccdeb18de08246fa40698b161f5c1848545064e417c240838f00d20bcc5f28af5070205e402c83d10f22) (q (ReplayFast.packedGroup 6 0x1dc024806d09521d72036c04900da01f403d8109031217fc33d80771742128c3af406d809201b4374407780921db2036c0490eda166403e808100fe01b403b8669011e192c133812b1d46062c03b84ad0946095400c82f0825701dc2cc8f9521fe166403b8f951f4619a41338d0d00fa01fc25f85771d4201fc03e8e9f095a01f403f8ea507961c7c3b8408f8b3201dc7ca808f174a331425f90ff1989023e03d8081011e01dc33482651aea09846c6808100f6086c6d0408f832201dc2cc8f95011e05bc87f408f897e3584749834680ef020403d807f0b7a16ec294808f165201dc599408f8a5200242dd85bd014204ac04782470002031c1d8412b8a52020403f812a80db020403f806d0a52430c095cc9717dd01b602484ad00d9045e16682ee80db01b412a84a30032154a036c4ad00da095408d81170cd21664040807b00fe04ac1ce83a30832107c3b08d851a461452095c4f7094600647c0406d84aa12b47cc875b094600c40a58afe8093012425684a9000601b40a0808100fe09542de85bb0a5208dc19e80779d2606c2036c049095a000c09582bf00da1bf4334406d857e01dc2568003094608145b6806d051d081603e807b0dba081438042bf817e14a2036c59909a62bdc03e807b021a276403686f10d0217e449e428f80fa01ec375878f040b133c49e412b809212a4256800300fa01ec102871480ef12b400184a900fa01ec03b8715025608163768fd30e5d04ae2568003095209241474077849212b400184a30952166403b812b0dfa1b7c2e18141040904ae25184ad000601dc12484a900f601fc011810d224204ac340860122861b8c147c141040a09562698668825704344ec84ad094616640368b710255081603f8529218608da095c7ab0f5e1e3c2a18af680ef01dc2ff862d0cf604ac08784730aea008c16d412b97421c6203bc07d00f60a3a024c2d3040a1f643b186b30d62180c03b80490eaa04ac3d3420585a61f643b186b30bf6081438485410fb9081603d807f106101de03e807f064a0b243a0404980921be403e808100f6179c2f8893d09721c9c7a387bc80931f64102872700ee095416187c90ec61acc30185390eaa1f742a082b30092025c06f8568840b01dc12a808100f6167c34389a70f4e1e643ec82dd0cce105c1bf87c9035e0a141028ff50a5101de3ee87d90e120afc393859f0d0e1e9c16e869902fe00943e481d31d7e01dc3cc42dd80fa020434685cf09721d8c3de87dd0f9214f457b42bf85a601ec03f872084ab0d5415382bf0e121f6412a82d38f920b0e01287dc84ab01ec03f81d30ec6279c12a42bf926a1f72151c49f02510a3e084818885070b2c06a42818022321209fc493027d09fe2eb815084f320dc0e987e081d711347be80ea84eb082c7ee427398c2082c62f4271895a150c0b9426383863df4139424d8f664122122c3b70ae220fa11fc1d503a2224a101c2030e1e306a06dc0db100204343f6423b83aa0dfc16e862f0c62174418f40899d5e0222112c1d5044908ce3dc827081cf3b5c32c4043846a010c073400b801617aa112c1d1114d087e0128aea83070c2c0c1421589260f741eb848b18d108060988c8083e727fc59141e5821a241a0e6c4d507da07542968b5e8397188c01c41c5833a2e420d8c5bb060506b60f28386834312b4001419d895a066e2518018831b0d140c6419380320a6a0c6c5bb001622da0c3c26f064e3fec2a28b8b023d06160c2895f030e0c1c4744185830a222c4fa800311d2257c8798a6913ea000c474818d149618c42f684a30e2604a20c6c4a914d106160c289bd14d2299c2a08fb2830b06144748187800627d20c2c95f05ae299c19d89f5030e18a486381cf031a18dc320868b045a318c0c2418d830e18a486381cf13ea0cec2d382c714ce0bfc0f981d10e9e222a0c3c33b0c6a061c4978128830f128c534418598a2222a068c52d16a21e04287403f83ae135c163822f218e2dbc84e862f0c5200fc09985df212a1ddc12985370a761a2c068818508260a3c21a81a120e905de16381d7218e18bc31485df212a1c342e28ab482e72f94554842882e30dec29881d509e20fb20acc2c502b21e720a3c5511081051640c87ee81df03bc437413b8c62054c438411989560c641c240bb9f3e0d52057c11910b900962cd853d15ee0092038cb73025101b65b88c3906f204a202eca33140a0fbc5134055996615a2012c06d004a01c487f853d00aa06bc00090ba80ab193c697402580da43fc01284c90465009671890e100da0174250849d00aa136c2cd839f04fa0092038c06d21fe14f42cd8011015e02ec25080711cb2170a05dc0bb016e134208cc307133d01b629e806d094641c45c2844302ee1582036c13b0226046419b84a100da2c4a09dc13b1626438429e81710f2618f405181472136005c21d89e3028a44da0b8c13b162645641ca853d0ffe051626184ae827714f42cd8af70ffe0bcc2b6408986820d52025c04b009a016a043c089010e14fc2dd8b49217607a2043c53f010e05141ff8c490275059e0178bb6828b021c29f8089028a32620afc5c30b020cba0a3c53f084a1e4c60e414582de04ee04d8bda81df074c4cb409b8b020cd2043c53f0112026c3d181cb09f20ff40438e810d6a130c263871702be1e5413f8d3101c6456440185250b5e) (ReplayFast.packedGroup 6 0x2bdc05589bb15a624da055c09b00e23ecc4db40598136073c0ea8dad03090126038822300e2012425488e28093114c45e85a700fe23ac055807101363ecc02488cf125e016431b80250d7e212c0c240ad821a404a055c2b900e102060c38dac80ff01fc012805880ff061403f852d0046000c2818059128a07dc040879f0d3218d40ef80aa8103000c04d8071039e074c43b816504aa08d4334407f830a135405680d50a5a02040388185094612a4094807f039a1a842f6871312b103560c2809b00e2166446a80d5004601fc3518601218e2f6c4d140d581ba2352056c185015a035446a40dd83aa061206ac1d500e2128c254812905a6008c75c40ad830a026c0388599015a07a4500817303f2170a056c0710a06026c05686690ab232440b983c6815b035440780ac81ab061442e81cd12c502b60c282b3013614b434d86d50b4624d419c85c68157026c0018cd91345026e02c8541013621dc04d89f900b202ac01281850136251406889f6815701c402c80ab0136037416580d50159037604d817711a902b62d785410b7e1664165814b07221644271846709220372055c0ab00b2044c0c2809b0b7e01c4892887713da27e44d181d3015a08bc4a28b1f173a37ea089c0710b7e044a0bbc0710b7e05dc0ee809b13da14fc02c41dd81360b5c05580711402008c4fc80ad163e1a8435185ed0c02347425482d2815b026c03884a90f49026e03885bf013602b2040c071094612a40408128815b16fc03880ad02ef0614089d0b300b102b605681130a7e29ba089c11302ee221403884a9110e04341314177822605dc01180ad00e2258c82482c5049d05de0898023015a0ce44b18a4120920cec31789c102660074415808d201a414c7e94113815a000c42e40ad800616fc03880ad063a016401291251cf6061450084d70046044c42c88bd0092169c0e382c90c861914304860d026613b47ac82fe822701c40018185022616bc01182c7218e407431486430c6a07740bb886483bb06140e382c7004601c4442833b088e2dcc15188868227008c089836b0a5a2584446802312f618a484a81c68227091c45e40ad80b201c405680030b7e166401291251cf606140f48a010226349c0c2802300e2128c2548129073a0b8c0918de7075a08dc170862f0c6204cc2eb85ed0e2628dc4ac88871b961cb2089c02300e224dc46789b5058a111c25489b6815b000c03885bf00b2009473d81851402044c2d785bf1cf6009400181e90b323ab40ff8355015a2f640ee8deb027a393a056c507019a02b483e411380e201642df8e7b004a000c0f481851402044c0ffc73b163a141a089c355188e07fc06640ab80e216fc04dce7b00b1020600188e11192238a038c059022600940c281d513fa259c162809b0a82169c04085bd00e2298c8518a5108aa29c426b84fd0d32335c38e409b93fa00940c2889112ce169c0388a63000623c416281d714e2135c04d8a4508c60a7409480ab093a2942055c4d708aa408a04dc025030a224453884d7000623c40eb8967058a169c040807114c6420c00e8a51105e1154087865c8103009412b4071822602ac4488071004a06140eb824b02de021c150833f073a349c040809a85431674693424b8156224401281850542092c4e24071804a01c4417424b82ee29c2038c0ab112206140eb896704ae021c522808d056a40f43178629026618d4806822d058a3f4c0a9833309860ce403840ab8156044e12588f0815702ac08982f081570b5c17285410b7600942e185fd21ea02aa178c18505ae0b9452285410b76428c52890d704c50b9638b82b313f9045e18b8117209907f60fe839d17261f3216ecc0513bd08ae50b82dd045602e42568531025108ae56082e5122202e425484ad152a04a4086822b05bb0b7455d42e5834202e216ec02515850b4e5078a11004a282c1698a0d0a5a0b742a084a3140e251c85581f70262322c72b42dd804a284443d8a0b05a628345a886990b9a0b744f789470a22128c50342dd895a2842169ca11059f2e442d7819d0601012619d88ce807f012401f42c3951e226411789ca857f06e45ec81c0851f1a9c15441eb869a136c0f5426386fe075411dc023047615cc2ba84ef1b4620fa12aced304c501a62a280690ea1091e42c80d111d508de35c837b11e508a63a18704840f008c1ef41a3923e2ae44ee8c051549065e0e78bc506ee2e32067cc290c6217d434285ed08e902b62479100812719641748664800f44ac01b835905623e8402280151be2001c0cb83c9015a30d412482071c0a37446f18dff000a380c643820b09d2024c06784150a0600e40d185e51c02172428d83631c0d081e1ac82b11f4201140cb80ad186a0bc4499810d094e2ac20cbc73b06b1001e15880071be22ff2056cc350bee2e442c2823706b20ac40cb84ad015a417c1148058832f0d645c88f7d0bee160c2cc8197040d08de2fb85b11ace39a41ac8ec7056208dc7d08045027a381211bc5f70b62359c076420595b221444f48d7f159106c64c78307123d062e167898482af2a9c5678927221a265a095c025067e00745538703159e351c33b868d0d810486098899e8157048c1ce833f16a5023e0c881a917c502060ab8bbc80ff14b47d7407d820a048203dc04b015501de47e87f9011a2182036c41f0322065407982888093))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4b688f714ee29f4162810d004604c461485f502520542005c043000e007c25480110946044c00180490016348c8538919130e2a745598983058a3d0408680230262033c3ce400b8016128c0b1815f0295058e25480030a8e02840fe842882bf2b1c0d784d082970d5475790c109a1002e2548003028236fc184817b1d0a0d3c860800a8087044c011801f0022449429f8f99054a05e402189930016411c4594043804a044c0248011215614c40218acd130d04a6089812580d60122089c4ad003d03ee003800f21320d142568f9902f900e64348131114900860038d22803f00e40d88021003e2b3c01c915a804300e448f8021150a007c567811306f62b6c07d89dd058e427456c41138092128456c8039123e007c5678021150a0244552886703c903ee0038011003e349c56740d586f6024201cc03901aa008400880fb054e289c1aa9009035e1de207dc039115a03544ee801f159e074c0108a8515b2094c513861d0c121a1c75f8aa481ab007c5678039003a0042010cadb0042289c06a89dd131e2b6c0088ad909ae039c456887901f5039e159832311b90376003908081af075c10340d5800e004469190a7159d018e1be80488023018c02484ad0021018e03180118022289a031c063002212a41698033143e02ae0128a2480ff001c47d40718a620242010c025159d00460108adb00e2018c010807f159e00844218aa5021e263c16280ab002222b40eb82df0c5e174438e8ad880230084421810f131e00442a082b30362225431786310ba217b41228a8505521edc56c40ab815602de29880488157001c4218aa5021e004421c88ad03ae0b7c31786310ba217b404d8a850a7e06c42508bdb0345026e1bf8ee1107d01fe038806300422b3c21c8021131e004445681d7036240f431785d100fe0246253804880ff14c43958ad880e3008400f40638022247c010c011095a012425484a300421fcc4618901121a0a345d0813100463faa010c4a3095212b40248021130220f45498ab7058a008c0128b6506fa2aca010c021095a01248a7898d004a261c019c1d5040d008625484ad0092004441a8979051a008c09887ad0c62175c7ed4011802212b4010401190860044567802100660a9c01c88ad15b6018c38b8a8480c7074c56c84a719862a9201ccadb0872289a019ca27006610e456d4033908600445678021115a074c56d8ad909ae00cc542853f1d02277480780d68067023488f837f094e2a92010c003144e000c0088a1f09520084001804910360b4c3098a228043000c02480110a62287a00fc02515b500460128adb095a00940018a24800f026c01180110b36167460980070092305c1eb83d1181a19346074007982e001c5fb801f0022166c2cc83e7181a084401c8fe3176e13a4572401f800e390a008c011000e00845e6801f180500860088021044e083c5ef402180222bf400f8b148037074445740118042004458a821900362f1a010c011000e300a008c0070b3617042cf8011000e008458182211769008611380070b3617042cf821b00222be200fc007042e0844581401b800e166c2e0859f002306ec0e18d6f03d1001e003801b0b3216742574007800e02dc0108011003616742cf86e11f7204dc0928b3f15de050c59c40078046018c038801f00fe008c019809b000e0d4c0d580aa80e3166403f859b0b3e01c40178757012203240898c8701a901c6073807101231d5c2be8579018e0aac04880dc80e3039c3ab859900fe006c2cd857b0b3a17042cf80c902961f0476b8625139a2f5c09b812916c601c20a5c59b0b322f1c6438113876a110c82840e780fe167c2cd81e900661f0c698844318e101fe2cc859f0046006c2cd80b1016a03940a582b1022601fc0178b9515f2039c0a4869d1685052e07280b10046006c2cc859f06362e7c3b2814901561a743bf40338b3615f42bc85991d5e430415e80330122321a00dc0230035044e2cd859f0dca34e40f440e78b3616742cf814902862ce40738b60815702ac5b5407f8b3616642cf81e902cd01c65778143167d006e038807f0afa044c00d81631e89006e00d82b10556446c0a580c51a81052e00d82b10556446c2cc859f062e2c1c1a98b9f0d76050c5b5411380c6166c2cc859f0ca624c2038c59b0b32167c03840638b32167c18b859b0b3e1d5c0f4859902cd006e031814b0eae17042cf859922ba01fc2be82951aee006c7a2811280c7052c3ab806300fe167c2cc915d062630242be857b0b821aa40af81c30f0e07d20a5c59f0b320c4c8ae859b03d2084c5db401f989e007a094c5990b3a167c5b18b38822716642cd859f0ca643da06ec5810b320a541488297065e1aa46168c2080ff01fc2cd8599190e01fc06a40338b3616642cf803281ab16642ac8c2d187502ae3cd8b068137167c2cc831680ff1d5c2cc859f0046166c038c1e9062e059a02cc6a9068a0c64605404980e2128c024800300fe052c4fb404980e2026c2cc8049094612a409480590156170c57b8583028207c407e81b7026204f44ae8bff12b102ae03880230092016425482e321a618c42f684a302520b1c3148635184a01c42518129095225645d087fc80b301c404d859917b601c425480ab05c6008c2518129009201fc4df880d136e2e8434080591b4d02ae03884a3025212a404d85991f66) (ReplayFast.packedGroup 6 0x361c0c740e79592114c2d2802b1f5a19dc3418121090d034e10f802b003a087c07385bd15d6059c3438a8f00562abc1bf88b910a2023403d81d30596034c01a8005182a0ba41d28d7281cf087c57580df005621742de8167151e039c02484a7155e2b7413140e782e2267a06fc01d0055027600e90a70055025e22f800a805300a40d68e7c811f3e440dd8360810f073c0218c97001a063c17482a480df130c005406ba0ee07b2034ca29001500c602485bf0952007c0a08030805b0de4024400f801e151401282851fa2035c016808f17ca01a4134817a80d31cfc007402d801e3f4414280250a8a12b40168dad055e01a2016c00f094e0a140f08bd7006e09a4768400f80de003c01b8195032201142508fb91f420d5405980b50185003e0358355035e01bc2568ed1001e181c1ac8b5b09422d54016808709a2032418b829f0c3e0332043c355035e12b41ac80c7098a0ed41188527200e070c119811701d2352a016c06f094201ac2568ed106b20d5400484a7010e10fc1f48317158e16d4165802c810f01ac03784a106aa06bc268806b06aa01bc2568ed1001e181c1ac83170c3e021a035c00900d616ec2de90ff208a0002035c06f05620aac021826d077a09ac25680090942129c59d8097032a1d4c1a987bb07f6008c144847100d607ca04bc04304da01bc15882ab03220ef43a98261095a0c5c1a78705050d021e61680ea80df01bc7cc8049001212a4043406f9f32000c011806f062e0d64152826d008501be7cc80030ea6064410e81a900de127409b84a90ca604d4076406f801201bc7cc8049010f0e74018406f8012000c1ce821d03223e64329833f0dce0452035c02b03aa447202ac15f146900ae011808713be00ac4cb833b01be0b1c088863700aa2a9c612849d157d01560158a2b010e277c4cb833b01be0154037800b058e11543238153031e0e5c073402b81be021c4ef884700562a9c087806b001611540118b4080d7027401180df00562a9c04382dc80572b94035800b0bfa00ac458406b81be008c04389df108e041c86986290d1a056c24e8fcd157d00ae1248ae501be0b5c011808713be211c08390d30c5e04cc01581e900d62a24046839704b101ae06f82d7094e012429f809700d605cc62f40df9456249c00184a1132e021c4ef833b01be2afc0058023125e18ec2f7810a81bf249c0118a2b0006021c4ef80df108e04ac55f8997067624bc31b86791742129c553412b83ba249a043c08703be249c0958847020e04ec011849d02ad077e09d81dd8e2228aa095c13b02562b9209dcabf010e16f457281671512002c57185d5132d021e51581df15ca1a1c0af845f01be021c45888471512023401189270056077440882e10276126a0efca2b01be2a9c0f28ae5010e077c06f8847094219b20efc847154e0424001833f073a048c01581e91bcd07760ef80df945601be06f89970b4e01542dd87110d0e2afc553813108a601bc4ef823d1855037e02a80de81cf04140aa40df9456249c4588023132e0b1418b90f306a618a419c863516e602762618abe812f008c253804917b201ac04b802b03d20c5c65a4097894e2f642a38a2b00aa035c851817d108e277c815815b001501be572816701bd015602a81dd15c901560f280548013269c004405595ca003c2a08935056640ec073809d012e1c0c20d833d035e01bc02a40df81be02c40d48bc881bf0c746e0831d0f961de42628d311a9e037c2b5412b8b7a059c0af84c30942127409541e582be2b920efc107108d07762a0817c83b33a0402c41cd83b2358a0e2c99f067627a2018c4a309520f240e68023155a00c400c86931d0e07120e6c3c90ed200a41ba41c5839204fc10a83dd07ae329a0dbc1d705c1005e2568049002e0dd20d1c023143a068c46b8949038a08ac0fb81cb036312b400c41a38346285450e84ad143212a402480b7135e0b4a0d5c00b0b76058a03ed0c721a6073c03e41a3804a286a003c00703d501e60038078823b001c08e40a5800e02920c2c0070a39017e003805e82fb001c57b4177800e35420bac0071a4d003e003800e81eb001c07a416b800e1fda0b3c0070d3d0586003816082cb001c83e4163800e3e520afc0072131054600386ca8297001c7d84129800e165a089c8090b5a210207dc3171321035e0038bda819f337c75d81431cb902ae48b81071081027e0ea81748087001c2e14039955a012200fc00700da170a004c0070a8e01fc3e68f950142387404f800903da09da008c0231ec2085c677400b801602ac003801f0016287c4a581130022010c1698a2501ae0e7469389a9067603ec251887d0072033a06bc0070226012400582d306fa252c840853f13520d14164833b01ae2364011910681af2d240b9817c819f044c024800b01ae2362021c4a9003d00e6005811300920044011801912d2342c035825d05a500ce09881d118e9002e0898003003e004425180fd09520504024800b12f22a4c0358131191214c455180251539002e005811300920de4067801f0046043461c86810c02434c25180430be600e4019806b02a204a409889871caa24ea094c01f0946274472a8ab28073044c02480391fb5033e0898003003e004425180fd0952050402488c3121a01ac09881b7190205ac48e4043821a07443e2400b803e044c00184a30952)) (q (ReplayFast.packedGroup 6 0x1fac053881510a600940b3802b1066074c1bf8065017735e40e340a7810e12b40848017014e20cc7408852814f041402d81cf010e12b400b8109014e0094015806506fe2c7c35084a10bda3f0442040a7810e12b400b80a68157021c25680170872029e0848852812b0ca40324087810e10e40018087004a07a400b803f04f220dc5b184a3012a02ec1538210812b000c0f48279106e02dc727813d1d59020600185450101013600b803f012a013403c40a58e76198c03a404d895a02540268017017e04145908852812b013400b803f020a02542568065004a00ac26b80bf028616f459084a1102a20248b6811310821afc342810a812b00940a18017007e000c5b180a3094608e403a404d802e00fc04a8025009a2f94051c003106e02dc0bc404d802e00fc08284ad08722d8c0e0804d05e6028c8058354812b021c01b8017017e067c25681f10302214a043c017007e01e6001829880970c5c1a9903101c1005e082818f032a005c05980b501c60d5402584a30185012e0828195002e038c1ac8355016a02cc0c783170e22030a00bc105031e005c0ca8079010e1b9c01b8745012a003c18b8ac7009602740534095820a063c0ca80790dce00dc3a2834f16b606a4064829f03c5021e0ca84ad1f32008c04382a501c1021e25680031f32128c5ad86a7001e06541a785b702f6010c04380cd188e059414f81210b22047465e408783d201342a180a680f3041400b818f0352003c0ca835306aa1b9c86082bd18ba0a4c0218037012a16dc2518a9700f21b3c0808087014a03a427981e8814b041409482d5037e03a204ac017001e0d5415e8105031e06a48608c5d00860a5c149819506a61b9c5ad8d37012a16240c781a906aa0a9c0a9808b01f60bbc0e78065134222ec4f58f8f127e096a04ac105031e06a41aa90c10202317412f80fb012a164c17784f30296029204ac521185a019406789eb045e22ea03cc1a916f5005e0828195002e0d545ad8079012a396a03cc105032a003c0c7801706aa01e40b380a7016a02f4082801706aa0654007818f00f2059c05540bd835200940ba814f0056128c36740aba012029a03cc5bf192e2c9c34a8568802f063c0d48b5b1a62110c494818f03522d6c698815f034e0adc012800f032a059c03c8b2f014e004c0b68175002e00aa01fc4a9020a02f401f8195094e2f9424e818f034a04fc012802b02ea0404205899d03dd00fe25384a9017a10e4012849d000602ac01781e9007e33d405c89d302e23c1a01fc0bd007e084a10ac02f03d2194c77c40bd820a12a405e84a7042a1a1c14540e186b2010c071826d01c1085624e819517ca063c0d28744817b12a405e41ef839207140f58ca8807f15542ab810509520094015803f16b6063c0ba81a91e5500fe08285550aae129c34381ef020e00fa0f7c4a900ca152c012802b0872218410b88d303de085210bc70d0d5a182405b872a842b12a421c8861093a245c39480250056019426b88fd0eea188425980970016055c20581a51a62213c3378241109204c44664213894e12a4012802b0d0e10e42b582a703d200bc108c0b7024a28b2105c5c70a66096201fc68709521fe425484390fd61bdc012802b00ca008c0eb803f102a420c41980d5213a0b14404420791be209c40f42059cce04f476241ff85fa07ac1c041fd8056075408b802e83ef077c7b341f5895e0c842fb41f391fa009401580d5223907be841893283db04c46a24049879601220f5c3d1009107961e7804883bf0f4c02441dd87b201220e2c3dd0091070e1ea8048837714bc02441ad87ae01220bec3cd009105de1ed804882e30eac024416f89620ec20b6c4b1068d002e24d800a82bf13140054157898e002a0a7c16f0015050e2dd800a8283053c238413b80460daa095c00f179104862c78176822f24cc21c88de822b23f4596879c822325fc19d89ce821f2bec6cc40ed86f60122074c6bd039203a40a4813d18ea082c63b40e984e6088423e40e798be085c6ee40d3858e0b144a140c19c9232e40a18eaa815f075c81a81b706ee18bc8ac81330116239c12d405d80ca130c00580af00ba12740608a10815f1284024837d08d102667e581db012713bc34085732009017651a81cf03a6220c228854102fa002c24e8a1108aa1284024837d00ca14c45e7810503820bbc02d8167059a281402e82ad0116407a048c5550ac9021e0b6800a80fb18ac320807c80cb28cc575843900ca0264575406581a627a445c806510ba087c01581d7010e024c00580af094e0244863862f0266214454787750e5a40343b98725054e041c42781ee8133024c00587db013102be06989e91172019442e821f0056075c04380930016024486386310bda18bc2e887db155e2b74575809b151e026626384c51a621c5a049c06510ba22e410f802b03ae034c4f48091218e18a4346808710a212c40ad8205096a12741c4409180ca02ba043c09115d6019442e88b9043e00ac0eb80d313d21f6c01190c7211218bc4e481530ba20a9c0c781050126021c547409386aa3f24147409181a60712043c26317360244557406581a627a44cf82c900ca2144011800309422b2461286370cf22e842538aae80cb087c5758003094222e401581d30d0e2abc01180d301ce2a3c0328e3d013214fc00681f9010e0a94049850b1b3e) (ReplayFast.packedGroup 6 0x24e1698055000e068c2298883010e237c0458025005600740eb87e51f96024c23b408b810e0b4c46f805d143a114c012802b06fe0434502808b00fe220c0e98473083a370a045c9b311be0b1c85e805d2052287202cc05500b1021e043802314220194045808f82861daa045c0250056135c0ec8a0500ba28742a083ef16923eb433e85df204a24a2043c0ab1106021c0e9808f1366019404c808b0a7e10a4212837707d6043c58f40999106074c043808f136608bc12c861b0b9e21e4386408f9d02021a044c9b31106071c03240879106017450e8a0514220094032850d0055021602d80e08107020c0e181eb19e1020e0fb8cf280b7016c67681df1ead016e02481dd19dd012e0ab80550096360402a815f1a71012e02585450151012e02a86870596016c082805505ce021c60a804b05960bac244805a809701940158055059610e41168ab100fe01bc054804b0d12099c02a84390d5a20744d08a9117462b2a025c67b16e22b2a010c711062e16f400382850046021c24e812301ae005c1ac826b03fa378a003c007003a035c29e80210e2224cc003801d01ae14f4010849d0e2201bc2a180cd00ca02d400b8a910096271c06f4021800e007406b853d1469001e01080dd0042017401080250056001c16b849d002e002c041897514f6045416284550b4e18a401384fc8107005c012802b093a020c13188a28107005c015849d03ae020c162897f06fe0262041c02b03ae005c16b849d01060b7c41d862f02661cb41538d8081070dfc16f8fcb0c6217b404d402789ae0192010ca351342169c24e8ab10016115400382c510a61f1c16b85bd00ca28243ce874d0c520ddc27e84d909ae02e40158dbf152200b404790e6800f0394074802101ca0b2c06785bd093a28d40058089010a18640138007002640ca010c0e50b7a12740758a3510a600840118017001636fc041807b000a30b42ac808505d2366a075c0e501d31c4402e40858596016c6b190871e22021202ec05d015503962de849d10c21fe448588df1266005c0b3800b11fa07cc0ed867d0ba640441f7806481c7007409a8e34804f009c1688fbd037a148c81940e19eb633c40f28f5e81933ba478280ed058500fe00e803f094e021c06b853d01921c44887800a819300fc165801d010e035c29e82bb11360a0c1e080b30632189407b403f894e007406b853d146a021c00e80d70192033429e803f003a035c29e801700ca032405a8153029e2a4449980df804607441708ab11e7218a2067caed0e510336058816917910076015808700390326043809c81873fec36d40b5810e22ec2de8043010e14f406f4087801e0152042c0f3206501163148c06806b011401a8085094e021c01085450152082400780170a8a1564548806502de30b41f78e1f06be005401381cd024d02a60a18042810f39540104085806a0084007801703c215642538123004630b418b8e0680a7282404340458042151400b8045016a00d431284a7001e078409181b30085011639f8020806b02e40dd80210a8a30b42ac8c3d0085008601a8c870042058c6168559187900d6548802b004202e401a86870046005c6008116806b00ac64380210046003c00b8035022e07340228143185a15647b58e230ade0ba460a806f01d613942da80f4808b02e426a801708c22ac201ac263156100866168c87005602e426a88bb13422eac5a8400b82ae00d4011801700160c5c022802b03d200bc6f1815d1c8e014c010814f06b20504072812a80a72024098806f108101160058035004a214c0a7803f80960642005c2cb006a035c03791330d0e00fc012806510a6053c1988191066a186419c86ff045a002c2c3878b017230b426c85370bbe1b642e3403f80de00d40a1803f01be059c429403f805600d406f8809108220ec00b8131174e0dfc4198175152100d6032817f0286008c00b803502ce36fc01f831703d200bc6f18123094e085201fc06f006a000c253814302ce2ac4565877d134100d60bf803f006a01dc0618687099601bc3be8146806b00fc0bf8017006a2334165807b0d0e00144bf87b5210e054c0c485ff0cf62dc40378984806b00fc0bf80d7002e01bc645808500060b2c03d80050d0e305401a87b521d6185438d90870c22014c02280a90a920e4c61685590406364462b820f1b0502a6012802b01521df40988b0114f502a654188ab170e2a6a042c17f00460c5c48b877d0262242c3ba8d42807f05fc011801705ae0c5c054815f02ae01bc1a9803f067234d404240a993420094015897501de410c0549034818721bc0468974817b2ac431885ed0de502ae012802a815303544bf40a783ae2d7c0db408790a627ac6dd8aca810b008c49981591595020e45d808d152101360168478807f008c04280830df60a044d540299c0a00a46ff81b51c0207ac7014029835a380a00bc0a7007e021c256801716c604143d480a9035e02ac01490090d4e15ac5584029810e12b401f80a7020a005c5b1897f0f52013402d84a1163a2a6c0988ab1004a10e40b3802914f601ec3ea90eb160102ae80c834f147502a61aa80a7010e12b401f8017009a02ac088897f0f522ac421c8167034e0adc05484cb163a07b454d40ab810e12b401f801716c60414114805a814f021c2568017007e2d8c0558087095a013400b81091012))) (q (q (ReplayFast.packedGroup 6 0x3d52013c0010012009c124829b093a006400281190001009e00288de8013008c002802700aa26cc01b800b004e0024002802b0002207c50280d5011e31140ad80bf17123fcc8154037804e001402a80090056000408b8a05006e26ca01cca05006f035401ac02b000207f4038803a804f00144418009000a2814015800101aa009c19c8005005600040e985c5094e019458f86990b9e02dc3869123136608b43828206804f0024002802b000212740108a1d103e074c502808d0b4a000406a802700ca00be58f86990d461b442fd820a804f023400080d5004e2f02004c005146a0014004888300120194015800503a6000425380b70e3a1a6484a802f1d0202244aa402f800a207c032802b11be041c0574021800a220a006c0050d510026004802b00e20002005c0051469002600280551366002408b802b02760192004c00500aa1aa41a28c1f1a49001600680010012050c002800b12260a140118007004201a418b8bd9007100860008097033219bc035804a80170034004800a801b0004002802300ca003400b8317004200940f4802f1bc622a465a84a702490086000849d11762b2c4f582fb134100360048143000a10e408b828500ca00ac00089eb0276129c3294009802e0014000849d004210e408b800f00a600840328005022e10e400685bd00fe0a1401584d71522002434780988043003422d80210b4a22ec0028861006a21d4012802b002e001403284d7005e1aac0224035804a00ac00288610002005c841889900ca00bc01180368043000400b8005004200940158035008e420c03284d7005e008c01f81f300ee1a4447e4047804200d400280250056003422d801700020194017804711a61fe40ad8fcd0d1e182425380b70e39011e012802b09ae000424e913301a6197201fc0250056135c0008071014d00d60128001094e038a010c001000a127418b835306b206bc86086ce801b000424e800d11560084000849d000a245c00b80250056075c01a89d521062a0c0c58065006f035481a4035800212740028917004a00ac0eb8017180e18bc2ef802300ca02bc5b48a828043000424e8aca801b000424e843915950026000849d1596268422d8464800f129c00040058d0e00060028317000a01740008439000e07a40128000800f001402e8001001210e40038023004a07f45dc80171bc600ac250835902ce02dc4eb8243019100260328009000a000401281fd0046017400b8bb9001a245c229802b120e059c47e400d800a000401281fd00ba10e4015801700460b84131862f0ba2019438e800d02ce1b0a006c005000200940fe802300ba005c17086290056098c05784d7150602d4162897480130014000802503fa008c02e8017087200ac48588a3036e18bc0998065015e40d453d8ef7082a2e0c1ac40058002001400480051c6a0172004c02500ba000c21c82cb007e2d1a002c05d0006000421c83050012228c4bf8025002e00ac0e984a1153604c400689cf007e345c740807b099600145ae8d3a801b0bec03240098002008402e83050872005c0048065001a00dc01a800b008e2a0c44c82fb1395011e012802b06fe451445589d503a602ea01ac05d001201940068037004a00ac00b804703b619dc346803506522a0a023c37f006a2a0a01bc05d000614fc0b3871701220d3c13d8f2f006e011c1f4400d80ba0194012802b002e0c1421c886f03a6455c4ba853f02ce2c2c006808680130094015805d002e10e405c800910de26144f08b50801310e405c80250056002445580d100c90026012802b002e0c1421c8453006a002c032800905922c6c7cd4035966e042a010c71100b900264a180d110e9000601a8ab100ba005c0268933001208242a188bb01ae27ac6df8fc51f2e01944b8858f028608bc5048c051c8a055456583770672132417a80011ff603e2004c035009a24cc02e8017156200ac010800910a6015c4f5807f1176008c00580bd036d015e565893314123012004c02b1266005c004809d004622ec2f489eb00ca08bc02b873502a90086015804d1266017400b8ab1004227ac011806f1c8a1284031404d80ba000c250805d009a019400b8ab11596114c045800f0a8e01fc42980a913d62dc40ad8ad681172b2c4d088bb00462ac417d89eb003a1df4429408783f206cc5ae82a4809b000c39e84331aba00dc6168784806b0174049804d006a008c001808b0cee021c31a84a11596002c4f58f9b1341022e558805d0006022c00b8472810f2ac454886770d1a025201ad06300690136049805d002e2ac4499804d006a151450480a908aa065c6d6404d9266017400b8ab11522021c2b9802320520b6c56586310bda12840264087917624cc0e8893301362a4455880ab005a24cc02e801705be18a404380b588a6169427e40ab9266017400b8ab101360b7c7da863081370b144d0409380ba005c5588a91005604bc049809b126617a411d409b8056024c45d81d315222ac402e80170006022c483806481270174015801715222ac413189330006022c41f86770d1a02540494099a14a0192049c02b002e000c045883f0cee1f7c2508acb0b4a019448384d7039e13f402589a1059227aa045c453010f1284565405d946a022c04382d311be024c4d9805d143a114c2d280250056026433b80270d55026602e8fc11439) (ReplayFast.packedGroup 6 0x3e6425180fd004200b4031823f12de006c53f4005800212b409280271f32128c07e800f002a008400680051b7e07a40088063132a22bc0198abc803704c463a4011800200340078015000a36fc0f4801f095a04947cc84a301fa008468480c1016e006a002c001095a04940138f99094603f400a8043002e00340158005007e00b46348d091d0e1a4c008801c807f00042568125002e002c251830500422a0401f8972804f00040078047004a00ec00681e9002a449401584ad073a3e6425180fd002e04940138c5f1d0e1a4a023c001095a011600b800b09460c14010802b12fa2a64092803f8f3a04c413f863080770084006802b013d00c6000802b023e03fc000400b800212b40008b91000217dc2d8800b001a00ac00b8023024600a2017c97304c62652005c00b06b200bc160800d00562f5a005c00f06a60d6414a800b1fee0104015802f00620e741ac800b21820d4c7c6800d0046021400383bf1d0e0652018c00b06a60d6401780411f1a00340188c19032900c60008cd50bed00be00084ad0061002e0008041005e002c892402f8002008c012802b00820e745c883590e762bfc0424021800212b40178007001a00ac00b8021024600ec554839d1f7e009409c812518b2245409888ca8077003401580210246001c00b81250076385c63480611c2207ac70a403b801a049401580210246001c00b803918de06b4636403980c200e470d81ad1c3100e60be80491c4100860108001005e001c00b80150cd2001407e8f99001a011401c803b030e00fa022c001005e001c00b80150cd2001407e8f99004a00fe0178007001a00ac05b812511f2243c48188c5005a080201dc039016e439c49240059f3200340158c1904fa001465186488043001c01580fd1f32003401781c91d0e3384349802080630004006800b006219a2017c01500020104006802f001e44946df89250076217a017c001095a00bc003800d007e012c4928045008d012e000853f002a19a2023c001001a150c6d680c304dd01160408000807f00040178007001a00ac01f88ff120624142a18171002e09c40918103024a31aa01fc02f000e00340158045002e048c01f4045801a001c48a812512560004003802b002e0034091802f02e201145d087f504e2150c0818c6a808b05c42d48e88807f009429f890f124205cc081812502e231aa017c041007e14fc0068173005e059a020c4ad000100fe00084ad016e001c0158017001a2454484845300c62f3c42e403b801a049405b8bf903d23e6465f4039837624aa01bc0d9006b09d40734019816e0a640128836802b000425680010b7e04b42de80a5005e006400a402f8056048c01781b3004a01e2017c02b014606ca00cc7911f320062015c4a90001002604181b50011009e28380c102ee05f465d4021802200740108f82803b00740bb817d1a1d004600881c5035a07ac6814011802234240248d1080433e1c0f28d18803b36dc683401982f20be40d68380802b07fc0bc401183ba077c7bf400b80463e64152400999de020c7b081c51ebd00160ca806d18a5000e00084ad00160034002800300460494004894d016e33ca004c001001600340028009004a0b3c76989ad0306254a005c00b001b0684000400b8002002c1a284ad0009002e00084a300160e64027814d096d002e7ea84ad0006079a004cf810001000e4b4800117ca000c0028345003206e47cc8bd91ffe01d415f873b093a16c400a80b3209a0bbc2ca805f02c2002402080ca80130834405886302120942003c4a30001001600080070b62006451d8bd90002008c00385b1003216bc0e5800501060042003c001000e00240ce8a3a8013000417485f6800f00040cd83fa800b00040cd80010946000416582eb14760144001828315da00142d783c5018e0eec409826519b100162de8151030a05ac85680c51db63a9a000c001004a002a000c005146a0014004800100aa001c2a0800d031a2d22006c023000e001446f8009140a00ac076800100aa00fc4d94001801a00740028009140a00ac000841d004e237c00380ed0041009e2538034801b0014441802b00122814000849d0346169440f808d001a074c06a806509ae2c7c5e086a30bf60964116822f005e440c4d9400d801200ac0028a051106237c000881f01aa075c002841d020e40d40324009800a28d4006800500aa00dc00480270636001420e8001094e12746228f9d182100de2a38005035e0d22013c001094e12745f38d25003201ca006c001094e001424e802700460064005853f1d0205cc0068345024a33aa013c00511060194002841d004e00ac40f88df020e02bc51a4027806e009c00084a7093a045c385811b1f4e006417640378002129c013800511be00d624e8192804f00740008009000a12740d189b30046009c03e8685090a06aa013c023003a00144d982c7000212740d1802b1106075c16c86290c6a3e6c4aa4021800a26cc44181d7006d0026013803b000a0b5c0118001005600e401382d7001200840028a35004600ec050915906ee00d201fc1fd006d00ee0048005003a26ca010c005001200744d98001094e009c163802b0042075c0118065213a05f45794037816e00ea013c027006e045c4304037804e008400084a7001200740068009003a00141a280010046127402c86530032)) (q (ReplayFast.packedGroup 4 0x1b4c25280e0801700040d88002800b0004256800f000a10e400b4005801e10e400780150412002c00a800f0a8a3a3c008800d0056001414c8123060a00840188255006e073c32b802d12e62a2c0dd8d64802b004400583050042005400c82c516ca00b40318a86803300340158005053200bc0104015801e00540b14011800a00844038011108a075403180ac8023003c00a8284801f0014010800f004a004400b80190fd2201c0e880ac8033002c182802116ca195c16281d110d9005e022800080230494000800d0056001400780250532005c09184a3007200446378ffb030e05f41e18c6a802f0ddc0078025004200ac0e781d11d1a22840168896801f0084007801703aa00ec0e8802d115e012c11f4017801e00340f4802b000a048c00b8019035a37a200bc00d03d200ac0028123002e37aa007c00d001607a4015800502460c14010800f00362fc4398801d1bd6036c41b824d0fc10076008800d005600140918019006a089c0fd8de08037003401580050246379c00c8f048023003401580050246317c00c8cbe801f001400583050042003442a803b1dba1f9a002c001002a0084006802b094612b400780fd1f3204940028025224a0e740f480111902030442a813104490046000800d001e001401281e9002a44942568125004e) (q (ReplayFast.packedGroup 2 0x140118028800b0014084800e800301047cc8023000200ac003804103ea0022000c001004600ac003804100b607d457f4005800a0512007c00505a5003600283108003008c000800d19e100060008023094612b45ec8fff00ea380c00980b1026e0812006cec50002019c00181491b4a380c01e80f11faa) (ReplayFast.packedGroup 0 0xe002c0068041000e00ac0fa80030056000409180070082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32031 : (runProg 6 (evenMask 217) (s32031,get4 s32031 0) p32031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h63 h64 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have u111 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u110 110) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2506 u80 80) u104 104) u110 110) 112) u128 128)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s32031 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4956 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5600 u32 32),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1918 u117 117),(R Z6516 u104 104),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z3456,Z7130,Z3456,Z3456⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5244 u32 32) u56 56),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5722 u56 56),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2187 u110 110),Z6756,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3715,(R Z7293 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z431 65),Z5374,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,Z5984,Z1364,Z1364⟩,⟨(R Z2612 u116 116),Z6855,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4219,(R Z7537 u116 116),Z4219,Z4219⟩⟩,⟨⟨Z653,(R Z5473 u91 91),Z653,Z653⟩,⟨Z1734,Z6248,Z1734,Z1734⟩,⟨(R u121 Z2953 121),(R Z6969 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4495,(R Z7803 u104 104),Z4495,Z4495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4991,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z986 20),(R Z5627 u32 32),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6598,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3533,(R (R Z7165 u104 104) u116 116),Z3533,Z3533⟩⟩,⟨⟨Z293,(R Z5274 u56 56),Z293,Z293⟩,⟨(R u71 Z1174 71),(R Z5764 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6782 u80 80),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3782,Z7336,Z3782,Z3782⟩⟩,⟨⟨(R Z488 u76 76),Z5403,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6040,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2661 u116 116),(R Z6886 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4299 u117 117),Z7597,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5506 u56 56) u60 60) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,(R Z6312 u80 80),Z1761,Z1761⟩,⟨Z3018,(R Z7025 u116 116),Z3018,Z3018⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5027 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R Z5659 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),Z6715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3591,Z7202,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z329 71),(R Z5318 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1234 u84 84),(R Z5807 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2346 u110 110),Z6805,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3837,(R Z7444 u80 80),Z3837,Z3837⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5428 u56 56) u91 91),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1582,(R Z6112 u80 80),Z1582,Z1582⟩,⟨(R u126 Z2813 126),Z6906,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4363 u60 60) u91 91),(R Z7676 u116 116),(R (R Z4363 u60 60) u91 91),(R (R Z4363 u60 60) u91 91)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5528 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z6376,Z1814,Z1814⟩,⟨(R u126 Z3204 126),Z7058,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5206 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R Z5684 u56 56),Z1106,Z1106⟩,⟨(R u121 Z2117 121),Z6735,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3651,Z7240,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z361 71),Z5352,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5855 u60 60),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2547 121),Z6829,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4060,(R Z7499 u116 116),Z4060,Z4060⟩⟩,⟨⟨Z621,(R Z5449 u91 91),Z621,Z621⟩,⟨(R u1 Z1672 1),Z6178,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6931,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4447 u32 32),(R Z7752 u116 116),(R Z4447 u32 32),(R Z4447 u32 32)⟩⟩,⟨⟨Z908,(R Z5577 u117 117),Z908,Z908⟩,⟨(R u108 Z1846 108),(R Z6444 u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z3376,Z7084,Z3376,Z3376⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4964 u60 60) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),(R Z5609 u32 32),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1922 u117 117),Z6534,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3472,Z7137,Z3472,Z3472⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5249,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5741 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2213 u44 44),(R Z6762 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3721,(R Z7297 u80 80),Z3721,Z3721⟩⟩,⟨⟨(R u12 Z453 12),(R Z5379 u56 56),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u12 Z1397 12),Z5992,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2623,(R Z6861 u116 116),Z2623,Z2623⟩,⟨(R Z4247 u60 60),(R Z7566 u116 116),(R Z4247 u60 60),(R Z4247 u60 60)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5483 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,Z6264,Z1743,Z1743⟩,⟨(R u121 Z2957 121),(R Z6980 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4504 u56 56),(R Z7832 u116 116),(R Z4504 u56 56),(R Z4504 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4997,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z990 20),(R (R Z5639 u32 32) u117 117),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6632,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3563,(R Z7188 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z297,(R Z5282 u56 56),Z297,Z297⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5780 u56 56),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6786 u80 80),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3801,(R Z7401 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R Z492 u76 76),(R Z5408 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1485,Z6056,Z1485,Z1485⟩,⟨Z2665,Z6890,Z2665,Z2665⟩,⟨(R Z4308 u60 60),Z7604,(R Z4308 u60 60),(R Z4308 u60 60)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5513 u32 32),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1765,(R Z6328 u80 80),Z1765,Z1765⟩,⟨(R u57 Z3032 57),Z7039,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4584 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5047 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5664,Z1076,Z1076⟩,⟨(R Z2053 u56 56),Z6719,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3596,Z7207,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5323 u91 91) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R Z5812 u60 60) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6809,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3861,(R Z7452 u80 80),Z3861,Z3861⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5434 u32 32) u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1603 u127 127),Z6124,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2821 u117 117),Z6911,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4388,(R Z7703 u116 116),Z4388,Z4388⟩⟩,⟨⟨(R u65 Z854 65),(R Z5538 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z6400,Z1818,Z1818⟩,⟨Z3318,(R Z7063 u104 104),Z3318,Z3318⟩,(R Z4687 u60 60)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z5214 u91 91),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1114,(R Z5696 u60 60),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3675,(R Z7255 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z387,Z5357,Z387,Z387⟩,⟨Z1328,(R (R Z5866 u56 56) u60 60),Z1328,Z1328⟩,⟨Z2576,Z6838,Z2576,Z2576⟩,⟨(R Z4071 u32 32),(R Z7510 u116 116),(R Z4071 u32 32),(R Z4071 u32 32)⟩⟩,⟨⟨Z628,(R Z5454 u91 91),Z628,Z628⟩,⟨(R u65 Z1695 65),Z6192,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6937 u80 80),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R (R Z4456 u32 32) u117 117),(R Z7762 u104 104),(R (R Z4456 u32 32) u117 117),(R (R Z4456 u32 32) u117 117)⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5582 u60 60) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6460,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3384,(R Z7090 u104 104),Z3384,Z3384⟩,(R Z4934 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4971,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z977 20),(R (R Z5615 u32 32) u60 60),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1928,Z6544,Z1928,Z1928⟩,⟨Z3505,Z7145,Z3505,Z3505⟩⟩,⟨⟨Z269,(R Z5256 u60 60),Z269,Z269⟩,⟨(R u71 Z1158 71),(R (R Z5750 u56 56) u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6767,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3738,(R (R Z7302 u80 80) u104 104),Z3738,Z3738⟩⟩,⟨⟨Z472,Z5385,Z472,Z472⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),Z6008,(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2637,(R Z6867 u116 116),Z2637,Z2637⟩,⟨Z4266,(R Z7586 u116 116),Z4266,Z4266⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5494 u91 91),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1753,(R Z6288 u116 116),Z1753,Z1753⟩,⟨(R u121 Z2961 121),Z6991,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4531⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5008 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R (R (R Z5647 u32 32) u56 56) u117 117),Z1038,Z1038⟩,⟨(R u7 Z1987 7),(R Z6656 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3569,(R Z7192 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z320 71),(R Z5301 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R (R Z5786 u56 56) u60 60),Z1222,Z1222⟩,⟨Z2295,Z6794,Z2295,Z2295⟩,⟨Z3808,(R Z7413 u80 80),Z3808,Z3808⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5413 u60 60) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1496 u94 94),Z6078,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u20 Z2682 20),Z6894,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨(R Z4332 u91 91),(R Z7632 u116 116),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R Z5518 u32 32) u56 56),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1790,Z6352,Z1790,Z1790⟩,⟨(R u121 Z3047 121),Z7043,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4604⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5052 u60 60) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5670 u60 60),Z1088,Z1088⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨Z3620,Z7215,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z337 7),(R Z5336 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z5828 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u111 Z2453 111) u127 127),Z6817,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3880,(R Z7462 u80 80),Z3880,Z3880⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),(R (R (R Z5439 u32 32) u91 91) u117 117),(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6136,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u63 Z2842 63),Z6919,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4406 u117 117),Z7734,(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩,⟨⟨(R u20 Z875 20),Z5551,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1824,Z6410,Z1824,Z1824⟩,⟨Z3326,(R Z7072 u80 80),Z3326,Z3326⟩,(R Z4699 u56 56)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5222 u32 32),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1123 u94 94),(R (R Z5703 u60 60) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6748,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3690,Z7266,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z415 65),(R Z5361 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1340 u94 94),Z5960,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6843 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z4091,Z7521,Z4091,Z4091⟩⟩,⟨⟨Z641,(R (R Z5460 u91 91) u117 117),Z641,Z641⟩,⟨(R u65 Z1703 65),Z6208,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2945 57),Z6950,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4471,(R Z7774 u116 116),Z4471,Z4471⟩⟩,⟨⟨(R Z916 u84 84),(R Z5589 u32 32),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1885,(R Z6476 u104 104),Z1885,Z1885⟩,⟨Z3390,Z7098,Z3390,Z3390⟩,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4981 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z982 20),(R (R Z5621 u32 32) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1956,Z6576,Z1956,Z1956⟩,⟨Z3524,(R Z7153 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z288,(R Z5266 u60 60),Z288,Z288⟩,⟨(R u71 Z1167 71),(R Z5758 u56 56),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2224 108),Z6772,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3775,Z7322,Z3775,Z3775⟩⟩,⟨⟨Z484,Z5391,Z484,Z484⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z6028,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2657,(R (R Z6876 u104 104) u116 116),Z2657,Z2657⟩,⟨Z4279,Z7591,Z4279,Z4279⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5500 u56 56) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,(R Z6300 u80 80),Z1757,Z1757⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6996 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4547 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5018 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,Z5654,Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z6688 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3575,(R Z7196 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5308 u60 60) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z5794 u60 60),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6798,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3825,(R Z7428 u80 80),Z3825,Z3825⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5420 u91 91),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1553,Z6102,Z1553,Z1553⟩,⟨(R (R Z2743 u54 54) u61 61),Z6900,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4354 u91 91) u117 117),Z7646,(R (R Z4354 u91 91) u117 117),(R (R Z4354 u91 91) u117 117)⟩⟩,⟨⟨(R u1 Z823 1),Z5523,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,Z6364,Z1802,Z1802⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7051 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4641 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5196,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5677 u56 56),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2093 57),Z6731,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3642,Z7227,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z341 7),(R Z5344 u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5833 u60 60) u117 117),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z6822,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3884,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3884,Z3884⟩⟩,⟨⟨Z606,(R Z5444 u91 91),Z606,Z606⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6152 u104 104),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6924,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4422 u32 32),Z7742,(R Z4422 u32 32),(R Z4422 u32 32)⟩⟩,⟨⟨Z895,(R Z5562 u117 117),Z895,Z895⟩,⟨Z1831,Z6424,Z1831,Z1831⟩,⟨Z3339,(R (R Z7077 u80 80) u104 104),Z3339,Z3339⟩,(R (R Z4715 u60 60) u117 117)⟩⟩,⟨⟨⟨Z194,(R Z5236 u32 32),Z194,Z194⟩,⟨(R Z1128 u94 94),(R Z5714 u56 56),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6752,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3708,(R Z7276 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z424 65),Z5367,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,Z5974,Z1352,Z1352⟩,⟨(R Z2607 u116 116),Z6849,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4115 u60 60),(R Z7529 u116 116),(R Z4115 u60 60),(R Z4115 u60 60)⟩⟩,⟨⟨Z649,(R Z5465 u91 91),Z649,Z649⟩,⟨Z1723,Z6232,Z1723,Z1723⟩,⟨(R u121 Z2949 121),Z6960,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4478,(R Z7796 u116 116),Z4478,Z4478⟩⟩,⟨⟨Z943,(R (R Z5594 u32 32) u117 117),Z943,Z943⟩,⟨Z1895,Z6496,Z1895,Z1895⟩,⟨Z3439,Z7112,Z3439,Z3439⟩,(R Z4950 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4961 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),(R Z5602 u32 32),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1919,(R Z6526 u116 116),Z1919,Z1919⟩,⟨Z3458,(R Z7132 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5245 u32 32) u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5723 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,⟨Z3716,(R Z7294 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z436,Z5376,Z436,Z436⟩,⟨Z1365,Z5986,Z1365,Z1365⟩,⟨Z2613,Z6856,Z2613,Z2613⟩,⟨Z4235,Z7538,Z4235,Z4235⟩⟩,⟨⟨Z654,(R Z5475 u91 91),Z654,Z654⟩,⟨Z1735,Z6252,Z1735,Z1735⟩,⟨(R u121 Z2954 121),Z6970,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4496,(R (R Z7810 u104 104) u116 116),Z4496,Z4496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4992,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z987 20),(R (R Z5628 u32 32) u117 117),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6600,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3534,(R Z7172 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z294,(R Z5275 u60 60),Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z5765 u56 56),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6783 u80 80),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3783,Z7337,Z3783,Z3783⟩⟩,⟨⟨(R Z489 u76 76),(R Z5404 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6044 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2662 u116 116),Z6887,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4303 u56 56),Z7598,(R Z4303 u56 56),(R Z4303 u56 56)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5509 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,(R Z6316 u80 80),Z1762,Z1762⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7026,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4579 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5034 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1073 u117 117),(R Z5660 u56 56),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6716 u80 80),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3593,Z7203,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z330 71),(R Z5319 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5808 u56 56),Z1235,Z1235⟩,⟨(R u112 (R u111 Z2428 111) 112),Z6806,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3840,(R Z7445 u80 80),Z3840,Z3840⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5429 u60 60) u91 91),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1600 u91 91),Z6114,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2815 126),Z6907,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4364 u60 60) u91 91),Z7688,(R (R Z4364 u60 60) u91 91),(R (R Z4364 u60 60) u91 91)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5529 u56 56),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z6380,Z1815,Z1815⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7059,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,Z4676⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5209 u32 32) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5685 u60 60),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6737,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3658,Z7248,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z363 71),Z5353,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1316,(R (R Z5858 u60 60) u117 117),Z1316,Z1316⟩,⟨(R u121 Z2548 121),Z6830,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4063 u91 91),Z7500,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩,⟨⟨Z623,(R (R Z5450 u91 91) u117 117),Z623,Z623⟩,⟨(R u65 Z1689 65),Z6180,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2908,(R Z6932 u80 80),Z2908,Z2908⟩,⟨(R Z4451 u32 32),Z7753,(R Z4451 u32 32),(R Z4451 u32 32)⟩⟩,⟨⟨Z909,(R Z5578 u56 56),Z909,Z909⟩,⟨Z1848,Z6448,Z1848,Z1848⟩,⟨Z3378,Z7085,Z3378,Z3378⟩,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4966 u32 32),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z974 20),(R Z5611 u32 32),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1923 u117 117),Z6536,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3475,Z7138,Z3475,Z3475⟩⟩,⟨⟨Z247,Z5252,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5744 u56 56),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z6763,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3722,(R Z7298 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u12 Z455 12),(R Z5380 u60 60),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z5996,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2632,Z6862,Z2632,Z2632⟩,⟨(R Z4248 u60 60),Z7568,(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩,⟨⟨Z683,(R (R Z5484 u91 91) u117 117),Z683,Z683⟩,⟨Z1744,Z6268,Z1744,Z1744⟩,⟨(R u121 Z2958 121),Z6983,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4506 u60 60),(R (R Z7848 u104 104) u116 116),(R Z4506 u60 60),(R Z4506 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4998 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z996 20),(R (R Z5641 u32 32) u60 60),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1977,(R Z6636 u104 104),Z1977,Z1977⟩,⟨Z3564,(R Z7189 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z298,(R Z5283 u60 60),Z298,Z298⟩,⟨Z1210,(R Z5781 u60 60),Z1210,Z1210⟩,⟨(R u108 Z2282 108),(R (R Z6788 u80 80) u104 104),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3803,(R Z7403 u80 80),Z3803,Z3803⟩⟩,⟨⟨Z493,(R Z5409 u56 56),Z493,Z493⟩,⟨Z1487,Z6060,Z1487,Z1487⟩,⟨Z2669,Z6891,Z2669,Z2669⟩,⟨(R Z4316 u91 91),Z7612,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5515 u32 32),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,(R (R Z6332 u80 80) u104 104),Z1773,Z1773⟩,⟨(R u57 Z3033 57),Z7040,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4591⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5048 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5666,Z1077,Z1077⟩,⟨(R (R Z2054 u48 48) u56 56),Z6720,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3609,Z7209,Z3609,Z3609⟩⟩,⟨⟨Z334,(R (R Z5324 u56 56) u91 91),Z334,Z334⟩,⟨(R u121 Z1268 121),(R (R Z5814 u56 56) u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6811,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3866,(R Z7453 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z5435 u32 32) u91 91),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6128,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2825,(R Z6912 u104 104),Z2825,Z2825⟩,⟨Z4390,Z7704,Z4390,Z4390⟩⟩,⟨⟨(R u65 Z856 65),(R Z5540 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z6404,Z1819,Z1819⟩,⟨Z3319,(R Z7068 u80 80),Z3319,Z3319⟩,(R Z4688 u60 60)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5216 u91 91),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1115,(R Z5699 u56 56),Z1115,Z1115⟩,⟨(R u121 Z2126 121),Z6741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3677,Z7256,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z389 1),Z5358,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),(R (R (R Z5869 u56 56) u60 60) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6839,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z4079,Z7513,Z4079,Z4079⟩⟩,⟨⟨Z631,(R Z5455 u91 91),Z631,Z631⟩,⟨(R u65 Z1698 65),Z6194,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6938 u80 80),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4462 u32 32) u60 60),(R Z7768 u116 116),(R (R Z4462 u32 32) u60 60),(R (R Z4462 u32 32) u60 60)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5584 u56 56) u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z6464,Z1871,Z1871⟩,⟨Z3385,(R Z7093 u116 116),Z3385,Z3385⟩,(R Z4935 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4975 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z978 20),(R Z5617 u32 32),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1931,(R Z6550 u104 104),Z1931,Z1931⟩,⟨Z3512,Z7146,Z3512,Z3512⟩⟩,⟨⟨Z270,Z5262,Z270,Z270⟩,⟨(R u71 Z1161 71),Z5753,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 (R u108 Z2221 108) 111),Z6768,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨Z3739,Z7308,Z3739,Z3739⟩⟩,⟨⟨Z473,(R Z5386 u117 117),Z473,Z473⟩,⟨(R (R Z1442 u84 84) u91 91),(R Z6012 u104 104),(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨Z2651,Z6868,Z2651,Z2651⟩,⟨Z4271,Z7588,Z4271,Z4271⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5495 u91 91) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1754,Z6292,Z1754,Z1754⟩,⟨(R u121 Z2962 121),Z6992,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4535⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5010 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,(R (R (R Z5648 u32 32) u60 60) u117 117),Z1041,Z1041⟩,⟨(R u7 Z1990 7),(R Z6668 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3570,(R Z7193 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z321 71),(R Z5304 u56 56),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,Z5790,Z1223,Z1223⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6795,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3809,(R Z7414 u80 80),Z3809,Z3809⟩⟩,⟨⟨Z519,(R (R Z5415 u56 56) u60 60),Z519,Z519⟩,⟨(R Z1497 u94 94),Z6080,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2735,Z6895,Z2735,Z2735⟩,⟨(R Z4336 u91 91),Z7634,(R Z4336 u91 91),(R Z4336 u91 91)⟩⟩,⟨⟨Z811,(R (R Z5519 u32 32) u60 60),Z811,Z811⟩,⟨Z1791,Z6356,Z1791,Z1791⟩,⟨(R u121 Z3058 121),Z7044,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4614 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5054 u56 56) u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5674,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z6726 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3632,Z7217,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z338 7),(R Z5338 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R Z5829 u56 56),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,Z6818,Z2507,Z2507⟩,⟨Z3881,(R (R Z7463 u80 80) u104 104),Z3881,Z3881⟩⟩,⟨⟨Z599,(R (R (R Z5440 u32 32) u56 56) u91 91),Z599,Z599⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6138,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2848 u56 56),Z6920,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4408 u117 117),(R Z7736 u104 104),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩,⟨⟨(R u20 Z877 20),(R Z5555 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1825,Z6412,Z1825,Z1825⟩,⟨Z3328,(R Z7073 u80 80),Z3328,Z3328⟩,(R Z4703 u60 60)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5223,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z5705 u56 56) u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6749 u80 80),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3691,(R Z7267 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z418 65),Z5363,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z5964,Z1346,Z1346⟩,⟨Z2593,(R Z6846 u116 116),Z2593,Z2593⟩,⟨Z4104,Z7522,Z4104,Z4104⟩⟩,⟨⟨Z644,(R (R Z5461 u56 56) u91 91),Z644,Z644⟩,⟨(R u65 Z1704 65),Z6212,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2946 57),Z6951,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4472,(R Z7777 u104 104),Z4472,Z4472⟩⟩,⟨⟨Z917,(R Z5590 u32 32),Z917,Z917⟩,⟨Z1888,(R Z6488 u116 116),Z1888,Z1888⟩,⟨Z3425,Z7101,Z3425,Z3425⟩,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4983 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z983 20),(R (R Z5622 u32 32) u56 56),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1957,Z6580,Z1957,Z1957⟩,⟨Z3527,(R Z7156 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z289,Z5268,Z289,Z289⟩,⟨(R u71 Z1169 71),(R Z5759 u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 Z2233 111),Z6773,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3776,Z7326,Z3776,Z3776⟩⟩,⟨⟨Z485,(R Z5393 u117 117),Z485,Z485⟩,⟨(R (R Z1446 u76 76) u84 84),Z6030,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2658,(R Z6883 u116 116),Z2658,Z2658⟩,⟨Z4280,(R Z7592 u104 104),Z4280,Z4280⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5501 u60 60) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R Z6304 u80 80),Z1758,Z1758⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7000,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5019 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,Z5655,Z1054,Z1054⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6710 u116 116),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3578,(R (R Z7197 u80 80) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5310 u56 56) u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1230 u84 84),Z5802,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u111 Z2332 111),Z6799,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3830,(R Z7433 u80 80),Z3830,Z3830⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z5423 u91 91),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u63 Z1566 63),Z6104,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6903,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4356 u91 91) u117 117),(R Z7647 u104 104),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨(R u65 Z840 65),Z5524,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z6368,Z1803,Z1803⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7054,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4642 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5198,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5678 u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z6732,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3644,Z7230,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z342 7),(R Z5346 u32 32),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5835 u56 56) u60 60),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2535 121),Z6823,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3886,Z7490,Z3886,Z3886⟩⟩,⟨⟨Z609,(R Z5445 u91 91),Z609,Z609⟩,⟨Z1659,Z6168,Z1659,Z1659⟩,⟨(R (R Z2873 u117 117) u127 127),Z6925,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4423 u32 32),(R Z7743 u104 104),(R Z4423 u32 32),(R Z4423 u32 32)⟩⟩,⟨⟨Z897,(R Z5563 u56 56),Z897,Z897⟩,⟨Z1834,Z6428,Z1834,Z1834⟩,⟨Z3372,(R (R Z7080 u80 80) u116 116),Z3372,Z3372⟩,(R (R Z4716 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5237 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5715 u60 60),Z1129,Z1129⟩,⟨(R u108 Z2164 108),Z6753,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3710,Z7277,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z427 65),(R Z5369 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z5976,Z1358,Z1358⟩,⟨(R Z2608 u116 116),Z6850,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z4116 u60 60),Z7530,(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩,⟨⟨Z650,(R (R Z5469 u91 91) u117 117),Z650,Z650⟩,⟨Z1724,(R Z6236 u80 80),Z1724,Z1724⟩,⟨(R u121 Z2950 121),Z6961,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4480,Z7797,Z4480,Z4480⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5595 u32 32) u56 56),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1897,Z6500,Z1897,Z1897⟩,⟨Z3443,(R Z7126 u116 116),Z3443,Z3443⟩,(R (R Z4953 u32 32) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4962 u91 91) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z971 20),(R (R Z5606 u32 32) u60 60),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1920 u117 117),(R Z6528 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3469,(R Z7135 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5247,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5730 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6758,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3718,(R Z7295 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z440,Z5377,Z440,Z440⟩,⟨Z1394,Z5988,Z1394,Z1394⟩,⟨Z2619,Z6857,Z2619,Z2619⟩,⟨(R Z4239 u117 117),(R Z7544 u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨Z657,(R (R Z5479 u60 60) u91 91),Z657,Z657⟩,⟨Z1740,Z6256,Z1740,Z1740⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4499 u117 117),Z7822,(R Z4499 u117 117),(R Z4499 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4993,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z988 20),(R (R Z5629 u32 32) u56 56),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6604,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3550,Z7174,Z3550,Z3550⟩⟩,⟨⟨Z295,Z5277,Z295,Z295⟩,⟨Z1177,(R Z5766 u60 60),Z1177,Z1177⟩,⟨(R u108 Z2276 108),(R Z6784 u80 80),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3784,(R Z7338 u104 104),Z3784,Z3784⟩⟩,⟨⟨(R Z490 u76 76),(R Z5405 u56 56),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6048,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2663 u116 116),Z6888,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4306 u60 60),(R Z7600 u104 104),(R Z4306 u60 60),(R Z4306 u60 60)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5511 u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R Z6320 u80 80),Z1763,Z1763⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7037,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4582 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5044 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u117 117),(R Z5661 u60 60),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2031,Z6717,Z2031,Z2031⟩,⟨Z3594,Z7204,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z331 71),(R Z5321 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R Z5809 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u111 Z2429 111) 112),Z6807,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3841,(R (R Z7448 u80 80) u104 104),Z3841,Z3841⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z5431 u32 32) u91 91),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6116,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u126 Z2816 126),Z6908,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4376,Z7691,Z4376,Z4376⟩⟩,⟨⟨(R u65 Z851 65),(R Z5530 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,(R Z6384 u104 104),Z1816,Z1816⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7060,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5210 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,(R Z5694 u117 117),Z1109,Z1109⟩,⟨(R u121 Z2121 121),Z6738,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3663,Z7249,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z366 71),Z5354,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1317,(R (R Z5860 u56 56) u60 60),Z1317,Z1317⟩,⟨(R Z2556 u117 117),Z6833,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4068,Z7502,Z4068,Z4068⟩⟩,⟨⟨Z625,(R (R Z5451 u56 56) u91 91),Z625,Z625⟩,⟨(R u65 Z1692 65),Z6184,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6933 u80 80),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R Z4452 u32 32),(R Z7754 u104 104),(R Z4452 u32 32),(R Z4452 u32 32)⟩⟩,⟨⟨Z910,(R Z5579 u60 60),Z910,Z910⟩,⟨(R u108 Z1853 108),Z6452,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3380,Z7086,Z3380,Z3380⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4967,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z975 20),(R Z5612 u32 32),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1924,Z6538,Z1924,Z1924⟩,⟨Z3501,(R Z7140 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z267,Z5253,Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z5745 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2217 108),(R Z6764 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3733,(R Z7299 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u12 Z456 12),Z5382,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z6000,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2634,Z6863,Z2634,Z2634⟩,⟨(R Z4256 u91 91),(R Z7576 u116 116),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5485 u56 56) u91 91),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1746,Z6272,Z1746,Z1746⟩,⟨(R u121 Z2959 121),Z6986,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4508 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4999 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5644 u32 32) u56 56),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z6648 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3566,(R Z7190 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z317 7),(R Z5290 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,(R (R Z5783 u56 56) u117 117),Z1212,Z1212⟩,⟨(R u112 (R u108 Z2285 108) 112),(R (R Z6791 u80 80) u116 116),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3805,(R (R Z7409 u80 80) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u12 Z496 12),(R Z5410 u60 60),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1490,Z6068,Z1490,Z1490⟩,⟨(R u20 Z2670 20),Z6892,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨(R Z4322 u91 91),(R Z7621 u116 116),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5516 u32 32),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1787,(R (R Z6344 u80 80) u116 116),Z1787,Z1787⟩,⟨(R u57 Z3034 57),Z7041,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4592⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5049 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5667,Z1079,Z1079⟩,⟨(R (R Z2055 u48 48) u56 56),Z6722,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3610,(R Z7210 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5325 u60 60) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),Z5823,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2438 111),Z6812,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3868,(R (R Z7459 u80 80) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z5437 u32 32) u91 91),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6130,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u63 Z2836 63),(R Z6915 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4392,(R Z7732 u116 116),Z4392,Z4392⟩⟩,⟨⟨Z859,(R Z5547 u117 117),Z859,Z859⟩,⟨Z1821,Z6406,Z1821,Z1821⟩,⟨Z3321,(R Z7069 u80 80),Z3321,Z3321⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5219 u56 56) u91 91),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1118,(R Z5700 u60 60),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z6743 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3679,(R Z7263 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u1 Z392 1),(R Z5359 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),Z5956,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6840,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z4083,Z7516,Z4083,Z4083⟩⟩,⟨⟨Z632,(R Z5456 u91 91),Z632,Z632⟩,⟨(R u65 Z1700 65),Z6196,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6939 u80 80),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4463 u32 32) u60 60),Z7769,(R (R Z4463 u32 32) u60 60),(R (R Z4463 u32 32) u60 60)⟩⟩,⟨⟨(R Z914 u84 84),(R Z5587 u32 32),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1876,Z6468,Z1876,Z1876⟩,⟨Z3386,Z7096,Z3386,Z3386⟩,(R Z4937 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4977 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z979 20),(R Z5619 u32 32),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1937,(R Z6552 u104 104),Z1937,Z1937⟩,⟨Z3519,(R Z7147 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z284,Z5263,Z284,Z284⟩,⟨(R u71 Z1163 71),Z5756,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u111 (R u108 Z2222 108) 111),Z6770,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3756,Z7311,Z3756,Z3756⟩⟩,⟨⟨Z476,(R Z5387 u56 56),Z476,Z476⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z6022 u116 116),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2655,(R Z6869 u104 104),Z2655,Z2655⟩,⟨Z4275,Z7589,Z4275,Z4275⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5496 u56 56) u91 91),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1755,(R Z6294 u80 80),Z1755,Z1755⟩,⟨(R u121 Z2963 121),Z6993,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5013,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R (R (R Z5650 u32 32) u56 56) u60 60),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6672,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3572,(R Z7194 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z322 71),(R Z5305 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R Z5792 u117 117),Z1224,Z1224⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6796,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3823,(R Z7417 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5418 u32 32) u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1498 u94 94),(R Z6084 u104 104),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6896 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4340 u91 91),Z7637,(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩,⟨⟨(R u1 Z814 1),Z5521,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,Z6358,Z1797,Z1797⟩,⟨(R (R Z3069 u91 91) u127 127),Z7046,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩,(R Z4616 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5193 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1099 u54 54),Z5675,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2089 57),(R Z6729 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3635,Z7220,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z339 7),(R Z5340 u32 32),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1282 u91 91),(R Z5830 u60 60),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2509 57),Z6820,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3882,(R (R Z7466 u80 80) u116 116),Z3882,Z3882⟩⟩,⟨⟨Z602,(R (R (R Z5441 u32 32) u60 60) u91 91),Z602,Z602⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6144,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2857,Z6922,Z2857,Z2857⟩,⟨(R Z4415 u60 60),(R Z7739 u116 116),(R Z4415 u60 60),(R Z4415 u60 60)⟩⟩,⟨⟨(R u20 Z879 20),(R Z5557 u60 60),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1828,Z6416,Z1828,Z1828⟩,⟨Z3333,(R Z7074 u80 80),Z3333,Z3333⟩,(R Z4704 u60 60)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5233 u60 60),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z5708,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6750,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3696,(R Z7270 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z421 65),Z5364,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,Z5968,Z1347,Z1347⟩,⟨Z2596,Z6847,Z2596,Z2596⟩,⟨(R Z4105 u117 117),Z7525,(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩,⟨⟨Z646,(R (R Z5462 u60 60) u91 91),Z646,Z646⟩,⟨Z1706,(R Z6216 u104 104),Z1706,Z1706⟩,⟨(R u57 Z2947 57),Z6953,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4474,(R Z7780 u116 116),Z4474,Z4474⟩⟩,⟨⟨(R u20 Z919 20),(R Z5592 u32 32),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1893,Z6492,Z1893,Z1893⟩,⟨Z3433,(R Z7105 u116 116),Z3433,Z3433⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4987 u32 32) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z984 20),(R (R Z5623 u32 32) u60 60),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1960,(R Z6584 u104 104),Z1960,Z1960⟩,⟨Z3530,(R Z7158 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z290,Z5269,Z290,Z290⟩,⟨(R u71 Z1171 71),Z5762,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6779 u80 80),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3778,Z7332,Z3778,Z3778⟩⟩,⟨⟨Z486,(R Z5394 u56 56),Z486,Z486⟩,⟨Z1447,Z6032,Z1447,Z1447⟩,⟨Z2659,Z6884,Z2659,Z2659⟩,⟨Z4284,(R Z7595 u116 116),Z4284,Z4284⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5503 u56 56) u91 91) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1759,(R Z6308 u80 80),Z1759,Z1759⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7001,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4556⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5021,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1060,Z5657,Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R Z6712 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3579,(R (R Z7200 u80 80) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z327 71),(R Z5315 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u84 84),(R Z5804 u56 56),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u111 Z2334 111),Z6800,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3833,(R Z7435 u80 80),Z3833,Z3833⟩⟩,⟨⟨(R u12 Z547 12),(R Z5426 u91 91),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1574 u32 32),Z6108,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2809 126),Z6904,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4358 u56 56) u91 91),Z7652,(R (R Z4358 u56 56) u91 91),(R (R Z4358 u56 56) u91 91)⟩⟩,⟨⟨(R u65 Z843 65),Z5526,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z6370,Z1805,Z1805⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7055,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4643 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5204 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5681,Z1103,Z1103⟩,⟨(R u121 Z2112 121),(R Z6733 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3645,Z7237,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5348 u32 32) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1312 u58 58),(R Z5853 u117 117),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2541 121),(R Z6827 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4055,Z7491,Z4055,Z4055⟩⟩,⟨⟨Z615,(R Z5446 u91 91),Z615,Z615⟩,⟨(R u1 Z1663 1),Z6172,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6926,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4431 u32 32),(R Z7746 u116 116),(R Z4431 u32 32),(R Z4431 u32 32)⟩⟩,⟨⟨Z899,(R Z5564 u60 60),Z899,Z899⟩,⟨Z1837,(R Z6432 u104 104),Z1837,Z1837⟩,⟨Z3373,Z7082,Z3373,Z3373⟩,(R (R Z4723 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5239 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5717,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2166 108),Z6754,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3712,(R Z7278 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z428 65),(R Z5371 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1359,Z5978,Z1359,Z1359⟩,⟨(R Z2610 u116 116),(R Z6851 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4191,Z7531,Z4191,Z4191⟩⟩,⟨⟨Z651,(R (R Z5470 u56 56) u91 91),Z651,Z651⟩,⟨Z1726,Z6240,Z1726,Z1726⟩,⟨(R u121 Z2951 121),Z6962,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4491,(R Z7798 u104 104),Z4491,Z4491⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5596 u32 32) u60 60),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,Z6508,Z1899,Z1899⟩,⟨Z3446,Z7128,Z3446,Z3446⟩,(R Z4954 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4963 u56 56) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z972 20),(R Z5608 u32 32),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1921 u117 117),Z6532,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3470,Z7136,Z3470,Z3470⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5248,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5740 u56 56),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6759 u104 104),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3719,(R Z7296 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u12 Z452 12),(R Z5378 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u20 Z1396 20),Z5990,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2620,(R Z6858 u104 104),Z2620,Z2620⟩,⟨(R Z4243 u56 56),(R Z7550 u116 116),(R Z4243 u56 56),(R Z4243 u56 56)⟩⟩,⟨⟨Z663,(R Z5482 u91 91),Z663,Z663⟩,⟨Z1741,Z6260,Z1741,Z1741⟩,⟨(R u121 Z2956 121),(R Z6977 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4503 u56 56),(R (R Z7825 u104 104) u116 116),(R Z4503 u56 56),(R Z4503 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4996,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z989 20),(R (R Z5630 u32 32) u60 60),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1975 u110 110),(R Z6612 u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3551,Z7179,Z3551,Z3551⟩⟩,⟨⟨Z296,Z5279,Z296,Z296⟩,⟨Z1182,(R Z5777 u60 60),Z1182,Z1182⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z6785 u80 80),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3789,(R Z7398 u80 80),Z3789,Z3789⟩⟩,⟨⟨Z491,(R Z5406 u60 60),Z491,Z491⟩,⟨Z1484,Z6052,Z1484,Z1484⟩,⟨(R Z2664 u116 116),Z6889,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4307 u60 60),(R Z7603 u116 116),(R Z4307 u60 60),(R Z4307 u60 60)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5512 u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R Z6324 u80 80),Z1764,Z1764⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7038 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4583 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5045 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u117 117),Z5663,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2052 u48 48),Z6718,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3595,Z7205,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z332 71),(R Z5322 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R (R Z5811 u56 56) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u111 Z2431 111) 112),Z6808,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3854,(R (R Z7451 u80 80) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z5433 u32 32) u91 91),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6120,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u126 Z2818 126),Z6909,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4384,(R Z7695 u116 116),Z4384,Z4384⟩⟩,⟨⟨(R u65 Z853 65),Z5537,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,(R Z6394 u116 116),Z1817,Z1817⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7061,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,(R Z4683 u56 56)⟩⟩,⟨⟨⟨Z141,(R Z5212 u91 91),Z141,Z141⟩,⟨Z1112,(R Z5695 u56 56),Z1112,Z1112⟩,⟨(R u121 Z2123 121),Z6739,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3671,(R Z7252 u104 104),Z3671,Z3671⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5355,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1322,(R (R Z5864 u60 60) u117 117),Z1322,Z1322⟩,⟨Z2560,(R Z6837 u116 116),Z2560,Z2560⟩,⟨(R Z4069 u32 32),Z7506,(R Z4069 u32 32),(R Z4069 u32 32)⟩⟩,⟨⟨Z626,(R (R Z5452 u60 60) u91 91),Z626,Z626⟩,⟨(R u65 Z1694 65),Z6188,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6936 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4454 u32 32) u117 117),(R (R Z7761 u104 104) u116 116),(R (R Z4454 u32 32) u117 117),(R (R Z4454 u32 32) u117 117)⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5581 u56 56) u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u108 Z1859 108),Z6456,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3382,Z7087,Z3382,Z3382⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4968,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z976 20),(R (R Z5614 u32 32) u56 56),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1925,Z6542,Z1925,Z1925⟩,⟨Z3503,(R Z7143 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z268,(R Z5255 u56 56),Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5748 u60 60) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2219 108),Z6765,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3737,(R Z7300 u80 80),Z3737,Z3737⟩⟩,⟨⟨Z459,Z5384,Z459,Z459⟩,⟨Z1433,Z6004,Z1433,Z1433⟩,⟨Z2635,(R Z6864 u104 104),Z2635,Z2635⟩,⟨Z4260,Z7578,Z4260,Z4260⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5486 u60 60) u91 91),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1750,(R Z6276 u104 104),Z1750,Z1750⟩,⟨(R u121 Z2960 121),(R Z6990 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4519⟩⟩,⟨⟨⟨Z35,(R Z5000 u60 60),Z35,Z35⟩,⟨Z1032,(R (R Z5645 u32 32) u60 60),Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z6652,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3568,(R Z7191 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z318 71),(R Z5300 u56 56),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1217,(R (R Z5784 u60 60) u117 117),Z1217,Z1217⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6793,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3806,(R Z7412 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5412 u56 56) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1495 u94 94),Z6076,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u20 Z2676 20),Z6893,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨(R Z4331 u91 91),Z7622,(R Z4331 u91 91),(R Z4331 u91 91)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5517 u32 32) u117 117),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1788,(R Z6348 u80 80),Z1788,Z1788⟩,⟨(R u121 Z3046 121),Z7042,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4599⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5051 u56 56) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5669 u56 56),Z1082,Z1082⟩,⟨(R (R Z2056 u48 48) u56 56),Z6723,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3613,(R Z7213 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z336 7),Z5328,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R Z5826 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2440 111),(R Z6816 u116 116),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3875,(R Z7461 u80 80),Z3875,Z3875⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z5438 u32 32) u91 91),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1637,Z6132,Z1637,Z1637⟩,⟨(R u63 Z2839 63),Z6918,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4404,Z7733,Z4404,Z4404⟩⟩,⟨⟨Z864,(R Z5549 u60 60),Z864,Z864⟩,⟨Z1822,Z6408,Z1822,Z1822⟩,⟨Z3322,(R Z7071 u80 80),Z3322,Z3322⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5220 u60 60) u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1121,(R (R Z5702 u56 56) u117 117),Z1121,Z1121⟩,⟨Z2131,(R Z6746 u116 116),Z2131,Z2131⟩,⟨Z3689,Z7265,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z398 1),(R Z5360 u56 56),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),Z5958,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6841,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z4084,(R Z7520 u116 116),Z4084,Z4084⟩⟩,⟨⟨Z635,(R Z5458 u91 91),Z635,Z635⟩,⟨(R u65 Z1701 65),Z6200,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2940 57),(R (R Z6941 u80 80) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4464 u32 32) u60 60),(R Z7771 u104 104),(R (R Z4464 u32 32) u60 60),(R (R Z4464 u32 32) u60 60)⟩⟩,⟨⟨Z915,(R Z5588 u32 32),Z915,Z915⟩,⟨Z1879,Z6472,Z1879,Z1879⟩,⟨Z3388,Z7097,Z3388,Z3388⟩,(R Z4939 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4979 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z980 20),(R Z5620 u32 32),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6562 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3522,(R Z7150 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z287,(R Z5265 u56 56),Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z5757 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2223 108),Z6771,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3763,Z7320,Z3763,Z3763⟩⟩,⟨⟨Z483,(R Z5388 u60 60),Z483,Z483⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z6024 u116 116),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2656,(R Z6872 u116 116),Z2656,Z2656⟩,⟨Z4276,Z7590,Z4276,Z4276⟩⟩,⟨⟨Z705,(R (R Z5497 u60 60) u91 91),Z705,Z705⟩,⟨Z1756,(R Z6296 u80 80),Z1756,Z1756⟩,⟨(R u121 Z2964 121),Z6995,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4543 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5015,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,Z5653,Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R (R Z6684 u104 104) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3574,(R Z7195 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5307 u56 56) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,(R Z5793 u56 56),Z1228,Z1228⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6797,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3824,(R (R Z7421 u80 80) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R Z541 u76 76),(R Z5419 u91 91),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1499,Z6100,Z1499,Z1499⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6899 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4352 u91 91),(R Z7641 u116 116),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩,⟨⟨(R u1 Z817 1),Z5522,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,Z6362,Z1799,Z1799⟩,⟨(R u108 Z3107 108),(R Z7048 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4631⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5195 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5676 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),Z6730,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3641,(R Z7225 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z340 7),(R Z5343 u32 32),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R (R Z5832 u56 56) u117 117),Z1288,Z1288⟩,⟨(R u57 Z2512 57),Z6821,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3883,(R (R Z7469 u80 80) u104 104),Z3883,Z3883⟩⟩,⟨⟨Z605,(R Z5443 u91 91),Z605,Z605⟩,⟨(R (R Z1657 u80 80) u128 128),Z6148,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2858,Z6923,Z2858,Z2858⟩,⟨(R Z4416 u60 60),Z7741,(R Z4416 u60 60),(R Z4416 u60 60)⟩⟩,⟨⟨Z882,Z5561,Z882,Z882⟩,⟨Z1830,Z6420,Z1830,Z1830⟩,⟨Z3337,(R Z7075 u80 80),Z3337,Z3337⟩,(R (R Z4711 u56 56) u117 117)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5235 u32 32),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),Z5709,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6751,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3707,(R Z7273 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z422 65),Z5365,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R Z5972 u80 80),Z1349,Z1349⟩,⟨Z2605,Z6848,Z2605,Z2605⟩,⟨(R Z4113 u60 60),(R Z7526 u104 104),(R Z4113 u60 60),(R Z4113 u60 60)⟩⟩,⟨⟨Z647,(R Z5464 u91 91),Z647,Z647⟩,⟨Z1712,(R Z6228 u116 116),Z1712,Z1712⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6957 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4475,(R (R Z7789 u104 104) u116 116),Z4475,Z4475⟩⟩,⟨⟨(R u20 Z926 20),(R Z5593 u32 32),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1894,Z6494,Z1894,Z1894⟩,⟨Z3437,Z7107,Z3437,Z3437⟩,(R Z4949 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4989 u32 32) u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z985 20),(R Z5626 u32 32),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1969,(R Z6596 u116 116),Z1969,Z1969⟩,⟨Z3531,Z7162,Z3531,Z3531⟩⟩,⟨⟨Z292,Z5271,Z292,Z292⟩,⟨(R u71 Z1172 71),Z5763,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2271 108),(R Z6780 u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3780,Z7335,Z3780,Z3780⟩⟩,⟨⟨(R Z487 u76 76),(R Z5395 u60 60),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1461,Z6036,Z1461,Z1461⟩,⟨(R Z2660 u116 116),Z6885,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4291,Z7596,Z4291,Z4291⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5504 u60 60) u91 91) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,(R Z6310 u80 80),Z1760,Z1760⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7007 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4571⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5026 u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,Z5658,Z1070,Z1070⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6713,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3589,(R Z7201 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z328 71),(R Z5317 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1233 u84 84),(R Z5805 u60 60),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u111 Z2336 111),(R Z6804 u116 116),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3835,(R (R Z7442 u80 80) u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5427 u91 91) u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1581,(R Z6110 u80 80),Z1581,Z1581⟩,⟨(R u126 Z2812 126),Z6905,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4362 u60 60) u91 91),(R Z7658 u116 116),(R (R Z4362 u60 60) u91 91),(R (R Z4362 u60 60) u91 91)⟩⟩,⟨⟨(R u65 Z845 65),Z5527,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z6372,Z1813,Z1813⟩,⟨(R u126 Z3197 126),Z7056,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4644 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5205 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5683 u117 117),Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6734,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3649,Z7239,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5350 u32 32) u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5854 u56 56),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2542 121),Z6828,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4059,Z7492,Z4059,Z4059⟩⟩,⟨⟨Z620,(R Z5448 u91 91),Z620,Z620⟩,⟨(R u1 Z1666 1),(R Z6176 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2876 u127 127),(R Z6927 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4435 u32 32),(R Z7749 u104 104),(R Z4435 u32 32),(R Z4435 u32 32)⟩⟩,⟨⟨Z907,(R Z5575 u60 60),Z907,Z907⟩,⟨(R Z1844 u44 44),(R Z6442 u116 116),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3375,Z7083,Z3375,Z3375⟩,(R (R Z4724 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5241 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5719,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2177 108),Z6755,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3713,(R (R Z7285 u104 104) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z430 65),Z5373,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,Z5980,Z1363,Z1363⟩,⟨Z2611,(R Z6854 u116 116),Z2611,Z2611⟩,⟨Z4211,Z7532,Z4211,Z4211⟩⟩,⟨⟨Z652,(R (R Z5471 u60 60) u91 91),Z652,Z652⟩,⟨Z1729,Z6244,Z1729,Z1729⟩,⟨(R u121 Z2952 121),Z6965,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4492,(R Z7801 u116 116),Z4492,Z4492⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5599 u32 32),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1902,Z6512,Z1902,Z1902⟩,⟨Z3454,Z7129,Z3454,Z3454⟩,(R Z4955 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32031 ok32031)
