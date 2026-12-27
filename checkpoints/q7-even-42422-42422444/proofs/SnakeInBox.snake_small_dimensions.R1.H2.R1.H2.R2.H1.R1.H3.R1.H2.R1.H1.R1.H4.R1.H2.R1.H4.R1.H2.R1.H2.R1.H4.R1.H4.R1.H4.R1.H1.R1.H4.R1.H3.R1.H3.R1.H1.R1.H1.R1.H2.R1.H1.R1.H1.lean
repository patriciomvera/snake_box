import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s40028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008900883859898412) (lf 7231844334202947633172) (lf 155653)) (node (lf 12148121765) (lf 9150611975841031946284) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 963882478899740748) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 1130517866820010022) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 41784394752004) (lf 963882479503720524) (lf 6494019610548032061466) (lf 41784394752004)) (node (lf 26941055131685) (lf 1035926877858742324) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456714) (lf 1035947768579670106) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906480301) (lf 1130531063778312272) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230220957683957892) (lf 136348770959472) (lf 8781442906086034505770) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 9150611981338590085174) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14295916739) (lf 1103496267042521096) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7231844327605877866504) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117414157133615939732) (lf 1035913684658733084) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 32439015923739) (lf 9150539929242110165056) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 1103509462121775126) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 6124985642184786214924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 900819990092513334) (lf 7674728321559367811092) (lf 1204363)) (node (lf 15503515811) (lf 8043600170231632674868) (lf 15503515811) (lf 15503515811)) (node (lf 5839069251) (lf 9150548947436481200212) (lf 5839069251) (lf 5839069251)) (node (lf 131407277777063) (lf 1103509463463952426) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695889) (lf 116557561593940) (lf 7674593220167616217120) (lf 1695889)) (node (lf 8707709976289488486564) (lf 1053942375476838454) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849485) (lf 1117015860944175200) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407076245678) (lf 7010393326728413020168) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805764233) (lf 7084369465202851627036) (lf 7453340390867895566392) (lf 10805764233)) (node (lf 93696104730989123407855654) (lf 105560632983610) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 1130494775330652172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 6789149491433807593480) (lf 2056427) (lf 2056427))) (node (node (lf 53330676293661) (lf 7084369473998944649260) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823216705591) (lf 9150611986836148224064) (lf 69823216705591) (lf 69823216705591)) (node (lf 69275608629334) (lf 1130531060154433562) (lf 69275608629334) (lf 69275608629334)) (node (lf 3375461) (lf 6125012663782550487052) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630683653) (lf 125353654517818) (lf 7453223278585886048278) (lf 4630683653)) (node (lf 15637733513) (lf 8633941016587685855284) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 9150639019429028773972) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 1130534360165761072) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456905) (lf 1035947770123173978) (lf 7010591500505180471332) (lf 11879456905)) (node (lf 1450033) (lf 7896107283534492270646) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 1117019159479058534) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7453151213295266594824) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 864776898818342940) (lf 8781695115361749106744) (lf 1269787)) (node (lf 9076653869361651826838) (lf 117655261069370) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950551) (lf 1130488178797658132) (lf 16711950551) (lf 16711950551)) (node (lf 69826438225983) (lf 7010555456314998652936) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 123705863938193) (lf 8043645201829859950636) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592313) (lf 954873080621727816) (lf 4362592313) (lf 4362592313)) (node (lf 6510223393) (lf 1130531060557086752) (lf 6510223393) (lf 6510223393)) (node (lf 3424627) (lf 7231889365801174908940) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4831911940) (lf 105562176995392) (lf 8781478923887937257494) (lf 4831911940)) (node (lf 1044936280432214152) (lf 9150548929844295155764) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 58829979607107) (lf 9150611998930776129622) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 1130531062570352702) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161207443) (lf 1035953267681312868) (lf 7674674288259443916838) (lf 14161207443)) (node (lf 3959873587) (lf 8265105215404137693238) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 1130491476527284232) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 8191029983444245594120) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 8634040082585348653084) (lf 1286173) (lf 1286173)) (node (lf 1515703) (lf 1053968763756265530) (lf 1515703) (lf 1515703)) (node (lf 52232909840411) (lf 1130491477466808342) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 8781505937789120135176) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 9150548925446248644652) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305052832) (lf 9150611991234194735176) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772459235) (lf 1103503965503078436) (lf 15772459235) (lf 15772459235)) (node (lf 1008892087498440732) (lf 6124994653782087483412) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 548883) (lf 1053936880133685292) (lf 6789140490831622602772) (lf 548883)) (node (lf 15369412773) (lf 9150620983040286703660) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289283) (lf 1008918475173527628) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 1103512761730449446) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112710479093893) (lf 1026932874555457612) (lf 8781415875692177211418) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 9150639001836842729524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 1117012562409291866) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 1130531064717836382) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5771550738) (lf 136348771008632) (lf 8781478934883053535274) (lf 5771550738)) (node (lf 103916265447573) (lf 1035927978309894198) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569923) (lf 1103509461182251016) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 8560009900915381501960) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829787) (lf 1116978477548830748) (lf 10805829787) (lf 10805829787)) (node (lf 1414162721943142426) (lf 9150548936441364922432) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304989) (lf 1130491477735243802) (lf 15101304989) (lf 15101304989)) (node (lf 3375445) (lf 7010429357724455305228) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 1008906381418037302) (lf 8191291198819703324692) (lf 1597587)) (node (lf 127005875298467) (lf 819754095744565300) (lf 127005875298467) (lf 127005875298467)) (node (lf 6845694018) (lf 8634085149367948017748) (lf 6845694018) (lf 6845694018)) (node (lf 9076870068535266394278) (lf 1103483075587145776) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302663) (lf 981902375839809622) (lf 8560118000500578123808) (lf 1302663)) (node (lf 8707709976289488437388) (lf 7379562420672666271798) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1035953266137808996) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 8190984947447971807240) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237129) (lf 8486322014807327686684) (lf 8781505964177399201848) (lf 1237129)) (node (lf 105015777091735) (lf 1008916274136809530) (lf 105015777091735) (lf 105015777091735)) (node (lf 7986733143) (lf 1103483073171226636) (lf 7986733143) (lf 7986733143)) (node (lf 2056381) (lf 7674593206973476683784) (lf 2056381) (lf 2056381))) (node (node (lf 6442975265) (lf 8412535047308448284716) (lf 6442975265) (lf 6442975265)) (node (lf 69273460883510) (lf 1035933475868033088) (lf 69273460883510) (lf 69273460883510)) (node (lf 122610245099727) (lf 1130494776672829472) (lf 122610245099727) (lf 122610245099727)) (node (lf 3539301) (lf 6051252709085342334988) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221568645) (lf 136348770959418) (lf 6789149499130388987926) (lf 13221568645)) (node (lf 12416491657) (lf 8412616116499787612212) (lf 12416491657) (lf 12416491657)) (node (lf 128107132035269) (lf 1117009264277127252) (lf 128107132035269) (lf 128107132035269)) (node (lf 540493534982881352) (lf 1130514569493037112) (lf 540493534982881352) (lf 540493534982881352))) (node (node (lf 14027202705) (lf 119855828156506) (lf 8560118002699601379364) (lf 14027202705)) (node (lf 61576946524204) (lf 900819989488533558) (lf 61576946524204) (lf 61576946524204)) (node (lf 16040845519) (lf 128651317084266) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 8781316786604770230280) (lf 2056437) (lf 2056437))) (node (node (lf 50031738707987) (lf 900805694897848348) (lf 8191291225207982391364) (lf 50031738707987)) (node (lf 66524279136309) (lf 1035947767908483130) (lf 66524279136309) (lf 66524279136309)) (node (lf 2040023) (lf 1130496974890811412) (lf 2040023) (lf 2040023)) (node (lf 1040481) (lf 7010591485112017682440) (lf 1040481) (lf 1040481))) (node (node (lf 123708011454609) (lf 864785694911365164) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737953509409) (lf 9150548940839411433544) (lf 35737953509409) (lf 35737953509409)) (node (lf 123710025113761) (lf 1130496975964553252) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375481) (lf 7010591487311040937996) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122437) (lf 954873081225707592) (lf 8191291199919214952470) (lf 1122437)) (node (lf 58827831861283) (lf 9150566944242804670516) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416455883) (lf 1035945570495938646) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 1103496271069052996) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1220629) (lf 125353654730852) (lf 8191210143922015158310) (lf 1220629)) (node (lf 12282405043) (lf 8486484158687564480566) (lf 12282405043) (lf 12282405043)) (node (lf 123709085524113) (lf 1130494775062216712) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 6125012661583527231496) (lf 2007269) (lf 2007269))) (node (node (lf 18143888187405) (lf 8634058096983858167836) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1117021358502264890) (lf 12953526453) (lf 12953526453)) (node (lf 122610379350171) (lf 1130494776001740822) (lf 122610379350171) (lf 122610379350171)) (node (lf 3424565) (lf 8560172030501967134728) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 981879284283686956) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 9150620998433449492552) (lf 565315) (lf 565315)) (node (lf 15504007363) (lf 1103512761596231716) (lf 15504007363) (lf 15504007363)) (node (lf 85770967580700) (lf 8559964871516177481748) (lf 85770967580700) (lf 85770967580700))))) (node (node (node (node (lf 1138821) (lf 98965375107124) (lf 7674611227969055965204) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1053936879261270060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 1035940071998275660) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1130504672948715562) (lf 7449944167) (lf 7449944167))) (node (node (lf 7526974222789667537028) (lf 1117004867103031372) (lf 8191183115727181119514) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 1116991672091082804) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 1026943867859796064) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69276749652074) (lf 5460866824533992112136) (lf 69276749652074) (lf 69276749652074))) (node (node (lf 12282159251) (lf 8264916049926136627228) (lf 8560289142783976652842) (lf 12282159251)) (node (lf 9002857884217955877012) (lf 1116992771199991862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681647172) (lf 1103463281961631756) (lf 186922681647172) (lf 186922681647172)) (node (lf 1117028512710705334) (lf 6789140484234552836104) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10671579287) (lf 8043591158634331406380) (lf 10671579287) (lf 10671579287)) (node (lf 12685058221) (lf 9150566950839874437184) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 8191020978444014092300) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 1116992772475125814) (lf 8781695095570539806740) (lf 872488965)) (node (lf 12416508069) (lf 1053941275965210676) (lf 12416508069) (lf 12416508069)) (node (lf 5436416069) (lf 8486529211176512684116) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846502) (lf 1130511270421233712) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695903) (lf 1026938372113596502) (lf 8781587015776552484896) (lf 1695903)) (node (lf 16040468655) (lf 8043645207327418089526) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 9150639028225121796196) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161841) (lf 5903624711100845686792) (lf 7584161841) (lf 7584161841))) (node (node (lf 1319061) (lf 981870486714007580) (lf 8560172056890246201400) (lf 1319061)) (node (lf 100617327796375) (lf 1008918473160097850) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716439) (lf 1130511268005314572) (lf 16577716439) (lf 16577716439)) (node (lf 1941725) (lf 6789167505832317108232) (lf 1941725) (lf 1941725))) (node (node (lf 123705863954589) (lf 819749698637578284) (lf 123705863954589) (lf 123705863954589)) (node (lf 105565935550638) (lf 1116998268758130752) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708973726) (lf 1130507970812559392) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391851) (lf 7231844329804901122060) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 963875882702389312) (lf 6789194535126662774806) (lf 11074183301)) (node (lf 15637881009) (lf 9150503893848021368884) (lf 15637881009) (lf 15637881009)) (node (lf 15638077641) (lf 981902374967394390) (lf 15638077641) (lf 15638077641)) (node (lf 15638257865) (lf 1103509464403476536) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812111379) (lf 1035951068658057312) (lf 6789167522324991524902) (lf 1812111379)) (node (lf 12953460911) (lf 918834387058524214) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 1130480481410842632) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056439) (lf 6124994647185017716744) (lf 2056439) (lf 2056439))) (node (node (lf 49481915785234) (lf 8633995046589074866204) (lf 8560226109981379395658) (lf 49481915785234)) (node (lf 65974993100854) (lf 119855223881786) (lf 65974993100854) (lf 65974993100854)) (node (lf 2040021) (lf 1130511268542185492) (lf 2040021) (lf 2040021)) (node (lf 991297) (lf 8191183105831576469512) (lf 991297) (lf 991297))) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421873) (lf 981894678385999944) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 1130504672546062372) (lf 1859683) (lf 1859683)) (node (lf 3506553) (lf 8191183108030599725068) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1269899) (lf 1026930675532202056) (lf 6789122479731647971354) (lf 1269899)) (node (lf 58278008938530) (lf 9150593965840568942644) (lf 58278008938530) (lf 58278008938530)) (node (lf 129207314784459) (lf 117656200806486) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444023324234301610) (lf 1103512763743715396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 378317763271344132) (lf 1117019160485757030) (lf 8781559997477323096102) (lf 378317763271344132)) (node (lf 12282388627) (lf 8412724203990356328502) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322190992) (lf 1130500272620437512) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523817079) (lf 7453178234893030866952) (lf 8523817079) (lf 8523817079))) (node (node (lf 103914386186389) (lf 9150593952646429409308) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 136347898544186) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 1103486372377247766) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 8191291192222633558024) (lf 3359031) (lf 3359031))) (node (node (lf 55528894341157) (lf 8486511174787770613804) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 1053952272424058952) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 1103483074916057126) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 94567328596012) (lf 7010456383720266088468) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 1138823) (lf 98965107228724) (lf 8560117993903508357140) (lf 1138823)) (node (lf 6845546535) (lf 7379517383576880857140) (lf 6845546535) (lf 6845546535)) (node (lf 8412634141899923931268) (lf 112158642667596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024039) (lf 1130514568553513002) (lf 6913024039) (lf 6913024039))) (node (node (lf 1187979) (lf 1026937272333533268) (lf 8560172040397571784730) (lf 1187979)) (node (lf 103915728511117) (lf 963870381587251254) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 1035951068054077536) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877774) (lf 6051162634893771505672) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10805764245) (lf 8486313007608072929308) (lf 8191183127821809025072) (lf 10805764245)) (node (lf 34638441930775) (lf 963875879145439290) (lf 34638441930775) (lf 34638441930775)) (node (lf 186922681532436) (lf 1103469879031496716) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712130793) (lf 7674584199774221926408) (lf 16712130793) (lf 16712130793))) (node (node (lf 14966579351) (lf 810742498443296812) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1130511268944838682) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440987) (lf 6272568601973985820684) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 109960491499578) (lf 7674566193072293806102) (lf 1409392645)) (node (lf 11879637129) (lf 7896071253637961613364) (lf 11879637129) (lf 11879637129)) (node (lf 5436416009) (lf 1035944470044786772) (lf 5436416009) (lf 5436416009)) (node (lf 57731273498697) (lf 1130525564072607792) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715085) (lf 117656804900950) (lf 6789167521225479897124) (lf 10805715085)) (node (lf 12819226791) (lf 864791191529979958) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 1117018060370149476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 6493920521460625080328) (lf 974947) (lf 974947))) (node (node (lf 1319049) (lf 8043645193033766928412) (lf 8560226100085774745656) (lf 1319049)) (node (lf 7010591510958326464662) (lf 1053958868151468090) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255893) (lf 1130525561656688652) (lf 15101255893) (lf 15101255893)) (node (lf 8523800671) (lf 7674611221371986198536) (lf 8523800671) (lf 8523800671))) (node (node (lf 10805813393) (lf 1053936877918699564) (lf 10805813393) (lf 10805813393)) (node (lf 105015575691422) (lf 9150503904843137646664) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843297) (lf 1103496268653133856) (lf 1843297) (lf 1843297)) (node (lf 3457393) (lf 8191102043237306908684) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1237127) (lf 1053947875249963072) (lf 7453313350578433622038) (lf 1237127)) (node (lf 1044936280432230564) (lf 8043744285419708792884) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1044949476249731208) (lf 1008923971792142422) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129425608) (lf 1130511271360757822) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12013707411) (lf 1117015861950873696) (lf 8191147093527231856678) (lf 12013707411)) (node (lf 864788446912544912) (lf 8634031089679745056822) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 61578087596104) (lf 1130485978969063432) (lf 61578087596104) (lf 61578087596104)) (node (lf 2056419) (lf 7010438362724686807048) (lf 2056419) (lf 2056419))) (node (node (lf 8043492070650799079562) (lf 954848890426392604) (lf 8560289163674697580624) (lf 8043492070650799079562)) (node (lf 136901614297269) (lf 123152819290170) (lf 136901614297269) (lf 136901614297269)) (node (lf 2040009) (lf 1103509461987557396) (lf 2040009) (lf 2040009)) (node (lf 3449251) (lf 7453340364479616499720) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 8265105209906579554348) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171377) (lf 1008916276150272072) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181459523) (lf 1130511269615927332) (lf 7181459523) (lf 7181459523)) (node (lf 3383707) (lf 7674728317161321299980) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217674757) (lf 1117002668079775816) (lf 6272640667264605274138) (lf 42334217674757)) (node (lf 1053937981860438154) (lf 1026919678603984948) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129207314768067) (lf 1008926170815397978) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726093) (lf 1130531063375659082) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537312389) (lf 128652189499498) (lf 8560289140584953397286) (lf 10537312389)) (node (lf 31339638464533) (lf 9150593966940080570422) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1130507969201946632) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 6125039683181291503624) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914654638221) (lf 9150611967044938924060) (lf 103914654638221) (lf 103914654638221)) (node (lf 2039993) (lf 8265060184905422045248) (lf 2039993) (lf 2039993)) (node (lf 9224362949183415074970) (lf 1130514567211335702) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391803) (lf 5534689831825006821388) (lf 3391803) (lf 3391803))) (node (node (lf 11611185315) (lf 1008900882987483180) (lf 11611185315) (lf 11611185315)) (node (lf 1017928978064244931) (lf 954875278705459276) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603338648727339044) (lf 1103489671985922086) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 963864887317676076) (lf 6051252713483388846100) (lf 963864887317676076) (lf 963864887317676076)))))) (node (node (node (node (node (lf 286725) (lf 1026915282100977708) (lf 8191075026037589147668) (lf 286725)) (node (lf 11611185285) (lf 1026915281496997932) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 8486511192379956658252) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 1130525563401519142) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 41784394874893) (lf 1008918475777507404) (lf 6789167515727921758234) (lf 41784394874893)) (node (lf 26941055131661) (lf 9150620987438333214772) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 1035947769519194202) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1067481769849749676) (lf 1103512764549021776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 9060728944) (lf 7674674290458467172394) (lf 1237015)) (node (lf 103915996995749) (lf 8634112154473037873206) (lf 103915996995749) (lf 103915996995749)) (node (lf 14295916691) (lf 1130517864806744072) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 7453205256490795139080) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939724) (lf 1053928082228723740) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414164371814629418) (lf 954868682575216704) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 1130531059885998102) (lf 14832853149) (lf 14832853149)) (node (lf 3408201) (lf 6272559594774731063308) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335435) (lf 963870384875814966) (lf 8191237155624174780436) (lf 1335435)) (node (lf 12282355879) (lf 8264961099116549947444) (lf 12282355879) (lf 12282355879)) (node (lf 6912925769) (lf 963886876946251860) (lf 6912925769) (lf 6912925769)) (node (lf 131407143526567) (lf 1130531061228175402) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 1117009265149542484) (lf 7453313356075991760928) (lf 1302667)) (node (lf 8707655931444491223180) (lf 100063074795574) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 123153758945376) (lf 130305886871693) (lf 130305886871693)) (node (lf 1076488969238724782) (lf 7231754255613330292744) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416458903) (lf 7379517370382741323804) (lf 7674701319752812838968) (lf 12416458903)) (node (lf 93696104730989123407855638) (lf 1116998268757737530) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1130496974353940492) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 7010510420318724866056) (lf 2056411) (lf 2056411))) (node (node (lf 4295237660) (lf 7822239236948668891180) (lf 4295237660) (lf 4295237660)) (node (lf 35188600422454) (lf 8634112159970596012096) (lf 35188600422454) (lf 35188600422454)) (node (lf 123710025195735) (lf 1130534358689366042) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391845) (lf 6789095450437302304780) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630814725) (lf 126453166161978) (lf 7674584207470803320854) (lf 4630814725)) (node (lf 12416589989) (lf 864790092018352180) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 1053958869493825620) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 1130507972423172152) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14026940553) (lf 1053962168901124186) (lf 7453313358275015016484) (lf 14026940553)) (node (lf 62126769446957) (lf 8043681236124437119030) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 126452293828710) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 7674512142180183867400) (lf 679987) (lf 679987))) (node (node (lf 32437539397651) (lf 7822320292945868685340) (lf 8781650082664010203198) (lf 32437539397651)) (node (lf 9076653868811560468630) (lf 1117010363385823290) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843415) (lf 1130491477332590612) (lf 1843415) (lf 1843415)) (node (lf 14093884494345342271550) (lf 7231916385199915925512) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123708011454621) (lf 8633941012189639344172) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 8043744296414825070664) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 1130534359092019232) (lf 15101321437) (lf 15101321437)) (node (lf 3473779) (lf 8781415867995595816972) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4831911940) (lf 105562445430848) (lf 8191210135125922136086) (lf 4831911940)) (node (lf 1400875) (lf 963869284760207412) (lf 1400875) (lf 1400875)) (node (lf 49483124138050) (lf 1026938371241181270) (lf 49483124138050) (lf 49483124138050)) (node (lf 1630363545429098570) (lf 1103512763341062206) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013756563) (lf 1035953267949748324) (lf 8191183122324250886182) (lf 12013756563)) (node (lf 3691405347) (lf 963870383332311094) (lf 3691405347) (lf 3691405347)) (node (lf 123709085556937) (lf 1103472077786349576) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 8559964864919107715080) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 963856089681149980) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 126451354222650) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275530) (lf 1103472078725873686) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457325) (lf 7453367386077380771848) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 963864886713696300) (lf 12013887651) (lf 12013887651)) (node (lf 869299194036617376) (lf 1026930674659786824) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789635) (lf 1130525563267301412) (lf 15369789635) (lf 15369789635)) (node (lf 1008892087766876188) (lf 6493929535256949604372) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 548899) (lf 94567329038380) (lf 7674584206371291693076) (lf 548899)) (node (lf 15369281669) (lf 1035922480751755308) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311491) (lf 8486529206778466173004) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 1130534359494672422) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552835717) (lf 1035940073541779532) (lf 7010555466210603302938) (lf 112711552835717)) (node (lf 1351106279510458380) (lf 1053941277307781172) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921869) (lf 119855224062042) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 1130534363252768862) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47282624061458) (lf 7084324429206577840156) (lf 8781505956480817807402) (lf 47282624061458)) (node (lf 9002857885867424759972) (lf 1053942375879884854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 1130531058946473992) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 8781370829800298774536) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805829783) (lf 85770363600924) (lf 10805829783) (lf 10805829783)) (node (lf 12953559221) (lf 8265123235300205346880) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 1130493676758532122) (lf 14832804045) (lf 14832804045)) (node (lf 3391829) (lf 7231790286609372577804) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 1035927978913873974) (lf 8560226080294565445652) (lf 1597603)) (node (lf 127005875364007) (lf 9150404814656219037748) (lf 127005875364007) (lf 127005875364007)) (node (lf 6845808712) (lf 1008922872280514644) (lf 6845808712) (lf 6845808712)) (node (lf 1071984270166999206) (lf 1130504673351368752) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1433735) (lf 1008923973335646294) (lf 8781478929385495396384) (lf 1433735)) (node (lf 11879702699) (lf 7527136373262611120182) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301325) (lf 9150621013826612281444) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211025) (lf 8559919828922833928200) (lf 7584211025) (lf 7584211025))) (node (node (lf 1515671) (lf 819740901605031964) (lf 7453367412465659838520) (lf 1515671)) (node (lf 101717107859607) (lf 1053952271081603130) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054807) (lf 1130504670935449612) (lf 6376054807) (lf 6376054807)) (node (lf 2007277) (lf 8191102041038283653128) (lf 2007277) (lf 2007277))) (node (node (lf 52780853370908) (lf 8633895976193365557292) (lf 52780853370908) (lf 52780853370908)) (node (lf 106115691372719) (lf 1053947873438023744) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245099679) (lf 1130496975696117792) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408231) (lf 6125039685380314759180) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000375941) (lf 9329164346) (lf 8191102048734865047574) (lf 10000375941)) (node (lf 15637880997) (lf 8486403092794760036404) (lf 15637880997) (lf 15637880997)) (node (lf 114912455598217) (lf 8486484176279750525014) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835916005) (lf 1103496270263746616) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7674638256168252833928) (lf 119856096591962) (lf 8781478931584518651940) (lf 7674638256168252833928)) (node (lf 7516717105) (lf 7896125297933001785398) (lf 7516717105) (lf 7516717105)) (node (lf 1071978771065200842) (lf 1117021358905032810) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007267) (lf 5682272789415183171592) (lf 2007267) (lf 2007267))) (node (node (lf 31887716474898) (lf 9150485866255372320796) (lf 8560226106682844512324) (lf 31887716474898)) (node (lf 66524816023607) (lf 1053962166686400570) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101239497) (lf 1130500273425743892) (lf 15101239497) (lf 15101239497)) (node (lf 1040449) (lf 7231952413996934955016) (lf 1040449) (lf 1040449))) (node (node (lf 8265006124671624773776) (lf 8265042159511796252716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362543153) (lf 963880279876485192) (lf 4362543153) (lf 4362543153)) (node (lf 15101305041) (lf 1103478676735262756) (lf 15101305041) (lf 15101305041)) (node (lf 3408249) (lf 7231952416195958210572) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1187977) (lf 1008916276754251848) (lf 8560226081394077073430) (lf 1187977)) (node (lf 31888790347810) (lf 981883683269722164) (lf 31888790347810) (lf 31888790347810)) (node (lf 129206509478091) (lf 1053959968065929302) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 1130517868833275972) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801187861) (lf 1053968765702455398) (lf 8560145025396877279270) (lf 46732801187861)) (node (lf 12148170915) (lf 8634058111277509328950) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322191048) (lf 1103475376321282056) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007253) (lf 6789095448238279049224) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397525) (lf 981870489130188828) (lf 88521223397525) (lf 88521223397525)) (node (lf 136902151184565) (lf 128651317035066) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066955) (lf 1130496975025029142) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473717) (lf 7674755336560062316552) (lf 3473717) (lf 3473717))) (node (node (lf 29140078338083) (lf 9150566939844758159404) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033730115) (lf 1035937873914544200) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1130534359360454692) (lf 15504007331) (lf 15504007331)) (node (lf 1116978478555529244) (lf 6051225691885624573972) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1204357) (lf 900818890580885556) (lf 6789194534027151147028) (lf 1204357)) (node (lf 1368103) (lf 1116987273641852972) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 9150621000632472748108) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 1130507971483648042) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046280383705464964) (lf 112159515197516) (lf 8560117997202043240474) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 864791188308705334) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495239061920055308) (lf 1026943868799320160) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69276749652070) (lf 5534653800828964536328) (lf 69276749652070) (lf 69276749652070))) (node (node (lf 12282224791) (lf 8486276978811053899804) (lf 7010591507102250238000) (lf 12282224791)) (node (lf 9002857885867424645268) (lf 100064014762038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 186922681647124) (lf 1130484879725854732) (lf 186922681647124) (lf 186922681647124)) (node (lf 2039929) (lf 7010501413119470108680) (lf 2039929) (lf 2039929))) (node (node (lf 12819095707) (lf 8412526040109193527340) (lf 12819095707) (lf 12819095707)) (node (lf 12685058205) (lf 981890280339488832) (lf 12685058205) (lf 12685058205)) (node (lf 53332690034775) (lf 1130500273828397082) (lf 53332690034775) (lf 53332690034775)) (node (lf 3539285) (lf 8559955859918876213260) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 100064618856502) (lf 6272586621870053474326) (lf 1409359877)) (node (lf 11208532105) (lf 98963563167796) (lf 11208532105) (lf 11208532105)) (node (lf 7047028805) (lf 1026937270790029396) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1130514568956166192) (lf 1908841) (lf 1908841))) (node (node (lf 1695919) (lf 1035945571099918422) (lf 6789149506826970382372) (lf 1695919)) (node (lf 11745452199) (lf 8265006136212335362102) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132676) (lf 1053967665586847844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 6051198663690790535176) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220745) (lf 85769423634460) (lf 7674755362948341383224) (lf 1220745)) (node (lf 105015642742935) (lf 1035940071326974010) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 1130514566540247052) (lf 14967038103) (lf 14967038103)) (node (lf 1941693) (lf 7010528434717234380808) (lf 1941693) (lf 1941693))) (node (node (lf 12953329823) (lf 864785690750566444) (lf 12953329823) (lf 12953329823)) (node (lf 105565935550622) (lf 105561572900928) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708908190) (lf 1103489671583268896) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3441003) (lf 6789140486433576091660) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 981890281211904064) (lf 7010555464011580047382) (lf 13221666949)) (node (lf 15637815433) (lf 954862084565925940) (lf 15637815433) (lf 15637815433)) (node (lf 14027399305) (lf 8412724221582542372950) (lf 14027399305) (lf 14027399305)) (node (lf 16712016101) (lf 1130531062167699512) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812127763) (lf 1053965467436007520) (lf 8191120071929467584550) (lf 1812127763)) (node (lf 12953460909) (lf 9150503894947532996662) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192781) (lf 1103463281693196296) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 6272568599774962565128) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 918820094346887196) (lf 8560289160376162697290) (lf 120407194837147)) (node (lf 65974993100852) (lf 1026943867054456890) (lf 65974993100852) (lf 65974993100852)) (node (lf 16711950537) (lf 1130514567077117972) (lf 16711950537) (lf 16711950537)) (node (lf 925793) (lf 8560117987306438590472) (lf 925793) (lf 925793))) (node (node (lf 2886000675) (lf 954857686519414828) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 8634085142770878251080) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 1103486373316771876) (lf 6913040483) (lf 6913040483)) (node (lf 3539321) (lf 8560117989505461846028) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1400971) (lf 1035937874518523976) (lf 7010483408616565243930) (lf 1400971)) (node (lf 96218878664867) (lf 1008905281033994292) (lf 96218878664867) (lf 96218878664867)) (node (lf 120410416439491) (lf 1117010363788755030) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224435015574619766954) (lf 1130534361507938372) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10537312403) (lf 1117019160754192486) (lf 8191291208715307974694) (lf 10537312403)) (node (lf 819754100241744018) (lf 8486511180285328752694) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1008921229322158224) (lf 1103483072902791176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 7674539163777948139528) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230805) (lf 1008892086894460956) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581241) (lf 900825486107148352) (lf 1581241) (lf 1581241)) (node (lf 9224371956933029675210) (lf 1130507970141470742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424567) (lf 8560226073697495678984) (lf 3424567) (lf 3424567))) (node (node (lf 234211372362383364) (lf 8634085127377715462188) (lf 234211372362383364) (lf 234211372362383364)) (node (lf 15235326147) (lf 1117002666804641864) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130504672680280102) (lf 1876069) (lf 1876069)) (node (lf 864785695783780396) (lf 7231817312605183361044) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 1204359) (lf 98965375664180) (lf 8781478922788425629716) (lf 1204359)) (node (lf 56078717214754) (lf 7527091336166825705524) (lf 56078717214754) (lf 56078717214754)) (node (lf 8412670170696942895236) (lf 1117004866230616140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 1103496269324222506) (lf 7986864231) (lf 7986864231))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 8560226083593100328986) (lf 1187975)) (node (lf 103915460010125) (lf 981884780365168694) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1053965465624068192) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 6124949611188743929864) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659209) (lf 8633886960198017777692) (lf 8560118009296671146032) (lf 10134659209)) (node (lf 31339772698647) (lf 981890277923356730) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916741) (lf 1130491476795719692) (lf 14295916741) (lf 14295916741)) (node (lf 16712130745) (lf 8781388844198808289288) (lf 16712130745) (lf 16712130745))) (node (node (lf 14966841503) (lf 9150395803058917769260) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244535) (lf 1008911878103760960) (lf 35738356244535) (lf 35738356244535)) (node (lf 52782934212694) (lf 1130514567479771162) (lf 52782934212694) (lf 52782934212694)) (node (lf 3473755) (lf 7674521151578461880332) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 112159514787898) (lf 8560009908611962896406) (lf 2483134469)) (node (lf 15637815463) (lf 8043645206227906461748) (lf 15637815463) (lf 15637815463)) (node (lf 7047028745) (lf 9150621005030519259220) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642343) (lf 1103509463866605616) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456909) (lf 117657073336406) (lf 7010528450110397169700) (lf 11879456909)) (node (lf 16040452263) (lf 9150449851752004452406) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 1053968764158951526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 6789068426640514777096) (lf 974931) (lf 974931))) (node (node (lf 1515681) (lf 8265006121918684200988) (lf 8781587028970692018232) (lf 1515681)) (node (lf 9076653869361651925158) (lf 116556688949306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711868629) (lf 1103509461450686476) (lf 16711868629) (lf 16711868629)) (node (lf 8523735135) (lf 8191120055436793167880) (lf 8523735135) (lf 8523735135))) (node (node (lf 12953329821) (lf 94565516656684) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 918844283602698312) (lf 1581121) (lf 1581121)) (node (lf 6510338129) (lf 1130517866417356832) (lf 6510338129) (lf 6510338129)) (node (lf 3482023) (lf 8560036924712169029644) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 105562176880704) (lf 7674674279463350894614) (lf 1368199)) (node (lf 1044931881714614408) (lf 8265105214304626065460) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663051) (lf 9150593984532266614870) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1130514569895690302) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 1117015862219309152) (lf 7010591501604692099110) (lf 14161191059)) (node (lf 1466419) (lf 954863184077553718) (lf 1466419) (lf 1466419)) (node (lf 61579094270028) (lf 1103466580228128776) (lf 61579094270028) (lf 61579094270028)) (node (lf 2056403) (lf 7231799291609604079624) (lf 2056403) (lf 2056403))) (node (node (lf 981871590655615114) (lf 954848891365916700) (lf 8781695128555888640080) (lf 981871590655615114)) (node (lf 12953526455) (lf 1117015860944044090) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867253227720) (lf 1130531059751780372) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3482023) (lf 7674701293364533772296) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 8412679162496524402732) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 8486529204579442917448) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459491) (lf 1130514568150859812) (lf 7181459491) (lf 7181459491)) (node (lf 774704907143184412) (lf 8560226075896518934540) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 42334217805837) (lf 109960223506504) (lf 6789149501329412243482) (lf 42334217805837)) (node (lf 1053936882281627786) (lf 9150611980239078457396) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634058124478226456770) (lf 1008926171754922074) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726061) (lf 1130534361910591562) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147990677) (lf 1117021359777448042) (lf 8781650069469870669862) (lf 12147990677)) (node (lf 1387139475112869924) (lf 8486529194683838267446) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6107603027) (lf 1103489669972656136) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 6493974564656153624584) (lf 8523800663) (lf 8523800663))) (node (node (lf 103914386137229) (lf 8634112140179386712092) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576115755) (lf 918839884616663104) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956382669815962) (lf 1103496267982045206) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440955) (lf 5682263784414951669772) (lf 3440955) (lf 3440955))) (node (node (lf 12148056227) (lf 8486529189186280128556) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 1130511269750145062) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 963864887586111532) (lf 6125039689778361270292) (lf 963864887586111532) (lf 963864887586111532)))))) (node (node (node (node (node (lf 548869) (lf 1026915282369413164) (lf 8560009907512451268628) (lf 548869)) (node (lf 15369347237) (lf 8634112148975479734316) (lf 15369347237) (lf 15369347237)) (node (lf 3689691127900640133124) (lf 1008918474234003532) (lf 3689691127900640133124) (lf 3689691127900640133124)) (node (lf 9003074085041039229124) (lf 1103509463195516966) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112710479126669) (lf 1008918476045942860) (lf 7010528444612839030810) (lf 112710479126669)) (node (lf 24741897609229) (lf 1035926878798266420) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 1053962167089184858) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 1130534362313244752) (lf 1957999) (lf 1957999))) (node (node (lf 47832446984211) (lf 9329164400) (lf 8191183124523274141738) (lf 47832446984211)) (node (lf 103915996995733) (lf 1035927977370370102) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698602707) (lf 1103503963624030216) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 7674566185375712411656) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414155484147122316) (lf 9150638988642703196188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414164371814629402) (lf 8265105220901695832128) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 1103512760656707606) (lf 15101305045) (lf 15101305045)) (node (lf 3457353) (lf 6493920523659648335884) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597579) (lf 981884783653765174) (lf 8560172037099036901396) (lf 1597579)) (node (lf 15503581351) (lf 8486322028001467220020) (lf 15503581351) (lf 15503581351)) (node (lf 6912925763) (lf 9150566961834990714964) (lf 6912925763) (lf 6912925763)) (node (lf 135805726941351) (lf 1103512761998884906) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 116557561708628) (lf 7674674284960909033504) (lf 1433739)) (node (lf 8707709976289488486540) (lf 1116992771199549494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 1117015861346893920) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211049) (lf 7453115184498247565320) (lf 7584211049) (lf 7584211049))) (node (node (lf 1319063) (lf 7527091322972686172188) (lf 8191210153817619808312) (lf 1319063)) (node (lf 93696104730988573316399126) (lf 105561572507706) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376054867) (lf 1103478675124649996) (lf 6376054867) (lf 6376054867)) (node (lf 2056429) (lf 7231871349203642138632) (lf 2056429) (lf 2056429))) (node (node (lf 6442721308) (lf 8043600165833586163756) (lf 6442721308) (lf 6442721308)) (node (lf 69273528033338) (lf 1035933474928508992) (lf 69273528033338) (lf 69273528033338)) (node (lf 123710025195727) (lf 1103472079396962336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457381) (lf 7010456379322219577356) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9463472261) (lf 128652189450298) (lf 8191093041535610290198) (lf 9463472261)) (node (lf 11879620745) (lf 9150449850652492824628) (lf 11879620745) (lf 11879620745)) (node (lf 12101532530700077006856) (lf 1117009263874408532) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500738633) (lf 1103489673193881656) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 119856096477274) (lf 7674674287159932289060) (lf 11879587985)) (node (lf 4295368748) (lf 8265042165009354391606) (lf 4295368748) (lf 4295368748)) (node (lf 14966972619) (lf 1117019159881777254) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 8191020976244990836744) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50029725442067) (lf 7896107269240841109532) (lf 7674755369545411149892) (lf 50029725442067)) (node (lf 1515577) (lf 117656200593466) (lf 1515577) (lf 1515577)) (node (lf 16711868617) (lf 1130493676355878932) (lf 16711868617) (lf 16711868617)) (node (lf 1040505) (lf 7453277314084833198088) (lf 1040505) (lf 1040505))) (node (node (lf 12953329809) (lf 864785693971841068) (lf 12953329809) (lf 12953329809)) (node (lf 4362592305) (lf 8265105225299742343240) (lf 4362592305) (lf 4362592305)) (node (lf 15101321425) (lf 1103473179177041956) (lf 15101321425) (lf 15101321425)) (node (lf 3506547) (lf 6789194529629104635916) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4831911940) (lf 918844284206678088) (lf 8560145016600784257046) (lf 4831911940)) (node (lf 32438613270563) (lf 8265123228703135580212) (lf 32438613270563) (lf 32438613270563)) (node (lf 58279217160258) (lf 8634112172065223917654) (lf 58279217160258) (lf 58279217160258)) (node (lf 1630363545429098538) (lf 1130534361105285182) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161240211) (lf 125353654616164) (lf 8560118003799113007142) (lf 14161240211)) (node (lf 3959840803) (lf 9150548930943806783542) (lf 3959840803) (lf 3959840803)) (node (lf 114912724066449) (lf 1130493675550572552) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224480056518695862450) (lf 8781325793804024987656) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236557) (lf 9150548916650155622428) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 126452293746746) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 1130493676490096662) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375413) (lf 7674728314962298044424) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 8486484153190006341676) (lf 15235113123) (lf 15235113123)) (node (lf 869298094524989600) (lf 8634112164368642523208) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789603) (lf 1103509463061299236) (lf 15369789603) (lf 15369789603)) (node (lf 1035913685531148316) (lf 7231799298206673846292) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 36286165565444) (lf 1116987274916986924) (lf 6789149498030877360148) (lf 36286165565444)) (node (lf 125906229502117) (lf 1053936878321745964) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1026932872743518284) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 1130500274902138922) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552966797) (lf 1035940073810214988) (lf 7231952423892539605018) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 1116991671688364084) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 1117012562812010586) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 1103512766159634536) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5771804695) (lf 7822194192156302082076) (lf 7674728333653995716650) (lf 5771804695)) (node (lf 9002857885867424759956) (lf 9150639002936354357302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8043744303020015894674) (lf 1103512759717183496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 6125057697579801018376) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819112095) (lf 1116978477951549468) (lf 12819112095) (lf 12819112095)) (node (lf 12953559213) (lf 8634058116775067467840) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 1130494776270176282) (lf 14832803997) (lf 14832803997)) (node (lf 3424597) (lf 7453151215494289850380) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 1035927979182309430) (lf 8781587009179482718228) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 819754096684089396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6845808706) (lf 9150593983432754987092) (lf 6845808706) (lf 6845808706)) (node (lf 1108013067185963174) (lf 1130507971886301232) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1695879) (lf 1008923973604081750) (lf 8560145022098342395936) (lf 1695879)) (node (lf 11879702695) (lf 7822284278442500816950) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323533) (lf 1035953267077333092) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210993) (lf 5534689829625983565832) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805747849) (lf 819740902544556060) (lf 7674728341350577111096) (lf 10805747849)) (node (lf 105015642841255) (lf 109959619084346) (lf 105015642841255) (lf 105015642841255)) (node (lf 7986667543) (lf 1130507969470382092) (lf 7986667543) (lf 7986667543)) (node (lf 2007261) (lf 8560036922513145774088) (lf 2007261) (lf 2007261))) (node (node (lf 10805829789) (lf 819749697698054188) (lf 10805829789) (lf 10805829789)) (node (lf 106115691372703) (lf 9150639008433912496192) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708973774) (lf 1130500274231050272) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424615) (lf 6789122472035066576908) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074117765) (lf 900825487650652224) (lf 8560036930209727168534) (lf 11074117765)) (node (lf 15637717129) (lf 9150485879449511854132) (lf 15637717129) (lf 15637717129)) (node (lf 15638012101) (lf 8634058128869695373398) (lf 15638012101) (lf 15638012101)) (node (lf 15638257893) (lf 1130517868027969592) (lf 15638257893) (lf 15638257893))) (node (node (lf 1204243) (lf 1026943869403299936) (lf 7674728330355460833316) (lf 1204243)) (node (lf 11879702701) (lf 8486421108292781178934) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 136347898544240) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 5903633718300100444168) (lf 2007251) (lf 2007251))) (node (node (lf 49479902519314) (lf 900805695837372444) (lf 8560289157077627813956) (lf 49479902519314)) (node (lf 66524816023605) (lf 119854284357690) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711950549) (lf 1130507970007253012) (lf 16711950549) (lf 16711950549)) (node (lf 991345) (lf 7453313342881852227592) (lf 991345) (lf 991345))) (node (node (lf 1335331) (lf 900814490990870572) (lf 1335331) (lf 1335331)) (node (lf 4362477601) (lf 8265123239698251857992) (lf 4362477601) (lf 4362477601)) (node (lf 15101206689) (lf 1130500274499485732) (lf 15101206689) (lf 15101206689)) (node (lf 3449251) (lf 7453313345080875483148) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646729) (lf 1008916277022687304) (lf 6051252716781923729434) (lf 1646729)) (node (lf 58277069414434) (lf 8634085131775761973300) (lf 58277069414434) (lf 58277069414434)) (node (lf 120410282221763) (lf 1053959969005453398) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224444023324234498250) (lf 1130525565414785092) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 46732801122309) (lf 1053968765970890854) (lf 7674728331454972461094) (lf 46732801122309)) (node (lf 12148170899) (lf 9150566945342316298294) (lf 12148170899) (lf 12148170899)) (node (lf 8265082710607389065360) (lf 1130496974085505032) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007221) (lf 7010456377123196321800) (lf 2007221) (lf 2007221))) (node (node (lf 88521223397517) (lf 8486511165991677591580) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515701) (lf 136347495825466) (lf 1515701) (lf 1515701)) (node (lf 122610245066907) (lf 1130500273559961622) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 8191264170624869285896) (lf 3506485) (lf 3506485))) (node (node (lf 55528894275619) (lf 981879285223211052) (lf 55528894275619) (lf 55528894275619)) (node (lf 614467) (lf 1053952271484534856) (lf 614467) (lf 614467)) (node (lf 15772442819) (lf 1130496976098770982) (lf 15772442819) (lf 15772442819)) (node (lf 1116978478823964700) (lf 6125012668180596998164) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1335429) (lf 1035926879670681652) (lf 7231952420594004721684) (lf 1335429)) (node (lf 3624198178) (lf 94566456623148) (lf 3624198178) (lf 3624198178)) (node (lf 8412670172896167502018) (lf 1035940072937799756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 1103489672254357546) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582794) (lf 1008922873824018516) (lf 8781478926086960513050) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 900819985864540214) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 8634112177562782056544) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994831) (lf 5682227753418909384712) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14429905047) (lf 774704905331245084) (lf 7453313364872084783152) (lf 14429905047)) (node (lf 1499191) (lf 1116992771602710582) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 1130485979237498892) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121032761) (lf 7231862342004387381256) (lf 8121032761) (lf 8121032761))) (node (node (lf 14966579355) (lf 8486313016404165951532) (lf 14966579355) (lf 14966579355)) (node (lf 12684992669) (lf 8634085138372831739968) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701915) (lf 1130504671874973722) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359063) (lf 8781316788803793485836) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 100064887291958) (lf 6789095455934860443670) (lf 2483101701)) (node (lf 15637733541) (lf 7527136372163099492404) (lf 15637733541) (lf 15637733541)) (node (lf 4899512329) (lf 9150611997831264501844) (lf 4899512329) (lf 4899512329)) (node (lf 62129454243941) (lf 1103496269726875696) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600842271574581133446) (lf 117657073221718) (lf 7674593222366639472676) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 8486367065097252634678) (lf 12819226795) (lf 12819226795)) (node (lf 8117504253868195217548) (lf 1117018059967430756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7583965233) (lf 6124985639985762959368) (lf 7583965233) (lf 7583965233))) (node (node (lf 1515669) (lf 85770363158556) (lf 8560199078488010473528) (lf 1515669)) (node (lf 135802505322647) (lf 1053954470104891450) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 1103496267310956556) (lf 135804653068439) (lf 135804653068439)) (node (lf 1810621) (lf 7231889363602151653384) (lf 1810621) (lf 1810621))) (node (node (lf 15100813471) (lf 963864884029112364) (lf 15100813471) (lf 15100813471)) (node (lf 105565935485086) (lf 1116998269160849472) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926440472734) (lf 1130511269347491872) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457387) (lf 7231862344203410636812) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 1008911878707740736) (lf 8191147084731138834454) (lf 13221798021)) (node (lf 15637880969) (lf 9150539922645040398388) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035209) (lf 8486511197877514797142) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 1103512762938409016) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 123154362925152) (lf 8781415882289246978086) (lf 10134659219)) (node (lf 106114751766673) (lf 918834387998048310) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 1130484879457419272) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 6493929528659879837704) (lf 2023635) (lf 2023635))) (node (node (lf 120407060603027) (lf 7896161312436369653788) (lf 8781650089261079969866) (lf 120407060603027)) (node (lf 106115288719541) (lf 1035951066443415610) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843401) (lf 1130517865612050452) (lf 1843401) (lf 1843401)) (node (lf 925761) (lf 8781478916191355863048) (lf 925761) (lf 925761))) (node (node (lf 3422871587) (lf 954857687458938924) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389089) (lf 1008916275210747976) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 1130507971080994852) (lf 7181475939) (lf 7181475939)) (node (lf 3416479) (lf 8781478918390379118604) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1663115) (lf 109960223391816) (lf 7231844337501482516506) (lf 1663115)) (node (lf 783720904639398026) (lf 8486529193584326639668) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129206509461699) (lf 8486511200076538052698) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224444022773874507946) (lf 1130517869235929162) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 12147925139) (lf 126452897923174) (lf 8560226090190170095654) (lf 12147925139)) (node (lf 1482805) (lf 8634085132875273601078) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 1130504670667014152) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147479) (lf 8559982879317617229832) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386186381) (lf 8486529180390187106332) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 9150485886046581620800) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 1103489670912180246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522871) (lf 8560289124092278980616) (lf 3522871) (lf 3522871))) (node (node (lf 450384154476167172) (lf 1008900882047959084) (lf 450384154476167172) (lf 450384154476167172)) (node (lf 14161633475) (lf 109959619412040) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1103486373450989606) (lf 57731139018789) (lf 57731139018789)) (node (lf 954857688062918700) (lf 8191048004439824875540) (lf 954857688062918700) (lf 954857688062918700))))) (node (node (node (node (lf 1335431) (lf 100064886734902) (lf 7231979442191768993812) (lf 1335431)) (node (lf 11745419427) (lf 7822239241346715402292) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 8265105231896812109908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1130517867088445482) (lf 7449927719) (lf 7449927719))) (node (node (lf 1302673) (lf 1035944471856726100) (lf 7674584212968361459744) (lf 1302673)) (node (lf 130303739076749) (lf 1008906378532044854) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 9150639026026098540640) (lf 121509793849541) (lf 121509793849541)) (node (lf 1076488969238724782) (lf 6272523563778688778248) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416376981) (lf 810733702350274588) (lf 8781478938181588418608) (lf 12416376981)) (node (lf 65424767508503) (lf 1008911876090232890) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832804037) (lf 1103472078054785036) (lf 14832804037) (lf 14832804037)) (node (lf 16712016057) (lf 6272640657369000624136) (lf 16712016057) (lf 16712016057))) (node (node (lf 8191210140627843104918) (lf 810742499382820908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956091) (lf 8634103152771341254720) (lf 69823350956091) (lf 69823350956091)) (node (lf 69275675779162) (lf 1130517866014703642) (lf 69275675779162) (lf 69275675779162)) (node (lf 3490139) (lf 8191029985643268849676) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 119856096297018) (lf 6272631657866327261206) (lf 4630618117)) (node (lf 12416508041) (lf 8265006135112823734324) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 1035944470984310868) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243913) (lf 1130531061630828592) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14026940557) (lf 1008926172358901850) (lf 8781415881189735350308) (lf 14026940557)) (node (lf 16040583343) (lf 864791192469504054) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898083468) (lf 9150639029324633423974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 7010429355525432049672) (lf 974899) (lf 974899))) (node (node (lf 1515657) (lf 864776897878818844) (lf 8560289150480558047288) (lf 1515657)) (node (lf 9076653869361651925142) (lf 981902372551442490) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761493) (lf 1130534357749841932) (lf 1761493) (lf 1761493)) (node (lf 8523735103) (lf 8560054936911655288840) (lf 8523735103) (lf 8523735103))) (node (node (lf 15100813469) (lf 1116987273641410604) (lf 15100813469) (lf 15100813469)) (node (lf 35738356228145) (lf 954873079682203720) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332689952801) (lf 1130525562998865952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359091) (lf 6789167508031340363788) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 105562445316160) (lf 8191183113528157863958) (lf 1122313)) (node (lf 1044936279761125512) (lf 8412679166894570913844) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 50032947060803) (lf 1008923972731666518) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076801099) (lf 1130517868430622782) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10403111059) (lf 123154363039840) (lf 7231952430489609371686) (lf 10403111059)) (node (lf 3691421747) (lf 9150539923744552026166) (lf 3691421747) (lf 3691421747)) (node (lf 61579094270024) (lf 1130488177992351752) (lf 61579094270024) (lf 61579094270024)) (node (lf 2056371) (lf 7453160220494521352200) (lf 2056371) (lf 2056371))) (node (node (lf 981870491076804746) (lf 8265105201110486532124) (lf 8781695136252470034526) (lf 981870491076804746)) (node (lf 12953526455) (lf 123153758814266) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 1130534358286712852) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 8191210127429340741640) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 8634040091381441675308) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118384) (lf 8634103157169387765832) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 3911169165770642440226) (lf 1103496268921569316) (lf 3911169165770642440226) (lf 3911169165770642440226)) (node (lf 900805696441352220) (lf 8781695091172493295628) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 24191134965764) (lf 109960491941960) (lf 7010510430214329516058) (lf 24191134965764)) (node (lf 1053937981793255562) (lf 1026919679543509044) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043708269824413548682) (lf 9150612001129799385178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 1130525566220091472) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295474325) (lf 128652189614186) (lf 6789194546121779052586) (lf 14295474325)) (node (lf 1387139475112869908) (lf 8634103147273783115830) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107619411) (lf 1103492968507588616) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 6789122469836043321352) (lf 8523800631) (lf 8523800631))) (node (node (lf 6936696433977169445004) (lf 1035913683719208988) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 34638576115739) (lf 9150503900445091135552) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305051) (lf 1130517865746268182) (lf 15101305051) (lf 15101305051)) (node (lf 3473723) (lf 5903624713299868942348) (lf 3473723) (lf 3473723))) (node (node (lf 15369281699) (lf 8634103141776224976940) (lf 15369281699) (lf 15369281699)) (node (lf 46734412161093) (lf 8043744298613848326220) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727093284) (lf 1130514568285077542) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 981879286095626284) (lf 6789122476433113088020) (lf 981879286095626284) (lf 981879286095626284)))))) (node (node (node (node (node (lf 286739) (lf 1035922481624170540) (lf 8781370836397368541204) (lf 286739)) (node (lf 12148056197) (lf 1035922479812231212) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342723) (lf 9150593979034708475980) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229092) (lf 1130531060959739942) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552868493) (lf 1026932874287022156) (lf 8560054946807259938842) (lf 112711552868493)) (node (lf 26941055082509) (lf 1053941276368257076) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1053962168028708954) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 1103509466953613406) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3624067090) (lf 136348502573176) (lf 8560118005998136262698) (lf 3624067090)) (node (lf 99517816152213) (lf 9150620988537844842550) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1130525561388253192) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 8191075019440519381000) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615890572) (lf 1053928083168247836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1414164371814563866) (lf 963875880890449984) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 1130534358420930582) (lf 15101305037) (lf 15101305037)) (node (lf 3457357) (lf 6789068428839538032652) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 1008906381149601846) (lf 8191264177221939052564) (lf 1335443)) (node (lf 15503646887) (lf 8633895980591412068404) (lf 15503646887) (lf 15503646887)) (node (lf 5771952194) (lf 8486511196778003169364) (lf 5771952194) (lf 5771952194)) (node (lf 1108016365787996386) (lf 1130534359763107882) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1695883) (lf 981902375571374166) (lf 8191183119025716002848) (lf 1695883)) (node (lf 8707709974640019669132) (lf 100064014319670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 8634112179761805312100) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 7674476113383164837896) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12416376969) (lf 7896026204447548293148) (lf 8560145035292481929272) (lf 12416376969)) (node (lf 105015777091751) (lf 981894675969933370) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839151127) (lf 1130500272888872972) (lf 5839151127) (lf 5839151127)) (node (lf 2056413) (lf 7453232278088559411208) (lf 2056413) (lf 2056413))) (node (node (lf 52780853370908) (lf 8264961094718503436332) (lf 52780853370908) (lf 52780853370908)) (node (lf 69273528033334) (lf 9150620994035402981440) (lf 69273528033334) (lf 69273528033334)) (node (lf 123710025195679) (lf 1130493677161185312) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506533) (lf 7231817308207136849932) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074084997) (lf 9329049658) (lf 8781388851895389683734) (lf 11074084997)) (node (lf 15637815461) (lf 864790092957876276) (lf 15637815461) (lf 15637815461)) (node (lf 14027399365) (lf 116556689178708) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642313) (lf 1103492971728814136) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027071633) (lf 1117012563684425818) (lf 8191183121224739258404) (lf 14027071633)) (node (lf 7516594220) (lf 9150485880549023481910) (lf 7516594220) (lf 7516594220)) (node (lf 16040714443) (lf 1117021358502314090) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 8559955857719852957704) (lf 2023669) (lf 2023669))) (node (node (lf 50031738724379) (lf 8486403079600620503068) (lf 8560199085085080240196) (lf 50031738724379)) (node (lf 35737953558581) (lf 1008926169741606970) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761481) (lf 1130494775867523092) (lf 1761481) (lf 1761481)) (node (lf 1040497) (lf 7674638242969750470664) (lf 1040497) (lf 1040497))) (node (node (lf 15101075617) (lf 9150449846254446313516) (lf 15101075617) (lf 15101075617)) (node (lf 4362592289) (lf 963880278936961096) (lf 4362592289) (lf 4362592289)) (node (lf 15101321377) (lf 1130494776941264932) (lf 15101321377) (lf 15101321377)) (node (lf 3539315) (lf 7010555458514021908492) (lf 3539315) (lf 3539315)))) (node (node (node (lf 589833) (lf 918844284475113544) (lf 7674728322658879438870) (lf 589833)) (node (lf 58827831877675) (lf 981883682330198068) (lf 58827831877675) (lf 58827831877675)) (node (lf 58280156684354) (lf 1035945569556414550) (lf 58280156684354) (lf 58280156684354)) (node (lf 1630361895557480490) (lf 1130514570298343492) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7748434236364146507923) (lf 1117018061242564708) (lf 8781478932684030279718) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 963870384271835190) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556881) (lf 1103473177297993736) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040053) (lf 5903651732698609958920) (lf 2040053) (lf 2040053))) (node (node (lf 15944730714125) (lf 8486484144393913319452) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 128650377510970) (lf 12953526453) (lf 12953526453)) (node (lf 1558295504352788506) (lf 1103473178237517846) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 8191237149027105013768) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 8634058105779951190060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 1035937872975020104) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 1130531060825522212) (lf 15772475619) (lf 15772475619)) (node (lf 1053928084040663068) (lf 7674521155976508391444) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 1106053) (lf 94567329153068) (lf 7674593213570546450452) (lf 1106053)) (node (lf 125905692565637) (lf 9150638997438796218412) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 9150611993433217990732) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1103483075184492586) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 112159515082828) (lf 7674674281662374150170) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 98964503134260) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 8634103170363527299168) (lf 44535388872717) (lf 44535388872717)) (node (lf 61580101107814) (lf 1130534363923857512) (lf 61580101107814) (lf 61580101107814))) (node (node (lf 47282624061458) (lf 7895981168451274506268) (lf 8560172049193664806954) (lf 47282624061458)) (node (lf 9002839869819446395028) (lf 1053942376819408950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 6272631650169745866760) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966595743) (lf 6715425585324827770924) (lf 14966595743) (lf 14966595743)) (node (lf 12953559197) (lf 981890279399964736) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 1103475377529241626) (lf 14832738461) (lf 14832738461)) (node (lf 3473749) (lf 7674512144379207122956) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 100064887177270) (lf 8560289130689348747284) (lf 1089541)) (node (lf 11879637157) (lf 981883680853540916) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 1008922873220038740) (lf 1646665) (lf 1646665)) (node (lf 1108016365787996326) (lf 1103489672657010736) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1433759) (lf 1026938371845161046) (lf 8560226086891635212320) (lf 1433759)) (node (lf 12819243183) (lf 7896071254737473241142) (lf 12819243183) (lf 12819243183)) (node (lf 121509793800333) (lf 1053967664647323748) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856716849) (lf 5682263782215928414216) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416458901) (lf 918820090991296540) (lf 8191237175415384080440) (lf 12416458901)) (node (lf 105015642841239) (lf 981896874993221690) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104422856248672278) (lf 1103489670241091596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007229) (lf 8781397851398063046664) (lf 2007229) (lf 2007229))) (node (node (lf 106113677910173) (lf 9150404810258172526636) (lf 106113677910173) (lf 106113677910173)) (node (lf 864796144030826654) (lf 1053947874377547840) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8265145767599913156766) (lf 1130504672277626912) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359083) (lf 7010483400919983849484) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 900825487919087680) (lf 8191120063133374562326) (lf 13221601413)) (node (lf 12416589961) (lf 918833287546896436) (lf 12416589961) (lf 12416589961)) (node (lf 13490495625) (lf 9150566962934502342742) (lf 13490495625) (lf 13490495625)) (node (lf 16712016103) (lf 1130525564609478712) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 1026943869671735392) (lf 8191237164420267802660) (lf 1543675923)) (node (lf 106114751783085) (lf 8633995060882726027318) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 1103458883646619656) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 6051207670890045292552) (lf 2007219) (lf 2007219))) (node (node (lf 49481915793435) (lf 8486421093999130017820) (lf 8781695121958818873412) (lf 49481915793435)) (node (lf 35188197736500) (lf 1117012562409111610) (lf 35188197736500) (lf 35188197736500)) (node (lf 1843413) (lf 1103489670777962516) (lf 1843413) (lf 1843413)) (node (lf 991329) (lf 7674674271766769500168) (lf 991329) (lf 991329))) (node (node (lf 2617548835) (lf 9150485875051465343020) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421881) (lf 8634058121173113978952) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976714698912) (lf 1103483074781839396) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473785) (lf 7674674273965792755724) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1155211) (lf 1026930675263766600) (lf 6125039693076896153626) (lf 1155211)) (node (lf 58278008946731) (lf 1008905280094470196) (lf 58278008946731) (lf 58278008946731)) (node (lf 129206375243971) (lf 1117010363386036310) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444023324234498218) (lf 1103509465208782916) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 234202575195488260) (lf 126453166243942) (lf 8560199068592405823526) (lf 234202575195488260)) (node (lf 12282388643) (lf 981884782781349942) (lf 12282388643) (lf 12282388643)) (node (lf 941365585509941392) (lf 1103478674856214536) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 7231817306008113594376) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 1008892085954936860) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 8456634426) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 1130504671606538262) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 8560199052099731406856) (lf 3522869) (lf 3522869))) (node (node (lf 29140078338053) (lf 8412724198492798189612) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713411) (lf 9150639012831959007304) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 1130500274633703462) (lf 15772442787) (lf 15772442787)) (node (lf 85771236130844) (lf 6789095454835348815892) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 1597573) (lf 1116991672963498036) (lf 7674674278363839266836) (lf 1597573)) (node (lf 6845423650) (lf 1116987274044571692) (lf 6845423650) (lf 6845423650)) (node (lf 7822338331541218279556) (lf 1117004865827897420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927779) (lf 1130511270018580522) (lf 7449927779) (lf 7449927779))) (node (node (lf 7527046286980775231620) (lf 1008922874092453972) (lf 7674728324857902694426) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 918834384642457654) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 1035951067114553440) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411994799) (lf 5903588682303826657288) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7896026205551422750854) (lf 774704906270769180) (lf 7674674293757002055728) (lf 7896026205551422750854)) (node (lf 34638441930791) (lf 900825483422728250) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531270608053633044) (lf 1130488178260787212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1693419988264484920) (lf 7453223270889304653832) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12819095703) (lf 8633886968994110799916) (lf 12819095703) (lf 12819095703)) (node (lf 864795044384964764) (lf 1008911877164236864) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 69825498701911) (lf 1130507970409906202) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359067) (lf 5682272791614206427148) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 105562444922938) (lf 8191048005539336503318) (lf 4630585349)) (node (lf 12416589991) (lf 7822284277342989189172) (lf 12416589991) (lf 12416589991)) (node (lf 7047094345) (lf 8634112170965712289876) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1130517867491098672) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940489) (lf 1117010364392734806) (lf 8191102056431446442020) (lf 9731940489)) (node (lf 16040452267) (lf 8633941017687197483062) (lf 16040452267) (lf 16040452267)) (node (lf 8707800064226900869260) (lf 125352782200932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488242360368) (lf 6272559592575707807752) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12416458889) (lf 7379562406379015110684) (lf 8191291218610912624696) (lf 12416458889)) (node (lf 135801968320663) (lf 112158642372666) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1130517865075179532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1126034063100707004) (lf 7453250292487068925960) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 123708011454623) (lf 981879282807029804) (lf 123708011454623) (lf 123708011454623)) (node (lf 864796144030826654) (lf 918844282663174216) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1004422578034032798) (lf 1130514567882424352) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3408241) (lf 6789149493632830849036) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122439) (lf 1035933476740448320) (lf 7231952421693516349462) (lf 1122439)) (node (lf 828759099600830600) (lf 954862085505450036) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15638012041) (lf 8634085150467459645526) (lf 15638012041) (lf 15638012041)) (node (lf 16712016073) (lf 1130534360702631992) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403094675) (lf 123154631360608) (lf 6789194543922755797030) (lf 10403094675)) (node (lf 12953460881) (lf 7896161326730020814902) (lf 12953460881) (lf 12953460881)) (node (lf 52781994573896) (lf 1103464381204840456) (lf 52781994573896) (lf 52781994573896)) (node (lf 2023603) (lf 6789077433839769534472) (lf 2023603) (lf 2023603))) (node (node (lf 711654513434574986) (lf 8486457122796149047324) (lf 8781695125257353756746) (lf 711654513434574986)) (node (lf 12416639157) (lf 1053965465221333050) (lf 12416639157) (lf 12416639157)) (node (lf 2040033) (lf 1130525562193559572) (lf 2040033) (lf 2040033)) (node (lf 794689) (lf 7231979435594699227144) (lf 794689) (lf 794689))) (node (node (lf 6644097059) (lf 8043744281021662281772) (lf 6644097059) (lf 6644097059)) (node (lf 106115691323553) (lf 9150593976835685220424) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 1103489671851704356) (lf 7181492323) (lf 7181492323)) (node (lf 3359103) (lf 7231979437793722482700) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1155085) (lf 109960491827272) (lf 8560027925209495666714) (lf 1155085)) (node (lf 8633859947400709554314) (lf 8634103146174271488052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 8634085152666482901082) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 1130525565817438282) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108525670547) (lf 126453166358630) (lf 8781587019075087368230) (lf 117108525670547)) (node (lf 31339638579237) (lf 1008906379606097974) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1103486371437723656) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 6051252706886319079432) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223348365) (lf 1026906484464451612) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 900825487046672448) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 1130511268676403222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359035) (lf 8781695088973470040072) (lf 3359035) (lf 3359035))) (node (node (lf 450388552522678276) (lf 9150593961442522431532) (lf 450388552522678276) (lf 450388552522678276)) (node (lf 15235375299) (lf 1117002667207360584) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 1130507971215212582) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 954857688331354156) (lf 8781343814799604269076) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1597575) (lf 864791193341919286) (lf 8560145015501272629268) (lf 1597575)) (node (lf 12282290339) (lf 7896026217641687826484) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167501956) (lf 963886876006727764) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 1130525563669954602) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433745) (lf 116557293158484) (lf 6789149504627947126816) (lf 1433745)) (node (lf 6936768500368374268044) (lf 1035927976698921014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 1053965466563592288) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344681134) (lf 6789032397843495747592) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1237141) (lf 819740897981153308) (lf 7453340386469849055280) (lf 1237141)) (node (lf 34638307581975) (lf 1053947873035026490) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295802005) (lf 1130493675819008012) (lf 14295802005) (lf 14295802005)) (node (lf 1121531563521933496) (lf 6494001586253917896712) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1318945) (lf 819749694074175532) (lf 1318945) (lf 1318945)) (node (lf 69823350956087) (lf 1026926275673751616) (lf 69823350956087) (lf 69823350956087)) (node (lf 69275675779158) (lf 1130525562596212762) (lf 69275675779158) (lf 69275675779158)) (node (lf 3514795) (lf 6051225687487578062860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 123154631229498) (lf 7231862349700968775702) (lf 2483200005)) (node (lf 15637880999) (lf 8486367063997741006900) (lf 15637880999) (lf 15637880999)) (node (lf 44535120437257) (lf 1053958868554301524) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 1103512762401538096) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715081) (lf 1008926172627337306) (lf 6789194542823244169252) (lf 10805715081)) (node (lf 8781505959783715651750) (lf 7822320307239519846454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 1053968765098475622) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 7231790284410349322248) (lf 811091) (lf 811091))) (node (node (lf 828750302433935496) (lf 9150449837458353291292) (lf 8781650079365475319864) (lf 828750302433935496)) (node (lf 9076626847213796245654) (lf 1008923970718318650) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255881) (lf 1130485979774369812) (lf 15101255881) (lf 15101255881)) (node (lf 8523604031) (lf 8781415865796572561416) (lf 8523604031) (lf 8523604031))) (node (node (lf 106113677893777) (lf 94566456180780) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356228129) (lf 9150539933640156676168) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510338081) (lf 1103509462792863776) (lf 6510338081) (lf 6510338081)) (node (lf 3391859) (lf 7010528436916257636364) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73732) (lf 1116998270033264704) (lf 8560117995003019984918) (lf 73732)) (node (lf 1044936280432230536) (lf 963869283820683316) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 58829979623499) (lf 1026938370301657174) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1130525565012131902) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 123154631475296) (lf 7453313359374526644262) (lf 12013723795)) (node (lf 3959857203) (lf 8043744286519220420662) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 1103469878763061256) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 7674521149379438624776) (lf 1859795) (lf 1859795))) (node (node (lf 981871590588432522) (lf 8412679153700431380508) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 136902151184567) (lf 1053967664244621370) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 1130488178931875862) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 8560145008904202862600) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 963864885774172204) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118368) (lf 1026930673720262728) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504023779) (lf 1130517866685792292) (lf 15504023779) (lf 15504023779)) (node (lf 963856091224653852) (lf 6051207677487115059220) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 41783321010180) (lf 954875280248963148) (lf 8191102050933888303130) (lf 41783321010180)) (node (lf 1417261) (lf 8634112153373526245428) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 8634112174264247173210) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676909) (lf 1103509466014089296) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925125) (lf 136348502524016) (lf 7010555475006696325162) (lf 12147925125)) (node (lf 1387137825643986964) (lf 1026920778115612726) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698586323) (lf 1130514566271811592) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 7010483398720960593928) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117288054694580748428) (lf 9150620974244193681436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 34638576050203) (lf 954868681635692608) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 1130525562327777302) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 6051198665889813790732) (lf 3506491) (lf 3506491))) (node (node (lf 125906229436579) (lf 1026915280557473836) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 963882477960216652) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425541) (lf 1103496269055787046) (lf 128108474425541) (lf 128108474425541)) (node (lf 1008900883591462956) (lf 7010483405318030360596) (lf 1008900883591462956) (lf 1008900883591462956)))))))
set_option maxRecDepth 524288 in
private def p40028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34f405c91e51c4e280c8ef8e4104d20a0c69e806f050237ac026808f02da368c0b0826923ca389c50191df1c820a0c69e806f050237ac026808f02ee357406891e91b0e26d408351e984d247947138a0323be39041418d3d00de0a046f5804d011e024c0c691e923de39ec2b08e8b0a66063439185b70b5a02cc0e183b4a3df121c391849f093639cc74283e9086247ac74584c50b6e148c21351eb89ae164c21351e99c820a0c69e81771aba03440a651df831a0abc1eb83b4936b280c0c689b51cae0c5418d83b90572382a501cdc3140602740cd819703263a2c6c38da3230e27a28e7c3c90345471639491c49407479471389b5140647c48e751dd823606028e7c9b514060c548f58d86a3971c8c8d3c07102b5461e8e7816500de34f2501c729076227e61dc82af07c927b636e86d100b2016c19f91ca936b479471389b507aa27b472083d307620c5419391ee87ab06341ea83b493db47947138269050237ac1418d3d009a01bc4da87231b8627b40b0808f013a47240ad83150652368c8f68d8693db27940cd819703263a2c6c38da313d3034c0d2814d0b2604224f2c3b513b30eec0d149d7832646ea4dac26923ca389c04f80a5055e390414082831bd634f4026808f02c226d41d883bb07aa068c6e149b5a3ca389c15c8e0b0f73074c39cc31504290e06000805e84d31c8c13489ed07021ce43a589c087031c8c36d86d10336065c74583811b0d1ce61dd89d90e7247948f98e268e7309a43dc8a030e521c8c36e86d123be0ee41ad833f044e279439c83e5047627a431a8e8e8e730eec1eb89b4870314dc29589d684d30e041dd89d904d10e068f28e270e720e041d883b5139202cc1578e41230e0ca472b83c91b8627e408a89e293f326fc40791db1b46051c48b87230a4616dc7458593037a27e28c3d1e51c4e1ce41c083b5057227241d886dd0da20cfc1b18751142d13a63ec87bc87031b6c368819b032e3a2c8f48d8684d347947138739137e1c8450882690f72280c8ee83d31cae0e041dc831509d2085470544e98d92089c11d8a0b1d1e18dc8c343818f72280c3908a110baa26fc8f28e270336065c0c983ad1d16361c6d189b10ac2157c1c0831d0cc613a48d387b2a3d314dc29589e2a3cb1c843e0c07323c91ce63e083bb0e7247a44ec91f3877247c618a833323df478470551bf893612023e0c73923d20ec41da831506660ad470591e11c4d1ce68f487231b0e1ce474591ef076a02cc2db85230f82033406991bea3df0eec4ec8d8723d20ee418a91eba3d6368c8f6c0d3020d47ae391807123cf057c3acc0cd020d1ce66c391e90e46166439c85611b4601c40af80cd0f820eec4ec87590771276615789b5858a39023e0c3b10eb30c5408747398b2a16642c891e90f72280c39387230e421b6c3688e7b00ea479c29b8e2713b226d44ee85d50cc61ecc3ac87c10e72368c0ad815f0052121405984bf076a070c2e747398abe0e0439c84e8a3d31ca439387230e421b6c368809d014602c40cd8197032606347458da31b8616642ca8561239e39ec2408537121e27640c1849b0b9d1ec63ea87b0a3b71c8c8ed51e78e42479615a8278a3c701c48ed51e183a608528e9c5330b6d1ee63dc83b123a6477e15791dda3b239028edc0dd02bd47661dd82c4a3af06ec04751d38f7247241d887290e4a1c8c39086d90d920ee405180b10336065c0c9818d1d16361c6d180d323a639ec24283ef0c0a182c12591d5848e0f928e9cda31b86473c8e8c5610299473e0b0816302ca357469e91cd8096023a8e5c0a901560ee28e4c09d238f027c1dc47b9a37a1b44364865306c61c7a3adc75b0f7146f61d991bca38b027c06091c387ca0ed21d9c745076547061938e56a37f46ec6d151bd942e1d1c50951bb8e4646e6038815e87671d3450a43b1876602bc1d851b38e420af4351877581620ed23afc75f0ee91f468d98776810b0e3c2c780848ebb1d743e851b7822a0cfa3b3c7d50ecd46d637682e906191dc63ec8770a3671f643b251b189f6144a3c6c7cd0f1946be06383e4a35b0e148d5c79d0f3e1dfa8d4c7890f2f1f643cb51a78f9a1f023cac7d90f29469617e91a38eda1d743c885129407280c3a389fea337466c37247698f9a1da28d0c37707bd467e381852ea33b13f42b245418a8216da8cdc027005217c2042c1bf010a060a8bac6d90d9645d28ccc38f0e6d465e15a827489eb19e42c08471096513ae27580a109e9465627c8510a327004c0148416982701cc0ed82b504ed30460ed829304e93036376836707160c2a605cc0b181a18d43208c12981b305c31b8c109817303c606863b181546461c6873683bf029c056802c83bb07740ef86e4a31f132405a518d8b0e12e28c5c18f0b5d46262c384bca30f1b4438f8a168b9317248c2c4c109e5460e3908b6aa3030ac4350517f898213cc04e85b2a2f733fc2b08d068b6301d41f7917a8b5b16c405885aca2fb063c2e484c10b6545ee24a84bf08f945e62c783950e6d45de36d86cd22eb0e3c8b9c58f0e6d45c60f082748f471f543d1516f8b0e1cda8b6c6e30daa0d84113833ea2d7117c2b344e98baa1b12270c4e109d202d23ebc7d90fad45a60728158a2cf1404281802ca2cb0b841cd8382a287450c30e90e8a2c70784159822ca2c3164c8afc4fd0ac5301e26884d5180d) (ReplayFast.packedGroup 6 0x348292cc42f121648f4134925b24d6496493791bf897e46fa937d24d1bfa49b61f68428a4d7242c931925ca4d3065c933c3b924cb0c5410c526380de065c39082b504f20ee414a832904ad49760328ceca4b710bc4858269247a496c229925d089e498415a8e1707d210a2930c197076a0eec165525f852a09e292ec6af0d52115c740525b88a6496636886d90c62495e39092530d5e32ec5b1925584ce0b1a929d24d1c01494610b924f839a09f2926c1d3042d492e1f6842ca493121c04951bf80de1c8c39091bea487099c5b152418e521b74368833f07ca0ec291fc3ed0a5610b291ed24100de09a44858def0e4248f405781971ada490c18d8e2b247e38f43098217039a074c13e8e0ca47b49044858def04d248f403787290e421b7436882b504f20a541da83b906b60cfc1f2812104ad491e30e8428a48b009c13e523f8496095491f52438e4208548f081cd1c1a0ad413e524184d2242c6f791f323ca48f6706923b83a648c630e8216a44704e467851f98cbe0fb42b08466a3b701c48ed49958e42281c9188a0c921709a48fc899523e60ae402d890b031a0f541da83b907760c541998227244648f468a923b0502347c119923919a148ee68a87230e421b6c368923b244e34dc8be80c71a7202d425f8d330a6e197c29589dca47b0eec90c523b8e42203c404868d100d488e9118d26a4631a3450a5223a45a488c678522d8062017a911c233025a48b2485d1f305721ca492083e507620ed418a83330336064c48592231a4d242e3948727030648ec141890b247a48c2920c231064e08f41d883bb247e486468f921519a148fe6e6921519e1486614182c4a3f326548f991e5057209a47068d23247e47e41939219077148fe15c818d076a0ee41dd8315066635ac1629239050e33b41198dc8a3f30ae439483e51b560ec41da83330336064c6b58e1f23f23642485cdbd1b3e48bc0b2890aa47b14ac086523b9a2a34e49108d16a473017c91bc001020d48d632f8e48a46701d425f80b4a4470ae439483e51b5a0ec41da83330336064c6b68e3923f2364a4cec721154626b41338b0a932b26541188995009a0ae41348729242e26740cb8193031a0f941d88315046a089c9118d611ada35bc6c183c90d522e92911d22323da364a911c06f244648cc8fd827f011e05848e75233a3da36225d2c72117662eac3468ba4a46335848fd8d6ea45f36f41e48e4ea44735bc8f68d94933b0ae490b899500de016c39483b5077202d41dd83e5066605b44ce827f2445489e35782c8a4470c541628d9323da35b2032c065000a10a28fbc65f1af126760ec804d00de1ca439286dd0db61b64364809324560c34073821103be08d42058604932b0ae403791c104d21ca439286dd0d920a848fb83b507720eec18a832706660c2c90b83e502da48ac9139223132a267417c82c51c5526761628d4a932b1c844ce8997044e1a344ca52278e521c9415083e524560eec9169227244548b66e68e2b2452352a915c06f02ee4732914c2f9069d489e1408d91244b47b46b552239aca47b46c551f78e521c9415c806f23820a8404e819b032e064c0c691f71aca362c6d38de313d24876037816102c6023c0258d44a3ef0ae403791c1031a064c0cb819b013a1ca439282a123ee36b46c98d6d1c7248546788045011e05844f451f784d20ae403791c123ee48640e8818d0326065c0cd80b100b61b643688281243a0c9c116823f0c4d487639483e507620c5490e8d891ac236f4910c0d3243f14ac087521d80de1c8c39082c5058e0f243578e4d242246fc7245219831a064c0cb87291c1a36446b580d324320f941d8921b862a041a90cc32707620eec11f82cb0d52388a908c65f04d947de01389d7005600543948725057201bc8e082a104d21c8c390821f04420ec48e483b90776023c058819b032e06340b0848507ca08fc8fb92111ada35946af8d791afe0a0432f856113cd484639092110cbe48645088a0d0d16281290cc65f0e461c8490c82811b16378c6f385610d52321290ccdad1b2627a471c51f7a3ee35aa90bc729013a02e48e14dd99bb210d467252119c66376c906c281058947de6c88e1f1c32034c8e851c18e424842134c7290e4a1c8413491f700de470490482b9241a0a84908c1e104f94836134920d24120c541998d872422041a90ac03500bd484e307842ca423033406989d71b45483e19383b0a41347046f58e0b039e482472082af241e1ce41dc520f84d247dc1488e27032e361c8f0831506360ec41e98e56a41b0b4c1d8520b855e0b4c1da5209a38237ac70581cf04d209fc903c2c507761ce41d851c1a3ee09a413f8295052e389c72091c11c1648161629203a3c247fe1dd8315076147068fb8269052e390413f82c523fe06346e191f704d20a5c72083bb079247041d851ffa3ee09a414b8e4104fe47fc15c91d9a3b20ed28ffd1f704d20a5c72082951c4e382c0e9827f23fe1ce470552018636041a0b6c16d239547fe8ec83b0a3fb00cc02f51fb87920b128fbcd3d04d247cc8ef8dc323ee066c0cb81931d16361c6d191f982ca27a28fbc26923e6477c6e182af1a7a0ed41dd81a302c205948e58da2a3eb059403e51f38e521c9439091f1854a0aa403982b5140547a61548a0383b609f24dac27f058909a68f28e2704d2280c8ef8e410506)) (q (ReplayFast.packedGroup 6 0x86a902c1071ad5360e14382831b91265e32f8dfc932b1c8c945412d921609a436c86d1247a265409689971bfa18c49548d83240a37b2945c5230a5616dc7015205a516381c3548611240a0b1a954c6dd0da20cfc92083b107aa0eec15a8ded243234848df8e01254f1abc1654997932e2654134890b0dba1b643689211067e49041ea82b50c624a9c91d8d6aa54f4a9c91d8e10a54f0c6c30e92a596121a2458252a38636478294ac6d90da218a494a8e78a4071f643bb51c38d5e1aa47404d8380ea1c8c39082b504fa00ac24280b118cb0ed41ad83b8932f242c91e8995025a265c63286d10dba0ec419f82690db2470a632c7212406360c1d8831504d21b64368863118ca0ad46f692938c3a0862632c7210e4601d436d86d1076a02c40cd84850a6e00ac13e8c651bd9480e39187211af235ac03a82b504fa0ed401580b10909265e096899512161c8c3908997240635e46b580752545480e4cb812d132a48f448582690e461c8436c86d1240601d431892931bda4a8e15a827d07aa00ac920848506b64a6e05883b8a5271c8436e86d124220cfc94982b51c22187418d8b02a5271c8439180750db61b441dc80b10336121429b802b04fa319670f861d0a563192901c7211b0738646fe8073056a4a5a4cbc90b132a4a6c92086d10dba0cfc8e48263077609a491e86d90c62360c91d8997049a4a4c6744d838da21b7419f872125224a8c6c192030636394a94dd23d121609a436c86d123874a6c31491c325471c8470386a90c2232ea94dc90b251648f48e18268a50b2eb43a28bae825b09a4942812ca51b1c845d18ba50d162eba908c3732519470e8f0831507620eec35682ca825b04b48e182692422479494d8ced04aa09247118dc92543184c94fc1cf042d4a6e90a8dc900be092c0018e232533184c10b5211825a09a491e87290e4a09fc90882a10496388c35482c6a42347cc037827f238648f439082b5242209f294bc27904fa09fc908c1cd240d360e39086d90da218a46c192038d52184c65d412da38609a44ca923d12161b74368833f24820ec48e483d50776029415a812d1ad6486468a921104fe0a046b2804d23ad04b6485899524820f5415a80a50da21b7419f83b1077606348e491c3247a1c8c0968e11243234ac0b68d9501a6480c8be8e4f0ac2074c903827f05023744026808f02c20532901c2691216265492083d5056a38448e1923d24063932096c90b132a49041ea82b50da21b7419f91c304d248f418d9239252e04b48f08cec825b49041ea82b50da21b7419f83b10776472439487250e4209341509299025a4a6c32f921913564a761408d1ea53737249148d48a53306ec93d52978db21b4431492910cbe388c94ac6a90c262c12948c721161e2c2c3458b02a38709a44ca923d12161c8436e86d10d92470c6f6865f25220cfc9208df3076247241dd8997252633a41268e070e3e1aa438a8cc6a5270b14916827f1a4248ac8fe8d46932f37cc6f687290e4a1c8436e86c90542371c12b830b0502265c17c812d1a8d4a46134890b247a4a2c70386a905960eec946c36107614a2e12a824b19d24a1e90a8dc6a3871c8403982b504f209f413f81f91b8e0f54920921519d20b1c12a86a91c0d0f5636e86d1031a0f5419f83b8932b242c39081972386265293ec61d1bf926564ca8269247a242c93e9287251637f494686870d1a495692a8b6ea51b242c91e82690c22381c946890b247a0b1c14082831b8e348412691bf19d23804947c43900cd4a3639086af0d1638048df91f31a420a0c508528b932a187413452038d5e480c16552898c3a3632943c26924fa4a1632f923d0e421ab4165874b19914a0e3a28b68a423074c90844e98d8a13a43d0527f8e76321a93ec99504d2242c935c61d1bd9498e3458687190d498605e925b809a023a92cc12119d9494e8ee927aa38701cc15a827904fa498c1dc81f9065209640cb87290e4a093412a82a102420ad48e15249824233fa921c1c307c92656134923d12161b64368863124b2496c4ca9205050209fc357927504ce494c05e91bf00de49346fe8dc707da11940269248a40b1c849218cba932b4964485819723b626549268d8c932b49644ca925b12161b4436c863104d248f493f926b24fa498435792051c014a063448c82a4c301bc391872124e2023424080b324c149fe92c925b12161b4436c863104d248f48df926b24fb48146fe526b8e42197c3568cba932b242c36886d90c622654134525ba4b649624cac721140a282c3448994a4b3242c36886d90c62065c8ed87230252498c67692591a4600c49398439086a387470b85b11c3204946918d910e521c9c3918721030636ac0b2926912f6117c4b3526982ca01fa92cd2590252242c9318ced00de49ac21c84351c3a385c05e84a9009e024a92cc1291216498c6768ded24b2065c8ed87290e4e1c948f982a1040a01bc935804d087210d470e8e17017a12a4934841f012202cc28f84ed0b9a0602931c72100e60ad413c926323e549ee0378045011d49e6489891903e225d293bc689130149d63908b650d122d82938c72319022d8c0a3897ca3bb1ca4393812123b94966217925923e647949388d2324e601b467652738062018a938d25924b747cc48586d10db218c4134923d0e42496c1418a0514161a24503525ba49a) (q (ReplayFast.packedGroup 6 0xb7c17d834513390c7617382e50ef61f343b9827f062a0b848e291db25ea35cc96a8e13148237dc9848e43063a4ba41905309846208dc6ea82811c59290618a92f504fe4b5470991db1ae60c6c7218a41050238b4127921519f14b56038872125a92906721807104fe1c846ea8249048633e47168a411a5a0a0c709930783b609ea520d2db23fa3532190c31525ea37dc1908a411baa08cc96f8cf894830d148ed831525ea01c413f8721148246ec057818904f2384c14082851c5a34b411c92db027d290636e87290d920d140f4830b062a4bd4038827f0da21c8401380d704f6353470982f905022904716834b04764c1638f8a88a5fb06240b68d2ca5eb4b44979c19307714716170831505ce0b943bd87cd0ee61ddc3ec876504fe365c8f292d107620ee46c88197031a357c8e286fd25e60c6c9088d94a5e7365c18a92d1077206341d887291b1a0c841a283e525df08bc11c8d8b25a7485466e51c58e524bbc0f491c5068a0c6c1f2822f1b1947163908d9505f60d9c54542e784fe1ca43908399238a0b9c1d0839b11fa2ebc9698d9104f20aac96cc37307b94b4e39088fd073209fc36e91db25b2303454592d325ab09ec13c8027015e46ea969c6c90db21c943908d6b1b920c7c18c81f11bda3844659823f0c0d0b9e8e283990e521c8c36e86d10e424b4c1ce82e725aa01c48ed833d25ca2ada96ac27f0e423644979807325094b4e8e2839904fe1c8447e838723b636449799285839a09ea173c72105ce0d6c1b1928485cf1c8496a8b0e85cb1b74368872105ce0e648e2838905ca0b8416f92f323b60e1c1ce92f525fa08c49698343156d4bf68ed80710e521b2439186dd0da21c8419e8ab7144e0f7c186818901ae057a97ac6dd0da21c8497a92d3181a0cf451352f58e521b2436e872114822adc1ab830aa5e709fc3908d9100e609ec0f082151b1947161cc91c525e64bd41ce8a7725fa08c497f530388824c0601b8062a5fb29dc97e822f25ff47846c652fd94ee1ca436486dd0da21c841ee8ab70676089c11a8ba30e3e36845d6863b17554bee31b8bac94ef09fc39486c90dba1b6436887250e42362c14082851b26345c97c830b25f60cec113823b0e3e36843038d4114ee29fc31b8a889a83365413f87290e4207c417c8b9d1a8248ac1ef52fb9b2a1ca43908ab7144e0f7c17c922b1a814be636486d90e4a1c84128860725f22adc57e81f125a54be61ad8357148207c45ce52f587321b2436c87250e422c3c97a8d8b0502364c97c825106ae4bda97cc7290d921b7436c86d10e4a1c8419d830b04764bde545860703e232ca97ac3990e521b74368872125ea0cec6ca822f1b260f741de8baea5eb1c84121835b1b262ebc1618cc8a5e7471439083a107362ebc977837325e30e6439483dd1b2a08bc18b8d8ca5df1b2436e86d90e4a1c846c58c0d05022a2c6c981f11966181c12886531b2a0d2466551c587321c848e283a107362ebc1b992e8a5db07c43208de6a5d7098c1ed816d1b06349c1428dcca5d301c4973c7290e464b961ef81890376056a96cc7210e521b2436892d707ba091c664871f0e9a332a96bc0710e521c8c390824306ea0f84665818902b6070c3a78c9ea38b476c1cc8387073a47124ced1db070e09fc36e86d1133947168ed838704fe1b7436891c5133b0cf43a3899ca38b476c1c38721238a4b5655b83750e8a2c328e2c72106b60d8c3a28bac870f1b743688721161e0cf41ad8363175e1d4466542e78e521b2436e86d10e420e141c382e705c20b7c48d8b0f15160d5c186830b238a4abc8ed833ca38b1b743688d9725a24b541da8197067e4acc117890a92374b64972923d19ba4ba48e292d104fe246c8ef8d930506345c973927a9237471439487270d921b7439092d703020c3493d92ad12354ba612782491b260a046c552d7a5ae4b4439486dd0da20ee41da83e50472046c19f52e7831a06ec1da52e59b2e476c0838d72a5c70a141418dd5048a38b296cd2d925c34b7c6cb51db8322476a96fd2dd00bd4b6e038872325b54b760388723006200cc6968d4d25b7035c0b7815ca5b34b4491e92d5076a4b5e0cb81071abd4b5639083bb25a60d3c6ca52d386b60d9c51351d78e520f9490b91d6a47b4b4439487270e4601c40c992af02b64adc1da923d00ee06ec0c352d1857a0abc096523d8326476c95787290d921b743688721247a0b441e983b9061a0cfc1138a870d3629fc967c68b04d148f60c98729247a349c15e816d18ca0f9295bc19323b61b743688721058204b415e8c6507724adc19f52cd85c20e841c2522b817248aa965c4a901254b2639082bd258f130c34f52c59b22197c6cd51c5813a02fc8e2517ba2f63372961c7212573132434f52a981a6043a8ecd2a905821ca409682bd23b20ec41dc818d07c9476695492b9058204b415e86dd0da20cfc0cb91d8a5831c8434f52bf898602d295ec60f0d354aee26485b2a5730b0409682bd0e521c8495983e5031a0ee495bc2270d354ad61f6800ca5670ec411391b28653065c19483b8a56302dc93d52af81ae275a8e6c09d01464732956d2ad255e344c0b18d16a55f05a40b28d40a55b350c6c481671a354aa695482bd0e423194955c0b10d3d4aa6160812ca53b041c06980cf1a81360e6c1929d1a454a5e03982b50e424a5a945c1d30c3a) (ReplayFast.packedGroup 6 0xcfc1698227141a1a6c9678a04933b0b943bb838725a21c8c390899d07620ee4169819b13ce367c2cc859513ba150c4f9499d85ca1ddc1c392d10d921b44390899d05a60f4c8f28a0d1b2226ac11d82270e3e3684502863b141d26ae3908d8d249a183c345869b24112676172838725a21b7436883b5032e4bbc908833e8eef0e1c96886c90dba1b6436887250e4228441698cc907620ed40c9819713fa289c19f4387870e1b2436e86d90da21c9439087771b2e26ac1698a41133a0e7466489fd0676289e117823b044e36843038cbf0c6a32ca4fec6c90db21c94390824304a20d8c6d0860719961904659499d870e1ddc6cb89ab05a6290416686dd0da227f4113833b04a226746d049fd8e421a6c9468da293571ddc6cb83870d921b7436c86d10e4a1c84508839d0742270c4d5835b141a0cec117823b044e36843038a050c6a27f23bbc3870dba1b4439091db0eee08dc1a18a2714820b4c545ca11074226aa520c72114820e6c1d08bae94831c84587839d156d289e3bb82511cc22674390874b0eaa33224cec7210db21b24121872504a2181c4ce82370da22e745d586350c5a2e8a4cec2d306ea28344fe8641141d1dde8ed80710e521c8c97286dd0da20cf41c386c90db21c943908777156e2eac5d783a11ae6390c18d8df7045e08ec38f86071cc22eb43208b9c8eef1b74368833d070e1c843bb839d07362c3a3bbc6dd0da20cf41c386c90e4235cc4ce89ab0eee091c102871f1cc22bf4586864116151dde391872115d6390c39486c90dba0c2c6ea8a2705f20bdc1a68385161a1ddc2a887d915b228c63c491b0933b390c39486c90dba1b44390831b068e0d2c6fb822f04760c2c98243878e521b2436e86d10e42460c4dc82d3059a2d9c58f8387133a476c520833d15420e7c6b98e4306360d1c6fb8a31045e0c2a520c72116ce460c36486dd0db21b443928237048609441a1860715422d7c1cf8e610c6a18b45b0499da3061b2436c87250e42365c1cf8aa1133a090c12883631b42181c5b4864116bd26766cb923d1b290e1e3908b6723060ec41da80b10326065c34f921104d22a2c345822716c10b9636e86d10e420b948c1899d25a20e1c8ed92f50326319419f822716ce2d8434d92ce870f267413f91e5070e0b946c8921114821ca436486dd0db21c94390822f0476362c1858607256e28c2545cd5f1b2a1b7436887211b1a0cfc18d8aa0933b0e1c17291830d921b7436c87250e422a2c6cb899d048609446c5860716be07c45188c0d06ae2c7c53bc39f154126766cb8721108a09fc39486c90dba365491e8b1f05a209e46c88a7725e20c5c6c5830b1b1a0a144ce8a311a82345a53bc72104fe21146cb8d95247a2c7c16882791b221b743688aa114ee08bc19d523da3061ca436486dd0da21c841cf8aa1067608bc11d830b0e3e28c41a68b689517460c39486c90dba1b4439091db15160cf4550923d163e0e7c6b98e43068e0d2c18d8a3116d237dc18582350e3d48f6390884525cd2a2e8c186c90db21c94390824304a2181c5af874b163e0dd41b38b6914624bb45b3438785ca460c36486dd0db21b443928721070e2a2c8ed923d250638b49598b1f073e2a841a18357046208fc5188dcd0c0e4ade0f88b5ea56709fc96a8e0d23b635b4716923d0e521c841ad83e115420624975831f046237ba941d23d0e42460c9598b1f06ea4a0a959c72105862d9a91ec27f25aa476c8c187290dba1b4439083dd067a2c7c550839f1c5a384c72183c905064bf46d84a8b85ca0e1c39487211b2e364c5458d9507ba0ef458f4a8b9b260b941c38d970e4221148c1827f0e521c8c545809f015e02cc91e8d8b05020a1c6c88d1704f60adc00a8da3011e1d046cf85b316ce0b0c58f81c307c148f61728721108a09fc11893071b1a1dcc6c851d7a49a4716307869895171c84172884504fe09e46c882811b1608c4520cd8d0ee7074c138438784fe47941c38d911b260a041418d8b1a2e0134908812d25a21b74368877307620ed4959891b832e0cfa3b9c721108a475a1c3d2d10e4221143948723063b064c0ad8c65076a0b9e0dd83e485cb1ca436486dd0da21c8417287770fb21d8417392d1070e0c748ed92f5255e0cfc1868227123601c4391819302b6058497a822725a24adc95787290e4e1b2436c87250e42477c117823b030e181c34d807704d21dcc91e8a4103e2329c3458cae948327946d347738e422a2c65981f105190c76390877311fa09fc17391e51b224b4418e91df031a364c1da8281050607140dd8d8b24b6345a18ec773063a09fc17391e51b220e1c52092fea3671d346644a418e521b2436e86d90e4a1c84520822f0476362c18592f694831ca409683e52565267636486d90e4a07a414086070476364a3b9c27f05ce47946c8831d0ee60a046c991e11b1a08e4969477384fe0b9c8f28d91070e4b4418e8d8b0ee6065c1dc833325fd1dce96886dd0da21c843b983b9067e089c117891b8d3604b23b9cd5f0e461b7436887210336367c3b98aeb067e089c1d6822f236604b23b9c59902190e1e90882e686430b7c17d42e7863a0b9c6cb91db070e0c847168773048637543a592f88ee70b9c18e8d9704fe4b544ce8e1286430c741738d9723b635cc13f92d51c260e1c17287770fb21d9414082831a5a4b6c6a680cf1236)))) (q (q (ReplayFast.packedGroup 6 0x3634991816503454ce605792b3161e37b46e3837f03a24ccc0b18d47266f473499ac27f04d54cce069814aa64b4c94997c16103454c9618f8103013a028c9978061005e00c401a8d2d1baa023c587827f058a4ba2991c3bb26460c541d89325063e4cbc03349b9815e028c39081cd03a626e2997c4391cba394c6cb80d3033e040c0ce932f02114cc62548090a65f1c8c29185c50b594cb62e28e5ca657148c084532982120694993c5230b7216b2992c3bb26460c541d8819f1ca61ca43938df706320e6c1cf8df3264a04d40c053259ca6363449a8163026a351a991ce5325da4c868f68d8ca5ef389c6a28deaa5bf1a8c7204e539ca648e497b4e53a5ee4b7c0ca81931ca6380c72f83191c9e08c498fd2151bc54c76745865f1ced394e72992df00be00c40198d2125b6351a98dce130632384298cc3c305954c2e72d83191c91394e18a92f7032602c405780a901461c8c390930b24260c6490a8dd903b208c41168e49046a183c2428e5307ce4c5e21d84289bb302c4051805d0e461c846ed848507ce0fbc2958dd9084d4c568e08e1104623722909c0b1015e02a405187230e42396c242802b07ce14ac909822ca62714ac5a2530ba3824bdc0a0815b03264c2c32f8e13063238441189311a42a3722985c31525ee4854985930f8c1e48fa986ce651bd60c641188e56a61702c405780a90e4208b435181d91bd54c1e21a8428a60b16f426e52f1816202bc39086210d454b7e8ed92f125be02bc051872123c208549278d6a95eb2bd46b652fb815e028c39091e1042a493c6d552ed842a001c08352dfa5e2065405780a30e424b7c8f08215249e387a96fd2df25e2476c0c986dd0da2084c1a1814102b6062405880af0e424bb497d93050d3e2c4c6e1868704314c160c480b1015e1c843a092fea5db4b7c97891db03261b7436882130686062405880af0e461c8457792fd0e824bb497fc69f1b854b7e0c992dea5fb1c8c577839d15354bee0518723020e0434066859302ba05840d252f99b5635146d352ed81461c8c08381a3019a4bb2978d2f125ed2bd68ed81891ac2064c6b983c3015e0b1413f92d51ad6099c57a8b24a5ef476c97b922d1a294bde8ed92db23fa34fa978c193063e4b7a976c16102b94bae2958108a5d338b418f8d6ca5cf0abc97952e581a648f296cca11163d4b5e3908dcd1c1a01cc50152d3a5a6368a6a2c1db1a894b4e1bf8e26a59f121471952b7855637b2959c06f0e420a4413c529d85621a7a941c745129948f61bf814aa44f1c8c94e810700e203340ae52099c1a0dfc71651c180e62bf28c1c16102ca2c3c6954d458e4201cc147827a9a831d1465b4cbf960a0e846614baf8db21b443164ba3806200cc6a28d13161e352a5cec193055e0ed25afc7290e4a1c8415482a716af0aac13e4afd8e422bf23bcc7d50ef12c3e03780bb052e496a57ec1e1056609f257ad1db0e4202c40ca869f15b335fc3a08d869483049429b4a27887201823aec75d0f21279e1e983b093bb365c8ed8d728f17357c9578d3e8eef1f543c5431d85be0bf2172c2df0709056e39082e5070e0c744f389dd0eee38b45138db102b602bc0588a411c2609f40ed8dd523f60b1c90a8e4319f21a7c12a8e650d523982520c72115fa1a7c732415ba3b61ddc5138db11c5a279c39487270e46057c0ad802701ae061c5208e1315b22bd457e8e64961b121472d4afda3f60b1c72186a91cc208fc13681d31bed2bd66d88d730e4e1b4439086db2582130c2648e5d1cbe173c29b85bd0a56315a56cce130e4202cc56c82bb23ae37da56cce2d1cca0afc8fd82c714ef390c354823f1cc1290639092d504fa0a5415b8dd51cca47ec16392151c861aa467c82551cc1289e4f387770e4606240af815b02da035c0b08d2d1a9a27f601c807c937309f47094777a3b6279c39487230db21b4439287210eee26e44fe8a0507ba0f841ba818902be056c0b6802703860a94154827d0462092c10280b3056e18a42d992d7144e1c8c39083a115d62c3457a8afd16064a442ca863722b9289e391872123062d2c5b48b5716be2d842ca86371d1126e64f387290dba1b443928343067a088c8e0823106b60a844dc477793ce1ca436e86d10e4a0eec4dc8a1106860cf411191c10eed28461dd8721144d277618e87211b2e277450883bb144f290453b918294231ca41c3831d1b2e277496c8a058e4228124eec9dd070e364c18e8d9705ca1b7436883150446363419d835b144e0adc5088d8915170f0c1624a119b46364c3918721078a2ebc3a08d9f22fa489c6ce49c38d5e2d9a4dcc721137228441ce89c2944f47846c849dd863a0e1c1728a2713ba3632513cd9713ce1ca439091c1144e089c54589b914220e744e1835b07b92a2e6c98d970e521b2436887250e420a841188235040a36541ee871f1b420ef45ce92fb1745289e6c98d970e521c9439089fd054208c46ca83dd077a28165208b1e93fb1c8454589b893bb0e1c18e872904264b644ee49e78e521c94390807300de0a9440449dd870e364c18e8d970e4227748c18b1f073e0ef455083611b29277618e8d970dba1b4452089ab86c20cea4cec72123c208549278d90863b0e1c172831d23b2364a3bbc23105410c7696887290e4601c418e438785ca1b743688721070e4b443bb899d23b64bd40c98c65076a) (q (ReplayFast.packedGroup 6 0x491e36886db0316063c6b685371c72484e2958741168929de05880af0e421a7c53b51838876019253bca771ca60f6c8e087230e42242c8c193231b62365c7328e131cbe062c6b980d324b62e3a8c1d21307b647044858a771ca61ca4390928d230636246d583e106fe2c9458f865f248d460e0c7818b14ee0f6c48591c124264a3472993090e82460c70f8d7f06fe0e8c18c8e4f046248346f153099ca60f6c8e0818b24260e949848d6b06fe357a984c3db24260e9c1d283192612485498a530986fe056c13382c4a51b394c1ed91c11b86389c969818b1b0e0e8c906930ca427394c1ed8a7712160f1490952478162028c39187210e821a34923818f1b6e12141f383ef085210d46da52478162028c39187211cee12141f383ef248d484e8e087230e424c8c6d88d971cca384c72f818b1ae6034c5c7865f0ac2473e3a58c86971f484c18a921e961b0f6c8e08e130162028c3918721006a0744006826d07ce197c5864a7787b602c405787210d3e242c5c791cf07860f2453b8e64a39f0f6c0588721015e1a7c4858729033e0f845c782c501621c84057869f07b647048e78e651c261aa41408e61046a37528e7c2c301621c84057869f07b6470472991cf163e281496982272519473e161827f01621c84057869f07b64704729809d26122c943448da31c4e461c1408deb0462473c72b530981621c84057869f1ca60f6c8e092d304ce1aa4711823526212e3e394819f07b602c439080af0d3e242c1f091c11ca61c8c1639309171e2c845d582671b224d360a381a2a61347041e183c91c264c24721534b9cbe06646b95349a37e396a9a0c00300c54bfe1e1837f13654b5e16393191c260a046ea43db816202bc390869f07b548669268d9095330dfc5a343db87b6062c0cb8a99015e028c39092191c16370c7328e8b25ae389c13e81db242a37aa96bce531b4602c404e80a30e461c841bf81d304d609fc8c3814b029e002400085611cf61204242848707de49a47398d3d086a46fc8f58e84a4330f6c0cb8a991ca648647018e5f1b3e4d2470f837f2692387c0e980b101461c8c39082710cbe39dc24283e707de1874923d3071cd948661ed818b032e1ca4391934107c2491c90c92ff25ae36a46fb8dfd1bde1d049a552d7a4621ca40cb818b07c202bc05187230e4207340e789b904fa4b5c3a08dab1c324d2e1e185611725486639483db032e062c1f08e53015e028c3908d8d1b2e36246c98d91078609f40e69218a48f1ca41ed819703164d041f08e53248e36346cb8d891b26074c1e19218a683394c05880a30e461c849a0815b1b1a4d24962848525120f9c1f793071b314d2605780a30e424d1e13e81cd24614d061ed818b248e4d0490a92f8a683491c97f83db032e1b643688631268237dc6fe85bf8e8215842df859ca68302bc05187210c3a494499ec7231c2638643a0856119054bfe05880af01461c8c390848500560f9c1f7827d1c2e4cf46f6524787b6062c0cb80b101461c8c36c86d10e424bfc24084850c62121c1f3924707de46fc9a0923b268b37ec6909343806e49a29a0cda91b6a4cf630e9306a48f028c05887230e420f6c0cb818b25fe12141f3933d1b5236ec21c9246a67b2a641ed818b0e4e173c39080a30e4602c40cb92ff0902121c99e874106fe2d945ae85bd267f1874700533d9cba16f421c84d6a5ff1c8c39089e924fe496c72d527f8e820dfc1e383a493d31c8c3908db11b6e0dfc32f856116950f6e1ed89e8a4b7158432f927e95330f6c0cc89e99ad227a405880af0e42085c30786a30c3a361a4f4c0af01461c840e681d304fa35aa1edca9926420f6a3eac27f04f10f6e97f89e91b622a6408187d5267a0c6c72183db24b64cec7325339815e1a7a92dc31b1c8626e4081921925d2085c30982511cc1486616582170d0e183c94643db813a02bc0518721035e0f6c97482c504fe09e47099219050234b492d8dd4a5ff02bc08189e915320f5499c80b1015e1c8497d831b1b5e0f4c97f868502594c8e0c7819b1b611f564f4932307762a6499c8db1267a0c6c09d8e428f7f1f543df86c4a67b26e410a5339953227a408180af07aa0ec418a92faa6472a64990c31f25d9460e6cf818f1b112a664f481031ca602c405780a30e461b7436887210db636346d483d5031e0d0c6fb8e0323064bf42b08dfd090a14dc015852b04fa37b41bf8a99073e2d1297ec72325fa0e6c1cf8b50a30702bc058872123064ce2908c72315622e4c1d08b1aa30727a46d4818f1c0602bc08183d51bee394c6c68741230637b41bf81b31649460e4f48da9031e380c057810307aa37dc3a086dd0da20d0c7298d8d0162028c391872104fa09e4015827f090a37f42b08b9315de0c646f983db267d27a672993230336460c6c68e0324224c8418a83b105a627a40b0816302ca351c8e68d20a67702c405792c0a6434c8c8c19320a6731a7c7055211a64602c405787210d3e04b28c1d2ed062a0ec4394819f230648441f25183a5da0c6c18a819b13ce393c8c192151ba1460e7298d95230627a2991d32325da4c8c990ce5326414c961bf83a2a647067c7299323015e4c946c68df706324cec690933d02c2058c6a391cd26824ce47298d8d1bee37b41bf8df30e520f8459283790e8a2c8a9a0c27f25664cfe1628deea67b4c8c0d1533b9ca6) (ReplayFast.packedGroup 6 0x4d2c7098e65171e47e472d4b8f8b7e02c405187230e4229de24292f107de39620a1c5bf26760f6c8e087230da21c8436d8147028624d40cf818b031a063c9238d730a6e384c732852b189a197c5c74935926a066c49a819714ee05842df8b0d02ca34ac084852b1a722c3c98f4d2b9a2a2c3c90a8d64961b491c9758d60926b05842df933b14ee39946d8816302ca35346968b0f239a375413f8b0c8b7f4cec53b8e5307b647042df8d51126a062c0c78ad91a5637640a58de7000e0344069826b1a7e09fc117922b1aca0a1468a4dd9831e062c1ed91c11ca602c405187230e424b4c1bf93151c3a35ac70f8e19087214ac24283e7084d2b663918dd916a205440698ad89bb34b4c1bf8d6b1c3e1d0429585a09a5705841ed91c12676354449a818f031616fc53b81471bce4874956822f1a564b2c13f826b1bb207446b252cb8162027405187270e461c94390808f012a005c0278485096534ae36d86d10a6e34ac69e92131a294ab636d86d10a6e01dc0b38d2b1aba484c69f4dd984d609bc0e88deb1bc6197c6ec521d9aa204c449a4de78db61b4429b8e271ad6484c70f4d51a676394c05880a30e461c849ab84851a634bc41f78d98926b16fc1ed91c1267624d46a88e271c3a36ac69893431c3e1d042de859c9aa324d41ed8a7706fe052c003826b04fe4d62698c9350b7e0f6c8e080b101461c8c3908e1d1b5610e49a18e1f0ac216f470c84d713d3121c24049359ca60f6c8e0809d014605844f48935255a2d741bf92f102a2001c068826b1aa209fc027808e96bb36ac0b18d48926b27a40b085bf07b6470453b809d0146379c1bf893502a22d740038d3104d609fc047921d087234da6f3c1610b7e0f6c8e08a771c3a36ac21c81651a462c3c6e48d57806a01824f4c16107b6470453b82c1028e24d45ae89e9000600d45d18dc9266e347a4f4c5bf13d216e46ab8a271b7536d624384d69aaf0f1c0d449e987b647040a38a77126a2d740a281610e4627a40cc85ad0a46355c6da81091ac136d60b181091a7d355e1ed91c1021235ac68a8d65239a074499a4b5d82ca36ac6d381d1050a09aa4f4d33b1ca616fc0a38399033a27a40b1811f1aaa35746ab85bd0e822d72698c05300964bc469849e987b6470499d83990162028c39187211b8636ac6de92f113d236d41f78484926b08bc1ed45bf87b6470499d930d26ae24d47138e19262a36ac9a785bf14ee0f6c8e0816102c62c3c6a48dc9009600d496592df1c2d24d699d930d26ae0dfc6f3826b04fe24d26f3c3db14ee000c6f3843b00c524d649a933b261a4d5c1bf83db14ee4d6690e931d8876379e117823b242a379a90ec3db14ee02741178063000200c401a814b1b4e487468f4935a6764c349ab837f013a028c0c5818f126a4c747368d7f1d1639dc1f580d30cbe052c137846502c209fc243807b012a34e29a8c02f00c54c765a287411ce639ec6c3843507d614ac2134935831e062c99d930d26ae0dfc49a802f00a601540278d2b168a1d0473d8d871bd60fb406981d1001934ae6bf8d571a72034c0b3814a926b063c0c5933b261a4d5c1bf8e531a560734138931d06fe24d45a283ed26b134ae0c7818b26764c349ab837f1a5602a4051802d019a05449a88b450ac24d663a08e7aa6a34cec986935706fe02a469580a3005a03340a5816125964d6473b8d3907da4d6a695d33b261a4d5c72986d90e421b6c00b83e707f24d441bf893526b234ac0c7935c9a570dfc3908d2b03324d7692d8e769a570dfc3908d2b24b635e2695c37f01a6052c0b092cb1a56346c6db935b8cbe09bc03d84649a5729dc69583daa6b30dfc53b83db1d16063c0cc8dc31b0e34ac9998161259524d61bf87230da21b6c2c88935031614dc5a287411b0e39ec295856116792d1636d85910da214dc3918b51168a15842958d78a6af0f6c8e08e5326ab056c9628da2926b0e6404e80a3126a0584965935302ca27a46e153539a6634f42b093318cbe119a965c09d01464cc249ac37f0e521c9c0a7814b0ac2001c73d826b0e8209fc49a92cb03054d4636c930d0db60fe400b8e5307b6470499d809d0146389c6c88e19262a36ac9a784a9012205842dfd3430b7e387a9a1ce5307b647049a18d90a69f0f6c8e08dab1ca6364439487271a46060c0b2896b1c3e4d0e0cc8d6b23da4ccc1cd81a292d71c8c3a0856112d54c560c5818f1ad6387c29587410ac21682986c3db238202c405187230e42120424a91bf090e4c34989d2f11c2d4c3699d8e53261a4bc47398d991a621d041bf8031262649a40c58db4a627164436886db0a6e4c4c6bb530da61a063c988d2f11cd94c3698692f11b694c36729930d0332367c73693431a714c36729930d1aee34549a18d5ea61b394c1ed8a771a564c266cc92f1806e4b7e21a80609a570dfc8f693330632059411b8d2aa59f121470c5247a646397c0c68dbc94ef394c53b8d93248e38b40cb819b1ada38e4946c0d325d5496e32f873d16d511861bf8009001605442308270a48f29dc05880a30e461c849238e3d0876496c21483e707da4b3a92dc0b1015e1c84307861125bd491e7298a771b260f6c8e08e0d06fe1ca439292f11c82491c6d6925b1c7206646b680d3020e4ccc18c816102c605947158d4b1a4e08c415091cca4b74704706837f0e820e941df823f1c55))) (q (ReplayFast.packedGroup 6 0x349c30e93428f871c9c3928721097a02349b2872126b1186e9788e728c2f00649238e268abf2d1400c872323de47042af85b12625157e2af856106fb470470e8e270e820df49ad934f1c190df68e08e1d1c4e1d04390837d26ba185c30d86110d8a388c3e187bb0f6a08ec70686af0cce33229aec6ab0d2547be00c86d10e421c8c5a286d90c6201d48f78741248e09e413e802b090a120c25f935d26cb051c9b1cb6b16ca4d863438b6ea6bf00c4040535d890e09fc36886d90c621c840419349011a4d664c589870d0e26029a4cd371a4210e493fc61d00c9491e3a080190da21c843918b450db218c403a8ded0c3a2d9434981470d5638745a684bf248d47be03a81430e461c84713827904fa09fc01581db090637ac24391ef006a020469e4b458ac22d149ac8561269238645a280191cf60dfc3a0927f055a38cc1e283a4a4ff00642b08e7b269238642b08dfd0e820dfc93f83a8a69300645a28561055638cc0528afd1cf60ad472d874124fa4d0e3568692a59f08ec3134b45803215849a48e1902862d149a18e5a968b39ec1bf8741074a2d149ae8e3307860ef49678db6a6bb4d5c73d935b8e422dac36c86d116de08ec343862716c94d5e73d86d90da24d5a9a4c0190ac24d2473d5359a5a2396a9abc63124fa2d929a7c6af16dd1ee63dc83b8a6931c840398afd04fa37f40e6927d042d4d0e1dc831523c24cd46fe5311847639e293fd27f063e0c5c6db819d259f048c72440198e461c8400c92cf00ea131c24283ef26214b3e00c92cf26860aec15b8e031c3e485e0e984c3242d4d0e99492cf80321c8496780b305760adc70191d71c3d4d061f69337887210a2967c0191cfa10e400c8e7707da1c849675335866647b40ce52cfa57a10a28e6c72104fa076c6ab8de2803347342668019056e0aec05980a50ac21c8c39092cf0902125424283e725be1c8434c860f266710a421a924d1bf54b7e5a68e1700624b7a967c2b7057602cc9678e18a64718548c1531583a6485e3909216a39b006415d80b3014a15843918721239a4b3c2408485090e0f9c1f791c51ca639ac986c43500c94b3e39091d71bf9485e8e28216a3ff0f1416541498e4201cc13e801d0291006639092c7003134ce14192fe82931ca4392872100e609e413e80b503b64c3200cc019239a4c5439081490d3d0ca621c84dd0b2610aa0a4c5611cea029c0508439268209ac0a4814b00030004030414982c21c9c392827f0292023c04a804f0965052673a87270e4a12e4699807b166e165426b401982920ca400c91ff057a485c72f51ff9afe050c90b91ff1cbd00660a38019259e133499182b1057a0adc5c78e131c5a00c4141807ca653130c960531f803e02d2967c0190e4e1c8c3928721259e01d42638481090a121c1f383ef097a01dc98f9323a59e4c5626392c0a59f00642b083290286067472d82bd23ff0ee418a923880331584391872106fe47fc00e8019003e02ac056827d259d0ca60a481430652485c72f82bd07720ccc7018143057a0ee418a83b524b7496c8f08e1ea4b71c840398279252e0b4c71c52178e420dfc70f8073056e4b2c13e8e77039a076c6f1803525690ca602c91ff0ac2051c39187210652133426192c9171e496c72d43298ac201648ff83290e4e1c8c3928721242e01d42638481090a121c1f383ef097a01dc98a931f857a394c5c753158e42158490b84c70d3d485e0a18e5b057a0ee418a833323c237f2194c7210652130c8fc8e13240f0af434f432980b2050c39387230e4a1c849038075098e120496584851c260fbc15e8329097a02d405d9216a40f050c3908e191cb601cc15a8afd04f20ed413e8dfd04fe073490382d31c654c3605e82a8a59701cc39082b704fa00ac39184c709094ab6351921d8c1e085a8ffc37f0ac2051c391872123fe487426684c323f238645a6925b80ea491e2408031090e01fa90ec56102861c9c39187250e42379c03a84c70902121424383e707de12f405c8e53016a0adc70e51ff8ac21c8c39091cd099a130c8fc8e191b562d3403a84810062121c93451f989861c848f5c2b70d3d47362b087270e461c943908de700ea131c2408485090e00ac1f383ef097a01dc7298b4d056e09f2729c43923d5379e3908e191cea01cc15b827d0872076c6ab8dda9bb317342794d779d1614ac6c34d518db61b4429b87231c2635ac70f8e270a561d046284d2b9a7a46fc7424b459cf639dc3a08b44971f397c72e8d2d0ac24d225a6ce1f1a4638742b091bf1c3124d61bf81508b7f001403043db86fe1c8492d419d9afe15846bc41439aa216fc99d83db23821c8c3908dd9028624d45a5819d0336384c7328b8f0cbe396a0cec7231bb2050c390893516962d44695933b1ca606741348b0d8d122d3249acdd9028634ac2df8935161a066c9998d72961b24d46ec8b0d01a635da49acdd9028a24d26eccd2b0b7e4cec1ed91c10e461b4439086db033e06340c792471c2639945c78d730a6e14ac72d865f0ac231320a1c1431bb234ac2df80b1013a053400080d31ae635840cd8d7f034a01842dc85bd085e13cc6be4dd982860524586c5bf0e462c342c8819b26464ca49a54b0d9a5616fc729819d161a35dc0d191ff23d935de69580b101461c8c3908d7f0ac235e424292f107de35da695c5bf26760f6c8e08103032e) (q (ReplayFast.packedGroup 6 0x1c8c21c8427264e135a57ec01915fa497a49bc3c3126d2bf63918143098a16dc29180750e4212141f783e726262bf4965861b084e10b421a861d1bf54c4e39184c500ea1c8424283e72625497e92f801926b647049b1ce1923821c8c1f6931309824d8c70e8e0d0d5e10e426e9327084d4c4e0a187230b6e16cc291842708724c4a9b1d1c1098238749a086110476388a9add25f00324d6c9288dfd24fa4d8610b935f8006017a928c1430e460fb49289287016616dc2d98523084e10e49aec5c51c014a1e039872104fa076c943525187da01cc0a187230e42187421685230b6e347e0599250874b073410b414580e61c841558d450ee609e413e827f039a0e9401a92311bfa34841f68144874b376c1d28d1e828b051403e535b9c324d666f681430e460fb430e842d2682148c70e931f898216da92fc019263e39ec92f8e26a69f148c087525f82861c8c1f6925f08723a149a2c4c1268717142d9525f80e6050c3918721084e018c2918031006a16dc69e8deb0166497a99ad21525ed4cce15d869ea63f1c8c0a184c90b6e148c2d987211bce0fb421684270c1e10e435182b72627171470e4de79c3247e46f3524789921176390929c86530c7c087401980320ca422e92471cda397c96fce8b028648ec70182b907720c541999255a3da35fa736c37f1d1639b4390872300ea495471c806525be39f48df84bf0f8634e296fc7210d5e2dbc959c68d16cd49567368e8b24aa050c1568e591cfa4acc99b861104763a22959c0750e461c841f3800b090609c4243935b0d12136292ace8b24fe380a923c01906523a2c22e80751c3e2bf4701861d00ca39b63918435087239b42d88e7ca3ff18445b04e318d162d9a5c7ce031d162d9636c86d10e422d1631889e98c3a2d823b9c2ab256511761948e770286117472f87731c060ae41dc831526691dce00c83290abe387c096873982860abc3dc455f82861c840398afd056a380c13e83b9039a1ce222ec01906523a2c22e91c107b6387a22ec01906523a2c701845d1c3e197c1bf877288bb0ca400c8e8b08ba38e435691fe89cb0e84345821888bb01cc194872105564acc13c827d1a7209fc0e683a580624d7c03e845d028b051400643298abe00645a28329074a399403a87230e4213944858e2d0d2239749238b8e8f870a0c4f446918f861abc1d4869089cb00642af8b4506520e947328143055a39642728b651cba0ee418a8d2b866647b46be4b658e421f0c98943a980ea1c8c39084390d261a1c1d44693887201d4391872124a913960a182ad1cb2051c2728e5d076a27645b244e580ea1c8c39084390d560ea626e84d90b26121c21383e709050e961bf80750e461c841d480b3090a0fbc1f382ad04c61ca43928d2b0e824c7c1d29333237e0a944df84e50e424b7a272c69308520b0c21a8e308753016c13187210e4601d40a187290e4a0ea46958741074a4c7c99991bf0b6212fc1528481016a2dbc4df84e5058638c421a8b2ca66738dc5b783bd238608fc726531f8e424c4e5b5872300ea2dbc343843924ab4cdc21583e70b2636d42414d2b9c8234ac3e183a516de0ef43598e57047e3a3a695c0750e461c846958e85248f0a0c25f89e993d24d7a1d4c3a90e824d6a1d4c1431cb2016c74287c308720ea418a8e530c1e08b40ec8d571bd5394e21c8064865300645a2855f0652394c73280750e461c84059848507de0f9c999861d25e237ea729c0750e461c84059848507de0f9c131839906fe0afc36886d90c621c8498986d10db218c47058e731ca610d42cc842696cb39648ef8dba8653157c00c92471cca1c843918b4500ea050c5b2934306524c7c8df85b1097e12042428487003e0f9c05a9333018e18749a28da88653399492a861d0d560ca292ace650e4237bc357925519914d0e03a81430e461c842ca87c3263e16c425f8481090a007c1f380b52666139c346868b19352d9600c855f248e39943688721168a1b6431881431cb24c7c3e1934316ca2dac34384390c3a4c146fb91df1b514d0e0a393432693050c6fb83b523be0eec0d18da8a68718749ae533f862a0ee272cc0750e461c8472c531f8286380472e81d30c3a0ee418a821aa48f00643688721168a1b64318855f06fe491c989c74126c54b7e9b08b6aa4e30fbc05d84bca48f382c0e986d10e421c8c36c863100ea09ac9238e410c360a0c1f78d3d093e120a923c7210e4601d40a18e530f863a1472cc4bf01924c7c24247c388721f0a729cb650752185418b8e8f04a2395a3e1c0750e461c842cc8595084e135c1f384870905157e0a1855f0f86470470982b907720c5419992211ad51f0e00c855f1cca2d1403a87230e42394c3e180b3056a12146fb83ef0c3a4c3472c47c39ca600642af8e65168a1c8c390807504fa00ac2418487090a12fc13c827f0da21b64318935f2692127c04687c30b2a47bc93884db267d47be39086890d1649d40a3897a9ccb09a47324e538abe00647138ded1c2647bc5a280750e461c840598481090a121c1f383ef1ca64b7a8f7c1430c2f0ee418a92928abf2d1403a87230e42157c059848507de185c8e093128c2f2d1403a87230e42157c05984850056185c155827b04fe006436887210e462d1436c863100ea12141f784810c361d043e191bf26c61c8403a87230902121c0a380831a42) (ReplayFast.packedGroup 6 0x18746418c7f0d1213742cb8d2a884b047422e8439003205040a187230dba1b443908d2b0a4616fc062842500ea121400f8029016a0aac56c811702460cea212c6d10db218c400c8425266e2c9c93e861d08c64736998848b1ce737b43b98d20964f006436886d90c62109499b84390e4639ec705933508c618541bf84891d1e2c9c2268e72884b1c8c1f684251cee39ec6a3c741190516fe21c845d00321c8c3908a990b7e01d42408485090e0f9c26c9263266d16fe21c80190b7e4cdc93e861d08ce380c6d4868726092a6626687270b9e00643918e8b1b864cd42de8a989a57109c21583e707da4c9c93e8e7a823b10e400c87230db21b44390811d1cbe37dc6958e650c6218746418c7f0d1213742cb842a9a5702cc39084c71cb62e8e95e9340829b34b43b98e12823b10e41608d2b24a2148c8e6811d023201840028033266e357430e8d46823b02b400c814102861ca439386dd0da2053408b833b023a01840c080351745473605980a7003205043908ad91aee473413e852b039a48c46b4525188722caa695c4c701661c8423d92bd266d2d7605686dd0da2053408b812b0675053605980a70e42009c06680d504fa05440a6837f16b911ee00c800907da05441bf8de684df034c08441458e4616dc36e86d1055e0ed41dc83d30a660cfa00cc0190e46050c0a285b304de34ac23d92511cce242c996525188f60514137801924a2495c732525188f600643918143028a16cc1378721240e4cb2595c5bf084d11ee69587230032050c0a285b30b7209bc21c847b1cce39944858e2d0d5e137223dc4391a561c8c00c8143028a16cc2dc85b70a4609bc9288e65165611ea928c43925820af421383e707da4c9c72d4d2b8e4600640a181450b6616dc92893331a564aa4988531d86660ee2954c3ed0a464c742134d2ba4a20ab40a18723003205142d993330b6e148c1378d2b1cb60ee418a8333255235e2928c14504de006422e8e6524a2495e39181430b6e148c2d9925707ce0fb4993927d26a210aa993c7230e4249be03a8484a4af1c8c0a185b70a4616cc216861d26b949460a280190e46050c2db85230b6616e4137845d1cca10e4695847b8e461c8426b84270856121c1f3847b24f934ae21c81450e4600640a185b716c7148c59bc3ed084d1aae3908b6b0d162cd20a2c26f0032132426086ab1cba04b40a180b304de006426086ab1cba0ee418a8d2b0d560064260826f099239942628e010c3a051410b81d31c391aae137801909923994262872108722cdc3558b631216396c716865f0d5e33243a484dc96c7006426484c10d5609bc7328b37098a1b64368863116562d8a718cb351c622daa5b1ce3324fa495a595c4390e460fb49a084270c3a148c6f785ad0d5e4c9a355c26f00321314059814316c61aac72d83b906660c548f68d788d571aac13780190992399459b87210cbe2dac928872108722cac36c86d10ca2189a355c019098a02cc1378143028e1aac72d83b523be0eec0d18db68d5709bc00c84c91cca10e439183ed084e148c2d685b90d5613725b1c26f003213247328b37087213145b1934924fa49ba9a4c01909921b4436c863104de3994390865f16d649467188b6096c709bc00c84c91cca2cdc26280b30286051c9a481d30c3a4d0410d933f1cb52cde00c84c904de2cdc5b191c11216384a5b1c01909922cdc21c826f1cca131405980a70e422d8c13c827f24a238cc92ec6af058d2d8e02e8ded0c3a497259bc0b304de050c59b91c11c260ee418a833324492cde13780190992399426284c10db21b443189371166e2ccc9b9877326b12cce393872500ee122c25c8b32966f49f459ad27516c52cce3908b35166e1a34599537184de02cc0a1814726e24dbc9b987731c26477c4f28daaa6e709bc00c84c91cca13140a28d22a6e309bc00c84c91cca13140a28e18a6df00c49b6c48b00fd4dae18f93698cbe2a829b3c05b055a02d2735ce751d0a197c73553658e4636b48be8e36a6b7389c3b98d3c9cd71b643688721168a3802137c7230032050c13784c50b6616dc29180750e4212141f783e70902121c735533380ea1c8c390848507de007c2408725055a396405a80bb231139ae6fd8427086a171473551d787862c7a733c72126652bf615692c084df2bf41bf801902861c8c13783db23ae16dc2d985230b724d44213842b00160fa430882711cce1cf473c8687165a13742248e74a6a310e4988c5c51ce9475e57e826f07b6475c1bf8019098239d49888e330d5e1cf45b75311887216fc99b861126214c9e2dc84dca3af09bc57e83db1bfa211693e924c84df0064390884504de39ec230c4c9266509be57e801902861c8c230826f01660aec2db85b30a46109c21c92ca908b211457e80190e424c9c73d8dfd0992475a993cafd06fe098c1cc801902861c8c3908461264e497c98985b7057e148c8e2842c908b0064390935b055a09bc95c8e7a84df2bf41bf801902861c8c3908461262610e46fd8427090e117c245852326a2211413785b704fe028426480931a794d6e00c872126b639ec264929ca6b72bf41bf801902861c8c230932724be4c4c2d982b125954c9e0a18723087237ec213845f0a4609c42db81d30992382a989c1430e461c8492f85b70b66148c216860f0d464b2e2e28e84a4bf13042648e849bf7))))) (q (q (q (ReplayFast.packedGroup 6 0x387472e8073056e157e13e8279039a09fc5e7437d80020df4096837d251e00049648e3686fb0004716837d251e38dc00c81430e462cf48e08e0d0abe4d1454c4b3d9c8238dc59e84c124ad0df6000928f1c6e00648fc920902a20344069837c98a30dfc18f8a9a989b09fc9424bcf80320b1410a831525f91efe39186af0e82322a3d5c7bf0f552e8e9408c7e967b1b4436c86310e4638b46f78e411c722bf63a0861d190529de3908ded238a018a49ace390a5635b22dfc7230e42322c642868d1901157e716811d1c810df66b6811f1a950476391837f0e822d42000c11d055a47040a1872306fa0ee418a8001258209a42df80d324422e8c9a785b680030df408e8143055a0ee419983150002470400c855f04d216fc9108ba30982131457e8e1c8b7f0df408e8143055a0ee41998001238200646be8d6b1cb231d46bc455f8986137629f92211af90df6000811d055a470400c81430e460df49608a7709ba24d454c85b32666157c9a883ed18ea4c4a26ec11d055a00041be92c100b600640a1872309ba0dfc5a8883d0e8202d40648e8486fb00041be85bf1cba130472f45bf800214fc08e91c1003216fc54c84c1098a497c57ecc751ce914fe26484c31cf90df6000811d055a470400c814306fa14fc53bce131cba399472c8c751cb514fe00c872324c6137600c8723266a1d042ce84258ea6322a1bec723098639749318e1c8003109408e8143000200643918721087231341be8afd04d24b7c2db85b30b7214fc5e784dd17a10df6212811d02860ab41dc8333062a0ed41dd91df06f91096000811d238200640a18723087229dc21289351c26399472f8c750b664ccc72d4935823a470400c81430e462a642db85b30a464ccc213855f001224d254cc0191d16387c7368c751ced29de000811d238200643918721167a2a647098e6518ea396c03a8a769533000408e82ad2382016c00c814102861c8c54c80c5016a20f4465874125a52a662c8811d238200643918a990e822d442ce837f0b7a36aa59ec001084b2bf408e437da3da2cf2000c001023a050c15683b906660c541da83bb23be470400c872308720df41348425174613146268c510a4616b42dc8c75035236da63ac3ed26613146213800907da043c6bc4c4d823a050c15683b906660c548e0922497474b7c70f44258872006436886db0b2214dc212852b167b4adc6b044258e461c84212437d800204740a182ad07720ccc18a84c906fa4952593c72316a22d1c2cb8b3c86fb131c000811d02860ab41dc833306fa4a346bc437d823a0ab40a2c721174500060a2801906fa000472f8e65098a396c1f68b26800304740a2837d0872006400085bfa382387c262855fa3824d8c99a437d828a04741be8e651ca6184411d8e60884b3134215868d18a10df62668591099610e400c800108b6133408e8019266a1094292837c828b131c08e82ad0e424af49a0933708f6396a08ec11d055e050c1da83d313da006439187210b7e05142af8e010192396422e80b51bfa09a403988c30cbe37b22afd35d023905162df811d055e050c8ef80190e4e1c8c39084cd028a173c2af8da91c0616f463d8c770d3e31e434482688abf0abc1cc87210abe1a7c73245bf98ea047415781430b7e380472c93488b7f16fc08e92cb04d14d76157814307720c5497cc05f0e73000c10a455fa5f213340a182af07720c548ef87270b9e4d7439c855f1c3d4be60a182af07720c548ef821523c2073c97c535d80321c8c39085bd18f631dc346821898eb1b442df86d90c62047413491df00324b2c63a84c5269337f41f6811d23be36a415781430b7e09a400c89e502ca34843b993311bd931d66d484cd0e4e1c8c39085cf1c0616f463d8c770d1a31d2965c143023a0abc30b45bf8286047415783b9062a130c2df8e011bf608622dfc11d23be13241578143076a0eec2df8e03256e36a22dfc5bf02394ade2de81a88b7f050c15783b9062a16fc99b800b043516fe1578dfa823b16fc00c811d08ba23267328df70e461b6436887211191047608e85bf1cba37dc00c87230db21b4439084c30c62493c73245bf8b7e047495b845d24ae1c8c0a192cb0b654ade00c87230db21b4439084c10992497c70088c98c62493a2dfc11d0032050c39185bf08ba4d247018e011c161d040648b511192232c05a837f256d4d262df845d26914c4673e8e1f01924c424b5c16512d54d2600c87230db21b4439086312692493e30e8c7f19061a2464045bf823a16fc00c87230db21b44318924f1c06380470593598e82109464184230c222f442288e06a49f02cc05380190e461c849a4861d1692320c1bf83a10e82387c927821aa69300643918e8b266a498e1bf873f16a116fe059811d0032050c26384c31cea39f41f68dfb247e10b46be85230b7d37ee39092bc823b37ec6fb811d02861c8c9a4926289bb1a2426e5349899213147328e5b255318749a04dfb823a37ec954531180e60aac05a52a98e46050c931c5b70a46117469551cd80ea1202695c4391a5537ee08e8019099213149318dfd1c160fb48e68dfaa4c710e42648019000249fc99a400186fe00040a8406380c6000c10b4b27a662118c709848b0ee634b22dfc12516b916ee2dd859c884b1d042d0411d80321c8c36c86d10e4210e408e845d0c62109472f8df71cca) (ReplayFast.packedGroup 6 0x1c40af92dd0052132c32f8e5b090a12fc5138e5c899712043e182ab1c25120629f81430e4e1c8c3928721099631dc8e082ad14ee377c62584cd00ea1204242927126cd34de39180710286057c06691db1a6d31de2658723028631dc695c5b70a8616ca63bc53f099600040a187230e4231dc03a848500520f9c1f791bb1b32368c944930698ef1b4429f86d90c62132c000815b02861b7436d8c771a56476c53b83430a6e0aac5a883290cbe49f473b8d790e82351a194c72300e2050c0af80cd23b6361c6bb83289a571b4436c86310002050c6ce8da31b1a367c62580c90e82187403982ab11ea02d263bc53f0002132c0ad81430e461b743688de700e2476c0af8a77068603341558b5118ee34ac69b852b23ed379e0008da31b1a4aa46cd4a778e521c9c3918a76989700049aa44cb8996312c05980ad0a7e47046ef91db0e46029c0a1815f004e2d2c36c86d1259d377e000815b028636746d18e592589312e2658c4b1aa302cc053800102b6050c39187210982497c2628d9d1cea057c32f802704fa3872625c6d10a7e1b6431884cb016600040a186db189639647428d9d1c0239f430e91db0e8235f429b8d478a5631a2625c53f0166029c0a187230e42312c8ed815f004e03341d4c27d07512d4636886d90c62387c5d18b50989702cc053800102b61c846d18d8d268e4b121d4c00102b6312c69b865f075134de6c38bcf1c15312e6f68d6b063e48122ddc03300c1132e368853f0b76476c04180ad0e46029c0a1815f004e1b6405992cf1695020e0598721014e1c8c0a1815f004e09f406691db0106131426545b18cbe35aa265c00102b6132c5d185b10c3a2f3c6c344cba6820ea66fe8bcf1af1020e8ed86d10db218c40598721014e1c8c0a1815f004e09f406680292396058421c84cd0002056c36d84cb0a6e120c2438c770752354426c84d70b7216f459382670106312c3438c819b8605b469e4c4b8e46320c2cb8c4a98ef380c6bf8bcf863e041a1d4c4390002056c26b83a90b26361c194c3291c152e8e9358e2696a3389c6f68d6b0d271d0418f8b088b7700040ad8da30d26470496284c51b3e1d041d485ba8d2700046d1843902b61c8c36c86d10c62363430e8b51258a13146cf86931a8d2d46000877324e6345a349c0011b46363430e84cd09961a4c6cf4b4b8dba1b441168237067929de03891cb02be006c06b8a77016914fe39082b10d3e000426484c7014e265c15881430e462d2c6ce853f23b6057c5868d7c969700040a18723028a366c73b91db02be35e4586c0cd25d52a6618f921e94ef02ec0628186932f130c22e47c38002050c39187211b2e384c038924502bd186e6fb8e650e461b6436887210c62187463f455f8e461b64368861d0c6223046418741262113761e18b1a82934bf4908401987864842000c001003204b43908019057a4a3c0a183b902924b1c18a8e010666137473341498292050c00c837d857a1ee20a4c37d251e006415e92c902860ed41dd8e1d136a479200cc9970c364a3c1be80190e461c840a48e5d1cca31d472d8075237e12fc3e18d2c8293265c30d928f06fa05248e0801902861c8c390837f16962d4441e8151029e002400380d102c209ac13f8283050229dc586855f023a1a3454c842d167b148c2db455f9aba34f46f580510abd2c36391801906fe20f45a880a1098212fc54c93530e82023c6ae80511bd529de3918b510e422d2c5868e84932f186c1be80010292470400c8e27132e29da56cc6a9191529de70987290e461c841ee8e11077a2e345c986890595265e4cb814923824a3c70e8e130c36000400c814102861ca43918a7725fa48441f0917d02462b6253bd1c10e460c541958d511ad616dc069934e932f05248e0928f1c3a384c30d8e2706fa00642608a990e8216743ab87530595186e947837d02921c8415d861b132e397426186a30c1e18848c18e60932f0aec94780190e460dfc41e8151029e001c068816104d609fc14182812652355469b8ddf1cce0144050808e8c370aec8e087211c3a130c351860f0c42460c71145b1932e382a23dc0730e42086410b8315039a4bf44da827a82934a3c23d837d003229dc0a485b106fe37dc91d8e648b631b4436c863100321c8c3908b4b16a220f40a8814f1692001c06881610d1a09ac6ae861b04fe0a0c0298d3d0abf02f404741498da211ec36c863106fa00643918721029237dc7098e6500e6187463f821719060734344827b04fe0b1a0a4c019251e11ec53b86d10db218c439181491c1637b42af925726b2380a2afc0b3250d052600c8001251e11ec53b86d10db218c40a1855f167a052404f86d10db218c400c87230e4216c430e8ba30b7d16c600c928f14ee1c8c30d85b1264639ec74783ed089231da59ec7231c4e4a4c30e8b490742320a2afc019251e11ec53b86d10db218c41be8721014e02cc26084bf0abe389c54c861d267929de36886d90c621c8c3908e01249e3a1223dc47b14ee0df400c8723242e37dc1bf883d02a2053c003816104d609fc14182811a4249846e34a7780020df494780190e521c8c36e86d11c0239740e9837f179e085c14086151bbe3a04125833b07ba4bf458d447b80321c8c3908b3d098647e47098a77085e10d470b85b108f61a7c6f3809f18ef118c24384ee967b0df494787211c02)) (q (ReplayFast.packedGroup 6 0x2e8c2d0c73d1611050e36e86d101060d0c0a18d971b1a357c18f86d10db6491c29b8d9f0a561cfc57341438106050c36e86d106861c8c36d92470a6e0df42d08e5b1bee397c6b9852b0ac22b7c422c31b049e390a2d0d247132e0dfc09c85a08f7f35a418b8d6e8b431b6c36885370e4e173c3df819d0b42034c6fe8a991ced1efe3918a9b164e380c18f8d7e8b4315840ce8e0301a62f3a1bec6dd0da20d0c000872319d2336467c917b18a1050e36e86d10686384c70c8ded1ad60c7c6b587230da21b6c92385371c3e14ac2b08ade8107020c0a193550b420df22cece8b0e4e16723c5c2d101690df61be87230f16396c464856123a6397a3c5c6d10db218c41bf878b1bfa39ec30e8b348f171c8c8e9859b86fe1c842cd865f16d61d045c7459b8da21b643188e8b0ac2094c2cd459d8b9e167474245a18286020c1be81210b411a4670583171cad168604181430b42396c73d837f0e7a4d5a2d0c6d102861b64041837d0c621c842d08df71cca187432f861b16c2051c8ee897a8b430dfc1ed80a11c16370c0e9826b04fe461c0a580d1023635722cec72306fe04745a385bd1b85166e391837f023a2d2470586151d1d0df600086d90da21c846748cf919fe343c1bf865f1689050e22e82b100021b64368872102860df466e41438992050c000859d0b360484683459d800249222cdc143010604e429fc56100021c8c9318cf88287050c22e40838a7e020a2afce270db21b443188ba3267914fe00092588107386429f8d9101061c8c2af85b70a460fb45d1842c8abf36ac7138ded1c26387c3a085610b3a16f42af40839c32389c0008ced0106387c26083ed17463874214843704a6388a041ce130e82158404185a08a7f0ac40008ced09971b64368872106fb094c194c62d0d35050e26489970002050c1be83290996365c66e8d8d062e093c6ca44cb899200042658cf91bee094c92686151cc1132e18a8001029245ec12784850ac2380c18b8e4e890b37f418b8e488653029c1588329133a3632194c4c90dba1b44194833b23c237dc6fe8e030ac20522240c48104d50ca6264800106520dfc240824f042a33a2240c00703a605446fe85611c050df639483df05621c841288baf0d350ca6000824f19f1050e7098e191b22387470f8dab0ac216f42cd80838a462d72000c08306fa0ca4000853f12150006194848502860df40418329057239641dc8333062a00046af8d9d087248dc030432986fa1204041832902591206041800102861b7436882af076a0ee472c83d3067e476c9478d9c86fb0df40a18723090201c40af80cd0106050c15c83b9062a041c041814305720ee4199800123fa1e2a242c1432396058404192af0572477c4f291fd1a851206041837d02860ae41dc8333062a000491c8d5e87ab2e7497383d3067d0df6041837d25a21c8c038814302be03348e5816123b6020c1da83b907aa0eec18a81a3020e35821bec4810002364c6c680010106050c94b8c4b06fa3642240c0830002050c36e86d1055e0ed41dc83d3062a0cfc8ed92f91b1905162648e668107020c00092e0810712040a28083238214fc390872300ea050c36886db0f7e1a448e5815f0052033406b8485090612fc26284870a6e21142658a271afa4bac73e4a27887224d635784d8899735742658e84908b0584000815b1c7235b449a8d4b1c1a39043a092130066099c03e89e3011a349a348c00102861c8c6af8691264e0f9c1f78d99086a109c291852b0b6e367a3dfc00123b61a4469893268d2300046d18d93097e13146ce8d9f0d221efa29fc4c71ccd020e0a283290e421c8c03a81430dba1b4436d853f23b6057c1a18029090a020c25f84c51afa38047428e7d0a6e0c7c3a087c38a562b9a29fc3290002368c6c69289243214fc99383ef1b3210d4031453f8002368c94487c31b190ca60008143098e4c9c01483ef23764c220a2c145090200040ad832923820ea4625872300e2050c0af80d7108a14fc6a9803300c210e49a88d510b6514fe39180710286057c06691db0002056c2d8853f265616da29fc00102b61c8c038814302be035c8e581610982354429f936f0cbe32044cac3c303452116625872300e2050c0af80cd23b600040ad88450b62265432f8d77021126569758e1e8b6316c46c348459af24bac73b43a99c66383432f8e408653051453b872300e2050c0af80cd004e476c1d48d2b028a29dc03891db0e46050c0af8027019a0ea44ca8145090229dc8ed872300e2050c0af80cd0dba1b441a18845144e4b5413f86d10db218c419482c5058e187493a839b0431289e9748d6d126a043a422ca7700e2476c391814302be009c06683a9144e2d444228d3687531c8405983a894ef00046d18d8d0c3a000410b82192306073c18b8da11b16092c6ca47c380e61c8468f4145828a399c0a287c323b64b0415b8a271bfa4c846bc4a2787da1c8c038814302be03348ed8a2714ee26566b48995021129de39180710286057c06b80cd23b6074c00680331a7e0c7c8f04a278e4601c40a1815f01ae47f46a447c3828a399c0008d8d25820adc98a8d908a7f352470e84cb8066289a0a2c0a70e46050c265815f01ae130c29f814523fa354a29fd1fd1aa9051605981448997000426180b31b3605146ce44818002056c0a187230e4214fc2408d971cca) (q (ReplayFast.packedGroup 6 0x1c8c1f08da907862c6c2b0861b1c0506860418143027206820a5c0d1029526e670f896b8ac204dc497c7290dba1b4419d83dd0291068604181430e521c8c1f081a1029e186e2648d2a829f02dc22e837f03a609ac13f927b0b3605840a7814b01a606722cdc0b724a5117639385cf0e4638346d58e1f1c3a112e1e185610b7a2e2a0d0c72901060f8439387230dba1b4439284b90306068426485b70a660d0c2cd41a18e521c9415287270e46173c225837f0c3615844988b2f168e2c6c4db807b0342346a225c7270b9e38346918dab1c3e387424583c30b7a2de20a1c00119d233b4678837f03a609ac13f828305023344672806f009a050c91580b919aa023c06881610295050e1bf80010e4633842af83c3099216dc992831f0a663362041c7210106028c057809d0162050c6cd845d26aa35143b982791b16345c13f803b0102000466e8487091a122c6cc8d9d089613ba22ec0b108b924a63448aa2924b3a1469e8e8f0916302a464c65f25b12116000872319d23364687917b1a0e0c7c4f2469380021ca43938d0f22f6341c670811d19da1dcc0c1896b19a116762b0811d0b39166e39487270e4a12e40c1869306fe0534422831f1c0236a42cd8d20908b35846be859b1a291a4e70e8dab1bda348c6b5848b02ca0c7c492461b9a7236f473e859b82ca122c497455f8e4e173c000872322f6341c6818ce106fb16f45a3414d8e461c845508a9b08be2a5a0a1c083016211740a18e5b1bee39944dc83ed06fa35cc069855f0cbe384c0a68d450b3637522afc37d1ae61b7436883431bee02c422e8e650c3a000467c86d90c621c84422437d9bee02c422e8e650c3a1b4436c86310e521c9c391810303164d2c6d885610c36197c709814d0ee605940c1896682871b4404180b108ba1b6431886dd0e42050c6fe8e7b24fa27a4058845d1cf649f436886d90c621ca439387230316066473b874126ae320c1bf81471c3226043b981828287020c058845d0da202bc05186dd0e4229dc1a18143031e0df42af82631a8a09f40e692311ad239cc6e383ed01a6166e01d800c8abf1b4436c86310e42166c3498253119237b4703837f0cbe47fa1bec6d10db218c400087290e4e1c8c6878e0b1b0e094c18f8e8f0c2a2a7c57492d3028e1dcc0c1892882871b743688a770686020c058845d015e028c390837d15fa157c129814304f129de36880830162117436c86310e521b740c5819915fa093c19d83df029215847018e4f062e2c9a4f4c3431af20c7c9528b0291930c7c4f4837f1ad51a4e39088c90b430dfc9b4459b800233b41bf859a8abf157c70f4083810601cc39082ab04fa007400085a119ba030405a8acb1b4636346cd8d970ee61c9c36e86d90da21c94318861d0d260d0c6af831f159a2c2425c87410982367a349c6d115961b6431885a11b4636340008cdd1b36365c041872100e60aac13e801d0ee61c9c36e87251692093c5ae833b1b2a12e418b8ace8b43020c13185a1029a35146ea803b1cb61c8403982ab04fa07341f686931ae62486069800c8d2700040948cf88b432b2c041872100e60aac13e801d0dba1b64368863112420d0c3498b5d14ee37f46bc8e7b24fa0c7c2d04a778e4a1c9c3b984b900e63514155872104f209fc13e801d15321b4436c863104c629dc5678adf1ad20c641278df295bf1c9439384b9063e35f468a848b166618741d08c14959f098c3908acd0c3a39cc5678e00959b1c8c3908acd15d12b3e2458acf0d1a2b52566cb0308be2b3253bce8526b629dc97b46938dba1b44490834315961b643188adf1bfa35e473d927d0d2639da56fc0830e4201cc155827d003a35143b9827904fe2b2c54c86d104a6248436e834302872b7c0a18b5096c31d346454adf8da21b64318872315be382c7018e070ac218445744adf8db61b4429b8723164e2ba456f861d1aed2c9e2b08e8b0c3a168254cc00119fe2a645ae8afc9243020c3908073055609f400e827904fe1dcc6a28b4916ba04a4593491f925a247c1ce892096bb032426080b496932b2c0948afd8da21b6431880010e4633a4687917b15fa341a565c0830ee6000439386dd0da21c9436d899709722d742648b491b3e365c6cd8cdd1b1a367468b812909160d0c6af8537063e14ac5654b4981062d7426487250e4e1dcc4cb84b904c6000439186d10db62d2467c8e5b1cba053472f8129091615846b985370a562ff25aec72105561a7a5a4c9970e42020c03982ab04f209fc3b98d45248e2c9c0948b491bfa35e473b831f24412d2692386d10dba0d0c3b989970e4201cc155827904fe35145a4856116a30b4c0a44b499cfa378c53b8d38964f000467f8a998002340c6728cd114ef00ec2458080828715840ce831f1c05020e53b81430dba1b44041834300021b643908631153233e472d8df71cca35cc30e865f108b21145814a998da2050c36c863114ee4d5436e808306860dfc54c8dfd1af239ec93e831f153d2a6653b814326aa1b74368808306862a624f4c721063e361c2d889e895330dfc2cd8a99164e2d161ed8e0a964f0c7c6c385b116c92a6636886d90c621c845508a9f0cbe382c30a82531d1d166e000872119d233649b58d0e86fb166c1be4a7782861b7436880830686384c6f68d6b063e2322513c1cf042927963a08aee9193389c36c86d10c62) (ReplayFast.packedGroup 6 0x18a48e18ba487830afc36e86d11bde1f5419d8e2b062e0f04498414d829a0e7456a46918e420dfc464414b8e423904705814b00e6247c3488e57077a0b1462682148297000468780bf1c4e4b4c0e9826b04fe0a0c69e927b245605840a58d5c857f1c8c8be872907760f7415f87d5108a09548e182ca925f1c8449783a125662cd2497cb050d1a4a42422c001254e340a3eac19f00021b643688cf11bde4d9412a86291c7a184c353873d19851686000872119da340c1bf865f13850afe1dd8723031e00046878e41017e09246f587d5058a34f413f828124f6389c0e182bf0b6512160a1808300021b7436885a1125e33fc7198e7b1cee1d0442282550676392424283bd1579211673d8e331bfa1b643688844925f168400c81430106000436e86d112722a644978d071c06250412a833b1c9e0ef418b89309283380c36c86d10c523a243548613174a2cd41ce8cc2925f1b743688561125e05240918342823b0004676917b023a341a49cc0011a1e25ac74545a18286020c00087290db21b441ee85a119fe37f47198e7b1cee1d0412a88458c5239e4354861319851686041872907ba00640a180010db21b4448f85a119d2380c12a86291271168648f85a10db21b44422825506b618a449c8e890d52184c65f8b34908b0d6c091884492731c8c39085610e8216fc64389298d0e320a48fc001026e343a3eacdeb0c370a1c16245a1800204dc67843c7800204e4676414f850226da00cc14301061ca436e86d10e420f840a780a3015e00646fe8e331cf636dc1e189411cee06641a18d79140a0c7c5498abd06fe1a2470c87d5059100660a780af01461ca404183e102861b743688721003206641a181490b4209e422583c71b52370c6b0831f1262284422f861b12522a9a1e3c27f15161b7436883431bde390497483c71261186e0a48147073a247c0468ad48b431b7436883430e520f84390861b127236a46d58dc31ac20c7c2d04939878628142d889b90cbe24e46f649b99c16389c18f93248c371c841d4920925b10066394808307c2000400c89e919e1167632f8e8a829f1ca404183e102861c8c0a78e331b6e0f0c30d89410b3a39da4a0cdb71cf61c8c3a08b93269a2c9230dce331b6e0f0c73d872907c21c8470c837f163e2c94240c6891641053e04181430e46053c24080190c36370c69580730e4202cc26082791b7609fc92e4939863e24c639e8abc8c370f0c391859d9a560afe0398721016626d413c40198e52020c1f081430b3a186c00c82bf1c05186e3918dc31b7a15843a0892f04aa2b646e040198e520f8400c872907c20f0c36c86d10c62187439e8ba880333a2c2b0892f00320c541248215039e37aa2cec0010e46343c670917b1a0e0f0c3a08b9289031ca41f080010e4633c46f78e41057e38e469580730e4202cc9a3444b80e61ca4392872123d209e215fc6dd0da227920a7c72901060f840a186d90da20afc225814f08f6015c240806f016e02d426086310b3a0dfc735861b03a62d1230dc26b04e20a0432f8deb1b860f0c1268b210d663a3a2cece271b5638741e186af1749120604181430e520f8422587270e4a0a940c184811372020c0a1872907c2112c39381830902074c1bf83db04d60a0c69e44819b56348c1e1816512721d244a0447b80021c846878ced19c2197c1bf91d6829f020c0a1872907c2186c0d0814f090224c20a7c4dd0342053c2ce8e02889738341ed8e408287020c0008721028601cc15b827904fe11ec225832919fe38cc12a8aa11c9111ee3908143056e4aaa225c7250e52020c390814300e60adc13c827d03b60aa422580b9003a09fc05a84c906522a7c23d8255125e15847278aa1877a0b1223dc2b70e420004674917b257a11ea54fc00119e22a8471c43298db21b4439083288897050c15b872100e609e413f8083089638cc5458db68897020c3908143056e4aac39287290e4201cc15b827904fa076c15481cd003a09fc000844b099202d405b8a9f19e1112e39483e10e4e1c8c54d8a9f016e02d426185cf159638046d4844b1c052b2e39092bd042d2a862b08255125d2a7e0008a8b19c12a6e00087270e4633c46d68e39016e158405a84c30b9e38dc2de8b8b168e0e7463d41438e42050c53bc0b1267126e66d48d331a4124c670185611261186e394808307c237b4240845c8287020c0a1861b000204e467f461b9c320dfc71987290e460f846db83c30c3614fe3918b1b164a39dc2cc85951632150c58e41438106050c53b89b902721c8c8be80010a7e341a54cc001244526e6391917d000226e46764a778286130c04187290e460f8453b8ded1bde36a41bf83c31636158470185b3152f16e40d44a778286130c3919343090124e67068d231b5605941e181a689031ca404183e10342137449c837f13d224c42b08dbd078612049928281062e378c1248e4e92631ca41f086dd0da224c24f4c6dd0da238e44f2c561126324bc4988148927301dc39483e1099a1b743688e0d1b562d3400c892f1263049c1a144dd8e521c9c39282a5030613741bf8931127215846de8d331a7124e63918b1b136e0f0c1418d1a92631c8c6d68d271c7205942b0893089bb1c8c7068d231b56387c0b283c30ac224e20d0c0010e4633b46788ce122f60dfc26e41438106050c09c81a11bda0dfc0418def0e52)))) (q (q (ReplayFast.packedGroup 6 0x5220d0c01923b61b743688343018a093c0d0872907be1b6436880c504a618a436e87290d920914127830b018205040ad83a9057e37f473d8e491bb6354c73c837d05f2184c54242bf81820ea48ed814102b601c439487270e4616c415f8145244e061c04682d9015e479a1d4c7290e4a4b6c06b82a7237602bc16c437d8d1224ba15fc1490b62117c0a1831f1bda197c70541a18032476c36e86d10686031415884ca829b0efc0a6418f877e48a20a7cd691ac235bc1df8317029b2a4c13389a0823b117c08e8143028b0c6418f8df282870534555411d9ad235846b783bf062e2aaa062c14102b6476c03880010e461c846748cff19b20c7c0418d0f0cbe33b496a8d450ee60aac13e827f19ca3344013803b010246ec22f819515de1d04683408380021c841588083043607340e9827d19d9020e1588dfa803300043948725003247040418d9719ba36449aa82bb018a364c11e823325860f746ca8d8b0542367c1de82810e7e2722062c08325de0062041c0192382000439486c90e461b743688725010633e472d8e13018a38b4120823d04661c7c1ee8e431baa0a841858281023a158472f8145078904764c889eb069a2702062c00106f9020e041819f0032470439486c90dba1b4439280c502860dfc08e8241047a08cc38f83dd0542063c0a78145057e048419e869103410afe3908e3d075239049b286a716cd063e7198e49031e376a0a7c6dd0e521b24185837f0e46053c15f8561136e12041e3c2811ba10afe7278de3031f0ef414089b2829f38e47158561090104760a1837f018a020c00c91c100021ca43918cf1023a063c0a7823107ba33d41de8b1a829f000467887290e461c9467282a1029d068672b8d87077a0c64549418f800205148bd411d800233c467f87231a1e04748be85a0828700648e083c70105031600c80c5028608e40008cff07b6343a062c01900020afc00c8083028608e41bf845d018a000439486c90dba1b440d0806f045e08dc67a871f061611ec0c784818e462c6c5a7834d145d11ee36e87290d9208bc11b830b000233d4672806f018a1c8c99d82d326ce48ac2648cd522f60be4517445d855a1c84310869a834300044cb8d03018a1c9c391872519a212e4245883b165e063e8bd818f09924d9a0a1c0192382000411c8cec810700648e080830286396c70981a1078b399432f8e652382384c716800119f21ca43928721048208cc7308dd505421aa41408a0c83431c8415d92c71b621ca41f087270e46397473384c90b9e397c2b085bd18f61d2c5c541438e52020c1f0801923821c840a18e331b6e38641e1837f164a2c7c29f8145090239ea0a5c2330541050e39487270032020c8e083e10342050c1e2845d0296030c3928233054211ec93d44858222039a0a5c37f23821b6436882410466189c0a587290e4a0a947208dc31b064bfa22ed1c11c1a389c6d582410466388c35492d6878b050c00c80830e520f840d091c1078a0dfc120823d04661ca4364872505421b4438f86d90c4e117405b927b0e521c9c23dc1330301117636c86c90e4a181c39384b9124a052e0a5865f0d550f167068e271b5638741e186af0e7a2eca0a1c0190e420aec96381428297052c6d68dcd1a4e059401d828500f9052e6c182c68287006415d80830e520f840d091c100b61c8473380a70162132426e845d15361a6c39385cf2382089c11e82330292052c0a18561050248bc16241a1a382000467881a1028a11ea041c01900020df400c8001057e020c00c82392382000468783db19d9020e00c82ad0e424ae404143c18002340c68583ed074b10dc214408380320004041837d847233e2041c0190002020c15fc23919fd020e00c808304721a4a041c0192382265c11c808282971c8c6dd8e7d1c3a39342b0837f077e2c6a0a1c7231b92378c6d3837f0ac20df2041c00119da0dfc2af401981060064000813919b9020e00c8d8d1b36020c6cb8d9302b61c846c483c30286052c9aa8da300e60b1498c827f0d0e0e9413d4143810600646c98d891b2e0f0c39483e11b1a1b74368872102860cec6ca831726322a4c55e881f133a086427280b30c1e1a646d141439b2636241e1800119ba050c98c82bf1b4609543548da0857f1c84261869f0d320adc30792188287367c6c4800119ba366c0ad87270e4636742e785bd1716117c26d86b304aa368200cc0190286000409c8cf8828700640418e2d1cb6000467c87290e460f846d881431cca0f041e284851c860f2416586af1cba115415f44858002095467c43c59cca38b436c86d10c52398435483cd17490f066d88e2d1bee399439483e11cb6000467c87230e42397c2b083c1049a09546ea8e43039e0f2410b82cb0d0e2e321e0ce651c5a1b6436886291cc21aa42df41439bee052c0a142bfa65a45fa0a5c4c90e461c8434f8699015e183c2db85232495050e0a191f909864c5470941439b6238b472f85610e520f8439387231cba173c2de83cd171500660a180830e460064242917d0dba1b4415f814b07821f5419d83c511921abc4228e0091932c845d983a11571211650286af0d12393418b8abc8fab006400087d5026e33a23eac08302860064391848522fa0afc0a583c10faa04dc391917d00021b743688d030d5e048c1a18cd9063e2a8c1ce8b128fab1b64368884504aa) (q (ReplayFast.packedGroup 6 0x19e439b416b8ed6057e3dd8762829f19f439b414d82fe1cd40be414b8d020a820a4c753035104de2d985b50a0a15e2062c31b25d9020e00c86dd0da2020c8ed83d48107006404183b1026e006415780830772065c05889e70e461b643688721018a05245758c870296094c34f8c850c52057c134414b8002336467a831b19d10526062815b00320abc04183b9032e066c4f3819d0ac2380c727811d863647b2062c019055e020c1dc819b01621c8406281490d3e4d52062c0190106279c15783b90146065c06280b10e461b6436887210239052605887210ac2380c70f82bf03a64ab208ec2530d3e052a062c00119b233d4674831b0239020e00c82af0dba1b44062833f032e0ed409b808300321b4406291df0e521c9c36c814d030605240ad814f248e18c413487230e4205ac0b68721028e261c8f7898282db1c84718414f82b60abc39186d90da21c8412983290c5209a40a7856102d7321c2df815f8d1631fa0a7ce031c3e3a24309924c829b1b4436e833f0b3600640cb920a8293006436886dd018a0cfc0cb89ed23be0abc39487270e461b6439281830292491c318826926aa197c6f68dab1a46059430e87e512ce2d7422f84b9129d0526393801923be0abc36886dd018a0cfc0cb83b50e4a05246c48d9f1b224d5468b8997097236742e785bd09162cc413382d313a1052600c8083055e1b4436e80c5067e065c18a87230db205241298329029718a413485bf0d1224a20a4c2af076a158492d8e028107006415786d10dba031419f8197076a020c09bc2d323c9020e0008ce900320abc36886dd018a0cfc0cb89ed062a33b409b814900de020c9458268829300648ef800119c2337415787290e4e1c94390818319a205240b2917b0fce2d7468184b90916254209bc00119da1c8408e865f014e1a7c68740c5849e0c5409b8019055e0f4c1da819b00021c8c390917b018905260008ce102b61ca439387230e42060c668816512d104de00c91df026e35143b991e504fe093c0008cdd19c23394668803b23e904de00c82af07a60ed4051824f023b00046748ced0cbe020c68740c5a39e2e3200cc0010e521b743688725003205048ed80c5026e0f7419e815b023a33fc72d8e331c9235e498583bd152605348e08e1904ce052c0a4414d8dba1b4400c91db026e0cf4062811d1af24c2c7198e5b1c920ef40008cff1bfa05346db818902da472c0b58d5323c248a470c8ddb0896093415b92951cf5053608e80c51c6604dc6fe801923b635e49858e4923c2386496a827f23f505264d0899f073a26c20a2c4c30971047600c80c5023a04e41c3411d80321b7436891db026e0cf4062872907ba0df408e8db11c8638b40a28df7238208cc7098dd5050247ea0a2c3c9028227740ad831b152647ec13f826725aa384a08ec019018a04dc1be81410dba1b448ed833d02b61ca41ee87250292117c08e91c104660a841d48145237602bc0a6814f1b5e369c6d583bd06320a044d0414f82821b7436891db067a056c39483dd08ba4b6c0a7414d9b5a38ac7068319029905160a086dd0da2476c19e815b0e520f7406b8145029e36bc6d38d43077a0c64914414f87860f141628319078e4c6a0a2cdad1c5637346a58319031d047600c81410dba1b448ed8137067a056c062872907ba0df40388721028a0d0c08e80af032a053c0af813307b6280c1e243dba5f636a21e2c3c3058a2a4c13381431a91057e6d68e2b1c720efc39f8abc829f476c57a411da3b605040ad811d028a01c439487270e46472c0af80cd01ae061c04692d5020e053c6b54137818a00648ed8001026e33fc72d8d79047a09246fe83db1bb504de1be823d04aa092409b83431bee39846ea83c1839e185410b43438e520f848ed86dd0da20d0c1be814102b6052422f83a9078a02bc04e83c11b520c7c97d43c1a3b6117496d83c107860b1413f932f24f51176225845d0786360c162445d9a4e37347068285007602021e2c3a9078a36a46d383db863e289a1e2c72300e2057c06b91cb02c2476c4ca83c19bde352c97481428753476c6b08d6d1aca0f0c162827f05024b546b5437d80021ca467c8cf1070e0f84670837d078626d496a43878312472c0b5816102da00046788cd119aa00e403e800104fe0a0c96a8cec86fb476c0008cf119b233841e1837d19aa033c1c381951a0e06a40838109062a164c0a44387a65e472a1bec00119da33c4394872525b6035c66882a523760a0c0ca89c90e7e341a0a1c0cf020d031600c8141018a0e1c11c80c5238200640008cff19da050c32f8d0e857f167470f4143855a016c8ed80710e461c844cb845d0782183c3518b4b0162009c0af40c58032476c0a0807100021ca436487230dba1b441a180c5031205b48e5815f02d6009c15f814313ba33e46fb8d2d1a9a384c127824525c6390c1868dd516be0c6c1be414380e21c8c0c4815f004e0afc8e5816d0282056c8ed813902850df617c898e857f1c845ab4145828a1efa0a1c1bb02920004393872519d233fc66c8ced063e117c32f81431a1e265c25c40c58032050400080c513ba33e46fb824f048a094c7218dd51cc20c6c0e782bf05560ca494c8e64857f37dc8f08e1283431d540d440c58032476c36e86d1068601c439487270e461c8406281a10ee60aac13e802702ba04cc0c3411d823a) (ReplayFast.packedGroup 6 0x160468d841700f221b440087e3112e22141fe807b09f2233c7e0826711a501e62c0894106e6148c4178d1b02361d4c40588a100f2223a68dc65708f501e6053809900de0094008807300e213b420b887707fa133c84b9067221a3f640698265084201e4006482f814e028c03a80710daa16d422548299a3620a43a9882e9a37345c2ab88309a2f1d143a689049a2b071c1f24cf980ea01cc3c8806f004a004433c8cf896670e8459948cf80ea01cc3c8859b119e1744201860b8c16343e33a85109a1719d43054d078b1e12e2681c6a1099533fe7fe8fef02ca3e1a67cc4bb0972138c20d4cf58bf233c6336876a99db081414d4ce985ba0bf265fc38f00de01c465f4ce59ff205947bf4ce185820e641f04cdd8baa17e266ac0a5014601d41dc801891cb1d344724cbf8b12070c0c14c8188be158a4a0c07500e215fc4a04c518eda19d458d4c4d8d261e4a4a0c4ff0af1046e05280a318a2320465f8cd507720084051811700de01c42a487ed12823e94626811b245a3bb2626c1251899250601080a3022e01d40a388c7128220ea66cc85f0e96242266accbf18a2008405181170a9233523bec26707121994339877c907720ec46d4cd590620e844844cd18cda17da465c3a110c5209646583a11049313603780711897312c6264cbf8042028c08b85430e9e1d3446b4c4b98963ffc0b38fae989b31348394a998dda2a62643c4f3097132161c78c8383760f7a640c06f00e2047c092814c98a3008405181170a9221242a18c5098ff1cd41f24c778e9a211a628c74f107d31367f881691f49312e0b181651f11305602780929823078c0f286e497fb2bbc1ca809097bf03242784baf87da18742164ba981760a440494ba58326055a5d1c18d01690a3e155828f173b076c13a4b8f8e8a2e3a5c9c6450c822f9a5c7c74d19852e3631d863f0c6e2f7a5c5c74d0e8a2fd25bccb6b16f21d1c3a58bb096f333343aa8bb496d71d343a287511765221e2ea85fa90cb2dac4328401110d2dae20183fd10dd2d9621c842a96bf15842314b5d855e0eba5abc073056a02d25a8c0cf01a63dea5a7c0e323712d36772865f1db92d2e02a802c969318442144b478322037408b4b4583260ad41d74b358176024a599c2670d12442a598c58f011a061a597c2af07712c9e264918086e30dc41864b1f8ba617e258dc4f90a252c66282857495fb035c0ab4af5817a13c220fc6c10bf5105620a8017083d2bbe05e809295d7013c24f8ae987de105a56fc6d30b612b6634982fa959f1b842904acd8eee1e8c2fb86bf0a212b2e27f84e495430da41894a9f822a2a6e387853695330e2c39b4a9385d20c3a542c4110a4128be3e8831c942317842404a0d83860f7a502c58108e215ca501c5e500591e663cc878d0a2507062f285e3005906c60e081b1016927b60af877c93d717842d849e985be0e224f3c1db04ed279616983dc93bb0dd423d40858b1e02141c780b500de060a4e8c5810af11eae3d5861e9387013c04849c187da4c5a4dcc039136f05a403e49b58bce12021d1c3c3074526762c48186932f011404849918562130c34e45a98b5214142b9498f832203740ab496b8d0212ea4b4c5e70d3d259e18c810692a3038c0ab494f8c06113420c49418a0a15f42d18572927314cc08b47918cee1e42498c157234e03942b9417d8bde05f2497c58d0e6d24a60c0858f0125249618f8142923f114c27948c9855e0b62422c2e9061520ee3a989008fcf01640cb80b487b30f6439b47d985620b623eac6790b351f362f0857a8f8f0c5c99247c5855e02ec14b82d88f7f0abc0cd8b5c8f7b066c3ce47bb8d421a7c2f3859a8f6b0fa421347af81aa045a0bfc19700b205fa3d6c3f308351e96264876e8f3f0cd419786e48f3b0af48c747918bc2166a3c3c5e70c591e1616f83828f03123c03f47738dce1cda3b7c2bd0d411d8e2e284f28547166c2f085ef04210a7e0ee821085370a8c399829e82f3013405c829b02f2023a39fc2bd076d1cf6301841a8e3f02f425480928d930a040e8826c87e70fcc1f886e4853b013414e84b10125063e14e818e868312c439b433986721b5c1a046c5800245ea355c7cd0f591a4e3c0876e8d231e7c3ce46758f3e1e42339c7bb0f6919c63dd87868cdf1eec3c2466d8f761e92304c7d90c11184e3ec87ae8c1b1f1c362460b8f8a1b12304c7bd0d89181e9688c648c0b01cc8cb45c980e630422dfc0c70b9111f603a847c812f01bc04b409380de024a2d8c6e90c0d0c3e376830e86231bb4188447f80ea11fa241c07509051686390866e845b016c116427d80e609f213ac07304e909de039827684f301cc13c459d80e645c213dc07304f515d639185748b371c8433945778e4615da2bcc7230af115ce3918572822f016408b409180de0242047c06f011d025603780948af71ba4302455f8dd2183229fc6e90c111486374860a89cb1bac29044dd8e4219c2265c7210ce91206390866c861b1bb418643138dda0c4a185c6ed061511ee373871e88bb01c48b4415980e205620abc07102ad0576038815c88971c8c2bd408388b6020a1edc05b22c50f560008cfe878f000467a43c5800233c21d4c00119d90e1e0008ce886fb000466c434380023352194c00119a10afe0008cf8833b0004685418f85361cda0bfc2bd257d05f62f6802c82db))) (q (ReplayFast.packedGroup 6 0x15c762881300ae01642e28ec31a92153c217884d003e003c20d8431086e155c75685270846193428a4527916e1d1445c451591e2226c45985270a5a14543ae87169027015c4098ec48c5f10bc056809b00ae16e427a862f1a7e13cc7614d3f8b7234fa6a8c4331ec9352e1258f189a7f18bc21780ad013613cc69f4d458bbe16c26a1c287010134f63768d3c9a7f015c27a88e1826a3d3a317c62f026a2382317c4f5085e02b404d8d3f087613cc815462b8c5e1b4c3154d3f91c213d42178d271a574854125900a92d31cf490a900a91c313d421780ad01362384279901691c32384217818f0ab6147c21784f51a4e23ae21a912c91c313d4217853d086a10ec466912d11bb44e439e921521891cf600f800f0e7923362178d26915f05ec047489f81522cca44ac03100fd222e238848090eb0c7c08644f589aa063c27a487387da118a437c0a9003646e2430c85b1d623a440b28eae90b7216c74b81671dcd216e0b481631d2921560f885fc89eb1d3c47f418f8a92218432784f5031e22ac411c42311a1063e411818f09ea1d5c42a84d510b5213602b884c90d30d8c69f484d886e3b1a415c05900ae10dc771482180ae10dc78444f5831e1564415418f86ea1544411818f08f61c144b48d4511ba1564439418f8ca6193c2a48657031e21bc4708423115d063e32b882110ea063c2a480e90cae208446a801f001e106c319889f1046133c20085190f1e19b427a85d30bed13d6459888b0846100441184cd015a02a402b8ae911d610e427a85af1ecd208641186570ea621ac44a88cd0a92100421c8d50831f195c0c78823003e003c6a1884d1a91063e0c78559104610e46a14813815a02a42da47dd8626091c1ee418f8cae1b9c05680a900b2015c00f800f1a9621a42a4813f03761f7407588131a560e2c1b883130dc61b744a8818f0ca6208420d8f511e963bac2d7886502ce27442c08e9f09461cda0c7c0ad0152026c02d8057001e3cac77485af02ce3a6c048808f0b02063a410c821015a02a402c8057063616d47704d4b8a92352c6a8c0ad0152015c00f800f0b6a21347b34d4d8b022a626a5c4311045352621c805708623afa6a3c70906be11ea6a2c057087210dc7ba4d318cfe1cda695c70906b234c258fc86d163d25a605680a90e0e16d247ac62d12d218ba46ec0ad0156016c30786a111ba43e430890fa91bb185430e915c9047218438e8713015a02ac054809b00b601642ac85490b6a34ac279913710460ce41da83bb06a1218647a83771a8a23743ab88609a8b1d243a5885491eb152423d87051a8a351c21188f49a8f15646a14d4591721d2445548f591ea1d244684d4390f61d244354d3f8e1211ea598c395166134f61c991729a73160c39b4d3798a20c72699cc4d06392b3e33f820d159e0c2a698c05b00b20ba419f4d2d8bbe18b2426c653083520ae43587571099208e41088230846193c4154d2b80b6016469390f3226e0c6c8344d27815a026c2794d238dbe1b8c0f34d218b06061a68fc2b92639346e1f7847c8adb15b48dc4cd5877a0b2a63bc56102a1259e067896696af0fdc3724b3382e22bf23cdc1c909ce173a0d8c1b111a519ce339879a95d3100456cc5d50bed236e35d86bd2349234e2c485ce919f0ffc32285f6917f06345ab42698e4209a415e869a9177060c0c0804b012522b62d8857b00aa2ba2454c04f012d2286790843521b9225e3a988da910b17542fc886d95b21ea241fc06f00e619fc10682a68d5b01bc03982d304020a6a03cc0790d5a31dc424482980de01c40dd814c904b414486b831f22251ab603c8557107e1d4c423407980f2155c356477d814e029403a80730da61c1468146ad80f232fc4148d1706e6335408d80a7014a028c039880d0fda20942c389010d5a231c4a08cf90772242434f8b3311f51ab640689010b0e32fc3f682e1014a01cc0118071028e21b447d8267210640cc18d831920f24214116877d210e188411d90890d5a42023bec07300e2099c6c786b10d4a42043be83d10baa1cdc33e88e690db161c406807500de0044039802300e21e4433c8cf911ce46342cd86eb09c6179c39b887911e619641c58639102e08440f89076904b046c05280a300ea01bc0398071112201ec412826711f61e4443688c7028e3e8c7cb831907723e92436c8e711220294051806f004a00444a088a3083a0ee4484840307423f5a412c11b014a028c03780731f7a3e6418c83b91f7d01e668b807910751fbe1c5830a80f3152403c88ad0ea622d23f1c8a9115a165445d407980f20e3c1b980a501460ee464147db8e0a11ea03cc52310520dcc08d80a7014a028c011807100f216bc3ed8705045a0ee443687e310160e8441281470fdd202e8929063063643a23edc5510fb51f8e8489037063641fa3edc11b06e620a403c87db08f61f8c29180a7014616bc405886d90da22fc2cc88de90db164c3a988c49017046c0378073100221b440590d305060a1486c8247216d21b6039904f05060a1482a82472089202e039831b220a0a0c1429119048e431a400cfd11f3a0c6c7dc47e3814a008c327822c8fb7148c05380a30b5e0b8403888010fb61fdc3fe814709f6164c8488565206e0c648d6407999aa029c051807500e201e409b857680f30dcc291882f128220a438182e100de009400880730e62) (q (ReplayFast.packedGroup 6 0x1854296c42d093b002c10b4001815a000404d842f09e614b424e80570ff23d2c2188f4e9a57015c478cf0108623c12460c057113e3da42188f728ff314b424e87f8917310c4794417b9e8610c47a340018a5a1274000817b00ae1fe42e681351d6118be02b80591d9a164431788b90c1e48fc781417b800214b424e80571e963bf421885cd1e9d0006460852d093a000402b817b1e960fa402b80591dae14ac05680ab085a183c30e86a11ea9200e39b8309815a026c25684ee82f700042c8819f093a14b4401817b0b9e015c09a8ebf0866204c25683091d21235602d870b0c5921fe0cf8591015a02ac02b842d0c1e187431786a11eed204e21788129007172c3fcc13510fd05ee0008803093a14b40bd87f90e6d22de02c80571db6229e2188ede913f10dc6a84865885e219243fc0571a923b0a401c591015a02a402c8057003e006c36d86d10e460df499391bb0a6e14ac36288a68ff3015c3fac13519a50c262ab849d0a5a015c4018001093a14b446080570612015c44f817b0b3e14ac02b82510ff20fa40cf8591085e02b40558057085a183c30e862f05521fd414386a11e3518be056809b0e62173c277867d0cb1167e21780ad0136016402b8edb1d2610c4219803d1dbe3b8c277824b04a2121c7678d431da905ee02c80570b3e05ec09a8eac8b3f015c219880282f7015c0bd83098496227a0bdc52b0b2216e446a862f04a221fc2cf830902f622da2cfc0571d663ae42cf82c690ff02ac02b801d04fe21fc7598eb904ea0a0475b48d580ae227e09a8ec68c5f18bc12880570ff304d475c462f80ae18bc3fc8803826a3afa3fcc7330152015c00d87f5072a0e4445b815704de3aba3fac7f9113e14e429087f50802200a460c52d00b6015c79081351d6922f602b805b19ce0e1c056809b0e6e13bc1258251090e12b47868f1f1d36010c6a148b78036003c459c54f020121be2e68d268a5b000424e843512d2016482b81351fc91276217801f001e14b420b851f093a0004056809b00b2015c2a7853d027613b44378ead1d6223c4761486f80b210e44b48fe68a5b127409a8001093a14b445e852b10de0e0402d80571d863ad476384950c2a48fc760486f8002127429688b3117a14ac2dc842f00ae1c74460886f11fe22dc2cf85390e7a3aca460c49d000214b44b488bd80ae121c02c8ead1fce10ec2548fe91ef222f41288fe2917b016402b8ead006210ec7f48d4304963f7a459c52d085e000402c88b30a56349c7f348b38a5a10bc02c88b31a4e0e047f348b380ae349c761452d8002127402c8057087210dc7568ec70a5622cc45e85bd0a5922f602b86031d66121c26d859f80ae016c75a81cf0b3e085c05680ab00ae183c34586a11d9122ce21c849d086e015c763871d00b63ad421786590c1e092c94f8eb2913f016436f86d30a6d149e3c9869306011276459842f003e003c45e8417092a236424e8057078e0434000859100b2149c75d8ed71e9a14ac6938737113e150c77585770ac2229a293c001116610bc056809b00b210ec460905f0a56149c27948c191aa22cc217801f001e22f420b84950836236424e8057078e0434000859100b2349c2938737084614ac44f9059206a15dc2b0864d1181149e2a185570a4d2356459842f00ae02b404d805909e6173409f48bd916610bc056809b0a3e22f46ec8ffc917b016402b819f027d22ce02b88b30a3e3aec21c90169167015c21788b311aa3d3a459c001085e127402b84391d76015c1e380591dae14ac459810d0e6e227c1378eea90df1d143a68902893b10bc0008d2b00ae007c007851d082e1604437849d094a161c7a78ebb1e9a3bac2b08131117a16f477e4d2b885e007c007851d082e1604437849d0b1e129439a80010b22016400d84390876405c82d9133211e44e4080852b0ac21cf418588a70dc61b5c29b49698a560e061c0810891e316f429588aa91c307c418088dd99e217f246cc0ad0136129c27748af8b0e105a43fc09b001e22ba317c0ab00ae007413f82750c5e3a641408e9c8c5f0a0c1438f0e821b007c00786eb0dd2106a000c62f021a015c000887f0b8a236243fc001021a015c43f88d9826a3d4243fc10d0c5e000446c842f00b2015c2e1887f086204d42a783c71dae33cc7a588b30e6e227c77580d30862015c7a5842f00b63c847a9873d1e22073c02c8ed702122266211821687ab02b402d8057003e4c9c041c08307a921fe086800100ae2382432c86510fe0ffc44c48d980ae10dc4704001886a000245cc0ad0136126427740018c5e043421780010b8a04d42a788b90872235621d88dc917310e489648b3803e003c20d867d082d145621c90a48003000409a8131214d000621784391166172c2a78001026a44ba000c001003e003c20d84170dd219f424384a90e6e04d444f90910a2a3f42459c135226d1ffe1ca87fe8c5f18bc44dc18f112b23643a688d490eb220c426c4d111a91d762a78416821b10bc056809b021a10e421d875d20561d8c817475d821a10bc3ae8d27087234ac80b475d885e043421a84390eba1714810854f12d11d7681490230b9a400c4098487092a1d748138ff507da21bc2ae8462902702b404d84ee8ebb121c2548f910a2b059444a410d80ae1454291805b1d6a016475680ab015221d4086933f1d7914b609d8eb08a2b) (ReplayFast.packedGroup 6 0x16c768861510de090c76a87f9042e14a4292821905c6075c306875f034e0f0c191430980ae01641288ed51ad6092c76741f5885e2364184859e8343016402b801d10de000405581a103ea3b7a1ecc09b00b2015c0078d5d01263b2c24f80d1256a3b720fac82b085e16e402c8057003e003c09d854f1d9a106c20b873d0be6121c76781f504a23b520fac05700b2016c76881cf007e026c0078d5303ea136c749827f0586023c0b081aa834310bc00e80ab00b210e421d906b0a9e1cf40bdd215208502ae02c88b7086a10e483340a98b161392040c6cd0d8e14da03fc4fb0a210076000886f1ada0074040807f086e04ec02d805701523be47968d550156094478f40ab80ae016c09d8ef9019e016c02b810703520c541dd83c31ac23c8a054c00110de35b400e808100fe10bc09d80570152153c0bd882101561cf4211929f1ded05ee217801d003e003c054854f082e121c2dc800110de35b400e808100fe068426d40f18e9a1d1c48340a98002033c99580a8815710bc00f800f082e121c05680ab00ae3c0c1f68baf085a1194785860f0cb61a8a054c00110de35b400e808100fe033c07880a925d613d2054c86f027635b402b80ad015222ac29585b51e0d03c6000886f1ada0074040807f1aaa22ac295800110de35b400e808100fe355444d407f885e015c00f800f00fe106c20c854f0a7a121c0788f6b019e0fb405680a900ae0424295817b1ee103c621783d9027601fc00f800f0836153c29e80f10832121c06780ad0152015c2c28ea507da04242958ea902f705ec23140f1801e10bc00f8419090e02b404d80571ade13cc782407f827610bc02b801f001e03c401c807f1e0a05a46b78487082e153c2a887de80ff03c4217813b0eba121c01c805b00ae01fc6a98ef880ff35bc01c8077019e015c00d8107063e3bfc03f8161174a216a078c3d9019e10bc05680a900ae03c42c2875d1d4a121c1f681090a4614ac75484630b8a05ee2ae85ae81e30f6409d80571e0a3a9c217805700b63ca40678109020e148c2958315063e3dc47ad80f10b7206a41dd8d6081e335a408680ad0152026c00785af031e156c28d84110af2024c6ae8d30810300746b6886f0276000406780e9085e02b404d8057003e003c0bd8081082e11f4287851d0a9e14f431780f11d4e024c0488395030215bc9758f708c5f18bc44188810a5613d2317c4cf109903c601c80cf1e0a05a40784081885e00740bd8d6d10de04ec0008057090e127c040862f0fd635bc78247eb800235b4437813b04a220846aa8d508c5f35b443780571d4e10dc1288eaa8103007424f8487085e05ec6b6886f0276000402b862f1e0a3bec74b88210072015c04082870fd518be00e849f090e10bc0bd8d6d10de04ec00080cf0152015c00d862f1d4e3554084852b034a3aa40b0885b02b315bc0ac462f9ade00020bdc4950eb900766b6886f000205ec00e862f11991fa629b855a8c5f04ec31785b90b8a204c24d80cf00ae35449758ea88c5f033c21780571a4e17149758f068533172c39b401d9ada05ec14c886f02760004067805b00ae007431783ed0fd23c945e78f568fd3033c02d80570fd23be45e78efe8fd7092c77b47e9819e016c02b87e91e822f3c78f47e98866010406780e9085e02b4054809b00b6015c3f48f2d1e461c741e181090a4614ac0d481a31e5616e40b484ed0ab616bc74d84ab15951fa60678057020e003418f81cf1ebe092c789462f885e015c7818f451eb20f0c0d485b91a4d00766b6886f0276000406780ab00b6015c00e862f1e063c9c7b183e90082003445781cf1e6e3c5c13a827f052a26dc752462f90de18bc1e783611ac118be43783d91ada05ec000842f0fd2349c1ec813b0b9617142a785570fd61cdc21780571026121c401843310ca3c243178f0690cb016c02b8865117a3cb2432c3ed00ae35bc754852b10fd200e02b8f011ade3a8a3f5c0570e561ba467d84bb10c91fa6067842f00ae23342e2880325d634121ecc0ab0152319400c417b9ada0f6443788c10002033c3f4886f027635b46958d5502f606a23f4c0571eca0fa4020800d039e352a0bdc0571ada0a640bd886f027634ac00080a900361fa42188d55034a05840b181571ddd1fa609d8d2b0786230438e842f00ae3d947ad80410fd206942dc87de8fd3015c00d816102c62e9477947df819e04242918d5e853335b443780010532094446043d980b6015c1eac8b91e490a6602b825107b210bc128813b015a026c27784f307aa172c2e285430aae1a0414c43d99a1210cc67d43d58156026c1b982d885330f5405580a90136015c00d83d90e6e0b641ca829902ae216c3f587df0fd214ac3238f748ebb02b404d801f001e1d742764585821a16126afc0f10a1e156a69fc50d0dc921be02b8d6d0002016476b80cf10de14ac02b805902123b5a437cd5f1ada015c4378f4f1ea2171c69f4d6f8072354a2c2c8d9015a026c00784a909da2ff42c287369ad3007c00784af1ad135b68fe800090df21bc6af4d6b850e01f2437c42f10dd35562dc8d549ad3147420b4d659aaa1f826b0c0ab01520eba6afc00101d2016402b813e9abb02a400d817502ad200e2e588029aab16f427a4d5382d201fa457c1d30019161600f800f0b0a22ba6a8c1690349352636f84e49a7f063c27a88948ff3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab6205852094ab0d345564a3d947a0d2c5114a3780de01d404c80a7190d287652a8a370696287244fcdab113d29ae37886f70de62c2252cca5914d6164c5314a598b2e165452c424387be090c1f04dbf831a06026dec5950d1a117c8aa4dbb80e201bc0c24d5f9abe12ea6dbc4bb017a13ca44fcaf9068e2e6243dc2ab04ed20ce419889f10f536c61f7847e9b5f192c3ed4dad8e1a089c2ef864d0c5136ae1a4834d156536a622884f29b4f193c3ed4da38a5640fa6d0c3ef09052f766d086410c8e2f726d0ccaf0c8a2fb2436c6bd10d9367e36082fe9b3b1c342f586e49b37012c05d808e84531b7c36a822882df05bc2724229845218c23d9c347135d1aae38586e48c3f1ecc355861e9a1f13e4574c40115d2343c3d34c4f89f2313a6ccc4fb08021442441c8831ad5365e02a841a9b2b100c5664d938172023a6c8c6c70d96189a49dc557127535b66b687a69b1f1c241af833a9b1b0b7438086089407157c2d884131405362e16e82fa9b131c3419f4d8783d216c26bcc70d1af1360e16e834705f535fe02680969afb0b741a482fa96af0fd45ab42fd85fa35b43b64d738bae1a3433148838e9e220a53ec74514f9226e3a7889a8f531e9c3d486930cea35cc17f48c1869a23026bcc2270c5935de25f85ce9aeb08141504d738d86145a6b6c6750a312eb61fb85f0920f2eb43a789069ad72a443a48a709ad33fdc80381651f29359625f847e9ac312fc2794c37871a30da6afd26f097e12f25f7c6410c862fba6aec34915fd35561ad83389aa70e343b94d4ba3560e226a1c14713d134ae69387470e8a3112693cc470e9a31225c1cb830e8e1d246154b83988e1d4c61748bd97061d2c45e4b8397061d446244ca59a4e32943a38745194132966938ca30e9a3292693c7490ea61d3c66648cd919a1d243a98cc89a3f347c537874714e5347e3a48753151d33e63ab8ca0993b32745cdc74f0ea21d145cd4c9d993a1d2c3ab8ca4993b2ed43a48b98975b2eb43ab8c9c995732ac3a78751147932ae53887571489327e0c983b498cb1d445d54c3785a60aa20d6c1ad01691f463e8878497fb19d43d34beb8bbe19343134be98f961d9c3bb82fd0d86144a5f3d16123522c6a5f2c0c709e52f6e169820505512ece61f868b186d2ebe344868d17cd2e960d991a0972f1a243468c96972b1a243468c3897271a243468a808a0f141c3724b1f8b32202a567c6c70e6d2b2e3438c3c91b32b2c3aa875711b12b2e56587490e8e2e5a565cbb30ea62e6a55bc0eb1635284620091948b0b16145f6420f8826083c29049b7931203ac62248ff91fe1d1c3a28cc691ff46cc66540f181e2240c3a288fe932f1d143a68a8e929f22dc3a3874d152124e664987471921241e3a88b9491b3328c3a58b96919b327c3a38c9a91830d2455b45278a4e146245ec745170122e60f082b304f922de5478745151922be6df8e870b7a39fa44fc3490001226e3a2897291071d1453948818e9221fe3a9898a90eb18d458f486f80aa253a0ccc1991271136e03784da90cb00ec6a1485b8876227a426c637172505660ca8158907f161c67c482f8e0e20ba415c1971a3d1cfe0cd873e90431c8c0ae80290e42469c058926f03260062409c677142113d60ca84f490070ad42e447ff872220fa2cec2b30b391fe602682108fd7195c4ee47e18386234a3efc6e10c591e762f086770b611d7e18d81428ebb1b8c19f473d817a025234dc4c9033616ca34cc051020118be89a91410cbe441a306c6ff0dea1bec66245f58c8618f43238caa8b3f16145f5868717e11616345868917c915b631a86430c822fa228ecbe1171a2f6a27ac0e50ad9136e02b80b70f39101605b899687b313fc2ba437d8bd600b21a0c3eb0912118a191c31704310c26021843d0bea10120fac391159d075e33c85ed08de12020d0c197076d05ee0ec822c821b1a64059869a803b013c047400180b2015c00e886f03420004086813b1d99043621780ad013613cc21c8059027640e2000c1d70342016400e8001085e07d4019843902f6121c0868d271aa63e6a086c17b085e04346b484ab0155043621780ad013613cc2178435021a016402b837d068202aa0bdc42f087610e402c80ad0136007c00784ed015641ac20c860302f507d60cf81d70342007400080e9085e02b404d805900ae007c00781f51d2605a418484ed01563b7c20b8d650a3a061a184c001003a016402b81f51d2605a40cf81d7034203a421782e31aca349c76f42e38b1e061a0fac057003a016466b81d703420df421788cd01563b7c6b48d55068221d20ebc1a1003a10bc056809b03ae0fec21a84f3116d075e43781a10276016402b801d06fa000421780ad0136075c7668edb03ea3b7c2768585090e35bc74941f580ae007402c805b1da221bc000882b1aaa092c767803f039e094476a81f51d2635741ec8ecb072a058c3f041f59aaa00040b482870ffe35920ebc059087210ec466906b049605ea0d3c1691ad5068600091fd0341043602c810d1ae906860d085c50b9a016402b801d06fa21bc0008cd71d9a3b840fa829903ae069c74941d780b2015c04d800f17fa357424d8ecb1dba03440b191d0834f016402b801d034221bc2e685c51dc23b342dc8001007205a41848ee300ae007402c805b1da218540d3929f1d9d069e02b801d00b2) (ReplayFast.packedGroup 6 0x58c7d04ff18c2a436a7f7c61509391f1e1df87c69fdb0adc13e4fe3844e09627efc35b07c53ec67d890ef0c3a455a7d8c6150c2243c27d3cfa702ce058c7d84fa79f4e05a483a4fad9f5a3e023c3c69f0f0e1a827eccff302ca40027d6cfed02ca3fea7d1cfad02c63e8a7ebc8e7101a07c440b4fc18e8a3ee63a6898a9f5f0e3c0c14fa5982209d27cec52b205d3e6e3018dd09f3312fc2774f97813a02c42774db1897e36c21c2c2e107093d7e0ca81569e8f0ccc19583e29e8b3e147bf86c91f053d0e015802905e60fca792c7471319251e4a3864312f9127624e84288aff19dc2bf4e738bbe39ca555c37313cb0e344f24a3588e2274250dca3515560d3450d4a3586960d2451a4f1f81d633a22f4c6b90bd13c6e1ad833b067e097c1d582d70fcd3c5e15d817a9ba301541084adf86de08246e8830b0e662b7a788ce79005a03d41864f0f86161ccc2d843f78dbe15d42bc83f71b913c3639086790ee53bfe0d983ad07c52b7e56f847a974f0e2c5d34e738c9a16c26a6c38b04122e9a4b7c74712dd2f9e6d383750ca6351c1ed825886ab0d548da4ba786aa2112583c7231a992bd602a8e889587126c57a4ac1a356159254dcb11068e2a324f5cb07174e0d1c54141898312055a468cabf15862b045f38ac48613122418448ab80e60acc05a41e584f209d40f2848082b303740ac489588a6030c2e28e7290d719ac8f548278cee19544f5457f8bc216821ecc57f07b1208e32b886886c7194431541b9839e48c20c7c435229502ae2c6919881370c6418b904a8003000444a401f8a56438a007c2df0c1100062ac886b0002003c2a488aa8003000402d805900ae3b4421d8eff2099003e295818e8003063c2c8805b00b20004413870906c621a419f864f0cae1b8c468886b1536108c4554001801e0c6c000855910d5003e2ac80ad013613cc435801f001e02ac2a88549083622ac0dc88229dff02b404d865709e621ac32788d10ca6007c00780ab0846106c29d88aa9ccf14ac77641b98bbe016c0dc4bdb871a2f6a0d3c039034d25ae046896a9c0f0e4c7334a858ca2381a107c681041d136e33e8a84896f066c26d44b5896e1cc425a4efd862e289a77dc43f26013bb621c8009821200242134ee78f4617f2772c39104020c2a55ec0eb06392ac60298416859f0aa415382cf04f9291e2d0859d0c6128ee0378075097528b65168abd0692291a510ca21156228ea771c111067d3b5e119833e95630d245584a21869a0d2c5104ed58daa1b5c0734bb5962a2ed41a38a909d9f02dc0494ec78272061a51ec89f147916a62c185a89d83157c2d885e3082d28b61a5834d1459295652a8a1c9d7f05345a3813e9d731d2c42f4eb78dc21b4c19e46258c4a1b92759c38f03862672758c5a50b9d16a672d85790b52065405a4eaf8e1a18b2627c06b04bd1bce6278bb48c1b06340a643c58c1a1bca144c26705110ea68648fd3050a441a194c3c507520ca2753c42318e53a963a090c08a0f1c2c2834ea3a1fa42e41438fbc9d1301d4744499f873e0e744cf4e9f85560ac42d04e8f855609d23c0c26707050ea68f291d905060ea201ec03d0f013a2e0c991b89d130fbc0164e858906178c1f785209d03033c0844e7d856a09f24ebc02b004e1c8c8dc89d7016239ee99380189cc30af43514e139cf6285a627cb7107362c5228ac5151df930967098c4f1849054e0a98574964739845914a95873a2a52332c6130cc906660cc813e9cf7332c1338b708c170b7c305417582ea1cda73cc2eb05da00b273ac2ef1ce91c7e027871e9cef141472d4e7585e200b2739c4c109d939b684a910922524b948304e6ba27616f48554b2396460e8455d470f8e1e46da683c08d1a0d399e07d8312953f2a7c2ad4e61873e0e745524e5f81b2036c3724e5d8cf61c8439b4e1f8de2387a0dcc64b0e0a18b20d6c1b9035925ae2c7896a9cb7160c2b94a9d85be0b7454e46f38de631a272cc74516dd20ce374867b072a1c842c48736903320cc40c4e538cf61c842c4919094ab295438983491439393e38586289c932f1c3a38bca91bb237417d4e43a0ce10e476d48cf8baa233a720c6f10dea31c271ec6f10dee2c4a71ccb4703012a0631b8641150131963a68c649c6f1d34543466784c6116c3334e33a172432c32f90c29c6318e46604e0b9c160c2a4e2c7510e9a2712716c74d187d385e2018e169c57284c0f88a8c9c4f2fdc3a38bf29c471d1c6374e1f8df61bf45724e1d86d60f7a70cc24708f5234e0de88d29c2f10045dc4135826a0f7a709c4fb09fa3082273c4e709be02d2339c67322d533c667882fa90db113412d45e990da17e21bec5e906f938362f582210c592e4620484e495db2e441a38aec9c1707ec103802c9c0f1c3411385e90c59380e2e08ddc927324e43a48753196d38066268516976f100c2008bb69b570ff48ca8dab092533c667888869bfb342c28b4dfb8c862ba2044c08905c53736200860a972f2e5c6e68ca29bef05040c04da786ea369a6f7c6330fb537b62ea8664910b07c44424deb898a16ba5fec51717fa2b626f3c40300fe378e5fe85fc98f331ec3a38c78892313442484ddf89f2182a6edc5490b69375626291cc9ba31b5c23d4dcd8d0e32626e4c4c508fd371e1fe91949b87177c29f4dc18f961c5a6d5c6710f1d321e00a802b082d)) (q (ReplayFast.packedGroup 6 0x15b442d8bf286a31b9c4bc8971129625fc31c88ae81db14dc17c80ed021602b41a280e90e5a1cbc1a8818114aa1f943ab43518f8a0c541a847c58dce1d5c5728b470f891d5e6ee8da50a861d5c3e2812900be338a3e2c345027e358c11c831b1b891d5e37385c115f1042e05680e9068a14dc3ab810b0fca3fec3e282f91b4a0efc6e98193055e248e1dd83b48f8b042c39780ad01d21cb41a287570fca061c1dd86c70d9e08bc3e2833a8fcb03a446a8a5482171d5c29b82f9015a1b9c3f289230216151c2aa8c1c82170d1407486e712ba2f244b68439021525b636386cf02523b5a4aec6c70d9e46dc08a8233027d248e6e583c91b491d5e29b83470dce2b942a1875715f114de37386ed0a6e29842a186ed0dce35aa46ac6c70d9e46dc08a8239027d206636386cf236e0454120813e8fcb36e41e48e348ebf1ba436586c70dce196411d86308c6f342421c8e7e8a6f14dc2a186e70dda220a148c291256114de37689228217337c1e48cee815b14dc08580ad0dce1bac3f2875f188a03ac4c481bb17622a6c2a386368ebf02b408585370fca0be42a381250a861d7c40c81bb15b9206637386eb208a135481b475f9bba35ec11a875f1bfd1f9637686e7151a1f943aa8a448fcb1b9c3768a8d038e1d4c5384537815a1b9c56b410b815a1b9c0858ad6867b06f464e410b8a8e0cf405686e70a6e1f9473f8139024a34240858439068e41140dd8b748fcb14dc09c87e508760d1437486e717e62f84822856d0376097c1138b75068e297a3f2c6e71a0233bc359843717e514de37486e70dda29ec5268a8d0c8632ac73f40ad8a6e1bb4056875114721bb43738a5c8c6f0d1409286368a6f02b41a6874d0a6e151c5c345378e9a0d3405686e90a6e2e7c3228b728a6f1d341a680ad0fca14dc5c347e5869a0d2455c46378d8e1b3c45f833e815b29244ae872f067a0d141ee86e90d8e1b3c0e381c5037602b48db85370c662e343f288190c6e30c4075896c8fcb1ba45c682270fc914de36386cf068a46dc45f8df4815b04e419e872f068a0f744ae8a49038a14dc46a80ad0dd21b9c1dd8df50cb2183c5208e3516ca33ba520d2a723fa340246ac6e90c66206431b83491481206636586c711aa29d440c4a41971a213457d48bf8dd21b9c113865890331b1c3668a408a6f1cbc395807300de0a9403c40ad94922574397833d068a0f740c686ed0e8a206405680a5077102b619e872f068a0f740e2818d015a049405a88bf05720af47128e0925463612056c6e90dce049409c80ad1a1a3a3474186590c1e2d92056c0ad0d8e1b343de85369493257437386eb1433071c2ad495d838e06ec2a3874f12b9248e3a28a62867b0cf42a38a4905f2248c092831516ba28641178d630632374a491c9231ace292417c83450d8e1b3c09281390216292c117833f14bd29d63de862694bf1ba43738ac71602190c588410b9b02033c08549239ace0cf452482f906920d3452f82450472248c6f24a5f9ace297c524834d06920cf417c8923045e292e8fe8ce292470d1436786eb0dda292c3878abf155206ec4914a4b8dd21b1c36786450c8e46dc57f463b950229d431d8a789493316c38a90748c6f1ba43769077149218dc52550778dd21bb4322863f14e941d66b38df58272297a62dcd67067a1b9c3768a8d18b639fc2a38a4d195713542a18a7098b71b9c37486ed14f6190c2a38a4c94bb150c655433d867a359c09c8a5d14bf47f46844a5d8dda1b9c53086e914ba190452f433d8dce0cf456bca551bea06f462d433d869a0d143758ad7067a0f5c839c74d170d0cf636386cf024a0cf26fac1bb14a9359e6b38df507ae049483982f9068a1b1c36786e70dd6091c11d8d63067e371456b831b15c941ce1a286c70d9e1b9c3768a6114720d2c11d833f143d37d66b38125068a1b1c36786ed067a41cc6fa8a1ea0e71b3c1a286c7067a1b9c3758ad715ca37d611d8a1895af0d241a68ad7155e03ac0dd89269ae318c432c4d6784761b3c1a2870f048e1ba43738547024a2d7450c90730776196430782192452371250ccd671bea0c6c6b84923943203ac49150738a862b725aec18d07ae2d72831c25319c5359e18c83171acd316e8318c5aa0e315bc8c541d5839e075417d506b839e086a834c74d12c5418e3ab8b88a0b31b0417d4c2b8e8e30aa7ccc49b017a3e62274c4e90bed41563a38c4892df25bc4b950518dce3292827cb810e9a2dfa825c49f0839410e25489c29b1b174c6c649798dd21b9c3768a7b01d625e256ec6e719392a6e37386ed1535295637386ed2085287652a8a1d15ba0d1c5c050458dce1bac3768bbf149a03ac4a5504394c21b9c3758c21207f03ac4b2503792e203ac61650358e8e32e2819c6e90dce1bac61a8c450c862efa44ec35b067520563aa8ba08fcb03a4396872f1b761bac376889d0fca03ac40a4c318dd21bac819863b0c8230c2819c6e90dd630cc31b8c38983b1d5c62d495d8dd61bb44ae8a5b01d630721c4c2df04ce0e22817d0e520be0c7c893492f8dd60e5449750278ca20972805c04b012d401e102867f0b61400e3988733030525b64c0874912d93b3e0228ece87070e841708382990313f46404ff58992481a7d1cff51f46059c8384fff8cfa157a7fec3571089138e2718c9c9ff71cbc39681809feb05a47d14fa182d2) (q (ReplayFast.packedGroup 6 0x1f7e35880d3026e0a3405380a500e618cc3ef8d4705a623ec47988490d3a240440682670d0e3cfc11c87e38c2a43523efc6b101a604dc207c63310d223cc14688fb014e029404c806f0042004403980710d3a0b6448087ff0cfe401c102863d0d0e205c42482a70abe21e439a8395081a103c1fb87ed0202228c46380eb028e3fda3b4c1671f551ac606981370b6718cc2ef8d7881a704dc31985b301a6177c358900700f11ac62ef9007014a026416c40d38132029406985b305b201e4069c1370cfe16cc3b4828d014a028c0378bdb075e034c35888568ed301bc31987df0ffe19fc5ed9007049e1b4c3b447df814a026403c82d88ed311ec05280a3075e008c116883110be205c42488f3068e0e6c7f845b3814a028c1dc85b28e3724043a389088b6716cc09b46b1814a029c35188ef11ee20b44768689073e3d82069c61501a516ce2d986b10e361d2c41a876907d2203a3b4c39b051a23f4037807304ce45947df90ff0ef60a1c3b490bb1b06082440d471b87d21ac431987f1108e0b0c40e811b15be20441a38379014a008c23d88250e0a08b2358c71b106e1c6c1468859103e0fa43f9826710ba232c03986b121fd1c6e037807300f219fc1c682a48b6707cc66c43e980de01cc67641f386e6257209bc13707d207ca2a2c0a5014615120f9c1f311ce01b443c86431201151603c83ae88971b5c3ef442d80ea01c436a844b105d07ce05380a300ea01c42d986d50e0e07cc21685418b6a112e2be857883e716cc03a86d500e2112c05280230e0a08b405186d707721df438d895d0aae029404c8011004618cc2a281f30e661a0416c87e304b107ce037801100e6008c2a0873503e6091415287e3842204cc18641f3814a0264037807303e609622a2c10d0a8916ce319813d08f50fa62a983e88a8b15142d988890c6a223a2d9c0750b66241446b88f91b7a23122d9c6350e8e23a22a2c8ef0e8e23da2a0c07500de12e42298a3687d318cc47389010c6a23cc386822707d104de2a081370a8a20642a9c63310d11516319886911e5150609b80d30c2a23dc30a874711dd034e05280a70d420294011822d00ea3c9c0378e9b00e23ba40398f1d01460e94797861111da137433d8679100e22341dc80d300f648f4791453b969a3b4a069c0711dd203440698eb5023e3b4225ac0a7014a01d40398d02874b3c7432f8f2e826f02940518137074a1c341dc43a58c660fa409b80a501460e921f4c0a7014a23d21d2c2270771074628f841a826f183c03a806f004a004403881d11bde04ac09b83e91d963a4c7708edd0ac20fb41d28edf08c6121c2468edb088e106209bcdef025625c405380251cf6028c04c807500de00440398071085a250429d85411d3a3cdc25a81370b6a16042a284ed083a25b479c44b580e601d479b806f1d3a009400885530836171425a8f348a8310b44a0807500de0094008807106fe3a5477885410aa6106c2e28eef096b12d442d88668a83029c0518dda8a7710b44a080a7004a39ec051809900ea00440388541026e16d42c0854509da107429d45419282009400885530836171429dc85b107110b605380a30a8216ca1f4c60f07d201d47b683ed014e02640128011085210bc21984371ece3dc420d854d09e50fa63078075004a0044295930f085a10ac1f4842f1ec6106c4a0854d0a761f8a4b8c60f00ea3d644b88ed9247e3d724b8c0751eb201bc7508025002225c42a9854d0836171442d8f57096a219e246886692e301d47ac806f1d42029c0128e7b014602640088071026e16cc2da858112821514276841d1eb625b642d848b10cd07ce15382d883a3074448483731d710746484806f00e618cc4b68817109225c4418811b07423b647508f331e920c6c791897f1e2600ec0e8828503e525fe0398f3300de3a8411782011e820a0c40649718c6625c24b6c96d12e31c3446a496d906225b44ae885e92db0e7c1a38f4892bb279403c48d5844e18b4370833a915f17148c2481991ce18d448047e58cfa280a3e2c6d30dae3c3a3abc67d0af510462c584111a92136a387c0290a1227447af85728a6f11a42d28572851b01cc03a8790821702ec04840ad815a03b637386eb1a5502b6085853701da0d341a480ad0e1e41cc08580ad0a6e03b41a480eb0e1e41a41a2872f015a0f7c08582d3073214dc17c80ed06921c3c16080e90e5a061c7fd807702821d344ef828d16811c3e1a280e90a8623541a8c74f0e9a2bda085c0ad0e5e0d141f2853701da0d341a482f901d241cc397834507ca1ba436785430a8e042c387881912ba089c6f28dcb1bba1acc4268b9e82171d3c55940ed8a6e0be4056834501d21cb4374872f0dce1bac39586ed021603b41f28b8917422e042a180eb173224fc0c3854716ea10041a8804d0eae39a4575841b00561fe468384148eaf1cbc37383e516ea13545d843519c063692076c53705f21b9c37580ed18421bac3738543185a151c5df8c452066135473f82471bb903b6160810b0a6e0be4056834501d21cb439786e701d603b41a88a551712061c7fd83df05a601dc0a0839913c22d0c146c28d13da0b921a8c34501d2091409f8247045e1cb437486cb0d8e1cbc37386eb0dda150c2a385330c5a0d440c38297009a1fe4015841b0eae22bc31b8bd68eaf1ba4373875717c217d465a47578dce) (ReplayFast.packedGroup 6 0x18741f6868f08521344232446787da119a070c0270992131c7c88f8d0ac20fb4428400b81ba3dec066802711ee002c26484c71f223e342b08c7707da0dfc47c8466801723dc06e8f7b11e63e0407080df004e001c6898d1111f6183c9268f8304fa14d432d866b1f223e342b0800a8a6b09f4334866b0dca1c2c2a085350b6d23ee35088f691f3196c13e8f8291ef3e544798f8111eb187409583231f0d23ce08888f280cb1d84748881f087208ec03286111f2523ce07080df004e23cc116485190a2119a479cd111a26188c43c8e910c1e23ca43ccf9502720efc11e824110f23df2479c06511d3017c21d8035119520f67c780c3111a3a42312c439107a3a42311c6230c4908a617782291b39232e7bf82351f25216601a823b10b23e4a461c103027d21263079336908708ec7c9476385624afa1dfc253047218aa09ec4c101861d8a031c7552609001e4618f81027a3e3c0038e910872018c30e8f95016202bc42440079086230c7c080070a563e440cd81951f122d445e74007800e3e240c9826f1ef5001e09e8f8f1dda3a444618f81000e18547c9824d1efe0fac465413d827a3e141df8e9111863e0412782451f0e3dfc77e8f89032e3de446bc31b144d04f61df8e9108a60efc74881391efa02c404e84f30b7204f47c488d5878606a209ec8c31f02065c0c98f7916a204f49008f86919709547c343bf877e3e240cd8f91032e25a47bc43bf91963e4c058809d11aa3de40c58f7d11d23e1446b83bf11db09447c348e991aa3de40c58f7d11963e4c058809d0786235e0d485b91b51235646193211f01232e46193231f01127621d849c918f304413e48c5892a13ba461c88f1d2204e411e82391efa3e1c7c283c9035216e41208f9304723e1411e8f8702723df41e482cb01620274359891f1f1d223e4468f93046a219a446c43b00cd10ae295842a911311446ec487d848208e411e88799f263e147c386a907920b2a433d2151efd218e35482ca90bf065c08b485d806a216622180609037090411a881b1d211d8611c82411f0a20947c945c182723df41df81391efa17040d443eb86320fac5138f8087d704e47be82391f0a0fac13f8a8a87d70efc906859d1f050c26359876084370fac1844007863e043c003821a90af0ccc7c448538f4a3e52420c5230a562102428c65b04f9213e34e82350cb63d12425c2191093183c350484787e62d2a017c05b1a26344490a805f1efe00bc0ec8037005a0fcc7c5483d886e3e4c1298f85107a3df42de813d1f0e0f240d4484382523de2420c1171ef120f621c81391d2120e614082c68017085c0058466906f18741248f8702523de441ac31b043120c60059230905f0934748482d892a36c2412d2a70d5e184421b87510c91207e7c286af087249fc7c0881b04623e1c1658cd507923e247be818d24fe3e0415c8922903710e440d481d846a206e6ab8f7e903304a47484811945e0b92407c08f097920367d18cfe900f201c4d089b307422722403c99f13620e6c4df46f396461bca0a9c58302a51ff639686e70dd61b342e78a9e8fe73a3430e8e048fc7015420e477d809e1ba4375877c8f33014c080477d87de412a3b0c48909b11d2e30a86111c111ac60808cd28d5b10dc31b409b868a026c40546659446269c0f88af08ac713ec3cc8562873f0e7c54a455386ca0ce22a2c43908623da2216c5570a9216b2207c22d07d300541d7c02b08350e768d182fe86f3089c12f40d39a2e034a1b7c0eb1ad10d5e3a8874d10b907ce0e383de82371a048bc40d386de154c06981f306de046c479885f1a9a2062069c1f301a6046c1b783bb0aa60d5c02e863306f20824207826086f3046c40c88f286df046c0f9863306de21244218adf108218e42ac883886df07cc03c811b01a601741bc885f06de215a03cc6ad00f10de60f9836d014a07cc1dd811b004608b4069805d013218cc12e825f04020b621b7c0a501460ebc011822d014e01d403980710c660dbc12e839d04020de423d87070efa10b42db86a31f620fa48a185610d621ff208dc1f30c66046c1b787da873b0e74465881e873b0e741cd883484cb1b5c3708626823718cc069805d03e6199408d86ad19b1046e08d88311092029404c807500de01cc0388079101a151442f839b12020b64161908b21fe3f1c88f905304ca0fb401889208ccb21241ab82e9044e3b943158eaf04be097440686850ba2179c16081e911f60a2413386650ec1124e03d849283e7034c0f9871a873b0e741cf881c86f3185483e41f38c6607cc05280a306f20ed43a587e30e12235442e855910ae18f442747e390c620dc05280a3076a029c011811b103e11ec1d087050e0e10b411685b710a22c7c429474b8e96206c1bc863303e6029405183b50fc61c2446a89050ab223dc31e887c8fc7212c037883507360d1c7e4843b24e507ce05280a31a8e0ee40f947df99ca3faa0b5cfa920da059c7fc413782d60a22069c0d30c6621a409b46b1907a099c46143e98c221f8a09bc1370fbe0fa440686b111e60a3447d80a7014a01cc42482670fe6184434e8f3e8fe704dc3ef83e9101a0a3447d884904ce1ac447980a7014a01bc03987f304661a74480868722023f0c14390bc8fe704dc3ef83e9101a0a3447d884904ce1ac44798137051a23ec05380a500e61a7448086870fc5)))) (q (q (ReplayFast.packedGroup 6 0x15c9478e908037037416080571d22006c15d8f9500b6207c7c7405b80b610bc02b80671d21016e00d82b31f060aec7ca80dd00b63e4c354806510723dfa032c0dd0036016c7c982b91f120aec7ca823100ca3e1a02dc01b05663e0c15d80dd00b603847c6882d07de125432d857f083201543648f7e81c3006c1598f8305763e5406e82c10cbe08d47a2405b80ae039c748401b80b6001c0708f8f24663e3402b8e9111d203847c7805b00ae3a4400d881d1f25006e1f680571d22001c06980b50986006c7ca40e180b6037402b8e91000e206c7c980d30d66110c05a8107104a3e5407084c9098e08b47c88f8d021e3de419583331f0e33547c4410f8a562cda083cf930c1e015c74880dd104a041c7ca40dd9f0a03747c980571d22091c43341099086037602b8e91000e034c06e81091f02016c1178f7f0c223e54005810e8213185406ec0d300ae3a440848f8101ba08bc7bf80571d2227047c684bf021f21747c7410980ae12747484107898e4d047c64057820e3e4c0698007021e3e1411c8f8100ae048c7ca800b02123e3a091c1071f26043c7c282391f0209149508f7e821f043c7c780c3020e3e4c0698057000e04f40918f95098602d415d82b71f0249347c14123820e3e4c354812702463de209ec0c3020e3e4c0698057000e18543088f811f2a0aec95f412b80da04f2093c1071f26049c124823d1efe0f047c041279f0e049c7c4812b04660fac7bf412b9f0e3e240838f931f02185419141279f0e043c7c781071f26049c7c086151069049e00380570186041c7c980d302723df415c80b5098621f47ca410f821e3e0411e81391efa3e1c1e481071f26034c02b88250b823e547c481a90b7a3e4403587bc824704e47be82cb0792049c7c3410f820e3e4c084c4371fdd041e0948f79049a3dfc12082551f02235c7c340e19f2a131c7c684c91f2218941f681cd000a001c10981d903c23dfc7c18281107209ac35986c9084e10a433088410a52149429587ab1ef20dec42b40dd800e4d9c0648f8f045e21647bf40cd8bc2148202ccf9300b20954125812a818b031c261888880b33e4c22880dd1f26130c02c809f018603347c080e10189039e9788f8a81c30c5442540c59f0e3a447c080c51ef2001400381170a4615249b08b2b0c1e10d432c8f8b0c06095a066c09f0c421a8202ccf87098613cc277800701ce3e04070860f00b2033415e82b71f123e0c18b91e0819b1a7406680b480b301640628f7881cf001c02d82bb0c4222ac42740e1800e49349b08f831d2201cc15b8057016903767c980dd0c1e094c3108e9126c23e0206ecf9311da001c7c984c3019208ec7c0899108a213bc27980c51ef2016400580cd851a20fc2a6865880cb0ef4431401b88762d22005c0c90ec5001607080051f02054418a800b1f12039c7c8801b000a3e040328f7b004e493410b8f83039e18145a28f7f051e09fc1dd82c51f09006e307861d10a5002e0058f79000a3e0418f801b0c2a108c7c98a2701ba20bc7bf401b800a08647c0400581ce3e4400282b31f060aec7ca82ad1f0a002c7bc82b91f12041c05980cd000e006c7be83c30212148c54b85ae820f01947bd855d0ade31d47c6401b800a0acc7c182bb1f2a02cc0738f9100ca3dec07085230b8e041c8c58f8d0aba31d2002c01b00ca3dec07280e300163de406680271a2634440028e910ec23e543118122800b002c7bc801b019a009c0024107898a41c2002c10700be0c5400288490459006e0738f9100ca3dec014801b0042001c7c784c1016a030c74880e10a4617142d7855d0ade3e341f6805f006e00d4231883d1f163dfc243886f1f25038600580e11ef1039e0058b0d1ef10386066810880cb01947c480e1000e4cfc0a8406580ca3e0400580e71ef103860708f9500ca3e040058f79057a3e24073c31f02a103860328f8108ce48c49af8e9080cb002c7bc81d31f2a019415c8f8902a20c647c3823f047a3e4c7488611230501960e98f9500163de40a080e1019a009c003822d062a0bc4032810f243e039c7c785231f22142c98f41d380163de407080cd004e0aec091d21b045903860a0800b0246038443c82350257219c748412382563e3c09182b900360084003862109863e4c41e80b48257089c0958f850246183c0058f7900ca3e543108f93086e1acc21582cb1f220eec39f412b82563e3c11782391efe2164748412b8282002c00d8021000e03243b1823b01c1048e7c481231f2604ac0a8c00b0eb23de2095c00b1ef20c6411f8f8682473e24005860f1ef20334083800b1ef20c647c3823d23063a42070ced504ca189c36f80e681bb1ce4030400b801603747ca82bb1f020af47c482b71f06478418b812a81bb03747bd800b01c23e141578f8905563e0c1bf82ad1f02074c05980cd005209c40a8865b0cbe15749378f8c81c303847c0800b05723e241598f830a6a0f0c1de8f7d02463e1a29ad20d10c6232a233c61d253e20dc7bf40e18016038447a8f88825704ac7c340e1856a48ec7c1400b81c23e54003800b1f1223cc30b8f8081c30384350860f000e002c7c488f324ce3e02070c8f31f0203847c1800b1f12001c3dc40e191e63e0406e8f7b01c23e5423384bf1f1e187441893371031119e06e8f7b11e63e04070802704fa3e347ca865b08ce15847c884c11f1e) (q (ReplayFast.packedGroup 6 0x132a090c98d0e8e2622077cc6f01c71d1c63940df9412284c31a8a00817315f42d28576807f405c17a812101c6263c84780d102f20e4401f8143152500fe0bc83910242038c4c7908f05ea405c01f80df061e06440c4403f82f20e2c09080e3131e423c80b803f02c6059c8528fcf031602e40e58543022d00fe0bc8391202e0484071898f211e034417a803f061e06444458fce807f05e480b812101c6263c84780d105ea0c0c862803f01dd06267e7803902ce034407741798626405c09080e3131e423c06882f51132050e0c88fcf0072059c07740e381c6050c18982010321050e071839302420e440bc92b1218a48547a740e3a02e3f3c1c9812101c60c3c1768189211e059c82d82f5111d038e10090170726416c0719117045e43848ef89252245038e82d80e303b6167430290e122460c7c80b814320b5038e7e791030506405c1c988ab02ce423c090818901c60c341c5901720b6033c90d83b1100e448a455c28313fa405a1c9d01720b6033c17a90a511560e4c7e748ab91560e4409092b1027d0646090804d0322023a455d01720b6429409082f5062622ac7e7804d0322080404748ab819e0e4e01c816901dd0a760a681870b063a2a0c8c1210172429480b80b71e9e00cc17a819120b6263c84780d102c603ba0c8c0b9016e230a090c393062608040b0901705ea39348fe8f4f024202dc767812920b6033c0778041225a0a7469e41219f9e058480b82f50322223c0a6812120b5227e1c8889984020c4a0c8cfcf202e0bd40b08393111e416c0908d210321223e067888b807203ba444c0c909e51aae355868e8ce71aa433944b389720074259487f811a1a046af45c189fa051c2e0487d80d6095a242c2f1090917be2f781e690f30e342a48543193921be3aa8b5890d70e7c59648678052005c08048638d2e26d21c2c14709f62b041c2420383f2080c016485da3261e6242cc6431311215e69991b090a725448cd815690a3194c803484f82824b3214dc23b11720a6a426ca1b14a22df41a38ad29097313417f48498dae1b3c36e86e3118d210e06f885e885710ac2bc48418aa220fe2a78ca48de31bdc3788ae68e1f387c3818b1480b7031c02d4545886e1512236c46d0e1d20f60648668907303243ec48378b162e42194d1f3065114de2be8536906b12fc5614831898e21aa417c35d1dfd0f1638983c48f37161c3cd47cd8cee1f320c8c19123c520963298ade903f02f482145a98a0a16a2167c38d059d0f1637883c4903b2f0c5e885971799206e05c89c2903328845768a68849315bc12447b98a7a2baa3d5c04f07de127c20c47a5897e23121e8c3d10e6d1d7636a875c8ec31d845368753150d06fe1c782d7037e0f9238ed0af0e3a42921f5c38f07d511862ef8d2d08c2189a3acc759142119560748df689b7177c26d440d8caa10323b1c2271aa91d8671b85571511016e261805a864707f4191475999a21e3a39fc67f071a0b4c6ba473981d614621d7c3af04211c2e8848fd505064472364c6c914862a341a58a288d931b2455c834d16211b261a3834917611aae35486ab0d121a2c4608a7e8d571aac5c9868d06922c12355c8c1150d1aa63548cc10d1a331a354c6890d1632f2347ca2d176919ce6628ccd0d0e332a334c4c309e516ae2d581528bd7179c2f5827c8cc7166c2408661856e1a820e8c05303a118962ef86aa8c470b7c17f461f8ca6351a30bc2570c1b0ae411645f5939a155c3a989ca8b83117c3398662819b19dc06645b58a0a28122b6c1f10f461d9c6cf85f88a9b07c43d187670a4b41642fc4107820e1b7c51a451d81c218a21dac5250a3a0ed41c7819b057a0ee41ad852c8a83190c3208bf68a6b2edc5de83ff17f114b616b83e48a531c4c6524525876a03c46d387a4876b0af40cd83b48a3b066c15e87bd00e20ed47d78cbf0b064aea24ec2df11b9119e1c58e1c881b10347ff442b82ae05740ca8572884f01dc1418ea2884b009c0158c870fca106a1f5c35d19050f061cd83a116ed0ef60c1804b03010e062128c7a86b30d648da437f90fe25ca1bdca3d06f50cde3a38c08800f001c2fa83370c8a18fc65443378bea0cdc65a437b913e29c21b1c5a702a50d5633c888a866f17cc2fa8e30866300ac13a827b056e075a195c36d1c0d0c8e0e0853e85970e4473c831085670e2c5504271872a0602135c22706c50996893910706fe424a124c1951bd508f63748d30846735cc2eb861e84330e3c50642178bce178432c41e18d0213ba0e9c0c92309054696883b4827b099c1c14127828227a2091c9290299043e71c813e8213066c2da410788e21f52073c0bd011d038637086d30675037633f82051ce5016e15e8ba280b3127c6d04057871e0f82017c1930c19006e1c58354800f1474426856d17e5001608686a1098e166a001c003000e3e02001c0051ef2015c748805f0702000c44c8066800b001c7c080050a46015c748852d00b249447c7400780ae223c74840058036026402b8e91000a001c08b805b1f020cdc198802e80b7037400d805700b6016409280ca80b70014003805a81bb00140038117062a015c74881091f0248547bf82190c2a091c7c940658c1e493202dd265022d016630e861500b23e5200dc01b1f02015c748805b1f2a18749b0405b80b63e3c00d8f8100ae3a44991805880b7) (ReplayFast.packedGroup 6 0x3afc2a28092936728f401389b2947f066c5974297852e2cd2519c20701fe0aca192c3250a5128968ca896293a30e341698a4a938b1a24656499985ba2a8a3b4cfad1f421da483743258aaa0c9249ec93d06920d2c51f493d956a0d34512480783360f7a3f4c80703261dc657e830c8c8f30540c345a7836e169a2fdc6bf0bf518fe16e834901d60bf2192cb8b0c7e191c1928a5a8e2b1d1458943258a52153c192469b8ec22664519813d151d0cae21b843b1e9d0c9654f80dd15260c9438988f90e9a274454f8209064a274454f85b30e9e1a6c5ea432593a22a7c10483250c662a7c4e886471b86351433e8c870ea21c544e2832b16f62eac454893d00f60db413d8b2104ce3ef2192c9d1064a2a7c104832a864b274454f8209153e27443a783250b661a6e1b3869a864b191c2d98af704120d9c192469b8c660e2c2ef87c51342345431382d1089729dc1dc43258c66351433e8dc32326321c39883fb0dee0e2c2ef871306160c4c3e286e305b603a40298519145e1e242bc862708961dc4109813507321a6c19281030fd127465b58b8b13a207a454f85df0b661c4c3198647129e1d1465287151626362c3b68675157e4654560c54318e12afe1fd83fd0eae30624e8cb8b153e18cc6e18d450cfa191c55f86331a8a19f43998dc307f616cc389894f0e8a329438a8b1305ba0bf407489d11d652afe323885d11521c4c4a78745142a30644c5807b01d6000a55cc2dd07392ace16f839c955315f42154aa1957a03ac6284a9f8e8a2a7c5f18647196d2a7e320864517e92a6e6ae8a78826b04c409a4a998e26156a54bc40b0ead06b60d68186864f0984193825a952b05041c445b38e9a16ca549c7131a552a2e2c491988b6716cc2948745198618fc2aa8bf494b3142c2b945b38b662962544c2091ff92a1e4a78d4d16f12a06169890294ff19fc8c84a75841607f40164a73844e34b2230cd450e621e7423085ce94e32f7c8d784f08b4f169c2e741b5836a04fa536c35d075a044c19c45938b2632620e5c0a10162072a534c013012529961de80931f5d16ae28285aa835f06bc1ef4a6383ca13722bcc42b01ae15e227fc6eb0e4613fc3724a5f8276049419f4a5d80d2097252dc7451985296629485418a6e191438985550a8129561ad851d85ae0f8a115c3ab04560f8c38682af05621472178c2f11dc529463a68751173d14de3a68d4088e716942b985370fc211cc23b8d64949b0eb405a439d89f203ac1ce452d839214b2525c3731a29292627d8e010639165640e85950b322f12435c395011a163c0c147a18e922f522a0c7450a811a5e5c58e268a832f8c2a08bf4878310541fc439f8d2a1a5c05a439b87362aa41cd83c1162d0e6e435839b073e2b2222fc2df04ce117a055c6eb0155117e22f84fd028e352c2b346138f42184c6f64a0582fa132a247ca05091e122c2448fca891f44ac2478fcc940b3f3c899848d225927462a28c14893b46e47d741b183e21272057c39513a1028e05180af0162064c0c68a05036212b48014a47832636fa3c5c2d70f15139605d809480030004272450b8002142a101c0010405016e000805a859700041654425800210920d8c00103610df6000837c9487000491948478002211a520c00115e9002e000800a838300040e0478b80021e2a51ec0011e2106b600081ac8b5300042d44a2f80023a22516c0011cf1139e00084e69453000473a47e580021f92042c00101091ef600087bc8f7f00043df40b5800202d2270c00109c100b6000802c944700048b34a21a04614ac7f24a1b9f3a3fa2506c0010fc2002c4814a05800202c47cb81b0940736546e04a018d02354a4fec5d71a1527b62f38a46939b0e3c2c78f0c913f0e3416989cd113d277e0e385ce93a31a0404682a6939b04c41f249cba29a451c2b09098812f025c454804d019921d60f8887493932efc70b8be0936b1b940bec00102f926ce0008e0a8647000419149a7886a43b24d0c369071607ca4cfc67d12fd264633c897f8b0e2a62481c38f248503c627c852e800303c400087530e92240a4b8c4010ba61d624b6c5d31bbd03c62ab80f092d319fc497495d85ba33c24a0c78f0c6a174c668493fa1661874865493b86320c5c826418b831643aa2fbc5d30c6a17da496c62d000d15161b982d71259063e2a2818f1ee524b60e283e4909308d46b842b5856a2122494c0b3077124965ad874d16b114fe369853e8fbf44f489c905f1cce3d4a0b5c16b0fbd248e5ee8cb117de331a0b5c16b02d2058c7cf430f94b20c3c53242cf89020b3a490c72f07c9247e03d8002920b0a047d948fd8836105c47dc67d1a89212e39c80eb109523e647c8b730e9a2dd247cc7510eaa2fca47bcd17120123d68538fd102ca42421abc35719b11bc637a86f089cb459c27248f399721d1c65a48ed8aaa3272474c7450e9a3062285c50b0a1200b2164c3c3059123761c683e491af1784465c8630cc5231e34c87990a41231649e874d0ea624ec49f48c38ca621a2460c4af138522ae6488c5f0b2e32da44cc3db0b41223e2e284ea91171d04638433b8b3a1f0419d4309887a0c22403c19312a10e4e5628af308462b8204ec09d016213ca187ca730b32296a181c5950b262f2a0c8d14f221e197c8a3418b863641920c4c92d0e8e24aa0bcd1410c3a43920a1c5ed08f2))) (q (ReplayFast.packedGroup 6 0xe2c0c887ef0dba211417a8a991a2a26844cf82af106e0ad411d820707760ee42258ac50b4e47345c581f7074a14ec4aa831b069d07de0fb92151c6507de1a7832b0636165401a81cf03ed1656823903d0cbe4102195d2150b29081e1578f9707710646104801b0e26286410082070036089419289a7033a0da4389838b07761bb417a855b1342167c609830701ea064420a87ad03fe25fc2c384a70b9e3fd4388862f062a0d3a0c8c38b0e26156c1128325134e1bb40c88b8a85330a64273868283230674086818f05321a0c24c832b086a06424d3c713044a19624b9c38b1496156a4a4ca130ea627da0ffca4107de07fc20d481d9e3210c478a444b857a112a2cac43921690c0e2ca881d06062f624a2cbc117c62eec6f38bd091eb1d1c3a98bd88b3f0c3441b813e806710e44d34031806600c400142e985d21c2452f403f8b3e00fa1d2c3a51e4d216e12f860d07b90d662ab8358831f216c0c748eb886a390a44fc61707b90ca619483dc8fd30e2c126870382660c4a1acc38b0a8a02741ac8247108a0c4c597813486b302741c583e507ba04c41ac870280370eec00d82f506a50cae7b78f3d0cbe3dda16ad15d2222197c8a942cf8e8e306a153cc6118fa166465c428b98de32242cc8ccc841f0cac107428993a623ac7a7423d955a2f52107cf53087244e2106c6890d0e31a20facc5902bf1d24638410b8ea6315207fc7471629038e3a38c62807f2ebc5fa401b8036155c34b801b007e155c11e82890bbe3c942ab89a107160da468a82c1038e2a5c07480ff02660f1c4cf90550216057c071410b82160da41c581f50cfe08341078c871fda0a9a0afc4f90a261e3c0af87471836285c709807b05150a2669582891bf640d2144c4f901c508f61b481c70b7219cc08681a9215500fe2ab89a107320e2c1b48d15038e2fcc4c4890118de311454b84f901d203d407f81330a260f1c3c787890cda057c3eb9203199a1bec3b8803f196a08f43428a7700163fd43a185cf0b3215f4644423d92020df41c583691a2a3334160820f142608f45d381e905122db211eca13162204f45b6420f86d20e2c0fa867f041a083c16a823d082e0fbc4608c87059d00fe200803f110e0b6c0f48c0c8ee331bc5f984231981006e00d855a82cf133c60b403f8baa373200dc369071600fc5d3801b0fd221a201fc369007e059c3ed864b0c66227c3a98770913f2abc4a44167807e059c4b747718e8e25ca0b3c10d007e0da41c58167174a04d423383dd062604941478771156a1c747364167821a00fc1b4838b15862b1455a81670e3a44fc89d84d5128a165c4a6471d8d0e49da0b3c88917ca0f9201fcda706d20e2c086871d172e00fc5d2813507ba0c4c80d8b0f0ee23f540b39094807f1c74086803e8fd304c48ea403f972e2b143ef803f03671d1c5ec403f86d20e2c01f83e515462224099913b08723d5201fc369036604c409c81c50e063d5421c803e8fbf325c62c842317a91f763a48cc28e3b0da41c587dd157e2b0c086836907161fa4562871d08f61b5c606830d026204cc08f83e511122c3c3ef88f50656167c735471d8c662b141c583690fd22b0c0868a3300f2227c2a289b3011e13cc014871d10be13542cf9061212a4a3489f47dd95860da41c587dd0dae1c64606830d026204cc08f813507ca1fa45628889161e1f7c47a832b17ea165c5e347dd86d211ec41287dc93a710e42188f4a8fbb04341b4838b146601e444f89b3005609ec4e981350fb9274e1b4889f155a28cc1c58545011e18cc56187e9158a13cc4e9871c955b1d245fa49d386d2227c319838b155a0f5c4e98ac715d21d2427c8c70958f1d2465b49d393a6311c5ca870a958b02cc94d4ac386d20e2c4948abf826a0f7418683130dae3862494c19b1252042255ac94912c6108c4be4aad87ca23d412985bd0a291c7601f8aad02621c72557c97712c6343c4ac4aada11e05947e74aa38716119c1f28a9786261fa4587880c93d727ac321863d194d1c0e49484f289d30da46d385570c6615241c5813107ca091c3f7884505b627ac5858c6b197632bc61f87030ba6100427c84e893d71d4c62b8c29192a25c464749a58802378c508499197a61d4c5f647ff99361d2466445859ada17da1c8c58517e10c2e39189a4841f0e4410787ff041a07d418580ff13210c461a68aae859701cc03782a6841f08343408311041e1b84556420f841a1ffc18882cb0dc2083a3b8c9510ee1269633f86e91a71255e3918d3892ab3d347aa865f1e61250e4aa89570846250a4d1c555171526462058a2c8d7b0bec35e87169087268c8d889a4855b0ab411645a78afa169a387c6f50e1d109601184248fcb210c3f2496b8e422642236c58108d9210e2f18a96906f0cbc42145018a0220da119c68d0465109e1608426884b0054212493d927a27aa333c0af0cce25aa544d131086244e23e2c64d1b850db633e85b0859b2dac4e8852884fb0aa415382cd04f908963898aa30c9a08246a2873315120db43e2831317d634b41128ab514ee0ee44d08ca4956b1934696822517d62e6c963813108c12a8e420874d0a52150c19287130aaa1d145c588ff1a5631c46878cb6953f348c01649b386da28b44d94a5b8386162475980d71f5d28f6087858f147903f607e858d04e1043e1c783730376043a51ec1bb071e) (q (ReplayFast.packedGroup 6 0x18661ae8d148b831c4c176830b03fe150c3f491930e8a0574454885d038e1f540248ec11f721d34120876911fe23a46388cc316de322c30e86190b811fa6176885d06161fa402487d5838e1f523f4d193190e105c51783f115511f561ad82571e8e04fa38ac1c71fbd1c4623c825683ff07fc294469b871e255a0ffc54f03fd18fe03580b483ff19dc39086e91516033418581ff05a60ba61ad838d0552206c1f241ff8cee1c843748a8b0bc20334146830b104e39cc643835b08f207fc13a82e905a2012412b430b85da0c2c225c44b0692265a185c30b08971d3438a430b8e26329431f85890dd21a6c33f830b0e222dac74291910032112c3b7c2d302591c4634d88330c7d0c2e185869b8c4e0bb437b87170e2218fc5b5838f038616243e5874d0ef21a6c3bc876719d203a40c081411cb24b344f48cc904ce2852388c6770c7e1ba43908a8b16d50c2e31f839506151c0e07588db17d21c5a31fc5290aaa1b5c176874d0e8a311c60c898b16262a3c5fa83fd0c7d1b5e389883e8d071d1438b8b1306922a3a32fcbd909a230221a8c74f0e9a0d441a48a6e85d3464c64384170a160ba21aac47106aa198c1a9865b898612ca317cc39183e108c5de46278c661e7419246138e4226d21c8d2b1072117d62f386308b4f184c66e4297809a0a5a2cfc74d16cd165618391308af3116c3c8453b8eaa2aea274c58f10fd12d67538bf688ff15e423f8dc901622bf42ba4307860e27220ffc275016607fa23cc21f044609d2112c225182d11be7d38fd90005119e1f98d3e87f313242e743d590fa02d21e0c4c90cc50d8e1b180b4874b179c4318b9d0b350c0e18185fc87231cd439984bd097602740618a4286e3358425d410982122e545d943678bda0cc41474359a58e11621a9c09f01421a821a7cecf1d8d04266238acb188500ce144810900650cae2ab88d8861b31143448c48831f063c1304307860e0c3461a4303910e248a176c2ed06060c4e2ab8b78855b0984156825c856f19e43ea82b709010c361fe8401181d0c1e1ff840117f507ee60381fa8413082461e416d8e4205b2181c8d905db006c2aa801b0ab2329213ac27506d50ba623c8aa8856b1c84086812d048e09140ce42b3994a195c6a3428f88de1f5211ec687138908962018c4484131d24613401b8412150c00d420f8cbe3f52104cca50a92006a103c5611edd080621c90ae83af218421a8fa70006075c0b28ff283ff346c33141d7886a400207dc0290835006e07d836703ae006c1c58313048a0b9a07dc0fb0035028e0cd80a283af075c00d41fb97e62ee42698bd683ef16342c7841480b70f9402d83dc83af06ec07d82b48037210400d41359f2e04d20c7c62104ad03fe07f8b1082fb0e9479041098636390c21a88a6807f00fc1c8401b87160d9c00d81090e05050e16983e48213006c1228367071607dc10340f58c2a184487340798c2a1844797401b81ea2e9c60682eb06ce0e2c00d89731b4e227a00dca3301ea2e9c03c8c0d145a0bac17686e106ce006c16b82d31d1e075c0a1810904ba0cac34b855b12d626841008f97031d042600d8a3301ea303417682eb05a63a3c0eb81090cb21b841598ba70262047c2ad817d1341075e0668a2f0f2105f61698e8f12d616e411d836707760bd4326869702862cbc7cb8289044a06a4478410981ea0acc08f813104760b4c51982d7011e0d9c60682eb1d1e2e9c03c8a2d05da1b84371801b05ea0d646d388250aae119c084814307f211d43b74143882a28bc3ea41098e2603a41dd81d70996050c20a845b08ea04241ea85f511a20c0c4008353218e0a1488240f583f60d9c1c581ff01ea34540be855a840317b415c860d016a0e7c23a862703ae1b541e0417d9a8e369c42d413589de130c52180a7140903d6104813505ae07fc519801b0716156c50c896b056a105407a8307023e080403c89b30d2e063c0be84ef098611d414784ca84030b4411782d714660d9c1c58a6d067e1d746c486d3096a26cc05a847507f104d616b81ff041228cc1b3801b0cb60e2c6a3855708f601e436a86d70da626cc18683e701d204d4107820107f21054243867903ae2c1c3de830300ce08f2100c3990401083e00d8557071628cc0ff8d4700f226cc17483670e260eec17a8353041d0ba6275883d03ad07fe1b3838b048e34540ff855a847b11947b6420188b611e418188d1047a1d1c596894d17820e145e841ff80360e2c5198247069e08d41748079136617b4014820106ce0f741ac87131a2a18cc0fd820902620dc4371860509d210540ff87d489d30d9c00d85ed041207a41dd82f507f211e423783d5047a1d1c4a243d586a60a221d2c43921c10dae00285a0856f0adc13a434f87160dac1f2432b86d611ec36b87ee863f014c20d42b586d20e2c2cf83de844b00cc1a7831b11d5026e04d880b20ba0c7c87141f786d20e2c3f4847b02661b5c1b8401b8036155c112401b8ab60ad41b3801b0fb620940fb403380660f5215ac01b056a155c47f42b587160ad41b383130036156c41284e913210ad600d838b048e0d9c68a88cc844b006c47f41f7932227ac3ff4191958a02748e384f28037006c0c8836907161c0c1b4871307160914103419186d2006c1c581910fde211417581f7044a098412e82d10459081e68a855a83ef006c4d385f306d2) (ReplayFast.packedGroup 6 0x32fc4e881c70fda3f5c10888b302d5041e05c822b04d615642a481070ea61d1c46f426b859a02e448080b9059a225a115c0b903f60b346d3883a83f723642ab8357017106ce2ab8356820f23bc45a842310ed02e60d98543068a0b3442081b304d602e44e885570aaa0b3417681070be6001c4a7869706b207c437f89a51c45041e1bc8bbe8173150c386822705e229b42f981fb038e155c69580b90c6608ac08380a10626137c2c385cf099218aa189c633038e274417685f3082a0c1c14c815706260254237869914ba0402083c78b189e02d205cc5570be6089c53681fb0e1a18d405c8c25020e389c1becae911fd08a62c381c70f1616dc38a85cf0756139a083c5a50bea16dc3cd839e8173071c1138a6d0e1a0bc41be815713a20bb4391846d01721e2c31f86190e2a248440187330756041c378869f04521fe21bec1c7120608641c786f705a21e2c1be84e70b4a1f847fa86308c6b1c3411382f114da17cc0fd8557038e274417683070532055c31a863f017230942d2894f0d2e23fc687903f17f916962f386950c6102e62be85a51aee02e231fca6d0f161c5412b83ab0c7d18d62f98307082a07a434c8d7f08de1a5c4d28964853327440df829907ed0de661d842318410d664e789e112e22822189c85912950ace5468635150509ae18981b391b20acc0d941fb80da0bb438682270d060de42a0865114da0b5c16881fb1c1a09ac6e883588dff2fdc6398cc50c7226920d9c1b30a9232922e9c38f03761bda0d9c87d10fe174c3a981b30c171d1c64c45d390fe21f41768759192e31645378bd516b2174c27c86ff0802182a3acc87f11b221f46528d470c661d643ee487f90822e0a3ffc749188d06ce0d987ff0e8e31723accaad08021d6243ec8d91b4e32923acc7530e921d62431c04d01cd1d662e98bf50eb231c2265d0cd087220720fdc5e70995059e0fd8ca102ce2fca25ac4b519890de632883788fab089c6c442cd85da0b32314c74d0b3b34ac4c58c7115662dba028c0510421132e38682270ca20e7c314447388d6298a166c2cd0b661b5c29485550a861d14389894f07661c4c0f8874d1a561a5c4d28c7085330e3c68a82d10a5a02d42c482190e4611cc2d286cd0daa1b7c3f0880109be12fc14c834f0996167430281db1ae20972378c55509ce365c8c445eb8bd622e475746838e1a089c1788a8504061502322c011004a106c51d45e98092106a044c41b063e0222151c21103b60a8a2b6c15316d511862aa835087830f0424043519736054e17680a3814619144d18528814719042f4834501462a041a840a38c820d441c780a30bd20d1410c81bb0a5a11840c988428147028c2a7835081470d442f483450c82150c37885551716240c10c81c30b1e0e3c4218a47014603a40a9874d0d061f2c3bb856d0fa9054e59791770336054a1a8c3510bd1210e4fc83de8adb1ddc1a4856d108505be2c784b102dd214e3688ace8def03e404445e98e2632944e889970bd21f2c2a683b28bd31d1438b86f70bd226c241bc2d305cf0e3c1b982e68cab0c7432a82e487ef11841fb91b88c830bb42258640906718747dd4641906e20cc32087450e9e328a422c1f1157120de4198645134520ce1768713194a153c17445e983e217a23eaca671b32294a3bac2df13310e5e43c83968697100c28b431186960d24188434b94720d2c50f44e596d613942944541844e20da272c1ff0aaa14dc2a0854f0eea13944e8883289cb274427287d4906707fc20a87450e9a23a41d9898b0a6a20ca41bc06d204d20ce0f8807b1f691f564e8900b080a1f520e4c1c914a91dd62a08ba7132d15060ff85410a9e1dd2410c06d10411dd6176877503fe20cc3ba8825069227443a68adb15a224ac4d6840301d607c43d4885490671d3454d482585da265a3bac1ff10661dd43a688248eeb07fc41989d10e9a1d146238c1913162854201877490670bb453e874d1c7a294c5018a4e904b30cc38189769043030c27747ef85da0ba2191c01506451c3e33b87ee8bdb148c387428f8bda0a3a0cec72102a202c41d882271cc2242c11c823b033a0c94368920f08f60e643398e6490370dcc51e480b9042214a0d6cdbb03590a7e176829e900332fc50647ff8c8625c2191c02306451fbe05988d6853708d414d42338df208ca3f4c18701ae3a2a1b1ccbf0b1211cc1b1436986d234523bac0eb11c1179620185fc8bc728bc52c400f89fa003a2e0c0b30ee907fe0ff8b6a8abf0e3c1ae82e6893b155429441ff83fe14a223fc68b130d07fe2aa81fe87ef29a41fb4461838616241c78a6488bf397c46341ff8e2607fc652430b8e1a193453941ff83fe11fa174c7450e26117a0ffc1ff06161c3417481c70c9a36b416892c708c111fe29485430e8a1d346618c7108462fd222fc74d129e34ac381898a86531ca419442e986160ba422f864d1fc50ba636b82e8869f04cc1a742e985d214a222fc35b06150ba618585c105d10fde0e1858914b61272174c30b0fd20ba40ff830b0a421b8436985e507ee0e3415088b91cfa22721fbc30b03fe0fdc2a187130e9a1d1454388ff076623a44c58b6f1916117c63843f786160d6c174855f03fe148437086d30bc61b7c2be83f708fe263c19f82410fa90ba618582e90b830e3c30c42e98616170433f82e88b830c2c2e087e98e66))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c1b981c900da10bc0348253048a0efc0c780b105ae0384091829905c6055417484b10cfa0f7c562842d014a001c54442e9871e0b441698373039201b4217806904a609141df818f01620b5c0dd823902460a6417483de831740bc49d818a85d3163c1c7885305e22cba14cc13303760e3c1a78ecf0e621c9c396858d0b1215a476083df169e0a74013802901ca298c2f886e50a6216b2091c1bb071e04cc091418f86e606ec0c78289826620a213ac5b90349038626080e104322222070c19b0f7e32fc070406d839206ec1b982d700ce075c34b806d1e060fb41328f0b16923c24123823b03733bdc0dc8ef884d709ac1298239048a03d486490e503724502135cf550c2218747a9823b1e4109960dd8c8504531ef403783b4842f14cc10b418f871e063a10bc1170f5e004c40d41d782c227620e4c1bb06e60e3c03a84c5031f201c3c541219622028c57f41138aba16b2070c071014e021427840cb8f160f52026c0e107560d6c176855713a2071c0268023002201d465f828d0422032c0898a630cf2139438d4113851a029c04c807500de00940088073014a46043dd85410cf2106427784e5091e2242065c0a700ea01cc16687bb14c501360e389d101c20eb41d5835b009a032c1668c7f14c6044c2e784c90f7a01ac3dd86a1173a063a089ca63098602d40358353074a063a065c04d0aae03841d683ab06b60bb4052854f0196002c27384e110260a64089870d0bce0bda089c415000e1964174859481970d6c070854f075a1e2c16b804d038e27442ab83ab05da02940658a63073e132413288010aaa161c2be8095234e0484003836f0cb2044c84981651fa504862f7827481970d6c070854f075a0b5c02681c713a2155c17680a50e6219dc33c826b0aaa0fdc20a8095234e123c0e48129023e0a244069283177101360e380e1075a0eac1ad804d0e621ccc166852d04521e2a026c1c701c20eb41d5835b024231fc49083f9065e0cd41998111022a075c2e78129098a16dc2b58257016a184c02680ca83af0fe40708335075a04842aa81c706b62484390832f16ae0444199855f131e0bb44e885570756029425f84e70e7a208478d847d04ae18cc10b84ff14ea1a643f182e903ad0fe607083ad024215540e3835b18fe157c4e883ab05da0fe425f84e7148601ac09f854f111e2bf4433847d0aea1b7c8b685f487f3173c2a184c50b6e02d4238806b0196402c09f4121838e27442ab80e1075a0eac1ad82ed05ae1e2c521854f08ee13142358475098e1f848d385430aaa02543fe8121039217846d688ad048e09d20e4c0a5082a072418383a98b660ba20e4c0a5062a42348f690568243029439083350222047c4f6850d101a1e7c2f08113800e0ba409040e186b607244f281f3038e1c54399873505a2038423c81130f1609945318229948608a2132c00b07f1038617680a500e2008c039801100de01d4069828d0b360844070823b04ca0ea43f8447986b6355475b876308f11bfe3e681da8def46fc36246978d2e1a8c2ab88f48de3099c354c7d106391a8e34b869f97ea155c3d046958ca62772341c2dd1095197e2ef864d06da07fa32dc03100c118fe0378075097118d67a6862b9ea215847754629814a24f20edc1db05da08422f7c7910e1e2e722cec1f10b391036374840c8b3b0bb4515450b8862136226fc2c709b209fc2438ece81f7004c07d440d8cfa45ba1b7c659000e42a21abc4c30d4107f620681fe83673f0409040b9804e004c10840a585da029405c81b303f902e605281fd09be230c1ab40a5814a07f41b78da70172239447340a586de07f41468dad014e029434f436f83fa17bc146859d197e071c285854f1a2e00840088101014e0294351806f00e2205c48488a30d520dbc3f645ef8b3a07f405c88e30aaa21c4211854311611676652850b83fa02e4384861f0fd615244718871084622c20fec2ed03f90f161cc8018829f1ba40a7434d8e8e197a0fec34d0aae07f44e88b78869b329446181fd0172137c2ab89d1045708ac528881485ef089c31842b58986198a115c34d196908a626285ce83fb07f45b5822a83fb17bc2a1862b0bde0d1411585b3061608a44818219037e06bc16882b503fe0fdc10581fd0a160d8a15ac78b05a20e3c374867d029e139c8ba82b50fc216c4262823b04a6020a114c5ef045618ac11481ff03d2153c3898a870e8a18a2114c5ef0c560c2c114822b0a9e0f143898a870e8a1d34695859d11fe262c6618c7109f22adc17b89fc8c5702e429b822a83af1a5c0eb81208c33023c009804d0fc909d62f08275019908ae2f7854304550b3e1678c16845708ac2aa85ee845717bc115861886ab1c8433b8a8a8457155c18587710e8e12d2114c67d0b0e1784115835508f229b411446198bde155c05c88f2869b29e41a68b9e8beb11e43ae45ef8bde32920a7c58f029d09d664382748aa70f7c09285528827102c2098a288bdf02e446189388b4b1a2c65944df817224e21ebca2f09710dc61b884ea86f3368c867435996e21d1c5b643138e9227ca0a1c38d02850286050846b0cb6298a166c73307c909ae1eb8eb10f1508ae33c80a108d6137c25941af871e0eb40d741dd8e420bbc10f81dd182217ba0fdc66d10a9041e20085f6817302e403780210022008c03882ed059a17cc0fd81070aae) (q (ReplayFast.packedGroup 6 0x116020909f01aa437406e90e1008a1314031404581ba438406a90dd008a148c21887b4808b0544020803f1be2059c79084051d9e0e5402285c304e239742b78dd4808b059c7908ecf04fe10140b0804501ba43840a88041213e00fc806824920f609c406885830b5e47340cd90db247a43443358ba921ce435c35782c882cf037487080d51df643720a8c041213e037487080d521ba018e87185bd034a06a40b084051e4210fc03140d98aba49ba020c0d50272228401f80d5201a04e479090dd0082018206ac03f201a03547db8171007205a484f81391e4205f432d40d582a210bc06c80d482a3013c05b849f012230541f78df3082e25a43d540d9809e02dc24f8c1507de113c20b87ab0a9e154410280dd03fe059c870403981b20674870803f201a113c09c909f034e437c6a8815121c216e42de90e3049241ec01c81cd899e134c3514039807e403401c9268834f00e49b6419da1c200f486e4185807e4034217844f02ef16ec790415182a210bc22792731e4105460a890e102e3125406e415182a23c8429e817082a30544939417195d63edc1f78049082e121c01f900d027235bc84f415187de133401f900d085e05f402487b9027214f420b8fb702a2427a00fc03f201a007c0a8c4871add007e82481512092225400f4151807e3a04806412d9d02412206ec4bf016e0374790845309dd037601f91fd2019035e01f900d090e126c6b78fb6817f0ac415e819d21ad014e870805304a609342dc8e4901ba438c06b8151025a193405f412d8b72198486b90b321a20a0426b8487082a07fc3298601139e04b41504151a1ae054487040d7a1ae4384264815080a7438487284371c92014c1f380d701ba438c26481cc81bb14ac0d340d7a1c2439421b80d3016e16e435186a70d66439c86b82b1048a02d406b879d14ed035e21b80bf9b6a1052029c0490836439487086a30d4e1acc87390d7048a23f43ce810c807f00fc0998f210b72014c870817d1b6a3bec86e80dd016e270c9398fb680a705c401f80dd02663c842e685cb0b8a427c871817721ba014c40f851f1f6e047c2a18557209214ac72480d708762ac48c98c8721ca00942f1818f09ca057405f896482ef04cc9788f2082e3155401f40dd81ba3edc0bb817081bb03740b8d09f007e058413a40dd826600fc2e680d99e4205f4939403f826600fc21780d580ce3c8201fc03f21ba04cc790803700c2228401fc0b701b246140c281710816036425384a5092a12a40e880d5023e412405b81331e42156c01f805307f603a46f88df321c614ac724843b21ca192c38c85ff0e6e13cc04e84c301ba077c873810904ca119c599857684cb1b8c16d82eb0ae60bf41874171830a036424a90df07da129c252848703a2035408f904902663c842ad803f00a637c46f9831f04ca438c2958e490876439438c873707e60c14080817116be41ea132c0d9016e461206cc185090e074406a811f209204cc790855b21c205f4776852b21c6036418f83ef085a437c06dc55d10e50366870855b0d3e036430180da830b04cc79081d101aa047c824855b09d643840be8eed0a56438c34f80d9031e036e6ab90b281b3439435986a721ae439c15884c9164e1c143c340d58a4604cc79080d5023e412477684eb21c1035679080d521c2035e79084a9245a3eda06ac5231dda061201fc0d52092035c83d803f0a4609ba01fc1d101f603648c980d52092035c06d8df11be6156c0998f21007e397c2ff847a807f1c64872843b1c9214ac87185ad146a00fc08690e681b303640e88df11be6177c2838e5f0e0a156a114cefb1e41074628f90dd02663c844509300839b2d2487340b7816e01ac7904165a1ae427c86d83e3126d02de05b806682a3439c35786a2817f059483d40b7885e0734870817d018202dc05f8431086e435c7db909f21ba054487241a7825241220a8c049034e121c24590df07de054420b851f2019069e432824d216505460a881a70c0642ca0e6c0bd01863edc9168f20833b265486d4185823e41220a8c41903a2121c6b7900c828b356c6ac8736826f04dc1904127830a098c093412d871a23e206ec46b028a204a02cc67f0db61c8436886d90dba1c8c39480dd040a401c08681c9025a006402c82a904fa0a6c1298251039a0e1c15f83c7062e0852096c6dd0da21dbc096815107620674128891a842f1ba41aa420184c615e42b341d7998a1d1c66041c98dd2148439286e48373043415d83db06d5063e301841482df029450e4155814a0c445308ae5068e2e22091c2b314f5038628d841a8157029454d8cb480db06ec1b982d705a201b421780e103ae02ac129851506e602ac12981bb05a60e3c1ef819b014a085c036842f05a20b5c070822903ae08ec1238123087240e4858909d21420c6c30e906a82470dcc055825303760e3c1ef82d70452075c11d824703723c2a055c1d703760dcc09180ab2151048e16882d706e606ec036842f01c2075c0aa838f024610ec21b8f0481570b4416b8373037601b421780e103ae05541008f09025204cc055903b200a259c856415585ae0dcc132412387be02ae168806d05ae0dcc0dd842f00d2094c144824505a607241df818f0162048c14c8155071e04cc17180b123760b5c16891b909ea0d8c2d48ac510d2156c0b780aa82ab0e3c09981bb05a2) (ReplayFast.packedGroup 6 0x266c3d989c686af33cc1aad2151b9d0d3e373854319490d3637386ed014a028c0a9868b03090d061a0868d0d0e32da11ecca7047a32a21a3c47f13050d062d28cae866b339c30e8d0c81eb03d48654333996a2624715839c833f25048ca40419d46067c4828fc4807f00fc020432f84aa094c1f14323871e1fa47d7413580da0b9a03cc079026900fe308803e86233b2475e87411d89042e085831103ad042e2ab810b18cd0c463a68c66861f0d9417840f7a09e03dc5bf40cf8ece0c74074858f0ef20e3c2068eb30386127c1e2865480b3161c02c80ce86131d1459d43058e2632942a1874d0b6602947208716825b0c144dd855702590c164de874d13750c0e374845e85f71b2c3748d7085ef0d4c086835709861e944654201a4061e5c0a3820113d10bae32688ac85d3217c09f42e38e920a2a168c74705150b2617685571a3d0a2e5b08c8d0aae0e020cfcea3084e0a1485f41838dfe279a09acf2d0c3a3dda07bc557033d015e5b6854f0aaa015c00d88b680af1f840e1838f0b12311402b80e9133a06040a085430aaa31bc3518f9909f203dc09a82e50ef61dfc3c686911b8e305c8bb8e5b030504d61cc83eb16220e8466640f780ee13342568dab182d015e62287e103860e3c09a8219068a2db402b831d10ae2c443b28c89240603dc4278ccc826b04d45b6418399120a2c2b24135826a22dc2aa801a826b04d42a78c44826b015c17a8399026a32248d888570f121e4c1a292030d261e143118a811c56284c65a8267042e331a09ac3990fc2070c1c780f70282064c4088345108503de2c481830aee15547cc40578fc2070c2c48901014a03dc29c8c4510ae322473b85ab163212fc0a0881107321e2c02b40f7814a0c743b686750eca480c3cb82c905a2070c2a58c6f0fc20e3c2c4890107320eb41d582e50f0a139c0a08263182e06040c183bd07b203dc05e813519120a2c6408cc685a30d6c10c42c998de2c6c62242bf93122614344898c857b023475942b381d202ba14dc3250e2d0a6689090a3078644520a8c71305da1d3c0a84291816611ca146c74f05da1c4c68f815103e22e6c0a985b30a9a1f2c2d980a50e2e1af435c8cf4851347241f1427587562932138c4cb086a2072137c67b0e4224ba05bc28d016d09ae17d8d1e84cb387c2f68c72829727840a989da8123023c0488879029508a63a9834c8437129c27542058e9226040758c3c83ef1d2462c41e185a627ea0efc055053d07463bb8acd232a257a0e0c1d7014a054c31441a99352054c4d741a78ec20c9466e41a5814a0d7c1e3419f8ea601120cec2dd10e903861f880e0832b02944264185814a1a3a0bec38b06d105e6013832282ef029440c41758be60c0a0b8c0a50d55059e381804482cb0b4c39f820517cd0566052837a82a302940a9837a825b1d4c083c925020e21bc58e41078a922cfc2ac855102a22ca402287190c9e04b45aa878f0cda194c5a9810716b105462ac83770fb62d5459f8423165104b62ac8b29008a284434a8b52824f049c4a38974824f18e431e8976824720cc7ee41139a1203f621a8e6e81eb3a9486340dd81ea05e206dc6e90c49035e37d84f91bf90356176894e803f060c1de80bd003d03462b8845c819f1ba453f40a38e26029405186c8817f029436440af8b1e0e540468127015d02de0118073002201d4108867b0b35018e01580170421014e31d8122808b30ac6174041a1ea18748ad403f8c2a43da004c009213e04940208045007e04b480640459e424124004909f0a56438c022842f0b7e05f2022c03f0b764032020c0090272427a00fc4ad03c22bba004c009007e403400f9049007314ac740401f807e403409491fd1e4100268718009003e438401c817d086e3edc872825321ae010486d84b721ce0f34953404191aa135498c401fa1c6010405b88ae8013438c01f900d02ee01140318041016e007c01c8fb700a602fc0b089c3090e002486f80db0b59014e2a78052817f007c01c8fb721c20104022805d00c6002486f819f019e41ec0ca80bf0992439c06890d704d649b2068c6af09bd02fe037805d0012437c1f680b70b5e02d42ae81a508c610a405f84d304d6137c86b40cf80de02dc0948049007e050406789c3012609c407e81f72326156c0e08850819f438401f900d2092033c02e800921be121c25780d524da034425b90db02ca48f414890d081ab121c0a090e100ba002486f83ed007e06041c780d501a210a206ac4b721b60ce41cd40d1a1ce09ac49a90d6807300fc80681690071007e05b80450252010426085c509da12a400f8fb6808b002486f83ed0082018c86e804521ba002486f85b90b8a438424484d6808b002486f80b7008a438426084ed090e044c231406380122d8c86f4041830a4374020845308a23c8498190e480834374870804108ae08a2022c1130681010686e90e508b2002486f90e10082086c85940418012437c184824521ad00260048fb70082427c01f900d02d200e406b80dc8013010484f804509364384243803f201a035486e800920f6058c21884d90ea60692004c045094612846f88df302ea034403181950ade011424d90e101aa4374218815920922cf40044063808a126c87080d521ba10c4020909f090e018a068c0450936438406a90dd0862010484f8487098a018e87185bd09ad))) (q (ReplayFast.packedGroup 6 0x8d4261802300ea016c0478cf301334c0c728408f8dd21b9c37586ed045605bc200808991da1a5a02dc00b0e5e016a03ec00b0e5e00ec68a8a7080771ba437386eb0dda01f2011c3fb0e5a1ba439786e70dd61cac37684bb004608b43078077015a00ec34b855514e201f6115816f0806065203bd30d1a1100ee67989c11c8d008e1fd872d0e5612ec37486e7014a089c7288d291c8e12346054011817e190c115400b80160044319808e8017004404c800b00460da434b86e90dd61bb411c822f015a338c21b841501f63404254883d0b9a333c2dc8cdf007601f46a881610f32334a008c0110476004400582391a110046005802306d21a5c1a786e90dce1bb400880771a12093c72880a501120b4c0a58423038227ea044c3690d2e0d3c37386ed0112055203bc3690dd21b9c32c40118132002c011801106d20d3c39686e90dce1bac0c3825104a633cc67380a503320b4c16b81a906360c5c66b8cf702fe1ef403b4199814a002c1b486970dd21b9c37586ed017e08ac0b7840119f603ec3a6853b014a002c1a7831b062e335c42f8cf6830f1b2c363862c8133061c00583690d2e1bac04c823b045e08e411b8d0919e602b40528425055902660c383690dd21b9c0038099049e094c0c380230dd21b9c3768e8d1c0a394430e86290382078204cc18700160da437486cb0dce1cac0cc8099090206b432c8d08835b002c1b486970dd21bac21b80ad06c6340204cc00b01320c9467982511a1106660c3800b0dce0cd40eb418786d21b1c3738d9104760bea07ec349132500ce3738b78801703f412383690d2e10e407683690d2e10d421c80fd04a2091c319801105821ba437386eb0dda1d7c342800b1f2e48b401982d3028a08ac05f816f0d6e2b343db41459c8a12a469440fd80ba0da434b86e90dd6009420a80fd0c6e12a49168d3a81fb0da401bc43b0d2d009602e80ad01f9008e1b486970dd21bac376827f0046018c1228d97048e044a011c27f004600cc0124035806e00d46eb40338066032400883690d2e1cbc0a282510ebe0ac40058839098620f40db83df258e1f9c0cd8193027e1ba43758f9706ce0c7c34b81871a0a335c9468cda830f10d490a8dd6828b00e438f8113822602b6219843b19f500e669d843b199d00ce12982390d8e1b2c31683690dd21b9c0038369069e1cb439786e70dd61cac01c4025804a00cc12982391cfe023e1b486e90d961b1c373892c806700941b486971a0210ec73f8251047600cc72540258046009413f83690d2e02b4356827f00460094056825104760d5c019c6eb069e0da4373855b04fe008c01280bb0d2e1cb437486ed014a05146cd808f003a004c138818713be173c11581250c8200cc2ce41878b8e06620a2c27f0046009405d83690d2e0d3c37486cb0d8e1b9c37688d3026a1f6411581550c62108c0e040ada56208e412986cb0d8e18b4127825306d21a5c1a7872d0e5e1b9c375872b0dda10dc728855b0266234c0a28135015a02262118628804b0da434b872d0dd21bac3958d35004a34bc20a84b907de10e420d8049199d00961b48697087a10fc69d8253199d008e011827f004901de4ef855a804b01dc1b486970112017421d843508720094076d2151bb90096155801106d21cb4374872f0dd61cac064802504a2061a012c0251cdd022603b8369069e1cb439786e70dd61cac04480ed035a342401cc55b0266171409481451d0e00e46c041ad81920aac00883690e5a1ba439786eb0e560944129818785b21d7c00584c3107a3e5c0f988310fce12ec0da8331063d03b615583690d2e1cb437486eb0e5603b41298d01086233ec20a84b907de106c00a82770cd61d7a076c6970e5a1ba4375872b1cfe342421880ed1cdd022603b83690d2e1cb437486eb0e5618cc2198437011239a468080ed882a03ec212804907ad02261b48697086618cc03b834f0e5a1ba436586c70e5e1b9c37586ed004a33ec6eb82390ab604cc2e6862d1bf2353c0c38db30c2a05a493c402586d21bac2128e8e80470da434b86e90d961b1c37380230c6610ec012823912590096675828519c5008e03b8023004a026437386e90dda022465c87470155022604c81ad01da02241b486e90dd603ec20a86970e5a1b34236842b083620b423480490c6e4a743af40898dd21bac1b484150e5a1cbc39581fb09720fbc20d80890ba606f456e41fb86d21cb436680c90f4a22bc2b940ed8dce1bac1a78c2506d21a5c373837d01d906b63968369069e1cac37486eb082a0fec365872f0dce1bb474f85a1051e166c23884c7063e116c61281ad054e03b4288878f03f6253a153c6e90dce1bac61a8c7d054e25e42b14099814a1ba4039402386d21a5c1c08433004501ce2b68536804b00941428e2104a2383a012cde504a2373a011c38106d21a5c21a8023050a38841298cea8047418c6f2401186d21ba437586ed004601cc008802500de106c04c821105960c1c1c08d2e860f0da437586e90e561cb432286970dce0c1c3a288a507fa224a1c0cdd7050a3852165c0990dd60da4374872b00e61b2c03a859b01a61a5c1a7880510121fec68787f68133029c1b486eb0dd21cac396864501a6026434b872f059613bc12382450c6d0dee5b88b6d0d122da21bbc6f31cc50dbe18c919e86d315548284363892a10521afc6e70dda) (q (ReplayFast.packedGroup 6 0x449478e3480471ba437386eb0dda22dc61980eb12ed001e021801100161ba437386ed009e001c71a80251cfe014c0118035068a01d402d81f1050232d470d82c307b60d6c5d0405b801600440278043000e009473f803504621cbc395805b01120a8201ac0110086013c00380250016098472580a500ed009637486e70cb208d42178d571bb9001e021807d004a0204044823f00161ba43738099000e008c01a8dcb0d660dcc5d8855519f100d601186e70dd21bb402981f1196a0dcc3aa80348133002c71d8de505023882040c02500860204044c36107b50206012823f00fa002c00880430e5e1cac150805b0c6e009411f800b00861cbc395807d0542016c040804e80b71ba4373802301bd009603e800b009e010c37486e704c21964217805b07b600940448d571b9d0226005872f0e560a8437486e704c219640448d1512921b9c37481a90dda054c07e40898dd21b9c376822b06be15540a84025801601f4021804f04c2016c0448024811f002c49082e71b2500961ed800b0d961b9c39581b90b420092044c00b0e5e010c5b5889f07ba248410e818d0771016e37486e700b6196201ac6e90dce1bb401a405b814a016c6e74035806a2e8203ec04f00860044005823100ee02947148231046a02947288023044610e40ec86b301121b2c395807d06d60a549398d2881131b9c3748cb50e5a1bac39586ed1ba21fe472284bd044901f6373810d0ce6395203bc23103b208d4021800b0e5e1b9c78b860d10b62dac03e8376809f010c008800b0e5e1b9c3768cef1a02013c68486b300ee07641188cf3014a216c05f40778086013c68480230dce1ba40058cef002234043598cb50dda014c67181f1058d013e0088d01001633bc02186cb0e5e1cac11f823519e6338c05283db19d60a84140804f1a1a0aec002404f8dd21b9c3578a1313fe0d3450340438022002c374872f0dce1bac39586ed008601dc044808f1a1234043108651047e08d4686869719e60aa467184310d5e33ec45b80bf01f6013c17c82e70d61023e044827f00ee00440478651047e1a5c21c8e4b07960b12047c011008618dc03340898022023c11080430dd21bb404c86370112374404040998ca208d434b921508723772047c0770086004437486e70dda34246808621047e08d46868cf319c61abc05580a31c55022631b84590d2d02066ab8de480ef010c008800b1c7638d467784390ca21a5a021c0110016010c6778e350886019a021c88d008501d66ee82311c95010e0088d010086018621b86968087089c30786e90086118429b4043885e004468086b30c91008e365872b0b660c940dc88988023008c31980110016098401dc373006500963398e3f1bd20a04712402380220094217844708a2008c0308d08804b01d434b803b0022002c37486e70dd6010c32c832704b618342128024808700ec03a80430022183c03b8355047e48549b08dc480ef48546f240438086004400586e70dda0d144908257017e0ae403b875302b2171490a8de080ef029439686e70dda1b342c881a1076e0614040819302aa15d42cc817680eb010c01d80111a1201d42e28d0500ee22fc15c823f19e6002c39786e70dda150c5258155034214ac66b40778dd21b9c68486590c1e004403b8ce280eb1ba437386590c1e338c03a8077a53e339a03ac00b0dce1bb411f892119e602fc3a98158807700ec684845100ea010e092804280eb002c39783e10065016e2178d568077485401d40438dce1bac2df85cd0102156a01dc0110dd21bac6f284510d2e10d46eb8415095248b468e4039861a310201ac1f11489008e01a8cfb0086338a008c6cb0d8e1b9c39580110046015403a824b046218b401c81d70076130c331801104621b1c12586cb0c5a1b9c01c81d7021a00ee3a587f28073004401182310d8e092c36580550c5a01d401c8325021a3814746861d171d00e6365872b056a1202011c02300221b9c1b988ec8047004434b824b02250046011803b002233ec01c8697001638bc37686e90d961b1c3738025109203144908db3017e0f240a440398046004401d803908a2029400586cb0e5e1b9c39586ed04be076478b83db10b639c42d0817080731b9c3288d911cde034c2aa805b19390046223803900ee015403a8cfd07da002c01d81e90e5a1ba436586c70e5e1b9c375872b0dda1a5c20a8d97090e19142548063054a098c008863310921a1402d822b0b4e1192008c6e90dce1bb46848d9100b6004203bc6e90dce111c32c80071a1100e637486eb0072111c20a40398dd21bb401d807700c609fc00586cb0d8e1b9c2548407245a1a5c6928039109203148fd8d1880ef015437486eb088e106a03ac6e90dd60fbc24a841c8077008c6798e45007608d4728843b088e1a5a01dc0231c8a33cc00586eb04be11240c7922d0289008e37486e70dd61bb403b802300ea00ea03ec6cb0dce1cac1ed85a10ce5008e679809919e6008c11a80091caa1ba436586c70dce2124217927e80ef002c3978d1520a1008e1fd872d0e56130c011807d00ee28ec02d40238016008c12f8cf3086a114434b40778dd21b9c37586ed00fa01d6115816f0802138c34b402389860fec37486cb0dce1cac376823503b20aec011806f0ff2016c14a80750b361a743078077015a022203acf990aaa20d2011c2bb03b2) (ReplayFast.packedGroup 6 0xc143e58777093a1a5c50886f50002160439188250ece1e8c3e485b302a61a0416f831d01d2003c2ea8ad90ea218241fd84f7015202b41c680f6801f15b418287cb093a1a5c3bb8a11000216040b781530d021c8c3898751015a0e3407b854f120d00060b788250ada0c143e587790ece1f2418a8153001600840a28001001e17543a28751130e051c1d382e4800320942b683050f961d9c010877902a6051400580010a7a1d344b1856d104a0c143e58779028e0b941cc81530a7a2aac3a8813a800315b418287cb0ece2094010831d01d200043bb849d0d2e002c6cc85f30e8a308c1b0811500e604fa010c0210e9e153c083400182660002010c56d060a1f2c3bb849d0d2e002c6cc8308800300042b6849d104a05bc012802902a617cc009841b09d20bd41d440018ada00940098021004e209418287cb0ef21e8c2d981530d0209fc000850307f604e456c8ee7166207a41b08111090a469c0c98aab067208e41208068804b0174005849d0ada0c143e587a30b6617cc02383fb00922b64773802d0056106c29e882502de127434b856d02a6167c10f82ef03d20c143e587790f9202bc04381e70ba21b4c0078961028e00941724087843e0c54131827313d2051c4b0842312f6289c2f58255001100b62b685b3060a1f2c3d18ad90eee127434b800b1b3205bc0a98e2d060a1f3c33785b30d02162c280802d088a133431f40478ada0c143e58777093a1a5c0058d9902de20943b387a30b66054c340808703d2011c0fc8cdd0642000459c408782a6023c046815d02a615b418a83050f961d9c412849d0d2e05bc046836102ee022c3bb800b1b321a0438980871172096404882ef06c217cc09487d50cb10246131800b05ea0c143e5877900020282043c56d093a0d840a98087011a022c18287cb0eee1a5c6cc88250ece16cc18a86810122058c120817082c70d8480c909304b2089c10f8139000242a40b1894282ef08e40b8c00903aa0852047c82505ea15b42d981710b1e161c2c5808e82e3054c24e816f0d0230dc2b683050f961ddc34b800b1b321c4c6af8501117900062c58a3b000102863a280a082df1c4c0b78b7880d30d8418a826104b2432488d8069026604e411181ed14461404854802d090a09b40a08c9f13d20e8c893416f8e42054c05f852882370e3c2c7811a82a7054c1d9416d8ae6002a0a9cb6b02a616cc05283050f961534412400f8dea003a0b3c525034d01ce2a180730b6602940b3853d05da023a0b3c71303760cf20acc3fd0d2d0206040838f16f102061a280a516f2007e0de8555108608642c480b10336064c040801f0fc1055636e8721014a0cec70840bf8d02161c05f415190f202b2089d12f2256158484640e181c2044a0a5ceef0ac23d8a093c1270d2d05264af8927033a243a09dcb870292155c09d41498ea62e120a2c321063a07a4159413b970e1d345c44007800e077a097c00703b904860038e5c8237001c0b64119800e2a2a089c007053d03f6003880a81db001c1e840df800e211a069c0071e85033e0038fa4818b001c3d640bf800e4642056c0070e6d02ae00386e481470ff4248409996d601cc04c807d05da0e3c0ff858f0cfa189c38987450e9a253c652814f10a645d48bb8e3d16de1b740e48717019e1f2a050ca5712b6350c59d409980e607fc313807d05da1c4c04c841109b603a453587170f961d9c3a2874d129e33a4589409980e6189c03e87ee811f1c4c3a7888302ce226a044c581001502060038a8b12060e3c10c81c30d360c8c4218a3f25ea002c52385cf02661bda03ec2ed089501de2a7835080eb02cc0504067800e070c729838d0d020af408d808d10d6275c957824304f901962e4836a80b70e3c0a786d10d29014e3448760809f18f434b40438a961a5a01dc4010c8606c201ac4d10d2d00ce2008696804b0e644d5400b85a2002a011c4030bf60d2a005c02300163222011c55705c631e2005c7450515001e01d80070272002a008c0c30cd1002e00589210065001e003803500cd001e00386e90d8e1b3c37386ed19ce014c0088cd3004a04bc08c8cf319ae0cfc011402580a6002c37386ed004a33cc49080be804b1fd4008c01100a6001c67386e90d8e1b3c37386ed0276297c0928cf319ae008e05f831b0241004602180e9006a014c0088d01004a337c9828d05009e33ec2448cfd0dce1bb445b86970e5a1cbc37585470aaa09240c089b700460a34163404f80a6004468080430a1633ea021c0111a02009402186b300b63422021c025008601540278ccf058e1ba413f828303b633aa02dc035089a1a5a027c04f004a0b1c029c011004a1ad4680404f8efa010c02a80111a02009437486e70e561bb413f82a3009e092c679808f0d6a02fa027c04303d20fec0088d01004a001c00586e90dce1bb4684825f0d660c941a28361116e331c65a895d1621010e00380350d2e002c4364035800e002c37486e7085e00d4673804304b6338c32c81cf2439010e21786e90dd600d40218cfb082a0044680800719ce1cb4373872b0dda365c1f7806309720a5421b8ceb1a12019432c4043802200d42188d00806b004421c8035086a39a201ac011000e10e46ff842f0e5a1ba437386eb0e561bb420a843b1cfe196430780351b2e0fbc03184b9052a493470d4035802203b2012c00b19de)))) (q (q (ReplayFast.packedGroup 6 0xf1c38480070dc20312003c365014a21a4301823502a60bb41e38709000e02dc05681f90406017c06f8a41081220dc4178a010f3225441e08089006218d2056c0550e12038202fc00705da02dc1b280a510d208d40a983c703f2080c5208409051e0a4c056858f011212943cc815d027500c6018805e82770d942ab80a50cc60f042e081cb039d001e4348603046a02941b283c70e1206ac371800706560e340a8813a839f203403b88c5053206e431541ab90d2180c02a80a506ca0f1c38480c58aa203120cdc10b0b32164a0cac195006e01847a7419583b63d4a0c0c1c103723d2a00cc0192029036e0b380da8047100c17f87a90eda19d4011417d82b2124a087c10f1a4d055684d91590ac245420a0cec3006e40aa09ec62b0ac23c1c79d8f2b0f8e3d72090cf6b0ac23dc2082c33b03c609ea07fd12d037a3d3a077c38911fd028e048808f0146247c0464095832a37240b8800a811705c4056407783be44ca029c34712f500e63de819b038e00e426084c505da04d403b8a4b07a6014c421407781661ccc39a83cf03ca13742598ac511fe025407780a51f7a083c7e64039833609d459782e70732164401c817701fe06cc0578385035500e62c8839903362cbc0be80ff00ee00e4039854f008501de07f91bd001a153c03b8d2a80a702940aa894e803702bc1d0801b001a04140b780770b22173c4a780530302143c27c839d0a2602bc3a381e90f12041c9018609259a0e0c09e85d10282098c47f81870cee03340eb857f05d60bda03bc105008e1d1c4a784f90eea01a428981070f121f5c9018743070604f434282630241010e082808b00ee349c17084f916f2003417685550086144c1ce87890f2607c40f592030f2a18243498ce90342073c1b787810bb903be07781b2835714e469541818e8e02620adc4b3002e0fbc40741558732003402688ff237a1bc405740efa37a01ec0774119a04607048144019837a3aea006c55705da253c006801901d606ca087c04301d600e200cc54f1a5500360748eb3106e16240e181350b9e0e3c0c080190a86003200cc1410e421b440ad91bf0032064c97a83ab0c0e02940aa92c7246a395a006c1c3026a05842a783bb0b72043c052835b035e013448188010aae00340d590aa821f03a47598589038604d42e78837023212b4767810e83db3dd41038ef483cf06e476641e19f9e445c14390c483bf44dc2b0908e83bb07c48de41db837244e20ecc55502b1075e044817f030d07562228696839f108434b41c188621a5a0dec4350d2d06e621c8696836f10fc34b41b588861a5a0d6c43d0d2d06a62208696834f135434b41a188461a5a0cec6430d2d06662ae850c832b1574241418f8aba469a0c6c55d237105762ae815c801715d400541878aee002a0c2c469001505fe238800a82ef168c00541758a12002a0b8c583001505be2be800a82cf141400541458e46002a03ac67900e901be037814482c719e4148401188aa00420a9c709061d05461c691f0828b186404a413b86ba154a090c57f11fd04564898975123222144bd411185e617c4055405385be0b740294001800223ca07fc00101fd041e000833280af000402b41058002099207bc00103ad03be00082ce817f000425a40af80020d62054c0011c55028e00089b6814300041124099800231ba048c001182d023e0008988811b0004509408b8002285a043c001199901f60008c1a80ef00045b84073800231ca036c001162901a60008b6c80a70004552404380022a4201dc001162100e6000898c805b0dcc0f9400d80020bb401682d300a6003447981f1194a00e42aa8697080205d43d386750e720afc036808100ae00ec1bd400d800223fc0348ccd0e7619cc3428dad16221bf4176802d05ba329401c804305a6014c2a18c6f09f22c6c3c487930f2a1824349852f0bb6176417f810503de0032034c7470002329401c80430ce61a146d6864d05da00b466580010d122c5416e85430aaa0994639869709f22c6c3c787890f2619c430486930cba0bfc05181e911f6306a029c0011426283c3448a16808f00040774043800219cc3428dad0bbe1934176802d05a60b5c07480eb057e0e3c0dd8043041609141178e4f1035010e3268d450f8a1cc433e8646805b00045488053116d00a607688c8801f0d0411e40018dae14a43a2874d005202640f48825001e38f45898d7d0d261f4c14d800116de2a4c412800f16d6085c4c58aa1158100a60008825001e0c143e587670e9a2dbc19081e903fa197c34b8cc30a86108c6384001800214da012ca2512b100862da800a801f029403e4001800202942b640018002054c01284e5004220dc007402180ee0082007c02100020094272858d02a60e5418287cb0f460484007802118ca14a44678042804b07a40128153004209bc0f4800f004219042d983050f961e8c2fe83ff0d2e152c32085b3060a1f2c3d185f90d821d9c176826a804b0bb4192856d060a1f2c3d1876702cd00862b68a93060a1f2c3d185b30002054c5b5800f0bca07a441b84e4801f23a4000c0010b021c8c0a9868102a20084007816f0e9a31aa010c00f00021604391882505ea15b418287cb0f621e8c2d981530d02175456c8cdd07f607a43338751015a0e341cb813a801f1d140008153001e1c8c3a8874f020e02fc592400f8ada) (q (ReplayFast.packedGroup 6 0x2eb40558167027e03a4023802f0625011e0398841137e275469b89e2805f1d1c1198a068053050c00282ed108208d405c80090d3200bc00b801980b2245200bc70b00a6187438e897c802b0ee405283e50652050c1768015019e005c00c806301b1006600080a508f608d40048143000a01cc1768841025e0144017801912de00a4385861d040900a63a48916802f00040a1847b000a095c020882b027e03a400b8749005227ba00bc073108226fc42b89d4802b1b7c1fa80d900ca1c42009c001013a13ac00282ed108212ac2568835017a011c8c280b31262061c362800b1402029443180e700ea00540098017045a0bcc040825d0be21c6405580438a92066201ec18f01a205fc07e402f88de06f4430402785da210400a8027020100ae0f88a071b1a26b2014c00110820114039891113ea03ac6d3865713e200cc2c2400583760012011c6f90df6042a010c2df05ba2a9a00fc8410411001600f802100fa13ac000838f07ca00840148245003e0a5c017802b0a9202941ef82af1b4e06fc1698247026a206c23d80f30daa1b4c00292f311750016176873102e205cc01e81830af6008c00285a100c6025201ec841190e290401e81b9006e48b47ed403d83da0184021402f871e0f940148021048a091c0ca4029871e0f941698001003e0e3c1ef83e5055e00a476780c102660534017825300e202d46a38ac48077000429f847a8053000401088411b4e00a4329861f00630ab42128178805300c4010801f00fa13ac1c783df07ca00a4420841500aa000409a854902c20eec052881b023e00ec01e92f103463c1201ec0a500fa0bb40db81ad007a3a5c74c8eab1d523a4c11d85bd1d360c6c332403b877600ec0dc81a31e0100ee7b29215219900c6010801f071e0f7c1f280290057004c1c783df01f20a72014c0bb01263054009804b00fa13ac01480a500a900a6000854905d100862ac8000803f00042ac8001106e27342c7838f07ca0f7c17688410aae174c09a805b010a02c404e8193148e3ebc0998021003e091c108806307d200a200fc001026a0e3c1ef80850326163c7d78021148e04cc2ab809d0162017c6d389cd07ca210400f823b0c1a00ac212802981b2008a010c58f028a01dc2518186803f00042c7838f07be0214523813303263ebc6d385490aae02740df8135106e0f94010849f0946007c014819b04d218741c340218002163c1c783df010a291c09981931f5e065c2ab809d026a0f9404180310ee612c400f806700424bc401d408580be0e3c4214067838206e40a5405f800204d41c783df07ca0abc41b89cd0aae09e42e9858f014a1c246a381af048e08ec12982f1078e1dcc042808d031a400c03384b10946017a046c0a7030a05b40ba8a9e810b00041c783e51a8e08ec12381af07be0abc04280710195022e03981330252288417c8378810f369c000408180021a5432986d30ead01f62ab800080e70b24000406d83723aea034c5490001019e80184ad09d501663a3891680af25dc48e81b11265013630b83e2808f36dc275403980c206e40e08f68805b06f47b94023804600b401c803b0352010e0908ef2807745142b09096807306d40d6814a805b00b40da81ad1ecd00b67b881a92291008e0f689cb036e0552005c00b022500867948edf023a3bca00fc01f1ece07047b8401f837206f48a4401b82162bcc2cb8b08801706f431a4001907e03540578ca50a86007c0058b79194a1d1c4e891bd00360bd408781b31a560b7c039839d236207c43c480570001007e0058b79194a007c3a389d1237a071c052806d00360bd408781b31a560b7c0b785430aaa01cc02184f90b220e7428985cf03d207c43c784cd000219c40be807d0cfa39cc05f401f80161d1c00d82f51a5632940d9810f157a1db433a85431636011a00dcb79106e2de41c7800b003632941b985430aaa1d1c03981a101ee0c2c00f401b803632940008b79071e002c006808106e60c042aa801f0ed60674026866d19ba23fa00dc1dd0001002e65280231a562de4006858705da22dc01680590cfa0234034800b042e0e3c0a781c322ea45dc47f88530dba0514133801b14921aa41fd83990486072200dc38f068a029400f400b96f201a402c808d05da22dc0068d2b011e002c05285550036015c518401b96f2071c01d808f011a34ac04385430035002e33e806900b202342c3800d063a1d9490180390132015c010816702ee23fc54a800a80af480c27d8147040203ba01cc00d1a6d00b601182ed16f234ac2a18069005a026445b82df13a2041a016c001116e0034033838f0102070c08d808d015201a447f8267026e3384354402385da2de465289d116f2329404586c10d7e22dc011800d1a56024401681e905fe1db433a81d90a2d00b645b8b79005a03dc2eb88ff042e03344138097014100b65bc8373116e23dc73987c50e6614b40168039182a155402b80a190ba028a045c8b7194a022c5bc8087012234ac2a1800d013215540ac80d681170b7c034402396f232940068d2b01220004050808b05da22dc05480230f52107a045cb7913a23292010c5e10e4205fc0108791056e0f040f180da80ef0e3c045405f80ee044c0db863480ab060407f403180ee06e431a400790d2180c018864f000d00c602a82ed0d0215441d7400790d2180c02a80a506ca) (ReplayFast.packedGroup 6 0x1524003884100fa021c0028073008a25bc00b86530026003c014801b109607a4018401b800e01f4043801b00e500a61fd8038802700040a180170ca601f442080450016001c04380050026006401382ad03d2007c1fd8159010213ac6018c05009e00b200fc001000a01f44b78841008a1524003808700e6212c00dc2dd0725005e000807d108201142a48087002d00660048140802700042a48133000201f442080450286021c0098653002f005c00d401380ba01f4043801900261f7a00cc07d1082011400585190a260fec01984f90052314a009c07d1082011400580870f1e19bc305804f2056075427583fb006606840408c52801f00040998549000e210403e8073001e004c23d86d3003200a41fd801f034e00d402285190f261a4c01b85b103d22a7417f40378cfa0cda00fc0010a9204cc043801300fa1f7c000800f003200a41fd847b0da6001c00280731082073400f8ae312c6307c5ff802f85ba19f46c3884a8053000423d86d3007615ec12282cc803f021c0d087dc8033050c0438019003e006c1fd815f005206846544029800e001403988410e9228545898c47131607c4341401f8286006400d8ac710821ffc01980612049006e003807d000a01cc420804512de2bdc6488c59108a27d200cc84100fa021c0d38045002f1d1c64c8c9318ba00cc0cf4013800213340028143256204a4003807d0e32194c129832f048231fc1669241002612f41148001000a050c95884cd04a60b3463f80070e32194c19781290482490400984bd00fa152449481330022003c08c824d108222ac29a9001011616f462c401385da210406985e880230044009800f801e002a009c011000a050c95881330776000c030901904a60934809861b20110046004800502864ac409983bb202e42947e781690345001e0008005014a351c41180090022005c00c8007214a004c129824d25623f3c0f089b8802747f47a740078002001c4118009014a005c00940198002001c00b8823001202940a18013827203fa003c0011046002405280171c9a187c0028841082a004c1c68a0102860b4c3408545118204e400382a88027004c00887530015004e0008823014a152404383fb0022351c319861f000a01cc17688410c5e03ac0094017800200440058823001f069c007401380ae2452008c0010022208c00480a5202e004c0e09014802700044118009014a004480b861f1a8e0014420841500da04e4129806b0bd2050c63f82cd02b5004600088230012187c052800505da2104433831f000215640998054801f1d24006c00500e6210462380eb1315002e006800500e6210402280eb12dd002600280090b7e04e4098800f00163b140de801f2045003e00485cd000a01cc43f80eb110225ba005c0010012031c2e684f3098604c409281390a9216fc0058ebb014a064400b400b8002004432980090b9a04e40988343018e13cc26184eb1b4e210403981bd00260294005901b02c6042400782fd0a4e07c416f812c802700040de80110ca6002406385cd09e602cc0028131024a15246d388410322004c00d8019203a007e40f922d0005006e03982dd10820bf45c1401986320c5c7f2840f1fc1004e1c9801b0e92068457340118002002406385cd09e6130c09881250272152427585bf1b4e351c0c889e502c600440098017006e40c480f8a1b041a1d0463640179d5a0c4475e83190f85004e00980371d920c443088cc2802740c480f8a1b1115004675d80372031002e00080090b9a031c00285bf09e613ac04e84bf14021294044818f0015002603e8001000a13ac04e801307f6086c25284a9092a002442181910e520e341f181d3111220f449880b300ea07946d38187002211ec36980170b6205ec122801900f200dc91681228033000423d87070dde042c0cd84fd003e01fc3c487970f2a457c8ce852f027a040c01b809b05aa2c0a00bc00108f61c1c00282ed108203ec1f48799022e3744116801701ba20344c0927901e9005e0028015024e062c0c4401582d6312c77e8768802300046d382ed10821c6432980d301f60fa402181108013000427580130436129451b84950952027400280a50e12351c00881a51402002444483e3002a36bc2ff84130cc602ac3e0801701ca055a00ac3e3000a210407d83e902ae181400a400980020bb400284eb0026129400881a51402351c3198709014a0c5424a84a90436027442080b30982130c03a81e51262005c07682471b4e187c11d80fb0012363c3cc82db101a0454513893e802f00141768841002a180c2ff80410606203400c4015800a0bb442080fb07d21e647cd880d00820062008c0011a8e18cc05284eb0026125425484a507f6027442084cd000a017412980c3025604cc02480690022075446e84f31262369c30f824108361e0c03a880d00120cc400b81d11219004e000809d09d6001400980c309e602cc00a83e51086094c6a34015871a0e42009c0011b4e0004009809d0052005438488430e660dc40648288802b0054014c09d09d6001439a8497011231fc421818f03a602940054015813a13ac00280150e660b3424c884303a60294498800b030d00560008005028613ac040847b0c66004c04e84bb06e2116c25f803d013e03241a9851d06520ee4052801502fe041401482570082084c196821f1056))) (q (ReplayFast.packedGroup 5 0x1d1c006c0010a920044000800d0a92001c04380731626330c65b8c7105ba1c04019896c801b0004003800500e6194c34a86d3001e0fec006801313162c4c0178c18802700042a48011810e01f43a98c9903423172006c001010e003c1fd8653001204e40038841090e321c15681e9001a1d4c00f400d80fa121c2758009026204e4651800d039a0502007c0010ca61524003807d000a01cc01d801103d20564010884b06fd00260008549002600241fd800f02b200cc00a8749002232da00ac753002500460008007000a01cc32980810076254c6008ad503d22ae2007c84100fa2e0a004c84100fa2e0c00080130a92021c00280090ea62ad2004c001002600242a48007010e01cc42582dd0ea62c140d08ae2801300040a18549000e2104043800500e60bb400a80090ca649e40078519232a009417c8148801f1e3c33681a112c617dc4af4009800200540f4807d010e0014039847b0da6002417c8519002e1e3c013866f00ba04cc00781d5024e16c401d879d059a086c0868239007e40b4352897c8013001c043884100220ab4004842500a900560f4807301d600540088019002e009a00cc00100e603ac00a82fd0d861ce43c986931e3e1e240098143000e021c329875300562bfa00ac00100e61ce43c7866f0f1203ac00981430a92001c043801b00321aec377802308f61a5400a81a7005632da00ac63303d2075402e8015003a0024833401d823e002481040158002050c2a48007010e0014176884101f60fa43cc804d027e0b5c11d8b4710be007400a401b800201cc07581e9028601f404388410206006c016847b0da6009c09980290b6200ec3ce82cd04361094086887b047200fc808924d201d00a600080730e721e3c33680130286152404380290061009e0038087000a04fc01382ac8063042c0af85f701c500b6000810300e61ce43c7875b0cde19b40f48013028615240038087000a18cc32981d500ba04fc013804d058200a4085815f0bee1adc3458c6280531e24003807d010e01cc27c89390ea600aa00dc00100e607a40098143000e021c002800f034e04fc01382ad0ca61d2450a81f1196d006600080730e721e243ca80130a9200a400c800f034e079c2de80f102bd0066000807301d607a403e800505da210400d847b0da600642d8803b0cfa086c42e8fe68033000403987390f121e5400981430a92006200dc00100e61ce43c487950026050c2a4801a8053000403987390f121e5407581e90026050c2a480170037194c00cc0190ea6057a00cc08700e613e429781a10b2e282c0f88cac802f047c0948007010e21041568019084a00e2009c0010286) (q (ReplayFast.packedGroup 2 0xe00083750002156403e8841170600343a38001001e1a54369865302ca00240e2800500de00340988549000e01f403980110e92002c4b78af713ea000c16e807b073a30140f4836c802301f40fb400f8002152403e800f03ea003c00684f90e92001c03e808700e6002c6488af7192e144c6c68788801f) (ReplayFast.packedGroup 0 0x1832b0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40028 : (runProg 6 (evenMask 217) (s40028,get4 s40028 0) p40028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h35 h39 h64 h76 h84 h93 h99 h108 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u135 := (R (R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23) u39 39)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have u193 := (R u135 Z3382 135)
  have u196 := (R u135 Z3384 135)
  have u198 := (R u135 Z3385 135)
  have u199 := (R u135 Z3386 135)
  have u201 := (R u135 Z3388 135)
  have u203 := (R u135 Z3390 135)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u194 := (R u193 Z3866 193)
  have u195 := (R u196 Z3868 196)
  have u129 := (R Z3319 u195 195)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3425 u197 197)
  have u141 := (R Z3443 u195 195)
  have u144 := (R Z3469 u194 194)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3501 u197 197)
  have u149 := (R Z3519 u195 195)
  have u152 := (R Z3545 u194 194)
  have u156 := (R Z3581 u194 194)
  have u159 := (R Z3610 u200 200)
  have good : Claims4 f s40028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4228,Z7074,(R u1 Z5 1)⟩,⟨(R u84 Z901 84),Z5301,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1726,(R Z5724 u127 127),Z1726,Z1726⟩,⟨Z2598,Z6432,Z2598,Z2598⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u134 134),Z4518,Z7332,(R (R (R Z270 u5 5) u8 8) u134 134)⟩,⟨Z1077,(R Z5409 u120 120),Z1077,Z1077⟩,⟨Z1921,(R Z5829 u120 120),Z1921,Z1921⟩,⟨(R u126 Z2818 126),Z6684,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z491,(R Z4724 u120 120),Z7642,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),Z5497,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6010,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6785,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z701,(R Z5050 u127 127),Z701,Z701⟩,⟨Z1464,Z5615,Z1464,Z1464⟩,⟨(R u126 Z2382 126),Z6226,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3620,Z6888,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4322,Z7147,(R u65 Z28 65)⟩,⟨(R u84 Z947 84),Z5319,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u35 Z1767 35),Z5759,(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2646,Z6486,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z322 71),(R Z4580 u120 120),Z7418,(R u71 Z322 71)⟩,⟨Z1124,(R Z5427 u93 93),Z1124,Z1124⟩,⟨Z1959,(R Z5850 u120 120),Z1959,Z1959⟩,⟨(R (R Z2876 u120 120) u127 127),Z6722,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z577 76),Z4953,Z7735,(R u76 Z577 76)⟩,⟨Z1363,(R (R Z5518 u93 93) u120 120),Z1363,Z1363⟩,⟨Z2187,Z6052,Z2187,Z2187⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6808,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z774,Z5209,Z774,Z774⟩,⟨Z1566,Z5641,Z1566,Z1566⟩,⟨(R (R (R Z2427 u15 15) u39 39) u175 175),Z6288,(R (R (R Z2427 u15 15) u39 39) u175 175),(R (R (R Z2427 u15 15) u39 39) u175 175)⟩,⟨Z3775,Z6919,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4400 u93 93),Z7209,(R u1 Z44 1)⟩,⟨(R u84 Z1006 84),Z5348,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1834,Z5784,Z1834,Z1834⟩,⟨Z2677,Z6532,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z366 71),Z4630,Z7522,(R u71 Z366 71)⟩,⟨Z1182,Z5445,Z1182,Z1182⟩,⟨(R u71 Z2012 71),(R Z5866 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z6742,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R Z4990 u127 127),Z7768,Z599⟩,⟨Z1392,(R (R Z5556 u93 93) u120 120),Z1392,Z1392⟩,⟨(R u108 Z2274 108),Z6108,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3231,Z6830,Z3231,Z3231⟩⟩,⟨⟨Z799,Z5239,Z799,Z799⟩,⟨(R u64 Z1613 64),(R Z5671 u127 127),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u64 Z2474 64),Z6344,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3837,Z6974,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u3 3) u8 8) u12 12) u132 132),(R Z4466 u127 127),Z7256,(R (R (R (R Z163 u3 3) u8 8) u12 12) u132 132)⟩,⟨(R u84 Z1022 84),Z5388,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1888,Z5805,Z1888,Z1888⟩,⟨Z2738,Z6596,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z428 65),Z4674,Z7592,(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5474,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,Z5972,Z2061,Z2061⟩,⟨(R u121 Z2962 121),Z6761,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,Z5025,Z652,Z652⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5577 u93 93),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2310,Z6176,Z2310,Z2310⟩,⟨Z3527,Z6855,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),Z5283,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1656 u128 128),Z5696,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2538 121),Z6390,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z4094,Z7040,Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4240,Z7085,(R u1 Z16 1)⟩,⟨(R u84 Z905 84),Z5305,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1743,(R Z5737 u127 127),Z1743,Z1743⟩,⟨Z2610,Z6446,Z2610,Z2610⟩⟩,⟨⟨Z291,Z4532,Z7342,Z291⟩,⟨(R (R Z1098 u30 30) u54 54),Z5413,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,(R Z5835 u120 120),Z1925,Z1925⟩,⟨Z2827,Z6704,Z2827,Z2827⟩⟩,⟨⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u139 139),(R Z4732 u127 127),Z7651,(R (R (R (R Z515 u3 3) u12 12) u15 15) u139 139)⟩,⟨Z1326,(R Z5502 u127 127),Z1326,Z1326⟩,⟨(R u121 Z2126 121),Z6022,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z6791,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5054 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5623,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z6236,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3707,Z6892,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4344,Z7164,(R u65 Z32 65)⟩,⟨Z958,(R Z5324 u120 120),Z958,Z958⟩,⟨(R (R (R u35 (R Z1788 u3 3) 35) u39 39) u163 163),Z5770,(R (R (R u35 (R Z1788 u3 3) 35) u39 39) u163 163),(R (R (R u35 (R Z1788 u3 3) 35) u39 39) u163 163)⟩,⟨Z2661,Z6494,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z327 71),Z4592,Z7451,(R u71 Z327 71)⟩,⟨Z1128,Z5431,Z1128,Z1128⟩,⟨Z1963,(R Z5854 u120 120),Z1963,Z1963⟩,⟨Z2885,Z6728,Z2885,Z2885⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4961,Z7740,(R u108 (R u76 Z581 76) 108)⟩,⟨Z1373,(R Z5525 u93 93),Z1373,Z1373⟩,⟨(R u35 Z2206 35),Z6062,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R u126 Z3199 126),Z6813,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u144 144),Z5216,(R (R (R (R Z783 u8 8) u12 12) u15 15) u144 144),(R (R (R (R Z783 u8 8) u12 12) u15 15) u144 144)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u159 159),(R Z5646 u127 127),(R (R (R Z1579 u15 15) u23 23) u159 159),(R (R (R Z1579 u15 15) u23 23) u159 159)⟩,⟨Z2438,Z6300,Z2438,Z2438⟩,⟨Z3783,Z6932,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4416 u93 93),Z7217,(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),Z5357,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1856,(R Z5788 u127 127),Z1856,Z1856⟩,⟨(R (R Z2691 u20 20) u180 180),Z6548,(R (R Z2691 u20 20) u180 180),(R (R Z2691 u20 20) u180 180)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4646 u127 127),Z7529,(R u71 Z370 71)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u152 152),(R Z5453 u127 127),(R (R (R Z1206 u8 8) u23 23) u152 152),(R (R (R Z1206 u8 8) u23 23) u152 152)⟩,⟨(R u71 Z2023 71),(R (R Z5870 u120 120) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),Z6747,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z618,(R Z4999 u120 120),Z7809,Z618⟩,⟨Z1398,(R Z5561 u93 93),Z1398,Z1398⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6124,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6839,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z804,(R Z5246 u127 127),Z804,Z804⟩,⟨Z1623,Z5678,Z1623,Z1623⟩,⟨Z2489,Z6356,Z2489,Z2489⟩,⟨Z3858,Z6992,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4474,Z7284,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1041,Z5395,Z1041,Z1041⟩,⟨Z1899,(R Z5810 u127 127),Z1899,Z1899⟩,⟨Z2758,Z6610,Z2758,Z2758⟩⟩,⟨⟨Z440,(R Z4692 u127 127),Z7602,Z440⟩,⟨(R u121 Z1265 121),Z5483,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2074,Z5980,Z2074,Z2074⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6766,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z663,Z5032,Z663,Z663⟩,⟨(R u76 Z1432 76),(R Z5582 u93 93),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2325,Z6184,Z2325,Z2325⟩,⟨Z3566,Z6861,Z3566,Z3566⟩⟩,⟨⟨Z864,(R Z5289 u120 120),Z864,Z864⟩,⟨(R u35 (R u1 Z1663 1) 35),Z5700,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u121 Z2547 121),Z6398,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4110 u120 120),Z7051,(R Z4110 u120 120),(R Z4110 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4260 u93 93),Z7113,(R u65 Z20 65)⟩,⟨Z915,(R Z5309 u127 127),Z915,Z915⟩,⟨Z1755,(R Z5744 u120 120),Z1755,Z1755⟩,⟨(R u35 Z2619 35),Z6456,(R u35 Z2619 35),(R u35 Z2619 35)⟩⟩,⟨⟨Z295,Z4548,Z7359,Z295⟩,⟨Z1105,(R Z5417 u127 127),Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5840 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2849 u23 23) u39 39) u183 183),Z6713,(R (R (R Z2849 u23 23) u39 39) u183 183),(R (R (R Z2849 u23 23) u39 39) u183 183)⟩⟩,⟨⟨(R u76 Z522 76),Z4930,Z7685,(R u76 Z522 76)⟩,⟨Z1339,(R Z5506 u120 120),Z1339,Z1339⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6030,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z6796,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z742 71),Z5200,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1544 126),Z5630,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨Z3713,Z6898,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4364,Z7172,(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R Z5336 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u35 Z1819 35),Z5774,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R Z2665 u99 99),Z6504,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z331 71),Z4600,Z7482,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z5435,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,Z5858,Z1969,Z1969⟩,⟨(R u64 Z2896 64),Z6733,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4971 u93 93),Z7746,(R u108 (R u76 Z585 76) 108)⟩,⟨Z1381,(R Z5535 u93 93),Z1381,Z1381⟩,⟨(R u108 Z2221 108),Z6072,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3207 126),Z6819,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z788,(R Z5221 u127 127),Z788,Z788⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5650 u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2450 u127 127),Z6316,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3803,Z6938,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4436,Z7238,(R u65 Z69 65)⟩,⟨(R u84 Z1014 84),Z5371,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u108 Z1861 108),(R Z5795 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u84 Z2702 84),Z6562,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u1 Z392 1),Z4654,Z7568,(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),(R Z5461 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2042,Z5956,Z2042,Z2042⟩,⟨(R u121 Z2954 121),Z6751,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z625 u5 5) u15 15) u141 141),Z5008,Z7835,(R (R (R Z625 u5 5) u15 15) u141 141)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u156 156),(R (R Z5565 u93 93) u127 127),(R (R (R Z1419 u12 12) u20 20) u156 156),(R (R (R Z1419 u12 12) u20 20) u156 156)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6140,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6845,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1634,(R Z5686 u127 127),Z1634,Z1634⟩,⟨Z2507,Z6364,Z2507,Z2507⟩,⟨Z3863,Z6998,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4492,Z7297,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1049 u5 5) u23 23) u149 149),Z5401,(R (R (R Z1049 u5 5) u23 23) u149 149),(R (R (R Z1049 u5 5) u23 23) u149 149)⟩,⟨Z1905,(R (R Z5815 u120 120) u127 127),Z1905,Z1905⟩,⟨Z2769,Z6626,Z2769,Z2769⟩⟩,⟨⟨(R (R Z462 u12 12) u138 138),Z4702,Z7622,(R (R Z462 u12 12) u138 138)⟩,⟨(R u121 Z1277 121),Z5488,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u120 120),Z5988,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3019 57),Z6773,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z684,Z5040,Z684,Z684⟩,⟨(R u76 Z1436 76),(R (R Z5586 u93 93) u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2339,Z6198,Z2339,Z2339⟩,⟨Z3572,Z6875,Z3572,Z3572⟩⟩,⟨⟨Z882,Z5293,Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5704 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z6410,Z2556,Z2556⟩,⟨(R Z4200 u93 93),Z7059,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4310 u127 127),Z7135,(R u65 Z24 65)⟩,⟨(R (R (R (R Z942 u3 3) u20 20) u23 23) u147 147),Z5315,(R (R (R (R Z942 u3 3) u20 20) u23 23) u147 147),(R (R (R (R Z942 u3 3) u20 20) u23 23) u147 147)⟩,⟨Z1761,(R (R Z5751 u120 120) u127 127),Z1761,Z1761⟩,⟨(R u35 Z2629 35),Z6472,(R u35 Z2629 35),(R u35 Z2629 35)⟩⟩,⟨⟨(R u71 Z318 71),Z4566,Z7375,(R u71 Z318 71)⟩,⟨Z1116,(R Z5422 u93 93),Z1116,Z1116⟩,⟨Z1953,(R Z5846 u127 127),Z1953,Z1953⟩,⟨(R (R Z2872 u120 120) u127 127),Z6717,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z573 76),Z4947,Z7694,(R u76 Z573 76)⟩,⟨Z1347,(R Z5512 u93 93),Z1347,Z1347⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6042,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3105 108),Z6801,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5205 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨Z2413,Z6264,Z2413,Z2413⟩,⟨Z3737,Z6905,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4376 u93 93),Z7197,(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),Z5343,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u35 Z1825 35),(R Z5780 u120 120),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2669,Z6524,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z362 71),(R Z4618 u127 127),Z7502,(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5440 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1974,(R Z5862 u127 127),Z1974,Z1974⟩,⟨(R u57 Z2939 57),Z6737,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4983,Z7761,(R u108 (R u76 Z590 76) 108)⟩,⟨Z1388,(R Z5547 u93 93),Z1388,Z1388⟩,⟨(R u108 Z2269 108),Z6092,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 Z3217 64),Z6824,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u76 Z795 76),(R Z5231 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5661,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2454,Z6330,Z2454,Z2454⟩,⟨Z3829,Z6968,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4456,Z7251,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1018 84),Z5382,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1867 u99 99),(R Z5799 u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2713 u120 120),Z6572,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4666,Z7585,(R u65 Z421 65)⟩,⟨(R Z1232 u120 120),Z5469,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u168 168),Z5964,(R (R (R Z2053 u8 8) u39 39) u168 168),(R (R (R Z2053 u8 8) u39 39) u168 168)⟩,⟨(R u121 Z2958 121),Z6755,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z647,(R Z5018 u120 120),Z7846,Z647⟩,⟨Z1424,(R (R Z5569 u93 93) u120 120),Z1424,Z1424⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6162,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3333,Z6850,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z840 65),Z5278,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1643,(R Z5692 u127 127),Z1643,Z1643⟩,⟨(R u57 Z2524 57),Z6372,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3881,Z7011,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z266,Z4508,Z7320,Z266⟩,⟨(R Z1073 u93 93),(R Z5405 u120 120),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1914,(R Z5820 u120 120),Z1914,Z1914⟩,⟨(R u126 Z2806 126),Z6668,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4712 u120 120),Z7630,(R u76 Z477 76)⟩,⟨Z1302,Z5492,Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z5996,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z6780,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z692,Z5045,Z692,Z692⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5601,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2346,Z6212,Z2346,Z2346⟩,⟨Z3591,Z6884,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z891 84),(R Z5297 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1706 u99 99),(R Z5714 u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6418,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z4218,Z7068,Z4218,Z4218⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4230,Z7079,(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R Z5302 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1729,Z5733,Z1729,Z1729⟩,⟨Z2602,Z6440,Z2602,Z2602⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u134 134),Z4526,Z7333,(R (R (R Z271 u5 5) u8 8) u134 134)⟩,⟨Z1079,Z5410,Z1079,Z1079⟩,⟨Z1922,(R Z5831 u127 127),Z1922,Z1922⟩,⟨(R Z2821 u120 120),Z6686,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z493,(R (R Z4726 u120 120) u127 127),Z7647,Z493⟩,⟨Z1319,Z5499,Z1319,Z1319⟩,⟨(R u121 Z2119 121),Z6012,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z6787,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z702,(R Z5051 u120 120),Z702,Z702⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5616 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6228,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3653,Z6889,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4334,Z7149,(R u65 Z29 65)⟩,⟨(R u84 Z948 84),Z5320,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u35 Z1773 35),(R Z5760 u127 127),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2652,Z6488,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z4584,Z7447,(R u71 Z324 71)⟩,⟨Z1125,(R (R Z5428 u93 93) u120 120),Z1125,Z1125⟩,⟨Z1960,(R (R Z5851 u120 120) u127 127),Z1960,Z1960⟩,⟨(R Z2877 u127 127),Z6723,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z578 76),Z4954,Z7736,(R u76 Z578 76)⟩,⟨Z1364,(R Z5519 u93 93),Z1364,Z1364⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6809,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R (R Z779 u8 8) u12 12) u15 15) u144 144),Z5212,(R (R (R (R Z779 u8 8) u12 12) u15 15) u144 144),(R (R (R (R Z779 u8 8) u12 12) u15 15) u144 144)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u159 159),Z5643,(R (R (R Z1574 u15 15) u23 23) u159 159),(R (R (R Z1574 u15 15) u23 23) u159 159)⟩,⟨Z2428,Z6292,Z2428,Z2428⟩,⟨Z3776,Z6922,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4404 u93 93),Z7210,(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),(R Z5349 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1837,(R Z5785 u127 127),Z1837,Z1837⟩,⟨Z2678,Z6536,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z367 71),Z4636,Z7525,(R u71 Z367 71)⟩,⟨Z1197,Z5446,Z1197,Z1197⟩,⟨(R u71 Z2013 71),(R (R Z5867 u120 120) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z6743,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z605,Z4992,Z7795,Z605⟩,⟨Z1393,(R Z5557 u93 93),Z1393,Z1393⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6112,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3237 u61 61),Z6831,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z800,Z5243,Z800,Z800⟩,⟨Z1614,Z5672,Z1614,Z1614⟩,⟨(R u108 Z2481 108),Z6348,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3839,Z6981,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u132 132),(R Z4468 u127 127),Z7262,(R (R (R (R Z164 u3 3) u8 8) u20 20) u132 132)⟩,⟨Z1023,(R Z5389 u127 127),Z1023,Z1023⟩,⟨(R (R (R Z1893 u5 5) u39 39) u165 165),(R Z5806 u127 127),(R (R (R Z1893 u5 5) u39 39) u165 165),(R (R (R Z1893 u5 5) u39 39) u165 165)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6598,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4676,Z7594,(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5478 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2067,Z5974,Z2067,Z2067⟩,⟨(R u121 Z2963 121),Z6762,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,(R Z5026 u120 120),Z653,Z653⟩,⟨(R u84 Z1429 84),(R (R Z5578 u93 93) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6178,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3531,Z6857,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R Z5284 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1657 u128 128),(R Z5697 u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2541 121),Z6392,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4096,Z7042,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4244 u120 120),Z7090,(R u1 Z17 1)⟩,⟨(R u84 Z906 84),(R Z5306 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1744,Z5738,Z1744,Z1744⟩,⟨Z2611,Z6448,Z2611,Z2611⟩⟩,⟨⟨Z292,Z4534,Z7344,Z292⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5414 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1928,(R (R Z5836 u120 120) u127 127),Z1928,Z1928⟩,⟨Z2830,Z6708,Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u139 139),Z4924,Z7659,(R (R (R Z517 u3 3) u12 12) u139 139)⟩,⟨Z1336,(R Z5503 u120 120),Z1336,Z1336⟩,⟨(R u121 Z2128 121),Z6024,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),Z6792,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5055 u120 120) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1539 126),Z5625,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2391 126),Z6240,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3708,Z6893,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4350,Z7165,(R u65 Z33 65)⟩,⟨Z961,Z5325,Z961,Z961⟩,⟨(R (R (R u35 (R Z1790 u3 3) 35) u39 39) u163 163),(R Z5771 u120 120),(R (R (R u35 (R Z1790 u3 3) 35) u39 39) u163 163),(R (R (R u35 (R Z1790 u3 3) 35) u39 39) u163 163)⟩,⟨(R Z2662 u99 99),Z6496,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 Z328 71),Z4594,Z7452,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5432,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1965,Z5855,Z1965,Z1965⟩,⟨(R u64 Z2886 64),Z6729,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4963 u120 120),Z7742,(R u108 (R u76 Z582 76) 108)⟩,⟨Z1375,(R Z5528 u93 93),Z1375,Z1375⟩,⟨(R u35 Z2207 35),Z6064,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u126 Z3204 126),Z6815,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u144 144),Z5218,(R (R (R Z784 u8 8) u12 12) u144 144),(R (R (R Z784 u8 8) u12 12) u144 144)⟩,⟨Z1584,(R Z5647 u120 120),Z1584,Z1584⟩,⟨Z2440,Z6304,Z2440,Z2440⟩,⟨Z3786,Z6933,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4420 u93 93) u127 127),Z7224,(R u65 Z66 65)⟩,⟨(R u84 Z1011 84),Z5358,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1857,Z5791,Z1857,Z1857⟩,⟨Z2694,Z6550,Z2694,Z2694⟩⟩,⟨⟨Z386,(R Z4648 u127 127),Z7530,Z386⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u152 152),Z5455,(R (R (R (R Z1207 u8 8) u20 20) u23 23) u152 152),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u152 152)⟩,⟨(R Z2024 u99 99),(R Z5871 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2951 121),Z6748,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z620 u5 5) u15 15) u141 141),Z5000,Z7810,(R (R (R Z620 u5 5) u15 15) u141 141)⟩,⟨Z1401,(R Z5562 u93 93),Z1401,Z1401⟩,⟨(R u108 Z2279 108),Z6128,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6840,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z808,Z5251,Z808,Z808⟩,⟨(R u64 Z1624 64),(R Z5679 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u108 Z2491 108),Z6358,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3859,Z6993,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4486,Z7285,(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R (R Z1044 u5 5) u23 23) u149 149),(R Z5396 u127 127),(R (R (R Z1044 u5 5) u23 23) u149 149),(R (R (R Z1044 u5 5) u23 23) u149 149)⟩,⟨Z1900,(R Z5811 u120 120),Z1900,Z1900⟩,⟨Z2761,Z6612,Z2761,Z2761⟩⟩,⟨⟨Z459,Z4694,Z7603,Z459⟩,⟨(R u121 Z1270 121),Z5484,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2077 u120 120),Z5982,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6769,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z679,(R Z5035 u127 127),Z679,Z679⟩,⟨Z1433,(R (R Z5583 u93 93) u127 127),Z1433,Z1433⟩,⟨Z2332,Z6188,Z2332,Z2332⟩,⟨Z3568,Z6869,Z3568,Z3568⟩⟩,⟨⟨Z869,Z5290,Z869,Z869⟩,⟨(R u1 Z1666 1),(R Z5701 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4114,Z7054,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4266,Z7118,(R u65 Z21 65)⟩,⟨Z917,(R Z5310 u120 120),Z917,Z917⟩,⟨Z1757,Z5745,Z1757,Z1757⟩,⟨Z2620,Z6460,Z2620,Z2620⟩⟩,⟨⟨Z296,(R Z4552 u127 127),Z7360,Z296⟩,⟨Z1107,(R Z5418 u93 93),Z1107,Z1107⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5842 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2850 u23 23) u39 39) u183 183),Z6714,(R (R (R Z2850 u23 23) u39 39) u183 183),(R (R (R Z2850 u23 23) u39 39) u183 183)⟩⟩,⟨⟨(R u76 Z525 76),Z4932,Z7688,(R u76 Z525 76)⟩,⟨Z1340,(R (R Z5507 u120 120) u127 127),Z1340,Z1340⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6032,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3071,Z6797,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z745 71),Z5202,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1545 126),(R Z5631 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2402,Z6252,Z2402,Z2402⟩,⟨Z3715,Z6899,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4366 u127 127),Z7176,(R u1 Z37 1)⟩,⟨(R u84 Z999 84),(R (R Z5337 u93 93) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u35 Z1821 35),(R Z5776 u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2666,Z6512,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z332 71),Z4602,Z7491,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z5436,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1971,(R Z5859 u127 127),Z1971,Z1971⟩,⟨Z2897,Z6734,Z2897,Z2897⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z4976 u93 93) u120 120),Z7754,(R u108 (R u76 Z587 76) 108)⟩,⟨Z1384,(R Z5537 u93 93),Z1384,Z1384⟩,⟨(R u108 Z2222 108),Z6080,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3208 126),Z6820,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z790 76),(R Z5222 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5651 u120 120) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z6318,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3805,Z6949,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4440,Z7239,(R u65 Z70 65)⟩,⟨(R u84 Z1015 84),(R Z5379 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 Z1862 108),Z5796,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2707 84),Z6564,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4660,Z7575,(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),Z5462,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2044,Z5958,Z2044,Z2044⟩,⟨(R u121 Z2955 121),Z6752,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,(R Z5011 u127 127),Z7840,Z629⟩,⟨(R (R (R Z1420 u12 12) u20 20) u156 156),(R Z5566 u93 93),(R (R (R Z1420 u12 12) u20 20) u156 156),(R (R (R Z1420 u12 12) u20 20) u156 156)⟩,⟨(R u108 Z2285 108),Z6148,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6846,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5274 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z5689,Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z6366,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3864,Z6999,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4494,Z7298,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1050,(R Z5402 u127 127),Z1050,Z1050⟩,⟨Z1908,(R Z5816 u127 127),Z1908,Z1908⟩,⟨Z2770,Z6628,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z467 76),Z4704,Z7624,(R u76 Z467 76)⟩,⟨(R Z1282 u93 93),Z5489,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2081 u120 120),Z5990,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),Z6774,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z685,(R Z5041 u127 127),Z685,Z685⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5595 u120 120),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2342,Z6200,Z2342,Z2342⟩,⟨Z3575,Z6876,Z3575,Z3575⟩⟩,⟨⟨(R (R Z885 u20 20) u146 146),Z5294,(R (R Z885 u20 20) u146 146),(R (R Z885 u20 20) u146 146)⟩,⟨(R u65 Z1695 65),(R Z5705 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6412,Z2560,Z2560⟩,⟨Z4204,Z7060,Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4312 u127 127),Z7136,(R u65 Z25 65)⟩,⟨(R (R (R Z943 u3 3) u23 23) u147 147),Z5316,(R (R (R Z943 u3 3) u23 23) u147 147),(R (R (R Z943 u3 3) u23 23) u147 147)⟩,⟨Z1762,(R Z5752 u127 127),Z1762,Z1762⟩,⟨(R u35 Z2630 35),Z6474,(R u35 Z2630 35),(R u35 Z2630 35)⟩⟩,⟨⟨(R u71 Z319 71),Z4570,Z7390,(R u71 Z319 71)⟩,⟨Z1119,(R Z5423 u93 93),Z1119,Z1119⟩,⟨Z1954,(R Z5847 u120 120),Z1954,Z1954⟩,⟨(R (R Z2873 u120 120) u127 127),Z6718,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z574 76),Z4948,Z7695,(R u76 Z574 76)⟩,⟨Z1349,(R Z5513 u93 93),Z1349,Z1349⟩,⟨(R u108 Z2164 108),Z6044,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3107 108),Z6805,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z751 71),Z5206,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1554,(R Z5637 u127 127),Z1554,Z1554⟩,⟨(R (R (R Z2423 u15 15) u39 39) u175 175),Z6272,(R (R (R Z2423 u15 15) u39 39) u175 175),(R (R (R Z2423 u15 15) u39 39) u175 175)⟩,⟨Z3738,Z6912,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4380 u93 93),Z7200,(R u1 Z41 1)⟩,⟨(R u84 Z1003 84),Z5344,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u35 Z1828 35),Z5781,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2671,Z6526,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z363 71),(R Z4620 u127 127),Z7503,(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5441,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1975,(R Z5863 u120 120),Z1975,Z1975⟩,⟨(R u57 Z2940 57),Z6738,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4984,Z7762,(R u108 (R u76 Z591 76) 108)⟩,⟨Z1389,(R (R Z5550 u93 93) u127 127),Z1389,Z1389⟩,⟨(R u108 Z2271 108),Z6094,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 Z3219 64),Z6826,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5232 u93 93) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1606,(R Z5662 u127 127),Z1606,Z1606⟩,⟨(R u64 Z2462 64),Z6332,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3830,Z6969,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4458 u120 120),Z7252,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1019 84),Z5383,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1871,Z5800,Z1871,Z1871⟩,⟨Z2719,Z6580,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z422 65),Z4668,Z7588,(R u65 Z422 65)⟩,⟨Z1235,(R Z5470 u120 120),Z1235,Z1235⟩,⟨(R (R (R Z2054 u8 8) u39 39) u168 168),Z5966,(R (R (R Z2054 u8 8) u39 39) u168 168),(R (R (R Z2054 u8 8) u39 39) u168 168)⟩,⟨(R u121 Z2959 121),Z6756,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z5020 u127 127),Z7848,(R Z649 u93 93)⟩,⟨(R u84 Z1425 84),(R Z5570 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2289 108),Z6164,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3335,Z6851,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z843 65),Z5279,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,Z5693,Z1649,Z1649⟩,⟨(R u57 Z2525 57),Z6380,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z4056,Z7029,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z267,(R Z4510 u127 127),Z7322,Z267⟩,⟨(R Z1074 u93 93),Z5406,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1918,(R Z5822 u127 127),Z1918,Z1918⟩,⟨(R u126 Z2807 126),Z6672,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4716,Z7631,(R u76 Z478 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5494,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z5998,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z6782,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z695,Z5047,Z695,Z695⟩,⟨Z1458,(R Z5605 u120 120),Z1458,Z1458⟩,⟨Z2347,Z6214,Z2347,Z2347⟩,⟨Z3593,Z6885,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z892 84),Z5298,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z6420,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z4220,Z7069,Z4220,Z4220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4232,Z7080,(R u1 Z7 1)⟩,⟨(R u84 Z903 84),Z5303,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1735 u162 162),(R Z5735 u120 120),(R Z1735 u162 162),(R Z1735 u162 162)⟩,⟨Z2607,Z6442,Z2607,Z2607⟩⟩,⟨⟨Z288,Z4528,Z7334,Z288⟩,⟨Z1082,(R Z5411 u127 127),Z1082,Z1082⟩,⟨Z1923,(R Z5832 u120 120),Z1923,Z1923⟩,⟨Z2825,Z6688,Z2825,Z2825⟩⟩,⟨⟨Z509,(R (R Z4728 u120 120) u127 127),Z7649,Z509⟩,⟨Z1320,(R Z5500 u120 120),Z1320,Z1320⟩,⟨(R u121 Z2121 121),Z6018,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),Z6788,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z703,Z5052,Z703,Z703⟩,⟨(R (R Z1470 u30 30) u61 61),Z5618,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6230,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3656,Z6890,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4340,Z7150,(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z5322,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u35 Z1779 35),Z5766,(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨Z2657,Z6490,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),(R Z4588 u127 127),Z7448,(R u71 Z325 71)⟩,⟨Z1126,(R Z5429 u93 93),Z1126,Z1126⟩,⟨Z1961,(R Z5852 u127 127),Z1961,Z1961⟩,⟨(R u64 Z2883 64),Z6725,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4955,Z7738,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1367,(R (R Z5520 u93 93) u127 127),Z1367,Z1367⟩,⟨(R u35 Z2200 35),Z6058,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R u126 Z3197 126),Z6810,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u144 144),Z5214,(R (R (R (R Z780 u8 8) u12 12) u15 15) u144 144),(R (R (R (R Z780 u8 8) u12 12) u15 15) u144 144)⟩,⟨(R (R (R Z1577 u15 15) u23 23) u159 159),(R Z5644 u120 120),(R (R (R Z1577 u15 15) u23 23) u159 159),(R (R (R Z1577 u15 15) u23 23) u159 159)⟩,⟨Z2429,Z6294,Z2429,Z2429⟩,⟨Z3780,Z6923,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4408 u93 93),Z7212,(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),Z5350,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1844 u44 44),(R Z5786 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2680,Z6538,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z368 71),(R Z4640 u120 120),Z7526,(R u71 Z368 71)⟩,⟨(R (R (R (R Z1203 u8 8) u20 20) u23 23) u152 152),Z5447,(R (R (R (R Z1203 u8 8) u20 20) u23 23) u152 152),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u152 152)⟩,⟨(R u71 Z2018 71),(R Z5868 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6745,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z606,Z4993,Z7803,Z606⟩,⟨Z1394,(R (R Z5558 u93 93) u127 127),Z1394,Z1394⟩,⟨(R u108 Z2276 108),Z6116,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6833,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u76 Z801 76),(R Z5244 u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u64 Z1615 64),Z5673,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u108 Z2485 108),Z6350,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3840,Z6982,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R (R (R Z165 u3 3) u12 12) u20 20) u132 132),Z4470,Z7263,(R (R (R (R Z165 u3 3) u12 12) u20 20) u132 132)⟩,⟨Z1028,Z5390,Z1028,Z1028⟩,⟨(R (R (R Z1894 u5 5) u39 39) u165 165),Z5807,(R (R (R Z1894 u5 5) u39 39) u165 165),(R (R (R Z1894 u5 5) u39 39) u165 165)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6600,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4684 u120 120),Z7595,(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),Z5479,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2069,Z5976,Z2069,Z2069⟩,⟨(R u121 Z2964 121),Z6763,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z654,Z5027,Z654,Z654⟩,⟨(R u76 Z1430 76),(R (R Z5580 u93 93) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6180,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3563,Z6858,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),Z5287,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1658 u128 128),Z5698,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2542 121),Z6394,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4104,Z7045,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u129 129),Z4248,Z7097,(R (R (R (R u1 Z18 1) u3 3) u5 5) u129 129)⟩,⟨Z908,(R Z5307 u120 120),Z908,Z908⟩,⟨Z1750,(R Z5740 u120 120),Z1750,Z1750⟩,⟨Z2612,Z6452,Z2612,Z2612⟩⟩,⟨⟨Z293,Z4536,Z7354,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5415 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,(R Z5837 u127 127),Z1931,Z1931⟩,⟨Z2836,Z6710,Z2836,Z2836⟩⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u15 15) u139 139),Z4927,Z7662,(R (R (R (R Z518 u3 3) u12 12) u15 15) u139 139)⟩,⟨Z1337,Z5504,Z1337,Z1337⟩,⟨Z2131,Z6026,Z2131,Z2131⟩,⟨(R u121 Z3059 121),Z6793,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5056 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1541 126),Z5628,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),Z6244,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3710,Z6895,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4352,Z7166,(R u65 Z34 65)⟩,⟨Z969,(R Z5326 u127 127),Z969,Z969⟩,⟨(R (R (R u35 (R Z1791 u3 3) 35) u39 39) u163 163),Z5772,(R (R (R u35 (R Z1791 u3 3) 35) u39 39) u163 163),(R (R (R u35 (R Z1791 u3 3) 35) u39 39) u163 163)⟩,⟨(R Z2663 u99 99),Z6500,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z329 71),Z4596,Z7459,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5433,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1966,(R Z5856 u127 127),Z1966,Z1966⟩,⟨(R u64 Z2887 64),Z6731,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4965 u127 127),Z7743,(R u76 Z583 76)⟩,⟨Z1378,(R (R Z5531 u93 93) u127 127),Z1378,Z1378⟩,⟨(R u35 Z2209 35),Z6068,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u126 Z3205 126),Z6816,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z785 76),(R Z5219 u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1585,Z5648,Z1585,Z1585⟩,⟨(R Z2448 u127 127),Z6308,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3787,Z6936,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,Z7225,(R u65 Z67 65)⟩,⟨(R u84 Z1012 84),Z5361,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 Z1858 108),Z5792,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2696 84),Z6552,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z387,Z4650,Z7541,Z387⟩,⟨(R u84 Z1209 84),Z5459,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,(R (R Z5872 u120 120) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2952 121),Z6749,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z621 u5 5) u15 15) u141 141),(R Z5001 u127 127),Z7815,(R (R (R Z621 u5 5) u15 15) u141 141)⟩,⟨Z1407,(R (R Z5563 u93 93) u120 120),Z1407,Z1407⟩,⟨(R u108 Z2280 108),Z6136,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6842,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z811,(R Z5255 u120 120),Z811,Z811⟩,⟨(R u64 Z1626 64),Z5680,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u108 Z2498 108),Z6360,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3861,Z6995,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4488,Z7293,(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R (R Z1046 u5 5) u23 23) u149 149),Z5399,(R (R (R Z1046 u5 5) u23 23) u149 149),(R (R (R Z1046 u5 5) u23 23) u149 149)⟩,⟨Z1902,(R Z5813 u127 127),Z1902,Z1902⟩,⟨Z2766,Z6620,Z2766,Z2766⟩⟩,⟨⟨Z460,Z4696,Z7607,Z460⟩,⟨(R u121 Z1271 121),Z5486,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2078,Z5984,Z2078,Z2078⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6770,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z680,Z5037,Z680,Z680⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5584 u93 93) u120 120),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2334,Z6192,Z2334,Z2334⟩,⟨Z3569,Z6871,Z3569,Z3569⟩⟩,⟨⟨Z873,(R Z5291 u127 127),Z873,Z873⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5702 u120 120),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u121 Z2550 121),Z6404,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z4116,Z7055,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4296,Z7129,(R u65 Z22 65)⟩,⟨(R (R (R (R Z938 u3 3) u20 20) u23 23) u147 147),(R (R Z5311 u120 120) u127 127),(R (R (R (R Z938 u3 3) u20 20) u23 23) u147 147),(R (R (R (R Z938 u3 3) u20 20) u23 23) u147 147)⟩,⟨Z1759,(R Z5746 u127 127),Z1759,Z1759⟩,⟨(R u35 Z2623 35),Z6462,(R u35 Z2623 35),(R u35 Z2623 35)⟩⟩,⟨⟨Z297,Z4562,Z7361,Z297⟩,⟨Z1108,(R Z5419 u93 93),Z1108,Z1108⟩,⟨Z1951,Z5843,Z1951,Z1951⟩,⟨Z2863,Z6715,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z529 76),(R Z4934 u120 120),Z7691,(R u76 Z529 76)⟩,⟨Z1341,(R Z5508 u127 127),Z1341,Z1341⟩,⟨(R (R Z2160 u44 44) u58 58),Z6036,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u64 Z3089 64),Z6798,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u71 Z746 71),Z5203,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1546 126),Z5634,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2404,Z6256,Z2404,Z2404⟩,⟨Z3716,Z6900,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4368 u127 127),Z7178,(R u1 Z38 1)⟩,⟨(R u84 Z1000 84),Z5341,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u35 Z1822 35),Z5777,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2667,Z6514,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z333 71),(R Z4612 u120 120),Z7496,(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z5438,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1972,(R Z5860 u120 120),Z1972,Z1972⟩,⟨(R u64 Z2898 64),Z6735,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z4978 u93 93) u127 127),Z7757,(R u108 (R u76 Z588 76) 108)⟩,⟨Z1386,(R Z5538 u93 93),Z1386,Z1386⟩,⟨Z2234,Z6082,Z2234,Z2234⟩,⟨(R u126 Z3209 126),Z6821,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z791 76),(R Z5226 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5652 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6320,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3806,Z6951,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4442,Z7245,(R u65 Z71 65)⟩,⟨(R u84 Z1016 84),Z5380,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1863,Z5797,Z1863,Z1863⟩,⟨(R u84 Z2708 84),Z6566,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4662 u120 120),Z7577,(R u65 Z415 65)⟩,⟨Z1222,(R Z5463 u127 127),Z1222,Z1222⟩,⟨Z2047,Z5960,Z2047,Z2047⟩,⟨(R u121 Z2956 121),Z6753,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z632,Z5012,Z7841,Z632⟩,⟨Z1421,(R Z5567 u93 93),Z1421,Z1421⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6152,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6847,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z5276 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1638,(R Z5690 u120 120),Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z6368,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3875,Z7000,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4502 u120 120),Z7299,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1070 u93 93),Z5403,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1909,Z5818,Z1909,Z1909⟩,⟨Z2771,Z6656,Z2771,Z2771⟩⟩,⟨⟨(R u76 Z469 76),(R Z4706 u127 127),Z7625,(R u76 Z469 76)⟩,⟨Z1288,Z5490,Z1288,Z1288⟩,⟨(R Z2082 u120 120),Z5992,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3021 57),Z6777,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z686,Z5042,Z686,Z686⟩,⟨(R u84 Z1438 84),Z5596,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2344,Z6202,Z2344,Z2344⟩,⟨Z3579,Z6881,Z3579,Z3579⟩⟩,⟨⟨(R (R Z887 u20 20) u146 146),(R Z5295 u120 120),(R (R Z887 u20 20) u146 146),(R (R Z887 u20 20) u146 146)⟩,⟨(R u65 Z1703 65),(R (R Z5706 u120 120) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6414,Z2576,Z2576⟩,⟨Z4214,Z7065,Z4214,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4316 u93 93),Z7137,(R u65 Z26 65)⟩,⟨(R u84 Z944 84),Z5317,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1763,Z5754,Z1763,Z1763⟩,⟨(R u35 Z2632 35),Z6476,(R u35 Z2632 35),(R u35 Z2632 35)⟩⟩,⟨⟨(R u71 Z320 71),Z4572,Z7406,(R u71 Z320 71)⟩,⟨Z1121,(R Z5424 u93 93),Z1121,Z1121⟩,⟨Z1955,Z5848,Z1955,Z1955⟩,⟨(R Z2874 u120 120),Z6719,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4949 u120 120),Z7696,(R u76 Z575 76)⟩,⟨Z1351,(R Z5514 u93 93),Z1351,Z1351⟩,⟨(R u108 Z2173 108),Z6046,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3117 108),Z6806,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z754,(R Z5207 u127 127),Z754,Z754⟩,⟨Z1557,Z5639,Z1557,Z1557⟩,⟨(R (R (R Z2425 u15 15) u39 39) u175 175),Z6276,(R (R (R Z2425 u15 15) u39 39) u175 175),(R (R (R Z2425 u15 15) u39 39) u175 175)⟩,⟨Z3739,Z6914,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4392 u93 93),Z7203,(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),Z5345,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1830,(R Z5782 u127 127),Z1830,Z1830⟩,⟨Z2672,Z6528,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z364 71),Z4622,Z7511,(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z5442 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1976,Z5864,Z1976,Z1976⟩,⟨(R u57 Z2941 57),Z6739,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4988 u120 120),Z7766,(R u108 (R u76 Z592 76) 108)⟩,⟨Z1390,(R Z5551 u93 93),Z1390,Z1390⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6100,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u64 Z3220 64),Z6827,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u76 Z797 76),(R Z5233 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1611,(R Z5669 u120 120),Z1611,Z1611⟩,⟨Z2463,Z6340,Z2463,Z2463⟩,⟨Z3833,Z6972,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,(R Z4460 u120 120),Z7254,Z141⟩,⟨(R u84 Z1020 84),Z5384,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1876,(R Z5801 u127 127),Z1876,Z1876⟩,⟨Z2731,Z6584,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z424 65),(R Z4670 u127 127),Z7589,(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5471,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u168 168),Z5968,(R (R (R Z2055 u8 8) u39 39) u168 168),(R (R (R Z2055 u8 8) u39 39) u168 168)⟩,⟨(R u121 Z2960 121),Z6758,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z650 u93 93),Z5022,Z7852,(R Z650 u93 93)⟩,⟨(R u76 Z1426 76),(R (R Z5571 u93 93) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,Z6168,Z2295,Z2295⟩,⟨Z3337,Z6853,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),Z5281,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1654 u128 128),Z5694,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2530 u177 177),Z6382,(R Z2530 u177 177),(R Z2530 u177 177)⟩,⟨Z4074,Z7036,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u134 134),(R Z4512 u127 127),Z7323,(R (R (R Z268 u5 5) u8 8) u134 134)⟩,⟨(R Z1075 u93 93),(R Z5407 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1919,Z5826,Z1919,Z1919⟩,⟨(R u126 Z2815 126),Z6680,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4720 u127 127),Z7633,(R u76 Z479 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5495,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z6783,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z699,(R Z5048 u120 120),Z699,Z699⟩,⟨Z1459,Z5606,Z1459,Z1459⟩,⟨(R u126 Z2377 126),Z6216,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3594,Z6886,Z3594,Z3594⟩⟩,⟨⟨(R u84 Z894 84),Z5299,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1723,Z5717,Z1723,Z1723⟩,⟨(R (R Z2586 u54 54) u58 58),Z6428,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z4224,Z7072,Z4224,Z4224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4236,Z7081,(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R Z5304 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1739,Z5736,Z1739,Z1739⟩,⟨Z2608,Z6444,Z2608,Z2608⟩⟩,⟨⟨Z289,Z4530,Z7341,Z289⟩,⟨Z1088,(R Z5412 u120 120),Z1088,Z1088⟩,⟨Z1924,(R Z5834 u127 127),Z1924,Z1924⟩,⟨Z2826,Z6702,Z2826,Z2826⟩⟩,⟨⟨(R (R (R (R Z514 u3 3) u12 12) u15 15) u139 139),(R Z4730 u127 127),Z7650,(R (R (R (R Z514 u3 3) u12 12) u15 15) u139 139)⟩,⟨Z1322,Z5501,Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z6020,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z6790,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z704,(R Z5053 u127 127),Z704,Z704⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5622 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6232,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3675,Z6891,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4342,Z7160,(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z5323,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u35 (R Z1787 u3 3) 35) u39 39) u163 163),Z5769,(R (R (R u35 (R Z1787 u3 3) 35) u39 39) u163 163),(R (R (R u35 (R Z1787 u3 3) 35) u39 39) u163 163)⟩,⟨(R Z2660 u99 99),Z6492,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 Z326 71),Z4590,Z7450,(R u71 Z326 71)⟩,⟨Z1127,(R (R Z5430 u93 93) u127 127),Z1127,Z1127⟩,⟨Z1962,Z5853,Z1962,Z1962⟩,⟨Z2884,Z6726,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z580 76),Z4957,Z7739,(R u76 Z580 76)⟩,⟨Z1372,(R Z5524 u93 93),Z1372,Z1372⟩,⟨(R u35 Z2204 35),Z6060,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u126 Z3198 126),Z6812,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u144 144),Z5215,(R (R (R Z782 u8 8) u15 15) u144 144),(R (R (R Z782 u8 8) u15 15) u144 144)⟩,⟨(R (R (R Z1578 u15 15) u23 23) u159 159),Z5645,(R (R (R Z1578 u15 15) u23 23) u159 159),(R (R (R Z1578 u15 15) u23 23) u159 159)⟩,⟨Z2431,Z6296,Z2431,Z2431⟩,⟨Z3782,Z6924,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4412 u93 93) u120 120),Z7214,(R u65 Z64 65)⟩,⟨(R u84 Z1009 84),(R Z5351 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 Z1855 108),(R (R Z5787 u120 120) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2683,Z6546,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z369 71),Z4644,Z7528,(R u71 Z369 71)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u152 152),Z5452,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u152 152),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u152 152)⟩,⟨(R u71 Z2019 71),(R Z5869 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z6746,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z609,Z4997,Z7806,Z609⟩,⟨Z1395,(R Z5559 u93 93),Z1395,Z1395⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6120,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6834,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u76 Z803 76),Z5245,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u64 Z1616 64),(R Z5677 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u108 Z2487 108),Z6352,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3841,Z6983,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20) u132 132),Z4472,Z7267,(R (R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20) u132 132)⟩,⟨Z1032,(R Z5394 u120 120),Z1032,Z1032⟩,⟨(R (R (R Z1897 u5 5) u39 39) u165 165),(R Z5808 u120 120),(R (R (R Z1897 u5 5) u39 39) u165 165),(R (R (R Z1897 u5 5) u39 39) u165 165)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6608,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4688,Z7596,Z436⟩,⟨(R u57 Z1254 57),(R Z5480 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2071,Z5978,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6764,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z657,Z5031,Z657,Z657⟩,⟨(R u84 Z1431 84),(R (R Z5581 u93 93) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6182,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,Z6860,Z3564,Z3564⟩⟩,⟨⟨Z859,Z5288,Z859,Z859⟩,⟨Z1659,(R Z5699 u120 120),Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6396,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z4108,Z7048,Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4252 u127 127),Z7102,(R u65 Z19 65)⟩,⟨Z909,Z5308,Z909,Z909⟩,⟨Z1752,Z5741,Z1752,Z1752⟩,⟨Z2613,Z6454,Z2613,Z2613⟩⟩,⟨⟨Z294,(R Z4544 u120 120),Z7357,Z294⟩,⟨Z1103,(R (R Z5416 u120 120) u127 127),Z1103,Z1103⟩,⟨Z1937,Z5839,Z1937,Z1937⟩,⟨(R (R (R Z2848 u23 23) u39 39) u183 183),Z6712,(R (R (R Z2848 u23 23) u39 39) u183 183),(R (R (R Z2848 u23 23) u39 39) u183 183)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u139 139),Z4928,Z7665,(R (R (R Z519 u3 3) u15 15) u139 139)⟩,⟨Z1338,(R Z5505 u127 127),Z1338,Z1338⟩,⟨Z2136,Z6028,Z2136,Z2136⟩,⟨(R u121 Z3060 121),Z6794,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z740 71),Z5193,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1542 126),(R Z5629 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2394 126),Z6246,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3712,Z6896,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R Z4360 u120 120),Z7170,Z35⟩,⟨(R u84 Z997 84),(R Z5332 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,(R Z5773 u127 127),Z1818,Z1818⟩,⟨(R Z2664 u99 99),Z6502,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z330 71),Z4598,Z7481,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z5434,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1968,(R Z5857 u120 120),Z1968,Z1968⟩,⟨Z2888,Z6732,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z584 76),(R Z4968 u93 93),Z7745,(R u76 Z584 76)⟩,⟨Z1379,(R Z5534 u93 93),Z1379,Z1379⟩,⟨(R Z2212 u44 44),Z6070,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3206 126),Z6817,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z787,Z5220,Z787,Z787⟩,⟨(R Z1600 u93 93),(R Z5649 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2449,Z6312,Z2449,Z2449⟩,⟨Z3801,Z6937,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4424,Z7235,(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R Z5370 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1859 108),Z5794,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2701 84),Z6560,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z389 1),Z4652,Z7543,(R u1 Z389 1)⟩,⟨Z1210,Z5460,Z1210,Z1210⟩,⟨Z2041,Z5954,Z2041,Z2041⟩,⟨(R u121 Z2953 121),Z6750,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z623 u5 5) u15 15) u141 141),Z5007,Z7817,(R (R (R Z623 u5 5) u15 15) u141 141)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u156 156),(R Z5564 u93 93),(R (R (R Z1415 u12 12) u20 20) u156 156),(R (R (R Z1415 u12 12) u20 20) u156 156)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6138,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6843,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z5256,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1633,Z5683,Z1633,Z1633⟩,⟨(R Z2504 u128 128),Z6362,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3862,Z6996,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4490,Z7294,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1047 u5 5) u23 23) u149 149),(R Z5400 u120 120),(R (R (R Z1047 u5 5) u23 23) u149 149),(R (R (R Z1047 u5 5) u23 23) u149 149)⟩,⟨Z1903,(R Z5814 u120 120),Z1903,Z1903⟩,⟨Z2767,Z6622,Z2767,Z2767⟩⟩,⟨⟨(R (R Z461 u12 12) u138 138),(R Z4700 u120 120),Z7621,(R (R Z461 u12 12) u138 138)⟩,⟨(R u121 Z1276 121),(R Z5487 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2079 u120 120),Z5986,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3018,Z6771,Z3018,Z3018⟩⟩,⟨⟨Z683,(R Z5039 u120 120),Z683,Z683⟩,⟨(R u84 Z1435 84),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,Z6196,Z2336,Z2336⟩,⟨Z3570,Z6872,Z3570,Z3570⟩⟩,⟨⟨Z881,Z5292,Z881,Z881⟩,⟨(R u65 Z1692 65),Z5703,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6408,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R Z4120 u127 127),Z7058,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4308,Z7132,(R u65 Z23 65)⟩,⟨(R (R (R (R Z940 u3 3) u20 20) u23 23) u147 147),(R Z5312 u127 127),(R (R (R (R Z940 u3 3) u20 20) u23 23) u147 147),(R (R (R (R Z940 u3 3) u20 20) u23 23) u147 147)⟩,⟨Z1760,(R Z5750 u120 120),Z1760,Z1760⟩,⟨(R u35 Z2625 35),Z6464,(R u35 Z2625 35),(R u35 Z2625 35)⟩⟩,⟨⟨Z298,Z4564,Z7372,Z298⟩,⟨Z1114,(R Z5420 u93 93),Z1114,Z1114⟩,⟨Z1952,(R Z5844 u120 120),Z1952,Z1952⟩,⟨Z2864,Z6716,Z2864,Z2864⟩⟩,⟨⟨Z545,(R Z4936 u127 127),Z7692,Z545⟩,⟨Z1346,(R Z5509 u93 93),Z1346,Z1346⟩,⟨(R (R Z2161 u46 46) u58 58),Z6040,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6800,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z748 71),Z5204,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1547 u93 93),(R Z5635 u120 120),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2407,Z6260,Z2407,Z2407⟩,⟨Z3733,Z6901,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4372 u93 93),Z7185,(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),Z5342,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u35 Z1824 35),Z5779,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2668,Z6516,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z361 71),Z4614,Z7498,(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5439,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1973,(R (R Z5861 u120 120) u127 127),Z1973,Z1973⟩,⟨(R Z2901 u54 54),Z6736,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u76 Z589 76),Z4979,Z7760,(R u76 Z589 76)⟩,⟨Z1387,(R (R Z5541 u93 93) u127 127),Z1387,Z1387⟩,⟨(R Z2241 u99 99),Z6084,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6823,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z794,(R Z5227 u93 93),Z794,Z794⟩,⟨(R Z1604 u127 127),(R Z5660 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2453 u127 127),Z6328,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3827,Z6961,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4452,Z7249,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5381 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1864 108),Z5798,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u84 Z2712 84),Z6568,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4664 u120 120),Z7578,(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),Z5464,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2052 u8 8) u39 39) u168 168),Z5962,(R (R (R Z2052 u8 8) u39 39) u168 168),(R (R (R Z2052 u8 8) u39 39) u168 168)⟩,⟨(R u121 Z2957 121),Z6754,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z646 u93 93),Z5016,Z7842,(R Z646 u93 93)⟩,⟨(R u84 Z1422 84),(R Z5568 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6160,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6848,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u1 Z827 1),Z5277,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1640,Z5691,Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6370,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3880,Z7001,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z247,(R Z4504 u120 120),Z7318,Z247⟩,⟨Z1072,Z5404,Z1072,Z1072⟩,⟨Z1911,Z5819,Z1911,Z1911⟩,⟨(R u126 Z2803 126),Z6664,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z473,(R Z4708 u127 127),Z7626,Z473⟩,⟨Z1290,(R Z5491 u120 120),Z1290,Z1290⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6779,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z689,(R Z5044 u120 120),Z689,Z689⟩,⟨(R u76 Z1439 76),(R Z5597 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2345,Z6204,Z2345,Z2345⟩,⟨Z3589,Z6883,Z3589,Z3589⟩⟩,⟨⟨(R (R Z888 u20 20) u146 146),Z5296,(R (R Z888 u20 20) u146 146),(R (R Z888 u20 20) u146 146)⟩,⟨(R u65 Z1704 65),(R Z5707 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6416,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z4216,Z7067,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4320,Z7143,(R u65 Z27 65)⟩,⟨(R u84 Z945 84),Z5318,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1764,(R Z5758 u120 120),Z1764,Z1764⟩,⟨Z2635,Z6484,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z321 71),(R Z4578 u120 120),Z7413,(R u71 Z321 71)⟩,⟨Z1123,(R Z5426 u93 93),Z1123,Z1123⟩,⟨Z1957,(R Z5849 u127 127),Z1957,Z1957⟩,⟨(R (R Z2875 u120 120) u127 127),Z6721,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4952 u93 93),Z7699,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1358,(R Z5517 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2177 108),Z6048,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3119 u128 128),Z6807,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z758,(R Z5208 u93 93),Z758,Z758⟩,⟨Z1560,(R Z5640 u120 120),Z1560,Z1560⟩,⟨(R (R (R Z2426 u15 15) u39 39) u175 175),Z6284,(R (R (R Z2426 u15 15) u39 39) u175 175),(R (R (R Z2426 u15 15) u39 39) u175 175)⟩,⟨Z3763,Z6918,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4396 u93 93),Z7207,(R u1 Z43 1)⟩,⟨(R u84 Z1005 84),Z5347,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1831,(R Z5783 u120 120),Z1831,Z1831⟩,⟨Z2674,Z6530,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z365 71),Z4624,Z7512,(R u71 Z365 71)⟩,⟨Z1177,Z5444,Z1177,Z1177⟩,⟨(R u71 Z2007 71),(R Z5865 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z6740,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4989,Z7767,(R u76 Z593 76)⟩,⟨Z1391,(R Z5552 u93 93),Z1391,Z1391⟩,⟨(R u108 Z2273 108),Z6104,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u64 Z3221 64),Z6828,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z798,(R (R Z5234 u93 93) u127 127),Z798,Z798⟩,⟨Z1612,Z5670,Z1612,Z1612⟩,⟨(R u64 Z2464 64),Z6342,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3835,Z6973,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20) u132 132),Z4464,Z7255,(R (R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20) u132 132)⟩,⟨(R u84 Z1021 84),(R Z5387 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1879,(R Z5804 u120 120),Z1879,Z1879⟩,⟨Z2735,Z6592,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),(R Z4672 u127 127),Z7591,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5473,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,Z5970,Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z6759,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z651 u93 93),Z5023,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1427,(R Z5573 u93 93),Z1427,Z1427⟩,⟨Z2308,Z6172,Z2308,Z2308⟩,⟨Z3339,Z6854,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z847 65),(R Z5282 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1655 u128 128),(R Z5695 u120 120),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2535 121),Z6384,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4086,Z7039,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u134 134),Z4514,Z7329,(R (R (R Z269 u5 5) u8 8) u134 134)⟩,⟨Z1076,Z5408,Z1076,Z1076⟩,⟨Z1920,Z5828,Z1920,Z1920⟩,⟨(R u126 Z2816 126),Z6682,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4722 u120 120),Z7634,(R u76 Z480 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5496 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z6008,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z6784,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z700,Z5049,Z700,Z700⟩,⟨Z1461,(R Z5614 u120 120),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z6224,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3595,Z6887,Z3595,Z3595⟩⟩,⟨⟨Z899,(R Z5300 u120 120),Z899,Z899⟩,⟨Z1724,(R Z5722 u120 120),Z1724,Z1724⟩,⟨Z2589,Z6430,Z2589,Z2589⟩,⟨Z4226,Z7073,Z4226,Z4226⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40028 ok40028)
