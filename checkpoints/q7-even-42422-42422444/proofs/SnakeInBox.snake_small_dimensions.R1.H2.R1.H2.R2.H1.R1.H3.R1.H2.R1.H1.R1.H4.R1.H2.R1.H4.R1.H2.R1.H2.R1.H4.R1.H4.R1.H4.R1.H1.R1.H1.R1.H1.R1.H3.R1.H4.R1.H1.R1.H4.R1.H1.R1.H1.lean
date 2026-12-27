import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s39244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 7453367392674450538516) (lf 57349)) (node (lf 1008911880251736208) (lf 1026906484061798428) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125907840311429) (lf 1117024657037197364) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175112393) (lf 1130507969201946632) (lf 16175112393) (lf 16175112393))) (node (node (lf 13490069641) (lf 136348770959400) (lf 1071957877524906022) (lf 13490069641)) (node (lf 783720904639398026) (lf 981896874993221672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 117661166649402) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 1130488178931875862) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 954868683447631936) (lf 1450129) (lf 1450129)) (node (lf 864788446912544912) (lf 8265006130714777223212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 8412670166292385923136) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 1130507971215212582) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 85769020932124) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 981890277923356724) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162959) (lf 9371981933915436531796) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178801) (lf 1103500669115629636) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335429) (lf 3375473) (lf 8191147084731138834454) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1026915279751708712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 8043645207327418089526) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 1130485979237498892) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098442) (lf 105557411659787) (lf 8781532981377116962864) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 1026943867054456872) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 1080980466318344250) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 1130514567211335702) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1080983766665396314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9150566939844758159404) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 8855419045659984740416) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 138001058709546) (lf 3326217) (lf 3326217))) (node (node (lf 981871590655615114) (lf 109961632235548) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1144019871287656622) (lf 136352864600116) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9371954918370892693662) (lf 9371981935014948159574) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3440961) (lf 1130534362850115672) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 972878684917268506) (lf 2483101701)) (node (lf 125355869642884) (lf 126450682724392) (lf 125355869642884) (lf 125355869642884)) (node (lf 927853687049044106) (lf 7896161326730020814902) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140203907735783) (lf 134699570216972) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 253959) (lf 139646432870411) (lf 8781532989073698357310) (lf 253959)) (node (lf 4228243495) (lf 963864884029063212) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 1144034160575987770) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 137999044624410) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777031044682629126) (lf 954848888546983964) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 9372062976718496792620) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675210) (lf 1008922878186094676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326229) (lf 1103492971191943216) (lf 3326229) (lf 3326229))) (node (node (lf 2080595991) (lf 8265006121918684200988) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1117009263874179124) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 9150621011627589025888) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 972878683709308936) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 85770967138332) (lf 972878685588357156) (lf 13221798021)) (node (lf 26940786663461) (lf 125351036928040) (lf 26940786663461) (lf 26940786663461)) (node (lf 120960038027404) (lf 9372026953419035902006) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194289) (lf 1103475377126588436) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433759) (lf 112155286781963) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 9150404810258172526636) (lf 35737416605737) (lf 35737416605737)) (node (lf 65427317907527) (lf 954873085050912832) (lf 65427317907527) (lf 65427317907527)) (node (lf 1720444884563640414) (lf 1103489671851704356) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1515671) (lf 8412490002516081475612) (lf 1515671) (lf 1515671)) (node (lf 34638576115755) (lf 13422247988) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 8043744298613848326220) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 138003206307928) (lf 3211559) (lf 3211559))) (node (node (lf 1302685) (lf 918820093004709916) (lf 1302685) (lf 1302685)) (node (lf 11953940561512599404548) (lf 1026943867054456884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 65428391780423) (lf 1103463281693196296) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359067) (lf 8191020978444014092300) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548869) (lf 3457383) (lf 6493947550754970746902) (lf 548869)) (node (lf 2886000675) (lf 9371981903129110954012) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 918834384642457654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355549855972) (lf 137997836664840) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 221195) (lf 94567328596012) (lf 8191327237512327004198) (lf 221195)) (node (lf 1417261) (lf 963886874261880872) (lf 1417261) (lf 1417261)) (node (lf 7583932433) (lf 131954818023482) (lf 7583932433) (lf 7583932433)) (node (lf 2056371) (lf 1130494776001740822) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 9371810775139363586092) (lf 1466419) (lf 1466419)) (node (lf 119311441764553) (lf 9371900858127027437632) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326211) (lf 137999849930790) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 819740897981153308) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705567) (lf 105560230330420) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862815) (lf 9372026969911710318676) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326257) (lf 138002265882694) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335431) (lf 3482023) (lf 999900282413105174) (lf 1335431)) (node (lf 55528357437477) (lf 1116987273641295912) (lf 55528357437477) (lf 55528357437477)) (node (lf 50032947060803) (lf 864791191127326774) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574823) (lf 1130493675819008012) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293049477) (lf 112155286732807) (lf 882809992917844030) (lf 95118293049477)) (node (lf 96768634470564) (lf 1080990361923141672) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698602707) (lf 1026938369496236090) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 1103512760656707606) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 1144039658134208523) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437260579116744491030) (lf 8855464070661142249516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 1008911876761583680) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 1130514568553513002) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 981870486714007580) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019320927797406) (lf 981896874993221684) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 193520556818520) (lf 9372062999808240975958) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195205) (lf 828752500516749320) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 828753601907441700) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 139646432870440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 8486466144289054965814) (lf 1679437) (lf 1679437)) (node (lf 140203907735727) (lf 1103500665357533196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 81605370723245044590002182) (lf 981884783385329718) (lf 1071964470836248644) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1035922479140732972) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406084) (lf 1080989262411497530) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161176) (lf 1130525562596212762) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671546515) (lf 85769020833820) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 918834384642424884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1008923977697722454) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 1103503966308384816) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 8855301932278463594524) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1026938369496236084) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 9372063005305799114848) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211601) (lf 5534689831825006821388) (lf 3211601) (lf 3211601)))) (node (node (node (lf 319495) (lf 963856091224653852) (lf 8191264186018032074788) (lf 319495)) (node (lf 1333091880732508196) (lf 136347495383080) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 647243) (lf 954868679756480570) (lf 647243) (lf 647243)) (node (lf 974899) (lf 134702523645972) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 123154362794042) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 918828887084318764) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511405016791359471638) (lf 1035937878343729216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310257855) (lf 1130514568150859812) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14564139159) (lf 9371720694350722990108) (lf 14564139159) (lf 14564139159)) (node (lf 483381) (lf 119852807700532) (lf 483381) (lf 483381)) (node (lf 53332690001951) (lf 8412679184486756958292) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326247) (lf 138004682702958) (lf 3326247) (lf 3326247))) (node (node (lf 1843359) (lf 8486457122796149047324) (lf 1843359) (lf 1843359)) (node (lf 125907571876035) (lf 1117015860944044084) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400242012121219110) (lf 1103466580228128776) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490139) (lf 828753600296828940) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3441003) (lf 828753600967917590) (lf 548875)) (node (lf 11476967587) (lf 94561490010152) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 1008906378532044854) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355549839560) (lf 1130522262853320712) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1269899) (lf 1144008871808172043) (lf 999900283755282474) (lf 1269899)) (node (lf 3020251173) (lf 1117009263874179112) (lf 3020251173) (lf 3020251173)) (node (lf 1513271053890732048) (lf 963882476215304250) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 9224480056518695862450) (lf 134702523662358) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 1117004867103031372) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 9150539918246993887276) (lf 3959873587) (lf 3959873587)) (node (lf 14564384969) (lf 963875880487796800) (lf 14564384969) (lf 14564384969)) (node (lf 3482023) (lf 1130522264866586662) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 7822239228152575868956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251522628260181950494) (lf 112163608428596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612367) (lf 9150566962934502342742) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359031) (lf 138003608223814) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3375481) (lf 8781505945485701529622) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 105557411659816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 981894682144096310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574767) (lf 1130496974353940492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6346382602072256233604) (lf 123154362794036) (lf 1071964475802632260) (lf 6346382602072256233604)) (node (lf 1433647) (lf 139646433312808) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1117010363385823290) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 1130494776270176282) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 131950724382826) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 8855473077860397006892) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 8855473088855513284672) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 1130534359763107882) (lf 3244303) (lf 3244303))) (node (node (lf 10537361549) (lf 85769020981276) (lf 10537361549) (lf 10537361549)) (node (lf 106115691389105) (lf 1117004865827602484) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095064) (lf 8855473103149164445786) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211591) (lf 828753600028393480) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 7010528450110397169700) (lf 10000343173)) (node (lf 100617059360931) (lf 1026920777309929512) (lf 100617059360931) (lf 100617059360931)) (node (lf 5167947789) (lf 9371927874227233570870) (lf 5167947789) (lf 5167947789)) (node (lf 1144046262788341934) (lf 1130534357749841932) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1433745) (lf 1035927979182309430) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1144008871808237612) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834291348) (lf 1117019159478976570) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121531563521802424) (lf 1103475378200330276) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118209782145171) (lf 6715389547731715719196) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 1008906378532012084) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 1117012567778066522) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 134702926594110) (lf 3195163) (lf 3195163))) (node (node (lf 1564831) (lf 954873082634993692) (lf 1564831) (lf 1564831)) (node (lf 1017928978064244931) (lf 1144031961552699444) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15369789637) (lf 9150666050922397696102) (lf 15369789637) (lf 15369789637)) (node (lf 3391829) (lf 6272559594774731063308) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 94567328481320) (lf 7453277330577507614758) (lf 1368199)) (node (lf 58827831894059) (lf 954868679756480552) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 1026926274868150330) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 1103489670777962516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 7114014731) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645356941328) (lf 1026915279751823404) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9076798002144061571222) (lf 8265060184905422045248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1148555360443547838) (lf 1103512761596231716) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12416360585) (lf 109961632186396) (lf 12416360585) (lf 12416360585)) (node (lf 532525) (lf 7114014772) (lf 532525) (lf 532525)) (node (lf 69825364451407) (lf 9371927890719907987540) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522857) (lf 1130514569895690302) (lf 3522857) (lf 3522857))) (node (node (lf 1843357) (lf 9150548916650155622428) (lf 1843357) (lf 1843357)) (node (lf 117111747322053) (lf 1144039658134208564) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 1103473177297993736) (lf 16577781927) (lf 16577781927)) (node (lf 3440993) (lf 972878683977744396) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 8781415873493153955862) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 954857684640038952) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504384708614) (lf 1080963973643714614) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1630363545429098538) (lf 1130534357481406472) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 42334217805837) (lf 3892740107) (lf 8781623050071129653290) (lf 42334217805837)) (node (lf 3288702989) (lf 1026938369496236072) (lf 3288702989) (lf 3288702989)) (node (lf 5704933443) (lf 1144026463994478650) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 1130511268676403222) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 117657073172566) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 9371909854331165917228) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 8265123235300205346880) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 1130534359494672422) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 8486322014807327686684) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117023) (lf 123158724870196) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161194702) (lf 9150593984532266614870) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244351) (lf 1103512764146368586) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 8781650060673777647638) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 117653515960360) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416455883) (lf 8486421108292781178934) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 138001058463756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980775231620) (lf 126453166161972) (lf 972888582535184458) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 864785690750517292) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1035947767908483130) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 138001058578458) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670533) (lf 85765396955164) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1116987273641803820) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 1144019866924957760) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178773) (lf 1130507971886301232) (lf 3178773) (lf 3178773))) (node (node (lf 10537312397) (lf 900825489059872796) (lf 10537312397) (lf 10537312397)) (node (lf 106115624272048) (lf 1008922871206674484) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 9372026973210245202010) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 828759097586614280) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 85765396856839) (lf 7969786163542802956324) (lf 11074117765)) (node (lf 1035923583015338118) (lf 112155286781992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 8855473083357955145782) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144045712428351662) (lf 1130488178797658132) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695883) (lf 105562176487482) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 8412535047308448284716) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 139646433312826) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 134702523777060) (lf 2007261) (lf 2007261))) (node (node (lf 10134659209) (lf 7527046286976412385308) (lf 10134659209) (lf 10134659209)) (node (lf 4228341803) (lf 1080963973643681844) (lf 4228341803) (lf 4228341803)) (node (lf 14832804045) (lf 1117018065336205412) (lf 14832804045) (lf 14832804045)) (node (lf 3359011) (lf 16845832262) (lf 3359011) (lf 3359011))) (node (node (lf 14966579355) (lf 1080973872201596956) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 119853881704500) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 1144050653250650218) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178841) (lf 7231790286609372577804) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740061023700435124228) (lf 116557292929064) (lf 101166210400294) (lf 9740061023700435124228)) (node (lf 90068884532267570048622602) (lf 1080969471201902632) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 1116998268757737530) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1103500665894404116) (lf 2007251) (lf 2007251))) (node (node (lf 1187981) (lf 136348770959418) (lf 1187981) (lf 1187981)) (node (lf 106114751766673) (lf 1116987273641410604) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 9371864829330008408128) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 1130500274633703462) (lf 3187075) (lf 3187075))) (node (node (lf 1777801) (lf 981870486713958428) (lf 1777801) (lf 1777801)) (node (lf 368669) (lf 109964048203828) (lf 368669) (lf 368669)) (node (lf 105785658223678075989245982) (lf 9371954912317672259668) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260715) (lf 1130534361105285182) (lf 3260715) (lf 3260715))) (node (node (lf 1581201) (lf 8486511165991677591580) (lf 1581201) (lf 1581201)) (node (lf 117111478853765) (lf 1144040757645852724) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712081639) (lf 1130500272620437512) (lf 16712081639) (lf 16712081639)) (node (lf 3391845) (lf 7969732111551181389844) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90117) (lf 3359079) (lf 1071938082557181972) (lf 90117)) (node (lf 1335331) (lf 8855464061865049227292) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 1144046255204073524) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711983305) (lf 1103489669972656136) (lf 16711983305) (lf 16711983305))) (node (node (lf 900799099506311300) (lf 94561490010123) (lf 855775193363628070) (lf 900799099506311300)) (node (lf 95669055742090) (lf 1008918473160097832) (lf 95669055742090) (lf 95669055742090)) (node (lf 130856783569098) (lf 119860189937722) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023603) (lf 1103472078725873686) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 981890280943468608) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880044) (lf 8412580083304722071596) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1549291054346977364) (lf 8486457142587358347328) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3260675) (lf 1103489671985922086) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 1080949679992504348) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956087) (lf 1008911876090232884) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862871) (lf 1080980466318524500) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211569) (lf 1130525565414785092) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597573) (lf 3408241) (lf 882806692101259286) (lf 1597573)) (node (lf 1351717) (lf 1035922479140667432) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 8265006136212335362102) (lf 14564270217) (lf 14564270217)) (node (lf 62129856929895) (lf 1103466580496564236) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293082253) (lf 105562444922932) (lf 972874282441424944) (lf 95118293082253)) (node (lf 95119232770189) (lf 1117015860944044072) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1144030862041055290) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 1103500666028621846) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 1117012563684425818) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 8412724198492798189612) (lf 34638307680295) (lf 34638307680295)) (node (lf 9150593986187843240136) (lf 9371927879724791709760) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3178765) (lf 1130507971483648042) (lf 3178765) (lf 3178765))) (node (node (lf 981870491076804746) (lf 918820090991296540) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1144019871287656606) (lf 139651399532596) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9371950412022486253726) (lf 1144031961552863318) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522881) (lf 1103512765488545886) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 999900282681540634) (lf 4630585349)) (node (lf 1368103) (lf 7113965608) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 8265096208204882935862) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507192058063) (lf 137998105100300) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385055) (lf 100059450884107) (lf 1071961172301365310) (lf 385055)) (node (lf 7449468967) (lf 981879282806980652) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785989) (lf 1035951066443415610) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 1130514567479771162) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238822162438) (lf 963856087935942684) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 100059450884148) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675162) (lf 1117009269243183188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 1130514568956166192) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 8412580074508629049372) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 1144030862041055284) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 9371981940512506298464) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 1071957875511640072) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7231862348606289805445) (lf 85765799510027) (lf 999900283352629284) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 126450682773544) (lf 22542605918217) (lf 22542605918217)) (node (lf 990904631520952460) (lf 9372062982216054931510) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175186096) (lf 1130496974890811412) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695903) (lf 116553870163979) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 9371765739143089799212) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 963880284305670208) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640382) (lf 134701180829732) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1777815) (lf 774704904928591900) (lf 1777815) (lf 1777815)) (node (lf 34638576050203) (lf 112155286782004) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 9371927886321861476428) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 134705074077790) (lf 3227943) (lf 3227943))) (node (node (lf 12953313437) (lf 7896161312436369653788) (lf 12953313437) (lf 12953313437)) (node (lf 11953940565910645915652) (lf 1035951066443415604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808136231) (lf 1130484879457419272) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 8781316788803793485836) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3539303) (lf 7010456384819777716246) (lf 155655)) (node (lf 3422904355) (lf 1080949679992946716) (lf 3422904355) (lf 3422904355)) (node (lf 8412670170696942895236) (lf 954863182198292534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131956832239816) (lf 1103492968507588616) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 352267) (lf 1026915279751708683) (lf 7969786166841337839658) (lf 352267)) (node (lf 26941055131685) (lf 1008922871206674472) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513262256589733904) (lf 136352864600122) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 1859795) (lf 1130496975025029142) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 13422911594) (lf 3422773267) (lf 3422773267)) (node (lf 3691421747) (lf 1117002670294368300) (lf 3691421747) (lf 3691421747)) (node (lf 14564384981) (lf 8043744292016778559552) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 1103492970520854566) (lf 3350935) (lf 3350935))) (node (node (lf 50029859659795) (lf 7084369465202851627036) (lf 50029859659795) (lf 50029859659795)) (node (lf 96111964126363120197550110) (lf 1080969471201902644) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245099727) (lf 8265123247394833252438) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375413) (lf 134704670638150) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3359091) (lf 1071957876451164182) (lf 1597575)) (node (lf 55528894308389) (lf 1144008871808172072) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979623499) (lf 8855301946572114755638) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 1103473177566429196) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112710479093893) (lf 116553870114827) (lf 972881985465417790) (lf 112710479093893)) (node (lf 96768634470540) (lf 1144040757645852712) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430134467) (lf 1035945568885194810) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 1130534358420930582) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 1080990363735162982) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 9150593972437638709312) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 1103500667370799146) (lf 3326221) (lf 3326221))) (node (node (lf 1946378261) (lf 1008892084880883740) (lf 1946378261) (lf 1946378261)) (node (lf 1581121) (lf 1008918473160097844) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 8486511200076538052698) (lf 15101321437) (lf 15101321437)) (node (lf 3227973) (lf 738665110377365512) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 7453232293481722200100) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 100059450884136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996997) (lf 9371909859828724056118) (lf 5167996997) (lf 5167996997)) (node (lf 140203773452495) (lf 1103503963892465676) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187979) (lf 981884783653765174) (lf 999910174259494982) (lf 1187979)) (node (lf 12819243183) (lf 94565113954348) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406036) (lf 1144039658134208570) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25233924184) (lf 1130534358689366042) (lf 25233924184) (lf 25233924184))) (node (node (lf 12282159251) (lf 1116978477548240924) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 954863182198259764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 1117010368754810966) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 1130525564072607792) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 9150449837458353291292) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 1035945568885194804) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 9150666049822886068324) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244369) (lf 5682263784414951669772) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 1116978478823964700) (lf 828755801064947750) (lf 581639)) (node (lf 1333088032240467976) (lf 139646432919592) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 647239) (lf 963875879145439290) (lf 647239) (lf 647239)) (node (lf 811091) (lf 138001058529300) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 125351036928011) (lf 1140957193) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 954857684640153644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 1080973874617516096) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203773386943) (lf 1103500666968145956) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1220745) (lf 819740897712701468) (lf 1220745) (lf 1220745)) (node (lf 483373) (lf 123151745237044) (lf 483373) (lf 483373)) (node (lf 69825498701903) (lf 8855401042256591503444) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408169) (lf 1130511271360757822) (lf 3408169) (lf 3408169))) (node (node (lf 15101075615) (lf 954848890023739420) (lf 15101075615) (lf 15101075615)) (node (lf 117111747289283) (lf 1035953265466703924) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238163494748198) (lf 1130488177992351752) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162463) (lf 7969759128750899150860) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 7010510428015306260502) (lf 286739)) (node (lf 12013838499) (lf 819749693805658152) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1026920777309962294) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 1103503963624030216) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 100059182432267) (lf 8781532978078582079530) (lf 1400971)) (node (lf 24741897609229) (lf 1144030862041055272) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 981896874993221690) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 138001058545686) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 963886877550231636) (lf 12013707411) (lf 12013707411)) (node (lf 3691405347) (lf 9371900847131911159852) (lf 3691405347) (lf 3691405347)) (node (lf 16711885015) (lf 8855401031261475225664) (lf 16711885015) (lf 16711885015)) (node (lf 3547567) (lf 1103503965637296166) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 8043600157037493141532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372703) (lf 116561655005236) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612319) (lf 9371927891819419615318) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408183) (lf 134706147213382) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3408249) (lf 972859988790263830) (lf 1335443)) (node (lf 125905692565667) (lf 13422198824) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 7822338321638029361206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1103478675124649996) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7526974222789667537028) (lf 125351036878859) (lf 118759604551750) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1144046255204073512) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1144031961552699450) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 1130496975293464602) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 136348770959466) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 9150620983040286703660) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 9371981922920320254016) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 134702523875376) (lf 3260687) (lf 3260687))) (node (node (lf 14832345243) (lf 1080949679992553500) (lf 14832345243) (lf 14832345243)) (node (lf 12953575609) (lf 1144026463994478644) (lf 12953575609) (lf 12953575609)) (node (lf 1859683) (lf 9371981937213971415130) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 7453232278088559411208) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 9060024331) (lf 7969759141945038684196) (lf 11074084997)) (node (lf 127005875298467) (lf 1144014369366392872) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495237412451287052) (lf 9150593966940080570422) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317645164718) (lf 1103464382010146836) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695889) (lf 100064887128118) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 819749694074175532) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 1144040757645852730) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 1130496975964553252) (lf 2089211) (lf 2089211))) (node (node (lf 118209782210711) (lf 774704901707366428) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 1026920777309929524) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 1144034165542338650) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 138001461477438) (lf 3244315) (lf 3244315))) (node (node (lf 1826975) (lf 981894680399265820) (lf 1826975) (lf 1826975)) (node (lf 1613893) (lf 1008926169741606964) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 9372026979807314968678) (lf 15369789605) (lf 15369789605)) (node (lf 3424597) (lf 6493920523659648335884) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 9060122664) (lf 7969786164642314584102) (lf 1122313)) (node (lf 58827831861283) (lf 981890277923356712) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989323) (lf 1035933474257109050) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 137998641971220) (lf 2023669) (lf 2023669))) (node (node (lf 139273) (lf 9329000506) (lf 139273) (lf 139273)) (node (lf 106114751783085) (lf 1035922479140782124) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108004270019068054) (lf 8412634137495366893632) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1148555359906676926) (lf 1130534359360454692) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14563844233) (lf 918820090991247388) (lf 14563844233) (lf 14563844233)) (node (lf 532509) (lf 131948912001076) (lf 532509) (lf 532509)) (node (lf 69825364451359) (lf 8412724220483030745172) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162411) (lf 1103500668712976446) (lf 3162411) (lf 3162411))) (node (node (lf 12953297041) (lf 8265123215508996046876) (lf 12953297041) (lf 12953297041)) (node (lf 125907840344261) (lf 126450951569460) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846502) (lf 1130494775062216712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 999900281742016524) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 828759098526138390) (lf 1106053)) (node (lf 15235080355) (lf 963864884028997672) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511622) (lf 1116992771199549494) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1630363545428901930) (lf 1103463281961631756) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 80999653353768227677749252) (lf 9328607284) (lf 972878686393663536) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 1117010363385823272) (lf 3020201997) (lf 3020201997)) (node (lf 5704933395) (lf 963886874261880890) (lf 5704933395) (lf 5704933395)) (node (lf 8523817079) (lf 134700241305622) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 1117010364661170262) (lf 14161207443) (lf 14161207443)) (node (lf 100067571941522) (lf 8486484153190006341676) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711885013) (lf 8412697187890150195264) (lf 16711885013) (lf 16711885013)) (node (lf 3227913) (lf 1103478677137915946) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 819740901202378780) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833775) (lf 126457259802676) (lf 140200551833775) (lf 140200551833775)) (node (lf 8265145767599913156766) (lf 9371954913417183887446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277119) (lf 1130534361910591562) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 3506553) (lf 828753601236353050) (lf 1089541)) (node (lf 1026915284114751620) (lf 119852807651368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 918834386655871030) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332567638062) (lf 1130507969470382092) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 139275) (lf 131950724382772) (lf 999917876880851032) (lf 139275)) (node (lf 3154468903) (lf 109962705928236) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 119853881704506) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114783927) (lf 1130507970409906202) (lf 17114783927) (lf 17114783927))) (node (node (lf 954848892909928580) (lf 85765799608348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 1144008871808679980) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 9372026958916594040896) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 1103489672657010736) (lf 3195157) (lf 3195157))) (node (node (lf 14832345229) (lf 7527136358968959959068) (lf 14832345229) (lf 14832345229)) (node (lf 1597507) (lf 1026937269984591924) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 9372063002007264231514) (lf 6913024035) (lf 6913024035)) (node (lf 3162443) (lf 7969786148149640167432) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 85770967089180) (lf 882806693040783396) (lf 13221601413)) (node (lf 1035927981061849222) (lf 117653516009512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 9371981917422762115126) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 1103472078591655956) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 105557411708939) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 8486322023603420708908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254343) (lf 1144046255204073530) (lf 65426915254343) (lf 65426915254343)) (node (lf 16779215068) (lf 138001058660388) (lf 16779215068) (lf 16779215068))) (node (node (lf 12416376981) (lf 7822194192156302082076) (lf 12416376981) (lf 12416376981)) (node (lf 4228341787) (lf 1116992771199516724) (lf 4228341787) (lf 4228341787)) (node (lf 14832803997) (lf 1144050658216755320) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 134703731900490) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 1117002669220626460) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150469) (lf 1080983764853276724) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892455) (lf 9372063014101892137072) (lf 1892455) (lf 1892455)) (node (lf 3227993) (lf 666609715362562060) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1188972292462395396) (lf 116553870016523) (lf 909828290939273254) (lf 1188972292462395396)) (node (lf 90068884532267569981440010) (lf 119860189937704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 1144019866924613690) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1130525562193559572) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 139646432919563) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 1144008871808286764) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348821) (lf 7896161332227578953792) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 134702523793446) (lf 3195139) (lf 3195139))) (node (node (lf 1777849) (lf 1008892084880834588) (lf 1777849) (lf 1777849)) (node (lf 1564735) (lf 918839882200645684) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 9150611997831264501844) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 134703328313412) (lf 3309867) (lf 3309867))) (node (node (lf 1843345) (lf 1008892085552283676) (lf 1843345) (lf 1843345)) (node (lf 125907571875973) (lf 131948912394292) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175128777) (lf 134702523547656) (lf 16175128777) (lf 16175128777)) (node (lf 3424613) (lf 828753600833699860) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 8781623037976501747732) (lf 155653)) (node (lf 2617548835) (lf 9371972895929856196636) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 1144050653250650164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712081609) (lf 1130511267736879112) (lf 16712081609) (lf 16712081609))) (node (node (lf 1138699) (lf 94567328546860) (lf 7969849215037097885734) (lf 1138699)) (node (lf 94569476931722) (lf 1117004865827602472) (lf 94569476931722) (lf 94569476931722)) (node (lf 7584096335) (lf 123158724870202) (lf 7584096335) (lf 7584096335)) (node (lf 2056419) (lf 1130493676490096662) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 981890281211904064) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328720) (lf 864785693569187884) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1549304248956297302) (lf 8855392024062220468288) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3285391) (lf 1130511269750145062) (lf 3285391) (lf 3285391))) (node (node (lf 50029859676187) (lf 1116978477548339228) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823350956079) (lf 1026926274868150324) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025162911) (lf 1144030862041235540) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244337) (lf 1103512763743715396) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138823) (lf 3441009) (lf 101165136658454) (lf 1138823)) (node (lf 55528088969251) (lf 94565113888808) (lf 55528088969251) (lf 55528088969251)) (node (lf 118760746287240) (lf 8412580088802280210486) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826572574827) (lf 1130488178260787212) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112710479126669) (lf 13422878772) (lf 1071953475719970864) (lf 112710479126669)) (node (lf 97318390243469) (lf 1117018059967332392) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 981902372551442490) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 1103503964563554326) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190509587) (lf 1144034161180262490) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 8486511174787770613804) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 8412724209487914467392) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 1130511270018580522) (lf 3195149) (lf 3195149))) (node (node (lf 981871590588432522) (lf 954848888547131420) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019871287591070) (lf 954875276826345524) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1843297) (lf 9150666042126304673878) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1130534363252768862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 8191210137324945391642) (lf 1409392645)) (node (lf 56628540153895) (lf 131948911951912) (lf 56628540153895) (lf 56628540153895)) (node (lf 981896882577490058) (lf 8043744286519220420662) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192058031) (lf 1103492968776024076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647199) (lf 864791188308672523) (lf 8191327250706466537534) (lf 647199)) (node (lf 7449600047) (lf 1008900880973856812) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 123152416636986) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 1103500666297057306) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777044239291965446) (lf 1008892084880736284) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 864791188308672564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 1144030867007455316) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 1103500667773452336) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 8486367050803601473564) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 981902372551442484) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 9150666047623862812768) (lf 15504007331) (lf 15504007331)) (node (lf 3375437) (lf 7969903241739952013320) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 85771235573788) (lf 1071957877390688292) (lf 73735)) (node (lf 26940786663433) (lf 7114014760) (lf 26940786663433) (lf 26940786663433)) (node (lf 120960037978252) (lf 109964048203834) (lf 120960037978252) (lf 120960037978252)) (node (lf 974947) (lf 1103478675661520916) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 119852807700491) (lf 1695919) (lf 1695919)) (node (lf 62126769446953) (lf 864785690750566444) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151174) (lf 981894682815184960) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563509310) (lf 137999715713060) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12416376969) (lf 8855211860285916020764) (lf 12416376969) (lf 12416376969)) (node (lf 11584834533905444192282) (lf 116553870164020) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825498701915) (lf 9371981929517390020684) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 138003608961118) (lf 3260711) (lf 3260711))) (node (node (lf 15100797085) (lf 8265096193911231774748) (lf 15100797085) (lf 15100797085)) (node (lf 11953940565911115702276) (lf 123152416636980) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 65427854647335) (lf 1103464381204840456) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440987) (lf 828752500785184780) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 8191048005539336503318) (lf 155659)) (node (lf 87650737709102135901454371) (lf 1144000075715657756) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412670172895966150788) (lf 963870381587251254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136354878750920) (lf 1130514566271811592) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 614411) (lf 94565113888779) (lf 855785095679164458) (lf 614411)) (node (lf 3288703019) (lf 1026937269984591912) (lf 3288703019) (lf 3288703019)) (node (lf 1513271052682756112) (lf 139651399532602) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 1859763) (lf 1103478675795738646) (lf 1859763) (lf 1859763))) (node (node (lf 5570256915) (lf 136352864755832) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 1144024268058640428) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509769) (lf 8265105220901695832128) (lf 123709622509769) (lf 123709622509769)) (node (lf 3416479) (lf 1130514568285077542) (lf 3416479) (lf 3416479))) (node (node (lf 50031738740763) (lf 900819991501651996) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608856825886) (lf 1116998268757737524) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202699612375) (lf 8486484176279750525014) (lf 140202699612375) (lf 140202699612375)) (node (lf 3391797) (lf 138003205521478) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3391859) (lf 7969849206241004863510) (lf 1204363)) (node (lf 55528894341157) (lf 100059182432296) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 9150449851752004452406) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897071) (lf 1130494775330652172) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112711552835717) (lf 117656804573236) (lf 999903583229689918) (lf 112711552835717)) (node (lf 95119165653132) (lf 131948912394280) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134419) (lf 117654858416186) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1103472078994309146) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 1117019160754192486) (lf 10537312403) (lf 10537312403)) (node (lf 11437512780695877238806) (lf 9371972904725949218860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 9371972915721065496640) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 1130522265135022122) (lf 3162383) (lf 3162383))) (node (node (lf 1946329101) (lf 1026906483658801180) (lf 1946329101) (lf 1946329101)) (node (lf 4362592305) (lf 1035940071326974004) (lf 4362592305) (lf 4362592305)) (node (lf 15101321433) (lf 9150593986731289870426) (lf 15101321433) (lf 15101321433)) (node (lf 3342661) (lf 7969732104954111623176) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 7969741127546529169444) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 918834384642424872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5167996941) (lf 8265123229802647207990) (lf 5167996941) (lf 5167996941)) (node (lf 140203773452463) (lf 1130525561656688652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187975) (lf 1008906381418037302) (lf 1071967769371164742) (lf 1187975)) (node (lf 16040468655) (lf 1080958476085526572) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 126450951569466) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130777) (lf 1103473179177041956) (lf 16712130777) (lf 16712130777))) (node (node (lf 14429708439) (lf 1144000075715117084) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651826838) (lf 963870381587218484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 1144031966519083094) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 1103512762401538096) (lf 3326231) (lf 3326231))) (node (node (lf 1302683) (lf 9371810766343270563868) (lf 1302683) (lf 1302683)) (node (lf 14161633475) (lf 1080981565829988404) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 1080990361923174502) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 6051198665889813790732) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 94560953106439) (lf 8781415882289246978086) (lf 1122439)) (node (lf 1400875) (lf 109964048203816) (lf 1400875) (lf 1400875)) (node (lf 778319) (lf 981890277923356730) (lf 778319) (lf 778319)) (node (lf 811059) (lf 1103486372243030036) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 126450682773515) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 981879282807029804) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568621101266) (lf 1117002671636545600) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1148555360443678942) (lf 1103503965503078436) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1515669) (lf 85765799706652) (lf 1515669) (lf 1515669)) (node (lf 483357) (lf 125351036928052) (lf 483357) (lf 483357)) (node (lf 69825498701855) (lf 9150548947436481200212) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424553) (lf 134702925660222) (lf 3424553) (lf 3424553))) (node (node (lf 1286289) (lf 9150539909450900865052) (lf 1286289) (lf 1286289)) (node (lf 125907840311491) (lf 1080989262411497524) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007335) (lf 1103472077786349576) (lf 15504007335) (lf 15504007335)) (node (lf 3277151) (lf 7969786150348663422988) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3162479) (lf 6494019608349008805910) (lf 548883)) (node (lf 15235063971) (lf 94561892663336) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 1035927976698921014) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 58830516477995) (lf 1130525561388253192) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1663115) (lf 100064886702132) (lf 1071950177185087530) (lf 1663115)) (node (lf 3288703013) (lf 981902372551442472) (lf 3288703013) (lf 3288703013)) (node (lf 5839167571) (lf 1035940071326974010) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 1130507970141470742) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1117009265149542484) (lf 14161191059) (lf 14161191059)) (node (lf 3691405331) (lf 8412679162496524402732) (lf 3691405331) (lf 3691405331)) (node (lf 15101272277) (lf 9150548936441364922432) (lf 15101272277) (lf 15101272277)) (node (lf 3383707) (lf 1130525563401519142) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897477251082) (lf 8264961085922410414108) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200686117047) (lf 117661166649396) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699579599) (lf 8412724221582542372950) (lf 140202699579599) (lf 140202699579599)) (node (lf 3522871) (lf 138004682096710) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3424633) (lf 8191327228716233981974) (lf 1597587)) (node (lf 125905692565637) (lf 112155286732840) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 7896125297933001785398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 1130500272888872972) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046280383705464964) (lf 125353654517812) (lf 122058139484230) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 819749693805723692) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369477) (lf 1008926169741606970) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130743) (lf 1130500273828397082) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 139647305891946) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091735) (lf 9371981911925203976236) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350219) (lf 1080969471202246720) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 138001058758704) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 1116978477548388380) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575601) (lf 963886874261880884) (lf 12953575601) (lf 12953575601)) (node (lf 6913040483) (lf 1080983764853407834) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 7969741112153366380552) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 85770966990876) (lf 828759099465662500) (lf 13221568645)) (node (lf 127005875364007) (lf 105557411708968) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 9371972910223507357750) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144046262788145326) (lf 1130485979774369812) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1302667) (lf 1080963975456096310) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 7896026213243641315372) (lf 12819226791) (lf 12819226791)) (node (lf 48934106587207) (lf 131948912394298) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056411) (lf 1103478676735262756) (lf 2056411) (lf 2056411))) (node (node (lf 7896026205551422750854) (lf 7084324429206577840156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 1035927976698888244) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 1117015866312949856) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 134703329247300) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 1008916278163537948) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150531) (lf 1026940568519524404) (lf 55530505150531) (lf 55530505150531)) (node (lf 125909316706469) (lf 9372063008604333998182) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 828743704692031500) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740061023700435124228) (lf 9328558120) (lf 855785095410728998) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 1026926274868150312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 105560230330426) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 1103492969312894996) (lf 2056437) (lf 2056437))) (node (node (lf 401425) (lf 131948912001035) (lf 401425) (lf 401425)) (node (lf 132503030849709) (lf 94565114003500) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568621101206) (lf 918839884214009920) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9408965512754617893054) (lf 1130496976098770982) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14564139157) (lf 954848888547082268) (lf 14564139157) (lf 14564139157)) (node (lf 434221) (lf 136347495383092) (lf 434221) (lf 434221)) (node (lf 105785658228184424664186958) (lf 1008922871877861460) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195179) (lf 1130522266477199422) (lf 3195179) (lf 3195179))) (node (node (lf 15100780689) (lf 8412697168098940895260) (lf 15100780689) (lf 15100780689)) (node (lf 112713432342661) (lf 1080990361923141684) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175128805) (lf 1130496974085505032) (lf 16175128805) (lf 16175128805)) (node (lf 3514795) (lf 6493929535256949604372) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 7010555464011580047382) (lf 1138821)) (node (lf 12013887651) (lf 981879282806915112) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1144014369366425654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 1130484879725854732) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000833945388945089052676) (lf 105557411659783) (lf 7969849220534656024624) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 1080983764853276712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107619411) (lf 1008922871206674490) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 137998776188950) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 1144031962425442390) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 981879283881033772) (lf 3557072917) (lf 3557072917)) (node (lf 15101272265) (lf 8486484164185122619456) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 1130500274902138922) (lf 3260681) (lf 3260681))) (node (node (lf 711654513434574986) (lf 9371765730346996776988) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200551833759) (lf 13422641204) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161194654) (lf 8486529212276024311894) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3309887) (lf 1130525566756962392) (lf 3309887) (lf 3309887)))) (node (node (node (lf 872488965) (lf 3539321) (lf 747682205236772890) (lf 872488965)) (node (lf 125355399856260) (lf 123151745187880) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982156300482) (lf 9150503894947532996662) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 110621361578709332299202606) (lf 1103489670241091596) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 253969) (lf 136347495333899) (lf 1071975470918910040) (lf 253969)) (node (lf 4228243499) (lf 918828887084269612) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 1080983764853276730) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781975) (lf 1130511268944838682) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 864776894657396764) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 9150666019036560490540) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 9372062987713613070400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 134701986136112) (lf 3227925) (lf 3227925))) (node (node (lf 990878240020267148) (lf 7822284264148849655836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 1035944469373550644) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 9150612004428334268512) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 855785093397463048) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 85765396856843) (lf 101166076182564) (lf 11074183301)) (node (lf 1035927981531652230) (lf 119852807700520) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120960038027460) (lf 1144014369366818870) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584210993) (lf 1103473178103300116) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433735) (lf 105562444922938) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 819749697295401004) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1144050653250650170) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 1103486373316771876) (lf 2089087) (lf 2089087))) (node (node (lf 14563860629) (lf 8043555121041219354652) (lf 14563860629) (lf 14563860629)) (node (lf 3959840811) (lf 1144014369366392884) (lf 3959840811) (lf 3959840811)) (node (lf 14832738461) (lf 954875278302806092) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 138002266783818) (lf 3309861) (lf 3309861))) (node (node (lf 14966579351) (lf 8043699236229295472668) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 1117012562409111604) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808365639) (lf 1103458883646619656) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277145) (lf 7453151215494289850380) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1188972292932182022) (lf 126450682626059) (lf 972878685722574886) (lf 1188972292932182022)) (node (lf 96218878664867) (lf 136352864600104) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 112163608428602) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 1130534358286712852) (lf 2056439) (lf 2056439))) (node (node (lf 1187977) (lf 139647305891898) (lf 1187977) (lf 1187977)) (node (lf 132503030833297) (lf 900825490133614636) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 8043735284817523802176) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 138001058676774) (lf 3219847) (lf 3219847))) (node (node (lf 14564139145) (lf 1026906483658752028) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244535) (lf 954868679756480564) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 1035944469642133588) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326251) (lf 138001863196740) (lf 3326251) (lf 3326251))) (node (node (lf 1843393) (lf 9150593952646429409308) (lf 1843393) (lf 1843393)) (node (lf 125908377247941) (lf 136347495776308) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999689) (lf 138001058430984) (lf 16711999689) (lf 16711999689)) (node (lf 3457381) (lf 7969786154746709934100) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 6125012669280108625942) (lf 286725)) (node (lf 2885984291) (lf 1035913683316555804) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 864791188308705334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117024664420122824) (lf 134699301781512) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 106507) (lf 94561892663307) (lf 8781505954281794551846) (lf 106507)) (node (lf 95668988559498) (lf 1144026463994478632) (lf 95668988559498) (lf 95668988559498)) (node (lf 7584096333) (lf 13422641210) (lf 7584096333) (lf 7584096333)) (node (lf 2056403) (lf 1103473178237517846) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 1008911878976176192) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880016) (lf 9150449846254446313516) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123709622509781) (lf 9150539929242110165056) (lf 123709622509781) (lf 123709622509781)) (node (lf 3318163) (lf 134701315047462) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 1144000075715215388) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216705591) (lf 1035933474257109044) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 9150666041026793046100) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309873) (lf 1130534361507938372) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3457393) (lf 972878684648833046) (lf 1204359)) (node (lf 29140078370853) (lf 1080958476085461032) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 8486367065097252634678) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 1103472078054785036) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552868493) (lf 13422198795) (lf 8781623053369664536624) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1144039658134208552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 1008923970718318650) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 1130525562327777302) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 1144034161448697946) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161703) (lf 8855446056262632734764) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905995) (lf 8486511185782886891584) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 138000118366250) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 963856087936090140) (lf 1286173) (lf 1286173)) (node (lf 9371810785588483047582) (lf 963882476215304244) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338137) (lf 9372026971011221946454) (lf 6510338137) (lf 6510338137)) (node (lf 3178821) (lf 5460866824533992112136) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 8191327230915257237530) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 136347495333928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 8265105215404137693238) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203907735759) (lf 1130514566540247052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 647215) (lf 954863185889493046) (lf 8781623061066245931070) (lf 647215)) (node (lf 11879702699) (lf 1026915279751774252) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 1144037459110920250) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924214) (lf 1130522264061280282) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279781031942) (lf 1026906483658653724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 109963377033268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224362949183415074970) (lf 981902379933450326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 1130522265537675312) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 864776897476165660) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1008923970718318644) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 9372026976508780085344) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 8781623031379431981064) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 864776894657298439) (lf 999889283538534436) (lf 188423)) (node (lf 26940786647049) (lf 131948912001064) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 918839882200645690) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1130500273425743892) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 119856096297018) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695639569) (lf 109962705977388) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151126) (lf 1008916280579457088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884026638398) (lf 1103492970386636836) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14563860617) (lf 9150359765465805717532) (lf 14563860617) (lf 14563860617)) (node (lf 532539) (lf 117653516009524) (lf 532539) (lf 532539)) (node (lf 69825498701911) (lf 8265105231896812109908) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 134706147819630) (lf 3309863) (lf 3309863))) (node (node (lf 1581215) (lf 8412670146501176623132) (lf 1581215) (lf 1581215)) (node (lf 117111478853827) (lf 1080987063388209204) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012121219142) (lf 1130485978969063432) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473755) (lf 7969732107153134878732) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 7453223278585886048278) (lf 286731)) (node (lf 11208532131) (lf 9372026939125384740892) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 981884780365168694) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136355549855944) (lf 1103500665089097736) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1155211) (lf 94567328989228) (lf 972878685991010346) (lf 1155211)) (node (lf 26941055131661) (lf 1035944469373550632) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473472877428752) (lf 954875276826345530) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1728691) (lf 1130500273559961622) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 139651399606398) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 8412670155297269645356) (lf 3557187619) (lf 3557187619)) (node (lf 15101272279) (lf 8412679173491640680512) (lf 15101272279) (lf 15101272279)) (node (lf 3449251) (lf 1103500667102363686) (lf 3449251) (lf 3449251))) (node (node (lf 50031738707987) (lf 7527091322972686172188) (lf 50031738707987) (lf 50031738707987)) (node (lf 96114251527134608588390430) (lf 1144019866924613684) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245099679) (lf 981902373625217110) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473717) (lf 134705073340486) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3252619) (lf 8191210135125922136086) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 3892740136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979607107) (lf 9371810780636921724982) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574799) (lf 1103475376589717516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552966797) (lf 119852807651339) (lf 999906881764573252) (lf 112711552966797)) (node (lf 96768634421388) (lf 136347495776296) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569923) (lf 1080981565829988410) (lf 14698569923) (lf 14698569923)) (node (lf 17114800375) (lf 1130493676758532122) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295408787) (lf 1144040757645852683) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503480342) (lf 1035922479409578028) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224209946) (lf 1035933474525855808) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 1130525563669954602) (lf 3211535) (lf 3211535))) (node (node (lf 10537361557) (lf 1035913683047759900) (lf 10537361557) (lf 10537361557)) (node (lf 175926223028272) (lf 1080976068271767604) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305049) (lf 1035947768177016922) (lf 15101305049) (lf 15101305049)) (node (lf 3162439) (lf 8191093033839028895752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 6494019616045590200356) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 963870381587218472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 8486484158687564480566) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788341966) (lf 1103512759985618956) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1302673) (lf 1026920777309929483) (lf 1071975465952673862) (lf 1302673)) (node (lf 11745452199) (lf 1116987273641361452) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 1080990361923141690) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16711884985) (lf 1130494776941264932) (lf 16711884985) (lf 16711884985))) (node (node (lf 14429905047) (lf 774704901304713244) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 981884780365135924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 1008926176720978010) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 1130534360165761072) (lf 3162395) (lf 3162395))) (node (node (lf 1302679) (lf 918844285615964188) (lf 1302679) (lf 1302679)) (node (lf 15235375299) (lf 1117010363385823284) (lf 15235375299) (lf 15235375299)) (node (lf 195719848296484) (lf 1117019159479009382) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375445) (lf 6124985642184786214924) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 94560953106443) (lf 828759099599880230) (lf 1237127)) (node (lf 58827831877675) (lf 918839882200645672) (lf 58827831877675) (lf 58827831877675)) (node (lf 909391) (lf 1008911876090232890) (lf 909391) (lf 909391)) (node (lf 679987) (lf 1130507970007253012) (lf 679987) (lf 679987))) (node (node (lf 139277) (lf 7114014727) (lf 139277) (lf 139277)) (node (lf 91882494649641645491159056) (lf 1008900880973905964) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 999917878962176150) (lf 7896125303430559924288) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1148555360443678910) (lf 1130525563267301412) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1777813) (lf 864776894657495068) (lf 1777813) (lf 1777813)) (node (lf 532533) (lf 126450682773556) (lf 532533) (lf 532533)) (node (lf 69825364451415) (lf 9371909876321398472788) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457321) (lf 138001460543550) (lf 3457321) (lf 3457321))) (node (node (lf 1581213) (lf 8265105201110486532124) (lf 1581213) (lf 1581213)) (node (lf 125908377182403) (lf 1117018059967332404) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911015) (lf 1130493675550572552) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 855785093665898508) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3211631) (lf 7969759134248457289750) (lf 548899)) (node (lf 11476983971) (lf 864785690750451752) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 100062672142390) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545429098570) (lf 1103512759717183496) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155085) (lf 9060171828) (lf 8191327239711350259754) (lf 1155085)) (node (lf 26941055082509) (lf 1008923970718318632) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 112157300195386) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 1103489670912180246) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 1035945568885194763) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 8486466138791496826924) (lf 12282388643) (lf 12282388643)) (node (lf 136903762026697) (lf 9371909865326282195008) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178761) (lf 1103512761730449446) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 8412535038512355262492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 119860189937716) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699579551) (lf 8855446079352376918102) (lf 140202699579551) (lf 140202699579551)) (node (lf 3391803) (lf 1130525565817438282) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3449251) (lf 8781623039076013375510) (lf 1597603)) (node (lf 94569074278532) (lf 116553870114856) (lf 94569074278532) (lf 94569074278532)) (node (lf 113813212455107) (lf 8043699250522946633782) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291535) (lf 134702523580428) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7527046286980976582794) (lf 126450682724363) (lf 130854232637510) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 94561892728876) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 1026940568519524410) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 134702523695130) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408773) (lf 774704900767809564) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 1080958476085968940) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 1116998268758081600) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 1103486374122078256) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 1144000075715264540) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526449) (lf 981901273039798324) (lf 12953526449) (lf 12953526449)) (node (lf 7181475939) (lf 1144034160576118874) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 7969759126551875895304) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 774704900767711243) (lf 7010555471708161441828) (lf 10000375941)) (node (lf 819750800901554310) (lf 13422247976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 1035927976967716918) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762097385646) (lf 1103466581033435156) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433739) (lf 1116992772475125814) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 8264961094718503436332) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 136347495776314) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056413) (lf 1130500274499485732) (lf 2056413) (lf 2056413))) (node (node (lf 1237141) (lf 900814493943431196) (lf 1237141) (lf 1237141)) (node (lf 136352328261814) (lf 100062672109620) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 1144037464077221984) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 16443179078) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 109961632628764) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 1035947767908483124) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369543845) (lf 1117024657037197418) (lf 15369543845) (lf 15369543845)) (node (lf 3359063) (lf 7010429357724455305228) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188959098322862084) (lf 100059182333963) (lf 882806693175001126) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 105560230330408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 1080969471201902650) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 1130514567077117972) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 136347495383051) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 1080958476085575724) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951382) (lf 8855355995265201438784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162371) (lf 1103478676869480486) (lf 3162371) (lf 3162371))) (node (node (lf 1515657) (lf 963856087936040988) (lf 1515657) (lf 1515657)) (node (lf 434205) (lf 139646432919604) (lf 434205) (lf 434205)) (node (lf 105784551419033653416149022) (lf 8855446078252865290324) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 1130525565012131902) (lf 3244331) (lf 3244331))) (node (node (lf 15101075613) (lf 8412724189696705167388) (lf 15101075613) (lf 15101075613)) (node (lf 125908377215173) (lf 1117019159478976564) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023753) (lf 1103478674856214536) (lf 15504023753) (lf 15504023753)) (node (lf 3375461) (lf 828744804740546580) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 7969786155846221561878) (lf 1204357)) (node (lf 15235113123) (lf 1008900880973791272) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 7527136373262611120182) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164155175485482) (lf 1103464381473275916) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000834017446539126980612) (lf 105562176487476) (lf 7969876242132420296752) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1144034160575987752) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586579) (lf 116555346772026) (lf 6107586579) (lf 6107586579)) (node (lf 8121147479) (lf 1103492969447112726) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1008926172627337306) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 8855419034664868462636) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950553) (lf 981890278997311552) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 134702523826218) (lf 3293449) (lf 3293449))) (node (node (lf 8043492070650799079562) (lf 864776894657544220) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 131954818023476) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9371954918371161129118) (lf 9150611998930776129622) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3350935) (lf 1103512765085892696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 855785094605422618) (lf 1409359877)) (node (lf 1026915284114751620) (lf 125351036878888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 9371864823832450269238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110621361574202983892762670) (lf 1130511268005314572) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 253963) (lf 136348770959412) (lf 1071978769453793374) (lf 253963)) (node (lf 7449468971) (lf 954857684640104492) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 1117012562409111610) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 134700509741082) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 918820090991149084) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 9372026947921477763116) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 963886881912307796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 138000521019440) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 8043645193033766928412) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1080980466318344244) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 8855473106447699329120) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 101164197134344) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 85771235524636) (lf 909828290805055524) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 123151745237032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713499443340) (lf 9150666024534118629430) (lf 112713499443340) (lf 112713499443340)) (node (lf 202317723713584) (lf 1130494775867523092) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695879) (lf 13422247947) (lf 1695879) (lf 1695879)) (node (lf 62125695688745) (lf 8855256905078282829868) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641470535) (lf 918844288031883328) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 1130507971080994852) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237129) (lf 8264916049926136627228) (lf 1237129) (lf 1237129)) (node (lf 3959775259) (lf 105557411708980) (lf 3959775259) (lf 3959775259)) (node (lf 8265136760400524181660) (lf 9371900864724097204300) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162407) (lf 134704671424600) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 8486421093999130017820) (lf 14966841503) (lf 14966841503)) (node (lf 11953868503918561476612) (lf 1144034160575987764) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 56631493189671) (lf 1130480481410842632) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342681) (lf 7969660049559096819724) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13490004101) (lf 131950724382760) (lf 999900283486847014) (lf 13490004101)) (node (lf 783720904639398026) (lf 963882476215304232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 116561655005242) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1103466581167652886) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 109964048785472) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 7822284272944942678060) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 8265096213702441074752) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 1103486373450989606) (lf 3227907) (lf 3227907))) (node (node (lf 972878684649324680) (lf 1035913683047710748) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738356244511) (lf 963875879145439284) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202833862875) (lf 8855473099850629562452) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391789) (lf 1103492972534120516) (lf 3391789) (lf 3391789))) (node (node (lf 15101075601) (lf 8486529180390187106332) (lf 15101075601) (lf 15101075601)) (node (lf 117111747289221) (lf 139646433312820) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712081637) (lf 1103486371437723656) (lf 16712081637) (lf 16712081637)) (node (lf 3506533) (lf 8781505944386189901844) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p39244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fa8c9d109231205c41528f4f23223864078806505463cc415982890da61a2433e87170f0201d48c982e9007e0eac73e83a502da0b541a55195836245d2884c6d322120e828c9c06502ae01d401f8e7ca32305dc7b4518f8bee08f28c6c2e9222a091a8c5c83f0ebd46260b89187a2f2460a8c2c8410ea1460e15582af01260b448c0c211050d43c622486d50da6115c7ca8f8700d611ac1de917d1f4a11f42cf85a30b4a134c878517f907e1eba8bec46b00d60714064872d0e621be438087c70f66122c2b18414a2f72104397517983a21b4c1659177876a0e920b8c1711ed145d636a9173812206821d1c6890cfa01bc038834b074505c60b8916ea2e3033c180516f8da607441d983a4a2d708248b7424183ae45420b8c6d322ba1c3c798824105963d3c1458ef3051e394416a8f1904120ac40708321066a3aac02c82370066454476581c1021245ac8b781711c3145be0348265027e091c8b6c74910361d928b5cecb021207040348e7d02ee386401f826501e2459609f807522c31d0c89ac83f0e2d0d76420873a848345847b483b11e9e0744120835d0da608e477982611e3244d419983a8a2c3074436983a5226b09041ae82d505963c647a7826104723bca884c3b31ed121be423882a8e1f024c8b0470d82060424386442d812a4422139c7070ecd090636a86d30d0e19f45158a1d048209cc0ef8fa50ade13dc50d42738482289450a887122c23cc4138827306ba44d42db886d10de1b5450e86d314561c3c344867d06f645941d083a506420b541658f1906963d3c12387630e021cc421680c901e21b9e0bb8e18885b1c5421686e70c2e45a642491679086203a8b2cf690756289450a887122c23cc4138886d10de1c3c1d8914b1e9d458e3b380c90e0e1cd28acc6d522b1458616882828e1f1c3c76581c11d5609068af8f68847308e40108240a2bf1b4c19a915d87660e82387c1bf017e02f41ae91350daa02440d081a5035e069c0d8801f0066040c73e8e51008a026c39287270dfa1c043c1873d0e1e08ec779822b02511c3e0df80c3017a1b4c38783a507560ed41748f4ea2b702448ac40c1818603048a3c209048d1c3e0df80c301821b5436980d701ca0b5416582d122b63c647a78f311f4a08242d1859f09a61c3c1d08321048e1d943828749228e3b2c0d28103022e050c75551478382451c755470f837e030c05f80bd0daa0eac8ae82e91d961e0437c877303ee09d40c6818312b90d7638783a306b9457636a81f70341456e36a81c9038a3aac7659159822e06928abc2e922ab03243c0914d907e1cb28a5c0f505d21e0437c872d019211ac7ca4b4180ae02c238ac4771f290e8e36980db01ba0ea21aec3a30e1e2ccc369837b16820b541658f191e9e0d7451490dd14550d761328e191ed21c54041817d02ca452c1ae4b418e1e1b4c0e883a8967b2be47794b338da6033c06883a8961701c416a8af9841e095a1d1c3a30e1f1c3c57c86cf1ed11c3e57c86d306f61c3c5a08b0b084618042fb8e191ed22cf45998a2906661a8c78c86e304ca209e426865f0e231c444134b0b8e1e2c2a586c2cb02020c1238ac6850cea014c02a85d88e1f2be427c837b16721b4c58686d3167613e421186010bee386459f8b3514561a742dc86c5106220d438a870f100620942f482650cbd2ce634d91370dc52be657c867d0cea0d4c3684b21804600dc11b4af9a29a0dec1ae8b0a8e1b4544765435d8daa1b4c8a986030bee2c4459c8b4116422be459984970d4616e437188490e1a203c416861906ba19c28a6d1472299454e36b86870cea0fdc26451518daa453e04881a4a29b0dec8a5ceab1f421b4c343867d21ba2cec58685f7166a16e434e86c710621c5440185e709ba13cc58c50dd8d3643728a4c3331ed1451e19a8f68a28b1a6c36343a38da60e841aa8f6887430e8c07083a0a287211438a88310d8d45063608351029e0c5c1a4513f8d2e0fc42ac84c88e271c4c3ca421b8432086c3485137a26e211289ec14f069544ee0528464a2731a6c372478d90861e3289bc71510621b2289acaf106d22b1a899c69b0d9144c6172865e8fe316a424a87f10fa612f23c8c8470f2144be34b84a10a16156c09a84caa25b125c25e512b8a9e1b6a894c30b048a0caa3e9c8370fa5449e36986af0ddd1f8642387e0a24b1f844238830a247040418047d7908e1f5a890c2ff05ee039a88fc6850cee43a213fc2d104fd44761678280a23720d441b87f0a233125425d5117803e00d420351158ebe20fc3c051138da61b6a000c009000a000423584dd082a0504888c7b5221f206c3a4510d81b2037c01c421584260854348510b812a3854884c47d088d441e24080e6a20b1554230510383a6166a880c469091d1fae41f87eaa1ff155423250fd8d261abc36850fb8da6336287cc06d01fe020a87bc06d21eb108404150f382020edc18350f1882a43be24590ed8f5e20fc3e34657859a195a875c67d09e232b227ac4f50d0213ba2cece0d0a5238522ccc59d01c61662874c55d0db5439e1698282a1cb1b1c2e590e390661fe642187f8a1c3155436d50df885614c286ec6c70dc6365e4188d77908e21126b5cd6b1aee13f46cb4d6b89fe14046b550db8d421b2286cc9c906da31da86bc4a5094e00e286ac563093a14aa869cce309fe339a868c24504d1) (ReplayFast.packedGroup 6 0xad477a4e3980ce3cbc7938e390392468a91fc3c1003146b623b8f08866b1b4c0ed833507512c761338ece8c6f0b7431b8b1d0109464e2f78658a2bf0da44a94b41819e03545a0515d816202dc011805b088e117231bc637163b0b648b74a238da6194432c865b08ce2c9a31bc1770c6d1bf657a8369159518de31b80bf037e0ad4034870f0daa1b4c37e8b1d144a2bd459d8265245206342b98df51bd608248a882770066007c01a810302221ddc11d910b1bc620bc2eb8e0d0dfe38141df804b00311bf631b80bf017a05c4387915f22de035c0728a23235a37d413286fc9447090c342867d0c2645741328a22a2bb06fc36a8de71c1a07042238deb006a454231bc171056a01a4387915f2326457491f826502ee05b46f38df51bc6022c1048105027e1d2440d80f50c6d1c1638286368ecb04fc08481051cb118de03487330eca032431b824ea47f05c412186850cfa288e2f98a22a2bb1b4c190915ca43f09dc8bdc0c922f61dd290ec83f0ee5464e3698afb226b0da45684701a43e487471846f980d20ae406487310e021d8c39686f90f021b4c10491d9228e44d42ed832123260e8455883ab0c520bba91ec09305a20a0c1438289040644d291dc2090bc6093a91cc0c9246f46fc8a35235905e1d8a919c13f1d1548c607880ed1bbd48a613082651bdd487e14b828f1da5486e417871aa3ab01a4132921a810b457c4478085245205c436a8e89243e06fc0e08eb122de02448a8919501ca0b4401a91831c5a198c77a8447051e19747868613166d0216042808901163ac477a81d723a9487e4478e89243e019c0b8846f05721b4c06487310e021d1c1d983a1064204fa917c6131e1948b632e9154a33b1c048ce522b80ce03248e38146a45303c4913c1771be5487e0818109243d489636a86d309a6138c2d18f14a44703d40645221878e119290fc2411d61472607183a89a5f1b4c69791c90c5234e23c1c1771be91bf638781d722a204447319175034e01a415c86d3076646541d08e310642011404d87230e4a1be437e875f0f06093417586230c522cea90ec28b1c51486e01f8074a4331b4c344867d03a245bc1a583a8a42f3c342f18f88a42b21043925155a2aa0baa909c321228d484675885e31d81483e39687730192063413d520d8b9621be338886f0fed482e02c80b0a41321043ba51bfa37e1d8a903c06923b148163128db2a407063466752018e5a20fc39151ff80b602d28fec08f009e02c28fdc6d319a6189466651f9807a1c1c03c82490e2e005c37c87af082d47de3128b30a3eb11d423c8f88a3731ee4385c0c90e161cda383c75f0ece1be438387170f6e46e28f9c70123e31cc406451ef81ea0ae436a91b11d663c9c6fa84790cba36c4667818d23db032439687310df21c0438b87b3237346e403c51eb877a47a606484170e62479e41787b2a3bf076c8ac86d3074a0ea41d5832105de1e0437c872d0ebe032412691dea3cb0a8c14151e38ece1fbc3db51e180d201ac7844dcd81160ae436a846f0cba37346d88ccf04de0bac3c086f90e5a1d7c06491d923bf063475851dd84060a1a8edd15f1ec947661048248a3af0f04271841ca3ab454416891d380660a1a8e8c069048e451c1018f1d238b0b4414351c38c260f042948434a2b302448ac51998da62cc459b8633167d4646045828f01da46da447d19123061c3c8cc888f1e4146763a3813e9c73040c08482411d65223e8ce8171232246648c182d50da607441d283a9067e223c71c51c180ea001409f4b27a3820322447ce9300e247440e0888e963f11bc8e2488f80ce03b414783ab057e022c4478b1f01ce119c8e14b1f8daa1b4c06981ff0cc6167c32e8f65167e2c7c2b28b26911f025444786131eb9474675c91cf83de45d28cecf3523330b548b7519185aa01c48cc820f233a07448c851cda38e03228d4d1a90191472e4178746a3931b4c69d8d350c6634c28e3c747237f20bc39851a98e0a1cca8c8c2d501f24664047919100e205c436983a50752039c1d5833f232a46a414491b1237e3cd4749806708ce471615c80f52387032432e91c18e6a0bb43c3c7070f0d46fe74981c11d7146f68dd8ec903923a028ddc1c1038a3a9a8dcc009082d46de15c915700ce01ac74e51b58c263a828d8c08901163aca8d4c20f00b208da8ccc2d5011e464403881710da607441d283a907560ccc19f80f901ce46548cc91a91e423a4c79a8eb9057e07048d851b38c662b228d8c08908ce019c8d7c0f522ad46b675981c11d1546a679a91a91db546ae04781b9168146a61458f20a33720fc3a151998da60b541d483332336013c8cc51a780ea4696064914da29a1c5a8d1c4e3028d468632e82eaa33f0b54038919d8666095a8cdc2d5011e464415486d3074a03e40f780b0a3333b6c79a82671bf9464e369826f14d618cc5314a238da6289451586331445464610b8286a313176c20e51498da60ec419983a08e1b0c841d5918c82e305c48bc8f4e8e0b1c143a4813e82e31c340b882dd05520b448b78f68a26b0ad403486d30192455c39883ab0e020e843b18321048d1c360e8870ca21344d43af470da31205c41528f4f23223864884870d04ca452478c470da312465476591090642464470c806502e20a947a782a31e620acc8c986f90e861d7c8a38f19067e3aac38691978382)) (q (ReplayFast.packedGroup 6 0xc8407080db16794ab62ed8258a55706fc06780e10dbe18f41c7865b07560c1a8e0c0e301c21b4c8c9516580ca47043f78767048e004c0039164a383019438f874b23814aa623d8714a37f46fc12652a78daa1b4c6288381181d4a96064838f0e664a8e40d879aa44349b479180e3019e038406a86d70daa0c1c3b286611ef2184c7b884432442111a950c3ab253f0a24180529da502388294dc4771d394a6679c83251d1d4a5e36982cb24854a5608481c101160d8c192819124ce1d4e8e58752a52730a463a52918fde1dea947c6610ca13b5e76b8f1d2303024c8c0528d8da60824946838b071e0d8c36f927f1d954a3636987990f3a20bc3f787630e6a093c06485db08f61c541668658a5134a24765526d842249b2945c7b308294a261b18f30a4f7070c044927a8f5720bc3d5528784220aaa942c79f0f714a0e3308306a503023c1508282a4ff0b3493ec6610ca949ee1c5819124f31e743f78756a4ef0da44d05201a402032293ac0590546084411b52738e5e0322938cf1d06c63ce2937c093223549b6049829f0509467e107919ea4d70194075809b00ee49a690d8726a4cf042409f526586c609d2931ccc106d22f7a582c6d3160934de0388b9c960b075c16583a49487125c25d476d811609d20d0ca4302ea4994934874303422c14936876c97f71dbc41c47a197f60da466a476da2b20244344867d039a45448ca8027230e0d241a7824322360aac16e8101076e0b2418382590bf209a43b8876d0f4a20dc41e87a1228a34dc66b8381075d2c160d08743012207348a891950066498a0d0c74322b2499493592410122290c0ba86d50d1219f40e681a1232a3b6c0f781ed24de0d3c76f8b050e02499c76b526fa2f20ccc76b82651d9d49ae3a1817524d608dc936d1590d1219f4019820f04820d3a935c0910daa007c0e681a4a4d31b4c5ff86d306d23362933c2c90601497e92f8b70a4cb290c932822706d62dc2932c7430122088c0e6919522a200cc37e9263855e0ab4930c2c7050d497e1b38b88a4bb0da41b78c749a730d9c69c479790861e5a72cc81b0ef11d0e3a18e5902da3ae2926c7cd21d71e7c39547298fde1ca23b2c0fb054a0c023a1c1750642290c0918eb902c205dc7408deb00ce00fc8758ebb038e1d943a1883f0e2e03cc03b50eb866645e487549b186d226c28efc08f01f60a94905514da2f23ad2385c70b0f99446e10b82cf050d43ae75882651d69327e75386df1d552fce16482568edf20a43b74be58cfa1a1c0b0817b09e12d5e33e868709ee058c27647d18192453403b41758fa22d5c3e881750da60e1c92e47e386ea2bd23e8c175185249343e888f30fc60d5466b88f30dae19d436a868703ce07bc0fe817b03423314265925f1d8d1f8e36a87e31d711f460ba88f31852493436a87d119ae0d548ef8eb88fa305d460b90fb0d4e30a492687d117e62f9464f4bf38a0207f466247d182461b5465d86c91066210c3e88be5225a327a5f2c13516e20ddc4d84b9d85922be2372d11b0b51144e1338eae82eb1b945ce92571d761b544798f53027a05d45f281a10dae19d434385131eea132c64f8bf303e233125f9c67d0d0e13ec2798cac8a271b547a9813d197643ec3698bf3198a15947bb85990a2649841ab4bf38a3e2fcc1ab4be5827a1b5465d90fb0d0e07645f28f7682eb1b5465d90fb0d0e04448a881d91eee15bc0ba90eaa4c304f45f98f52973b290c36983a124c2075c1d482d50596498c5ce8efd1e6a098476d52638da61b941d0926122b22fce36a8cbb21f61a1c1aa8bf319ad49861d98eb8a4bf140464f4bf3a28a20c44238845227215845f2c56f0aca32b4875850f19891b963728b5786d22d5a5ceceb910a307448bc8241232a00cc00f9183046d1f8e0e681ef034102160428ef88dcb0d9c372836917111e5642187e28dcb0da492f926117fa2e7436a8bd90d4e1e543d2885117ca1b925cec3110d4e290c195824517e617f45ce52618d4e1b541b48bd90d8e20c4423884522722f961b68565130207dc5f2525f8da649761b48bfea4b716a488d86c8906b20dc41a52598e6a032292bcebb22b23a5292ace9324a7456475c525190861f42521ca6506d2290a925c2871e4530a61d58c29249643ea927c65d19a92c163698af516760e04582524d985231d28eec069228e091c8ee8eb298bb0ec475c4c298da630a41be83871a7130a63698c5d070230a2925c383182d492632d8650a48f1a942b386e4a48b3dc423a8f78a4830244920524383ae0ea2920c285050600cc0709150a3bf073408881a4a35f07348ca515983aa456250ec0910daa28728ccc0910daa00f401f8e3b1cde287608881b5034521b607c91aa8e77211c42291388c6f1cec42087188b3b3acc3098ec287470b741d1888f02e20b74342867d0cc619742f99198874718dc344867d0da60b640e883a924820d2c1d18efd04ca057c6fe45718b3a37aa1d1c70f03a219f434486d305b20ea431b9241069645648d891a3074a0eac1d186d51456285450e887110da46bc32c865501ce176c32d80e903e607fc8ef89370b3e15c40c48ec8a35f119c24091af0ae706342b98ec8a4830b6436981d1075218dc1d1870f067e17bc328865904b2196c2338481006609048d891bd0da60ea419f83a507563a4c0338f21056603d459351a38566) (q (ReplayFast.packedGroup 6 0x3a141318a4d1d560b0c5298a4b01e203ac94e8e8e94a7178c74e4a4d8e52073474081d31d4e035407180e113163a2c1438e8904223a14131929b0eca02240df80650da619642ed80f314960b0490c8e949497458c124498b8e52074c753929b1d121d940e68e81011206fc07180e100ca1b4c15d898b1d5619642ed8a4b04921d9c3f787352561292e1328d2f1d1d262e3948e8903a63a9c94d81cd1d021b544c58ea10a52184c1af8cba93171d940e68e810112038c06a80650daa111c74e83bb078e178c74c8043082e1ec442086fb0032041c72a816d1d252316369927c8ecb038406a820304120a1c74547298d1219f409e91ad14a61d941bd8325069e23144c58a4b184603ac0e983250e52042419282c101c6038406a80650da629341b18799049a091c2ed8203040a19641438ed71da63cc471886df23be078c6174799837e1b543b387630fde20bc3a58799028e0e3c2b3856f1a4607ac6264c23837e0c9416088c522c91ca67b28f4b076e348c3948c06949746b45298765064a04f4344867d06f60d3c462898b058201940788c231a3e074c7d2808905823b6c797836314953b6e0df80e301c2035436a8287050600dc144844722ae11d47cb4d1f80ca0b0419288c501e2308c4c58089039a06fc07080d5149a347c36f847b2549347e8a5928905120a0a611c0e301c21b4c32c86550bb6196c540ca810499262e16081cd037e038c07080d50da64b248ee875f0ec620fc41787810f320e3c36f8ecb0caa196c6978eb501e20bba462c325058207340df80e300ca0994131898b25923ae475a8eaf076e49b407988c5251a3aca4c5c26304ca0c940e9898b259e3d941db8f4a931703843698a4d06c63b5c68f83b71a4630bc0c48565131607946114d1f9e4249b476d4a4d8daa4b146074765a35a04f40e680e103a64a9c9698ebb0112293413282631ea63ce41db8764949b07349698ebb235a492c09e86890cfa0d3c07081d3254e294c0328a4d1ea6464468f8f791a5e4a64078921e9a5f038c36980e124f9347e0e68ebb0112492c09e81bf01c2019436a82c308f634bc94c92d704921d9c3f787350f6e032496a80eb1ee238ec29492811a3e184c7914d2f8586019407880c90e5a1cc441f882f0f021d8c17782490cb6188c2ed8d2ea323073475d8089249606fc06780e101aa01940f183b7253203c415a921f1ef211ec8ab828905063c8c8c8828b1c76482c76f521f856a038c07086d30cb219542ed865b04922a0688a82ee94a704f40e680e114a6074c54092191d752a060448a53075646b409e80e1254e2a04132826324321d960df80cf01c201949258f391dbe0c04183926d0eca198491082891e4638ec7bc82bb01d611ec90f4a8181c204f452992a7235a038c06a86d70daa1a2433e92d3069e293496c82b505764a647918287250200dc71d844708c23dc4226852915014b669258089037e038c07080650da603cc23680c90e6220bc3b182490bb619647bc92d78bc63dba96ac0e301aa1b542238f6f0776138c23b841ca5a30dcc0c9482d908620b43384a4da49606fc0328a4d25a2091a526c0e301c2035436b86d5056a0aec79c8f23050e4a0401b8e3b088e11847b8844d14994b4e09e80e124314b463b387ef0e96499a953d2191eed294e1d591ad027a0734344867d06f60c941a792a72592074c9678a528e53022416080e101aa01941b181891e5e0a1c141928104060a24726824701d600f404d87290ecd294e3698a530702292a967c089058206fc06780e100ca09941318f4b1dde0c04183926d0eca19841448f2f1c9a3e94104836301d611bc8bd8274a59b08241b192cb851209d2964c1d31d914a9e19292a7027a19f4343856125924b2c1c0856f09ee3032965c1cd2596138c76052cb8da6158409e867d0d0e13dc62552c9a54e1b4c9628381031207844ce52c58da630742b281e9182146b609e81cd01c6038406a86d50d1219f436986871d6248640e9834f1e023c548d692b50a523c342238f0909ee00dc27182871dea0d8c606838319654ad636a86d3254e0df41c18cc0a35b074c78a91ad01c204f490c8f010d1219f41a781cd1d6202240df80e301aa019436a86d3256a3c6432a865b258a3bd41438283006e0a242238f0d0a52348c17d8ef901e20adc5934d238daa1b4c6108d23070e31b2962c1d31e2a038409e92191e02073475886d50cfa1b4c3438363258a31ec636856f09ee31aa962c0e1027a486478082bd01c61b4c95a8f190caa196c0e98f15235a078c9628ef9258f0edc77e52c5839a3ac404481bf019e035403280f1164e0a24147828b1c5a482c76752b583a63c54070813d24323c040e68eb10da61b7c95a8ef506c6079c63d52b583a63c54070813d24323c0436f82c5235a07347588089037e038c06a80650daa1b4c1438283006e084414484471d9e3c342948d231dfa0edc77c80f125694b0e0328263008201d2960d21b0f0946968d2807ca497038406a82030412492a95fc4d30b4a166295ec5db0cb14aee798926d1de54ae60218076a56f0af41598f38a56b099c8ab4a1d807a00fc7168a1d1cbd4ace1628f30a56303cc06452af81c6035403286d51dd2111c77283bb09c610528c4d26f15f23b4a12fc0e301c2036c06a86d51ee2111c7b780370776138c8c4825e95f3038406d8af8967b) (ReplayFast.packedGroup 6 0xeec224806f04be1b4c32a80e70cb202942fd89d783124b4c13889d6a5bb3dc416c92dca5bf01bc12f86d70daa4b7c04a847f08864b642238f23078e0b6423292e181f2039a96fcf291ee20b4496ec3351eb94b56294836325aa3c9c7c492d981260b4c14380370daa11fc22352d586c60634965c4770a52022412f86d70daa4b2c959c0651e52024c88d82d301e64aca965c09508fe110c2238449006e0eec1e3846525964b4e04492d181e645f2965c2b1056e039c14380fb1e394ace1438f0d04220b047748ed38192098c0208731243601e212fc0f304bd34be7d284e31d551ca6343867d09ee1b543698f231d163cbc79884e30dbe364a38ac6d30e29097e0e6825f1d82097c0e6872924de46c40df80651a5e073c0e881d31da62d04064872f10821d44957ce9d1e4e3dbc08492a586c6065a950c00900ed48868a48f20a2bb1cdc0644d2f84be0734394926f236206fc07180e101b6035403281d103a63dbc7698b4101921ccc40d879b1a5e45728e1c3630c260de413c51639d4e14a4750515da4de3c9c1b186d51f2a3e4429486df1f120e44223832122c53b4e76982bd1edd3b4e9378f269c7f20bc37f4c9fa43e38fa5a0c46d1f21097e0e6872924de46c40df80651a5e11ac12f8ecb1d664a9415f80c884bf327c12f8d2f0e5249bc36a867d0d0e07440e991c11e463de45a08e9509ee138c7b886130a52363a71fcf23057e3de264fc25f08d634bc0e6872924de46c40df8065027a076c7698f231ef20afc064872f10821ef45a091c31ee12d060e6872924de46c423581bf00ca097c6978f791e460afc06480e301c2036c06a86d52415097e2358d2f04be0734394926f236206fc06d806506f6487c064872f0e621ccc420882f10361d443ba87b30fda4a940e781d30af22d0464f819125be004c083810904ea395414492dd10da3a141498e20993f074c0e7872924de073407180d500ca1b54944836324423a2c7978f2909c6111c1dd84148af346c436a86d30af233040cb8109193d15e694483631d163cbc36f84e30af12d060d381cd0e5249bc8d8846b037e0194697921f01924a940e981cf0e66206c3cd8731105e1ecc39788410eea1d4412f80db03124b7c5a08e3f25424acc8ae828904ea4abc1038e84a2bb038c06780d50dae1b548ae52b38d0e19f427b86d32566394438a8e20a54349bc90f91df173a4acc72883210dbe0e4271fc6870cfa13dc369809703524acc73e87151ca92d0606d80e1019e06fc39481cd24de46c412f846b1a5e487c03280c9254a073c0e992df25421cc441787b30e5e21043ba837b01c6035436b86d525ba4b6496992cb25aa4abc1448b411c7e4b4423052af839a1ca493791b104ea09e41038ef31dde184c95752d9807a4b6296fc6870cfa13dc3698f311d161c5479752dd8d1219f45ce816d06914a962358d2f0e52038c07080db01aa1b54952920ba416111a96dc44908854b660e6872924de46c423581bf00ca34bc90f87d0a5af112424552cb9d1638847428b41040e4b2a96ac0e3019e035436a84430166391c2948e4ca5a71ca49378d2f243e11ac12f81cd236206fc06780e101b6017c02b8e31254238fa968c3c7088d4b3e2ed92c584ba0c0419083ab07154a8603280c90e66206c3cd8731105e1ecc39788410eea0ef420b85db04b20974101832104ea4a841c552b980420962959cea71cf6393408481a903214a9e2718ea0a54b1ca493781cd253b068494dc59d1d954a363098434a44306fc0e781d31d163cbc27186df0a5215e290fc2bd2565482e398882f0f660eec01b8065255a105a8fad2b91d7947b61908256a3bb111c79451c183a607447bb51b7a2923d928d6d21b0f952be603291ac84bf1ca412f8af91e72470444751ad89c60504888841a95f3097c57c8f3ea323184c13d827900260de40c85189857a0d8c00a8017032e10bc13d4af9839a097c75a872924de3c741b191c115f23d3a8b1c03704ad2be633e86d30d0e073c0e98e8f09ee3d2c38ac4e30dbe32ca12fc7292382097a289c06523d9097e0e6872924de46c40df8065111e347c28981d31d763de47918f77039e464474a80c902121cbc12f88410a521d441af81968a27458c394926f111e347c38a919103a61ca4447926f1a3e458c38a81cd236206fc03280c90e5a1ccc41f881b0f021e6c28986df25923cbc1b1838b06422be48d68eee8a270734394926f2362223c68f81bf00ca0324399881b0f36458c1c78321071a1cb441f8717039e1c542899189167b010413380748a270734394926f236206fc1b181a104de2be428991b68e2b0734394926f236206fc0328f312512074c7d2871501921cb4399883f10361e043cd838b167a46b6133828b05d1458e03281cd0e52223c9378d1f075a458a8c8c47b08f2074c7c85163a4de46c40df81d31d763ddc0e7846d1d2a0324084872f10821d4412f852925a1097e0df846d01921cc441787b304be0c847b7914b89c648aa76dd1f51f2a11c47cd4ed39eee077474a4e998e5a0322697d1c10e51347e95b82b71e451ca60e78728985f46c475982091495308e6978eb494a7294c16182c51e01294e78c82c11ef129361ad8cc093171b543698f231e521b7c2948db28ecb178c20b472983a61ca40e681bf01c203540328e811d123a9c04487652536262c74582870422)))) (q (q (ReplayFast.packedGroup 6 0x45be294916f1f354bc62f9921719a548e67cd86d305a20b1c7b886631e861b7c32e835b19b523f629480f3004a3e6c95481c50112097c03286d325e24bcc79482bf01921cbc3988733108220bc40d87750e8e1d8c3cd92f900e223f47b883a9064248e247ecf9b0da60d8c36f88fd01ce040497ec6631e864bee32e8cdaa5f30afc12f86d31e1a4be47b883a9074a0c8497452f99e1a082415f81c501120d8c36f827506e20e32979c0650126446c1438f0d040608441618ee904c6485c52552f1804a120a974c065228e09947ae83b11e8545be1b181c5057e1b7c1c885291e1a0c948b1818f82c23d72012c6d5031e009404a847f0886111c7c8844907760f1c7c1804301120194079846b03160ac416682d705b23d2c78a8f7704ca070c8d3418b88d603cc36986550cb2196c2ed848d21da0612012c18f1f2e022403286d301e611a401280e505620b3416b82d905a63d2c78a8f771e5e099410481c322dd00960c78f9708d203cc12f80650da6062c32a865b004a3cbc97480c3038646ec7bb83a9074a45e4190833f07563d2c78a911584ca0bbc88a9146a5d31b4c32c85db031e3e5c12f92e91eee0ea49798f9125df11a403283c1082d4ba636986590bb611a4079808900ca0af4064872f0e62210441787510eea1ecc8c48f91030b019420b40258da6195432d818f01e60094044825f00ca024c88d8283050e3c5414480290422039c77782fd04c63d2c15782b522aa028c0c2893a8317063c7cb80d901a63e441e092f11eee062c79792ef25d246ea97bd1470ebe1c1c8eec83f0bb61e048ee8650a5df097c36983a50752063c7cb83c108d203cc012808900ca4bcc20b85db0ca2196c97782b31e964bd61d88f64a5df11a4064872d0e5e20fc42087c70eea4bba979c3211f2e11a4079808900ca1ecc3da882f10361cc43a480c905763c5491cc33f24ce458a0c5c25f0da60ea419080f30112019488d82871e2a080c1088eef04c6010403c8717107e1bdc00c818b24714bc60c78f910782034c06c846901e6009404480650da6070c7698f2f057a0324396872f0e6220fc420882f0f8e1dd43d984170bb6194432d92ef891a1124215844b089a09e47c18e4d23ff0a248ff4ed380ca446c1438f1504220b047698eeea5bb019423b91f325b94bb607880eb1c694b7603287b3082d1dce03c8717107e1dcc8b5c28d04e9063e0c782d90562039406b85290daa45ac7b78f71247f110c223844907764b4a8b5c18f05ae0b3415880e501ae14a40e280890daa1b4c8b5923f0886111c22483bb25ba176c327865b25cb0714044806501e611b4971c0c90e5a20fc96fc7c709194b760e2808900ca03cc23692d31e123cfc10492cb84ca292a91fc0650da63d0c78680f308da0824132916f8192292c39685db107e193c3c0865b051a0baa8b5c18f05a603740e2916e831f097c36b86d52596063c04a923e831f1b4c9658659031e4b7c29481c51ee24b748b1810922f2097c36983a906423d0c2f782b322d63c32965c18f25be14a40e2808904be1b4c233847f1f123dc496e83a922c603cc190810909c648ac15992caa5bf14a40e2808904be1b5436992df0caa1964971809508864b6422384491e463c9c01583bb074a44849698f1d0bde468a971c25f0da63dc479483a501e611b4049911b05063c3417d8f4304ca48f296fc08901b2119c23f8f711e5203cc88d82871e1a08447748263247a4b2e8bc8f42831f097c36b86d5031e025423f923f8886111c01592e2831f063c15e92df0a520714012808900ca1b4c8b1810901e611b4064872d0e5e1cc441f8841105e1f1c3a887750f660644976846d01e6036406f80d31f124ab49658274831f14a40e280890daa063c91f809508fe00ac22352df80de009412f86d70daa48fc15e92e50a52071404480650da603cc23680c90e5a1cc441f882f0f8e1ecc96f92ed8caa196432d85db1f124bae23680f300ca12442b1841aa5bf022429480f3038a019423680c90e6220bc3d9872f10821dd43a8872d107e1f1c38b806f01b2034c7c492ad04ea4b2c0c892d1800a01da956c0650406005c1048417255a3c32965c1a70dae0a2496580b1016e016c22e52cb88da1b5c36984611c8e026464c8565091548fe29481c50112063c96c916fa5963c9a0c7c46d256500960c6818f004a45bc16c923f1eed45be91f8f7722de3d928eec65b05dd275e01580e6804b009404486d523ba025423f8443088e11241dd89d705620b649688f6e93af477404a86d508fe110c36b8447078e11941dd8023005600dc22492d9004a4b7c0c7818d04be1b4c32a865901ce176c05380fb014a17d42fd823b15f2275c7b78ee51e7e4b5614583a295f33c9c745847715f1477601285291ee20b648b78f5c804b14a436a836325aa00a4012802b01ba037c14391dca5bf063c0c692df247e3ddc16c92e9866a3d9291cc08908d24ba479782bb24714ba62348089247a4b9e8bc8f4aa47f02241b18f2f0126446c16992d9050e3c547cb820304220b04777804100ca03cc23480c90e5e210437d923f1f214b7e03792d525be3dbc16c825f0a521b5c36a92dd25cb025423f8443088e4b8e07383c701f2119296fc52900de4b5496f86d525ba025423f8443088e11241dd92e305624b4a971c52925ba025436a847f08861b5c22383c708ca) (q (ReplayFast.packedGroup 6 0x1be678a91b7111d15ce01283031f4a1d7c797808903021b4c5048f4b04ca2ac437c857314c9282612f86d305964bd41d2475f84be0194369809322360b443878f15050e0ea41d282890586080c108832107563bbc13182470ebe20fc3c082e925cd23f601283031f4a11d4044806503860b14064872f10821d443ba88fd24de3cbc3098363238609ec009819091fb00941818fa508ea02240e18065058a032439788410eea3c5447e8f2f0c260d8c104827a91fb0c0c78a80251f4a11d404481c300ca0b1406488fd1e96099432e82c501921cb441f8781075a0bba47ec0930e5e210437d872d107e1c8c181808900ca0b1c9408283050e39341448203007a10a6980809b08521d960c38018860703cc504802511fa1d941818f79057e4aa40e2808900ca032439687310e6a20fc41787ef0f8e1ecc40e92d7111e3ce47b78a0f941e19741c6863aa5af00949548089038a282447e876506063de415f806501921cc441787b30e5a20fc3e382c906be1b4c9838cd926160e3604a80650daa47cc311838ca3e7025403286d523e50e36248848d0ac6112420a83bb08890c0e0e2808906c603cc18182c9057a4aa403280c9071a1cb439886df107e20bc3e387b325ad0c0e07982bd04da4aa403280c90e5a1cc441f882f0f8e1ecc181838d0dbe4b5e3698cd90daa025495480650cc6336c311865d1e7e47ce0c2841b0776158c96b8444871b4aa415e806501921ccc40d879b0e6220bc3d9872d107e1f1c3698f951e9e283c331838d19b60b945354303a552019406487350fde2074399881b0f3601c48f986df07220e3419083ab25ba01c431e865b060e03ec5ce82ad060547ce954806501921ccc40d879b0e6220bc3d9872d107e1f1c0388f95141e0e441c68321075647cc96ec5db04b947ce03280c90e6220bc3d9872d107e1f1c04a86d5030a4bac1dd865b088e2d5e06983068ecb03cc01288fd14122d5c8f98f79012a1b54072844707760ac495481c5011201940648731105e1ecc3b282cb261e4b742f180848ecb00947bc80651ede1d9478051f3812a1b5407284470776110c22482b125520714044806506c64ac4158867d0d0a17cc0e286d323e61b7c6698cd90c464b928f9c73310361e6c398882f0f6619f434285f32552019478c8f9523e615bc20a4b5781e628240128b571ef20afc33e88fd0d0a17cc95481c501120194064872d0e6220fc41787c7261a4c3c9888f790da64c4c2f1835f19a54c4e7808085810a3bf2988c7b3141d4c3e7bc8f6f1e124bcc79f530d804a4aa404481c514122d5c7bc82bf00ca0324398882f0f661cb441f87c70cfa23f434285f30da64c1c1af8cd326124c2e8bc8f6ea613178c8bc8f00a60f097c3698a0f260b3dbc1d283b11eb14bfe12f86d3247f3c0491f83a4a5a70c841d44b57804a23f450481c501120d8c15e92d301e64aa403280c90e5a20fc3e38b56a5f30f1c07d846496af1b7c369867d0d0a17cc66992a90da6336431184910ac62d5c65952d381e63c6415e867d0d0a17cc954806501921cb43988733107e20bc40d87c70f661e6c7ca92a9141e47ca4ebc9d7088d283e0328a0ea3e71b4c6698391048a29aa507c0950daa15bc2b2841509160eec2248444941300945078a0924de3c8c8bc888e941300945078f792552071404491f314120ac416882c71ede3c0479c85e301e209942894a09a3e600945078f7911fa097c36980f31412294c15c82c3074a3be491fc3b11df9282636a8095050e00dc222844904220a0c144867d0d0a17cc95481c501120194064872d107e1c8c3e3930125fe115c94080af141215942478a078c4a18a48fd8189140d3de60b88f78a3e7283c01292a9038a02240328f311dea3c8c161923f01e647cc969523f804a3cc477a82c31e4e23f404a86d501ca48fa969c74704be1b4c1d483211c723a2c19a8f20941f23f404a86d5141e03941588443088e11241dd92f924de4b4c79352f991fa025436a8a0f01ca111c01b82b125f20b1c14280f3004a19f436a88fd0d0a17cc04a8447078e110c95481c501120194064872d107e1c5c98186df14131b5c36984650cc602bc504818919b2334c3118cda94131b4c504530380ca3c647a78f8704ca010c03c52f9804a4be47984a0f91fa00940798a0f24de3c9c937921f012a1b5497d80d3247d4bee93792a901120714032921f01921ccc40d879b0e5a20fc3e38f310dbe1b4c1ad90f10cc64bec78e50f1a4de487c1c683ab0da6323418385fb00e2025436a825d04b20c8401b838f088a0eac22483070cb61232507c02506f6294c33e86d511fa1a142f980952552071404480650da60324396883f0e4643c436f92f905060a1c1448037042211142248a0f03123364669862319b6198c94092ff260300f404f4a0f88920a2403280c90e5a20fc391867d0d0a17cc36980a125fe4a0405786631413283c506862314114bfe7168e431c524bf62f182630a254be636f80250cfa1a142f986d31e4e3bd42f1835b19a543c604a808904be1b547988283050e0a2401b8211088a3bcc22490f10082027c72852f1869e48e60b08346a2df3e6c342867d0da64bc247ec0250a523e6c95481c50112019407988fd05620324399881b0f3648e4794916f1ee20b541658f0d1e864bce13286f8a2df14a47cd86d306c61b7c8b782c925f9) (ReplayFast.packedGroup 6 0x254221844921de0af40e1808900ca0324396883f0f8e122a93fc0950daa111c1e3802b08860b2407380fb21fd17962f2846b1f1211a42f251018da649fa2f2d0ef057a070c044806501921cbc42087510eea179488086f91f1144062f2802522de3e5495691011f114ab63699192a3230b2446251018daa0094369825f22de167c2d290ef057a02240e1806501921cbc42087750e5a20fc3e383631e12082413d842b1f2a4644950864f0cb64402950c0650bb6292c1328f3ea3230b348c84573838602242b95191a2de23147ca516f89023e522f2d0ef057a02240e1806501921cc441787b30e5e21041b1802504be1b5436985e50b46134c20a87750ea2022400a80170322203e1bc82748bcb43bc15e808903860194064872f10821d443ba85e50df2203c0388731105e1ecc1b180e5255a09d4144916f051a3d0a8b7c0d301ca01c404481c300ca0324399881b0f361cc441787b30e5a20fc38b8a6b259e0612535c0652541203e2f2862121de0af404481c300ca0324398882f0ec61cbc42087750ea20d8c342867d0be61be4786916f242e0824525824f04ca0e0c7a18f5d076e31ca37cc363057a070c04491908bcb009436985e50df23e6c24091928df343bc15e8089038601940648731105e1ecc39788410eea1d44012825f0daa1b4c8c4930f260d179637c90ef057a02240e1806501921cc441787630e5e21043ba8363004a158436992bf1e1a3d0c104826504f647642dc86170bca203c42188490dc229aa37cd0ef057a02240e1806501921cb441f87c7004a097c36a86d30df20b249838f9b090219542cf865b26231694248530780e243bc15e8089038601940648731105e1ecc39788410eea1d44396883f0f8e0d8c012825f0daa1b4c8c492ef23ca10542ed84490856113426992b911e609e42d1828901a6120405a8e508df3009436992bf0df23e6a95fd0ef057a02240e1806501921cc441787b30e5e21043ba87510e5a20fc3e38363004a462412f80650daa1b4c8f284150856134c13d85a30412120478c51e580ca1b543698415257e122a877c1c3004a02248f290ef22364b6423591a188de3e5288dc46b1e4d43be36a86d304be11f42d184d3012a111c1e383bb006e0dec03290ef22364b641438a53058e03243968731107e20bc38b87b326064c1c8d08f08a60f019420a50ef8daa1b4c12f847d0b3e169404a84470776110c2248f2721de4c1a8f2d1e508de479416281c3004a022403280c90e5a1cc4399883f105e206c3e387b30f364c449378f291e4e0e3e93780650daa1b4c1e09307071e3c7432e8491257e1052983c25f00ca1b543699306871f0b241e08071058a019436a86d301a64bbc20a85db09a616642d2825d09220c8432d8629060e0eac1c75311a3ca0b140e18025261610a498881c301123c24162806501924686049872d107e1e0438b8f3f04ca4684144828504224b0c77251a1858a4682988c2c50112070c03280c90e6220bc3b1872d107e1c5c59e8f0d242e3d0c1328249000e01d259ec08900ca0324398882f0f66097c36a86d307821d9477c8b3d261f0394983c5a309a6105259ec0930e5a20fc38b8065050e084459e8ece8ecb01940648731105e1ecc98344298126022403280c9058e49b447e8283050e0a24101876508523e22714c10101cd10a639788410df61cb441f8723011201947728e43008210a23b2c08900ca032439788410df61cb441f87231c5201049868f0d1c5a0f043b2530d80ca178c1318a4a9c531cbc42086fb0e5a20fc391808900ca3ba471483c1007a1d963b2809aa6170b1404481c300ca0324398882f0f663ca477a8f27260f178c97751e5804a28247cd84691e62024c88d8f1906f6294c0e1808900ca03243968731107e20bc38b87b325ea3d3c1328f951de70f04049825f00ca1b54369841500f2134c01e80410b46394477980e523c94bd6396883f0e2e3cc4049911b1e324b0c95d4a098da61204504919385ae464a504c75f25ae4b7450452eb84ca4b9e1929164a5bb11ac2348f88a5af0adc1608ef894131d7c24081c30112019436980c90e6220bc3d9876314123c9c940d1db05a64af28edc0651e123c9c79f809305a60a1c13282030491282636a86d304be12042d184d300ca4acc1e084148ebf1b4c37cc48124fd15ce0848303864a48aa012c025060615cc7c8875f01e63e0c7bb86f923b646ea37ccfa50df20afc23c808900ca082450485e32502292a7c1c0f30112070c1b18fa5057e3e4423c806501921cb4398883f105e1c5c3d992d725ba3d2c7c192e58da619743318cdb0c6633527c1c06501921cc441787b30e5e21043ba8513082e099c00b83bd1dde09d47c1820f0bae0184144823aa5bb3e947c88479057e0194064872d107e1c5c398882f0f664b5c038873310361e6c39788410eea1f1c16492dd030a176c12c825d04060c8413d863307214b7616482bf012a1b541dd8017088e111413d80d3089243c4312848ca5af3e947c8847900ca3c542f191c3a542105a3afc02506063e942b98f9108f202540448f2f22363c5416185e301e61d7c7bb81c3012a446c78a8f912386144c940c2651e95470e04a82c71da515ce0798572a36f3c547d286850cfa3e442f98a658bc6333247ec2c7250115ce01283031f4a3e5c23a88fd1eee1d7c79786130ae6))) (q (ReplayFast.packedGroup 6 0x104439788410f7a022436a8fa51f364bd426b843106c63e842258c83083e3e1a208c6d50da60f042088f971f3643ae36f8db29e23105420d83bb0782483c90b8f9a8f7311ac012808900ca1b54342867d0da61ee47bb8f01038a3c447bc8a530be6178c0648db31b5e1cb43988625107e20bc3e387b30922159c20d4f1181ca11ac012808900ca1b4c23f8f7107823c442f292ee9e231ec43d98841105e1ef439884310192113415d8a819c7623f479147b988d6022403281c30f72294c064872d0e6220fc41787170f662a04788815700ee002401f81851cfa178c72f4f118112070c03280c90e66206c3f6872f10821d4407280d9004a06042bc8d2f1da649b414384e31d0a080c9868e8895031cc441787b30e5a20fc38b846b087b019421e47b9838611ac04480650f722a0406482c11e2a138c26b8e8902c63c423dcc47f0386039406c846b0112019498280c9057a0b049598ef5078223f414184151c5a0a243dc844d21d64c02982c0650e5e1cc4420882f0ea21ecc13d8414950311fc072846b0da61cbc3988841105e1d443d9827b030a17962ed928e84f7070c0128089002a0f040cb836325650096079827b004a4ab42f2888f260917968bc9304804b00942f28a811ef24c148bc93078cc61a1433e86d31e123cfc2f982650cba2aa2982c0250bca3dba91fc0c9238e0502540c02504f644045408f3f22930ad47844a818bca09ec88080251ede1cde12f80650da60b641d283a90caa19641d583210cb6176c79f8f0904ca2a02318c0c90e5a1cc441f882f0e2e1ecc21ec07700121052012c6310daa0094369825f04f6167c2d285a309a61794044806508d610f493791491ef2223c7918f39057e197424887cb0f9a20bc3cf87b30e6e106c064818d25c9452616b923e887b11ac31886d5004a1b4c12f827b0b3e16942d184d30bca022403292ff1ef248848a4818d0192211421e51498cfa1a142f9930722914bfe2358065247e0ac416c82d31e463c0479c820904ca4bfc20a83bb0782483c7b852ff8da61ebc3db883f0fde1f1c3b384910492196c2ed864e955b0cfc1d44631955a097c36a80250da609ec2cf927f0bca18c48bc8f708c631794032827b004a1b54369825f0b46134c2cf85a5155a0b2491f8f7908d602241e084150f5e1ecc41f882f0f8e1cc4248848b089a10ac31880c9031a23cc969c10121dd18c693786d3057e18c4718893501f643ba91fc46b0da6195432c865b2273176c89c520f8daa2ace04a8446955b179413d91011ef24c24032827b004a1b54369825f0b46134c2cf85a50bca44047bc8ab3087a11e433e86850be60224556914988f247ec89cc41b21db43b4248443d88f21b543968731107e20bc3e387b30916105420d8449077610f490b4ab38bca09ec8808f7908f219f434285f30daa0094369825f0b3e16942d184d3011201941e084150f5e1ecc41f882f0f8e1cc4248848b085610a4556c18d01920ac416192fe8853196c3698cd90c5248b213dc5e5004a1a1433e86d309023de413d8f6f08523cfc331888f0cba3c242f9826515532aa45568633156510a612f86d301ca1794982827b8bca00942408f7908fa10a413d86632272223c7b88f390c2619741af8cd4a2730094240827b0cc617947bc8429057e11f4233808903020194342867d0da617cc6e68613108a03240c6922d19b218a466a4dcd80ca3d0c786921704ca3732422c731105e1ecc396883f0f8e019436a86d307824bbc20a85e309a63be42cc865d262109ee2f2802508fa48fc13d8f7122923d7213dd2d3247e179401284811ef210a415f846701a6039406f85610112019436983c10c263364643930f199a17843148cd50c0a096466b8203227209ec90788450eee20fc423882f0f8e20c43d984910d8a13fc20a530f990e176c97785fb0f620c1442082890eea09e2969c35f085148fe2f28025085211f4072825f0da64b4c91f8f71074a0ec47ae523f804a120433e86850be617947bc80e504be1b4c3098ccd0bc648fa969c5e5004a12047bc8429057e11f423380e50112097c03286d3031a0324398882f0f661d8c97f82090bc64bbc12792d31ee110a601284810bca10a4987926f111e3c8a987c025090210a433185e51ef211f423380e501b20604342867d0be647bc1418289167a063491693078bc64b9477c522da3f6333a59ed2210112019459e8f431e1a0994916522185720b0c77c51ef80ca01cc78e8ef504ca178c8f744298bca10a493792211e4510a62f2802509023de423e80e501b2097c342867d0be610a498392cf261e23f48bc8f22a61f17948bc8e3aa59f1b5c04b844d08c24b3a983c6d31e52485c7b8828323f60e9417d8ccea59f1b4c64b8c990c663252214c5e5004a119c072808904be1b4c0c68189259e4afc21488fd1e460e941d88f208853179401284811ef211f42338e31085238b2967c5e5004a12047bc847d08ce3ca47868429858610a295fc03d0782113404e87270e4a20bc42087b30f9247922f2c0f30bc946861928613182d43be03882c901cd1dce79888fd1ca11be63a887750df1179601290ef057a0d8c2f2847d257e4b3c3b991938da611bc8c98f948ee7025436a802508fa111c1e38f7d01123c248d091011e7e0994104804300ca1dca967c46b257f1b5401286d304be179423e859f0b4a) (q (ReplayFast.packedGroup 6 0x3e0e1b18a5c830711fc07280d9005602240328f8303060a1c10891911e023ce476f82b504ca01048d351918c4200ac012808900ca1b5436992d7256603241e0872d0e5e09ec982883f1082176c27084d70f8e1ef432884350cb616e424886190ace20346a988470c0a20c43628dba9f0711fc06980e501b200ac04480650da64adc064872d04f620fc2ed87c70ca2196c248848d247211247808f711e721134225826522aa38ec8ff8f6a8307034c072802b011201943698f1d1e463bd415b826501923df439685db107e194438b87810cb601e4175803d007e0a2471891ab1cc500ae12f802b0306231623386d50da611ac2348b410b3e49fc7c447ed8daa1b4c1b186df19810e3e0648ee90e5d060e01582c900e20094044825f0daa1fb41c781c322f2040496680e7011e02544738f6f1c763dc40c192be871f45e43f6802b071e23149568f6f24de009412f86d50da63e442cf8f9524fe3c9c1b18cbb124f184c7c448c5871e23144938f6e871f1fb4015926f004a022412f80650daa1b4c9059191193e032439788410f7a0e3c7918f791eee4a342cf927f1ee10e3e398882f0f661cbc42087bd0ea200ac93780250112097c03286d50da63e0c2d1859f09a649fc20a838f002a4a927c1c02501123e947978f83251a3e5a8c8d1910055482e3f6802b059249bc03880250112019436a88c5193e032439788410f7a249c7918f79251a3dc404a920a924f1fb401582c924de01c4012818104be1b54369810101ce239c49386df2511231601582c9118a1fb68bc87eca51b0f0494651e5882a00541e081471d41462636a86d3198232d42b38ca4949b138c0a0480f83863dba3f6c7ed1ede00ac937880f0fda009436a8f95149a3c9c1b18cbb0c263e4423e8f88949b1b543698a4c8fdb203c01580250112097c0329189038607049668f791d2a11f47b883c10fda1efc41787b323c94626015926f101e327c012808900ca03248c4872f10821ef49628f771ef211f47b883c10fd94b16015926f101e327c044806501921ccc40d879b0e6220bc3d9872f10821dd43a8918901a60b24038802525a20d8c0cb80150026061413a85db05124b12968d26f1e5e11f41c7c73310361e6c398882f0f661cb441f87c724de4bd41c78f28a313203c01580250112097c03280c90e6220bc3d991891ef24b448f2d1e51ea54b462b086d50cfa1b4c34384f71d2a138c6c7841b0c66364a8c4c08900ca032439788410ea21cb441f87170ac2120c0698025231200ac16492faa3cb0b24038833717e6097401985db02aa134c20d480f805649bc012808900ca120496691e51ede3c9c1b182bd01921cbc42087510eea06540cb8013101d4b360e181c51eed47960448065259a03248f292d1057a3d4a968c02b24de479479052cda3ca11fc240802b059249bc369872d04f620fc2ed87c70ca2196c2488f6508fe3c847a99239804a1b54369930506c6159c66051e581a600ac16483b7250509ee398882f0f661cbc420875125de061413d8f70805745e401551bfa37e0322788c2bb228d144e17d82828823203c0ca402b8a261044780802b004a097c36a86d31e22168c2cf910109a616947bc8f6f0daa1a1433e86d30af2178c2f987af1b6636bc41f86250f8e1242788c0250112120423e8f6f1ef23dc42f183c125de1fb43d88ee990821ef2208c4110a27119c235846f22023e52208c02b0a2644045298410924b024c16380e688231b54369825f0b46134c8808089038601940648731105e1ecc2bc872f10821ef43ba87510e5a20fc3e387170b3e16947848f95091611242088f890f7302542214411804a0224208844d251a390c47e8f268af301947884513838600ac012808900ca120423e8a5301921cb43978731107e210441787c70f7a1ecc2898f091e1a3c641e0930923c9144e04481c300ca032439788410f7a1dd43a8872d107e1c5c240847d004a144c7c48579082210c2289c08903860194064872f10821d44396883f0e2e00948c48089038601940648731105e1ecc97a930b0bc649b428992ef04c63ba2015c02b1ede1ee4015802504be4404492518986c63e1e9688196924b1b54342867d0da63e447ca85f30dbe36cc6608db7124a188c1b18db91e4e0b1c7724f7d80ca0324396883f0e2e01e40038a4a9dcb024c1418a9f85fa039a3dcc02b0f723dba3f6d28d08623c8c22688fd1c751ee6015802500ca1ee43f64a4d8dbe29323f6c0250daa1b4c7c88f091f2a1b7c66083631e4e49b47728263153d1ee60e1846701ca0364044847f1f123c2416080c90e5a1cbc41f88410e461d443ba87bd0af210c400491891e4e23f41418e430512027a2bcc2c101a603640448449089611347be8e4311fa016c79392cd016910460e1808900ca00248c480791e4e098c9368ee48057009404480650daa1a1433e86d308d61ee48808a530be600ac7bb8f011ef207142f180c91b6636bc39687310c4a20fc41787c70f6612442b38f1080571ee48808a5308d60094044818104be019436a86890cfa070c064872f0e621ccc420882f10361d443d987ed1e22134c0808411012a111c015803501ce0b1c2bc923902a91046398882f0f661cbc42087bd0cfa1a142f9846b004a022420881851f0e485c2f1843126134a342268fa19dea23f47164f8788d6009433e86850be6) (ReplayFast.packedGroup 6 0x4a84784419580560224032808502ba0adc0648731105e1d8c0ca8f270da64a020cac02b004a022403286d301b2039424092cd1e123dbc160826501921cb4398883f105e1e043b181950bb6194432d915505de0a2495a82830642451c79341959e1201948ec91da82bb00ac79f40858056009436a86850cfa1b4c0ae8663010a223c0b885f3086a1c6c77c85e3240a36ba042c02b02ba198c042802504be019436a86d3032a49bc138827b03864b347bc85a30b3e197421a84d30b4a44e213dc15d032a49bc64f80250056198c13880850112019436a80c90e5a1cbc41f88410f8e1ef413d8f791e4619749468921091a4b6c7b8427b82ba06549378c9f01120194064872f10821dd43a8872d107e1f1c38b80250056198c138808504be09ec1b1833484f71b543698f310cba36e424886df0b4a167c7974195805605743318085004a022403286850cfa294c2f981950192070c7bc84351e71065633e86850be6198c12f86d50da61cb4398883f105e1c5c3d9857909a6168c0ca827b086b197438d427b80ca10d478c41958cfa1a142f986d50da63ce477c8f4f1e961b7c2f18db282bb021401286d50da618840ae837b05b2195432c85fb0bf2354c86e8d5082bb00ac04292ad04be1b54369815d03864b342d1859f09a6169497f415d80560224032815d256e0324396872f107e210438b8751032a09ec1b18f01086b099403e427b804a02240328f86832b0224032802b256e032439788410ea21cb441f871704da00949388f8682bb00ac0ae819525ae0ad4780419582ba021404480650da603240ca92d905a64af413d4195811201940648731105e1d8c39788410ea21cb441f87810e2e00943698ef51e4609947be80790bb60014003864f032e091c32d837d05dd05760158f391e3a4b641698a0923223d2a042c02b004a1b54042926f02ba223c3318271032a070c9668f791e4611f432e8f710c2636d20cac02500560214937815d111e198c1388c9f01120194064872d0e5e1cc441f8841105e1c5c3a887750f6606541af8335804a022403286d5032e32f4002801300f20b8c13a42718daa1b4c9388f4f197633043128cbc832b198c36a86d31e463c74798865d1b7236d436f86331e5e4bbc23e8f2882bb0214072825f0da612040ae92cd155a46ea0aec47f0902021493780e50056009412f80650daa19f4369868702ba0e941d483ab06420ccc19f84f7032a0cd415982f11b1e09c465243358056022403280c90e6220bc3d9874723ca0bc47b28335254d0bc67a584e31d1d06567978f291d160f0471c84e30e9a4a1420a415d88fe120404280d301ca037c06c802b004a022403286d305e24adc064872d0e5e09ec41f88410bb61f1c3a886512572196c248848d089205747cb8f77089a0d8c7268195034e02ca0aec731105e1ecc01280650daa1b4c2d392391eea3dc41e0844b082a05747b542f188fe1204042926f01ca00ac012808900ca1b543698f231e5e3c7479482b707820324396872f04f64c1441f88410bb6135c3e387bd0ca23cb4218865b08961244792815d8ace107c6a94085805600940c086d50d0a19f40ae86630be610d404281c3038a3de438d865d1e723be47a582f10bc611f46d786131b991c6e36a86d31b7236d43198db085e303940328ef91dae46ac2f182630e0d0216015815d086a0394044825f00ca1b4c06482f10e6220bc3b1871b075205c4190923b01091c6e015815d086a0bc4136808900ca032433e86850be6198c012871b0fda1e1478a8f011e3211f41b18845242e48b23f6c67d0d0a17cc36a8ef924e23d3c2f18cb88e3709b40158435004a1c6c3c28f010fda3c623c2c08900ca032439788410ea21cb441f8717004a06041328f7d00f2178c0028f792512065a38dcf390fda3d3a21aca53244205c2178c02b01ca03640c0815d086a0a0c1438211055e0a2401b808900ca03243968731107e20bc38b87c70f660bc438d8483167a3c647cd82651de51c6e36a84450892115c246865d260510d633e86850be6198c8f78f3085e33be476b92fd1e9d0576072802b04be0194369848102ba030c0e292cd1e2a3d2c1d283a904ca0eac190818325ee3cba0c1c0e501b20a1c1418203051246320aec48101ca00ac044825f00ca1b4c0c183a90642057478a8f4b04ca0ad4064923723a10576015815d04da0bc48d182bb1df10bc60ae825f0da603940c183a906420e941d5847f0056022403280c90e6220bc3d9876305e20cd49748f0c866b022403280c90e6220bc3d9872f10821ef4396883f0f8e009436983c125de10d420a85db09a61944511865b04de12442d2918885e303940328f430782105479a84e3066a3a3a0aec0e504be1b4c0c183a5075611fc06c802b0112019476982870506080c108828923a2057415a8f0d1d9e010413380790e2e1c6c41f882f0f5e1e1497782f11e8f176c924415d81ca00ac04480651df23d0c76b83c10082098c03c8717107e1ebc37b84150032138c26b81071d1e3d1c0ae8e66a3a3039406c825f0da60e941d58ed305060a2423f806501921cc441787b30ec646ac51191570bb609949778f0ca357097c36980e507520c8406c8ef91dae098c8e84ed380ca1b4c78e8ef5056a09940648f7d23ba1cb20c1c48101ca0364015802501121b540c18f151e963ddc1328ed31e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x444143921f014209642ed810d08fa1c146c9c0f308ce039406c80650f7a282457cce770e53022c01f87d0821b10bc2ce91590142037c36a80d904be069401980e504b22fcc19085db050e487c0798467004a0194407810d0e52022c241c0c90e5a1cc441f882f0e2e1ecc8e1410d8906009440780e501b21b5412f859d034a00cc143921f02064564079846700ca043404580c90e5a1cc441f882f0f8e1ecc3a391f3027e3a9a086c0e501b21b5412f859d034a00cc1438025101e45640818af91e5d028607280d90daa097c0d28033050e040c8ac802503421a2433e834f014211f40868705838e3aac75083038c263a2a086d21f01e6119c01281a100ca0c0c462808b01921cc44178747021a01942f18eab071b0c9409f43038cfa1a142f980f308ce039406c80650da61ef47cd8f0d14123a84104808b071902868ac86890cfa0d3c34285f301ca036436a825f034a00cc143921f020600d48ba81a701e6119c01281a100ca1a1c407848309ee111422485e506061ca404580c90e5a20fc39187c7091a122c2d2918904de02843828623167b465472847058daa1b4c6d985671b191796012880f0cfa1a142f9921f00ca1b4c7d28f2f1e2a3a9c04585e304120e36192870518b50c0e90f80f3004a068403285e5118a022c064872d0e6220fc41787c70f66122c1c685631d560c0c78c48c59e62178c77a45e58cfa1a142f9921f01e601943cd808b0bc91e6e3698f311dea3a2c36f832518b51676079846701a6039401281a100ca3b2c16288c524de46c4759859d08fa203c76480c90dbe1cb4399883f10361f1c3cd835921e123160128ecb058a03cc23381a10daa1a1433e86d30be63ac42f18b3d0b3a11f476488c521d52cf6012806524da23f47578e2504c647e2462c0251d963ac42f1867d0d0a17cc16280f308ce0194369880f09063b2436f892f0bcb03243968731107e20bc3e387b323e510be012825f0daa0b34079842f1d7602440d280271c52009492b8ebb23320194233847f09023dc47bb8f6f078236c2217c6d3059a49f421780250902203c23380df01b203cc166825f00ca1b546918ec101160af48ac81a501923a740818731105e1d1c09f8dcd064a3c22217c0250902203c23f846701b210bc07982cd04be1b5433e86d30d0e17945048ec31f2e022c15e9159034a3a8427b810309c6364c652838724551796462926f004a1204407846701be036407982cd04be019436a85e522b20694019810304b2176c97787bd0f6a0af440d8f2f1d161d2452645e5918a49bc0128481101e119c07982cd0da63acc15e85e4918b0094240880f08fe119c06c80f3059a097c36a88c51e1a28247618f970582022c59e48c5804a1204407846701b20b3412f86d5118a069401982871b6a0af471cc2c11de936d607982cd0da61792462c0250902203c23380f3059a1b4c75882c10bcb17943de442f81e60b34012825f0daa10bc75d8091034a009c714802524ae3aec8cc81a100ca119c23f84811ee23ddc6da8f6e908b02440d280271c5110be0799101004a1204407847f08ce037c06c88c5057a022c166806501921cc44178747085e21146e6c02504be019436a8ec122b2069474e8033020604fc1908bf2908b009412f80650daa21147618f9722b206947508103149910be462808b057a0094240880f08ce0194064872f10821bec23f80d9059a36e404580250342097c03286d51d823c247c481a5041210bc0818111003200fc7394db9804a1204407847f08ce036412f86d5108a3b0c7cb8f0d167b45640d28ea102060c948a548c5859a009412f80f3167a49bc75988c501224b4c0128eb322b23a2c36a809104be06940888e63007e0684032847f090228247978d231b6b10bc6d8c4e300ee363e20a8d51a2fe1c5a490c02504be1b5475d8f230122248259ed10101e60b3401280d908fe120459e8d231412203c1608467059a2112691c02504be1b5476089211e4d2cf6012825f0daa3ac44908ef49413009412f86d51d863ca4490d1d30349211601281a108561fb2407c1c703963a9c8ac8ec88fdb023403286d30f7a03242ed872d0ca220fc32d92de8f7b019404691b925dd009607980248f0b3c047bc86d50d0a19f42f98f6f0bc636ba39bd1850f610cd6032911484e34ad46914183a5b24b720aec06504ca060a086d22f1e31021604980c90e5a20fc3c091bf14960c8410192b5050a0a24174402b8e2e01f2012c02b010a119c063846b08de3e548c987371e7e11bc23584691f2a009436a8f091ede3e2413292d91f06446a085c363064a303a042c0850056042c086888f260e05c2086c10d010a05747b7926f0056042c3318085004a1b547ca8f270cba0d8c65e415d821a00ac0858663010a00940ae41958daa1b4c32e86df1b710576342867d1f2a17cc21a410d8056021479f410b810a097c369810b05b20ea408683331eb104360158f3f021a452439b410d84be1b4c16c83a90642022403284811e123e4413282b5038a48f406492371e4d042e042802b004a0224032815d021649bc9568d1f09024b347b78f2701920d8c39788410ea21dd40cb801322d5042e042880f010a3dbc042815d0c4200ac012808900ca1b5436982b701921cbc4208751032a0d8c65d8cc1032e004c086810b04e232e42dc86a30bce09ee416880484e3) (ReplayFast.packedGroup 6 0x373436a809104be069408191591db600940d08065071202340648731105e1d1c18187650c2634bc0a0476580ca2934797430386063aaa1c4c0651e523a847cb808b09c648fa193cf431e3a184c7a7432380560434529832322b20c9c0508d1e864f04340158a5306461b54048825f034a040c019867d22b229ec369868707121ef40158a53021a0c8c048915914f61b5412f81a50066040c1c48edb00ca245c0648731105e1d1c527802b021a294c1919159122e1b54048825f034a040c344867d069e29ec76d83270eca4904144879a922f1a1c33e84f70d0a17cc0468f9b1d423e5c90b84e3122d1e6e132867d0d0a17cc0328e2922ae45542f191fb06fa46fa3b2cf4325323a3c178808d24550c9e191809122b229ec36a825f034a00cc08183891db60194511879b064e3d0c0458209242e4b2a1c4c0e5050e36d2191c67d0d0a17cc76d80250da63b2c75a8ec31d62178c1918663245a19741c48dd2864702340128eb501e21d92015c323255a0434191802b0b3a456453d92d71e7e3c2468f842fa5d63a72015c323255a0c8c01591591a3e043453d86890cfa4b5c1a7842f05a6288c7a18d939e1a4bac7504d1f804a097c36a867d0da61a1c3de880e94f7097c8ca92ec94470f04238808d25ae1b54048825f034a040c8ac806501921cb43978731107e210441787170df61d1c3b1892f1446293e74492250281288e36a809104be0694088810322b201941048019007e399c72a8265064a451a497c6d50122097c0d281111e3a398c8ea8ef4885f1b54048825f034a009c8ac867d0da61a1c32c80e70bb603a421787bd8b4639442cf442fa5ae009433e8687101e13dc0c58f431e1a3a847cb826509c60c94527418b88e21ef2015c323004a3b0c95683c108e204340128eb501e23ac4132818b0daa1b4c12f85a309a6019420a87af107e00aa0c5c0251d6209940c582d31d660824238808d056e03c40d080650daa1b4c40780c914961cb439885db107e20bc32787810f8e1d8c32d82eb05de091c1378383091a10ac660418b878200940d086d50da6196432a85fb031610ac53d4323821a009412f80650daa036406f80e508ce1204079880f064645640d280330206044414387ed085e3cfc7c48e9d1ce60234064872d0e6220fc41787170e8e475409f91ed1e1110be08680e501b21b5412f8323034a00cc06f842f124f17bc12c47eda56e347c78e474981e60194731803f00ed10be07280d90daa097c0868323034a00cc1438111020645640128481101e03cc233806525ae36c404580c90e5a20fc38b842f1e863c348ea8e76885f0f04233810d25ae0094240880f01e6019407280d90daa097c19181a500660a1c8ac8103022236c404580c90e6220bc3d986890cfa0d3c34384f722ea06846c98db90fda10542ed92b504e211341788a2304de46540fb91891c990c8e0128481101e03cc23380e500ca1b4c75a8ec31d923b0415b808d0f7a0f0406485db0e5a1cc4328883f105e196c3e387b3092210542d384e31d8e3a040b48eb8821b00940d0825f00ca1b54217810d1d76495c7bc8091034a466401a832301160afc3098f71088e119c23e80f31eee07243e84323821a24841638f22821b10bc12f86d70daa0434191926f059221146e680950886111c97c90ee86470434012825f0daa0c8c3a48095088e3b0401a81a48e930c8c2178a53021a00940d0825f0b3a21141638f95124e45647948e8b038e179636a809104be06940819159004a0684032808d08ea184c77a8e8b064a04fc3a4881b0e6603240758579a32a38c2193c025101e1b54048825f034a040c8ac80651e623e946d9808b25521d2440d87330bca0322191c42f14a60434012825f00ca1b5436985790b46134c49780950886111c2248037006a0eec1e391511d7a3b2c7589211008611e420e87af0f621edc41f88410fde1e9c37d876707c20f7c9308025034216dc03291b11d6608248ec923b0032098c193832309364832497c10d0daa1b4c12f85790b46134c2cf842f14a619f4343892f22b2394628784f2925f3b6c01280651d963ac47618dcd0bc60f04936841d1d5e1edc10282630fde1d9c12445798cfa10bc34285f314a60434012825f00ca1b54369880f0af202542238035077645447658ec9242211e436f8417125e1ecc4178731256138a636a809104be06940819159004a203c7558d2f1e320c9491585e581d62cf22bcc42f1db600944078a53021a068412f80650daa1a2433e80f31c5202448ac81a5108a0d3c08182c70f36179404580c90e6220bc3d987470af236cc27191b49c5303cc76d80251d963ac476185e30f79211636a88449b9b009494e4d23811648aa3cdc67d0d0a17cc79788c50f35043623380df01b210bc012825f00ca1b54079810d1a46203c6e6926f243e16748ac81a50066040c7938e9d011603245f98731064246726e6c025021a348c407842f14a63732691c0e501b200940d0916f08fa249c6914dcd81e6119c07280d904be019436a859d22b206940198103050e3c9c7848e9d01160c948d44db588ce00940d080651b62022c0648731105e1d1c6d986131e1a0e347504db380ca3aac1c68f189b63119c07280d900ca282477a8e8b011a0c9406491c7246516760128ec0821b039406f80d9085e00940d0825f0daa16748ac81a50066)) (q (ReplayFast.packedGroup 6 0xae1b1802b08210576012815f1be9043679886850cfa3c9c2f988c51315031606282bd05763c02062ce391e4503062948f6480f30b34941402b802608240cb8f0d0a523c52012c02b22f201e401282f1005501e6015802504be49bc03c8443232a460c06083a310a21c02060c0250056110c447825f00f2024416a807122ea1b4c1d283a903e6039c240833f021a3a3c0e48f4a80f300ac012825f0da60b541d4833f24de04348de83231b990096015825f0daa030404a802522b2069401a844701ca4862012c0c1012a01e408680bd018600ac012825f0daa1b4c7588eb5018a3acc16883a507520a1c1d58321006e057422340c580f2009475a8eb104ca0304760810d018a02f4061802b00ca06840b892110e0e47620d0c10d017a030c015825f0da60b6423f83a5075219541d583210cb60cd2060c02b04be1b540608091034a00cc8e286d50182024412f81a5003e00cc03c802b004a06841c68327232a460c1d182370e01093640d873e818301e408680bd018600ac012825f00ca1b4c7588eb504ca0304049870f05a20a1c14483a50752080c38640c184ca0094761810d017a030c015825f0da6373475982d9074a0ea41d58321066a030432d87670ca21fbc2ed87b725de3b02086c02b021a03cc126844305e30284447424d821a025412f86d5049a069401a844701ca0bc2126c10d00f200ac01280650d0a19f47588ec11d6a099415a824d02e217cc23c85e3185e21f491e410d81e600ac086825f0da60b541d2926f0712473c01580251d660acc8a643898056043412f86d305aa0e9403880650daa0e240489175034a040c0f980e708ce15e4064808b011a28222bcc02b04be1b4c16a83a906420194398882f0e8e04fc015825f0da60b541d48333004a4952221d17900550e26015810d04be1b4c16a83a90666009475c410d80561a2433e810d0712456453d8b05252e0ec41a5438981e200ac012914c821b00ac08682b10712456490c43898056097c36982b1074a009475882b518ba3ad2086c389005604342378170821b04341c6c02b22b20b6490c4389821a00ac17882d10712022c0468f28871300940d080790056043417882d105b20c9c0b8806501921cb441f8717125e184c9798f0c85e3456490c802a821b01e40128eb51d863ac42348265004a3b0c046802b04be019436980c9247a1cc46e68eb3105e0b643b19213075101e6015802504be1a2433e86d305960e941d483b124a60d2a015c02504be019436a810d00563aec79c92570122069453d8033006a01e47b88447088a0394233847f08fa11244908287193e3de47bb808b039217940644079804a00ac92b8ebb0daa024412f81a50206009c019810d14f6068404680791e0249bc79187ed0c263de416b82f1032a07247bb832389024ab20cac065032a0322178c4711edd06560328731105e1d1c8f6813e80f30234012802b1d761b54048825f034a04447379175034e043453d91991e72475438c88410e4a465471d844d013900ae086802504be019436a86d30056025403c926f0fda02840ca80bd018a203c23e85a3241e110c68f84d3077611248ac8eb51d823b2c20a859d0f5d065636a8095004a097c032867d0da61a1c1788f951e7e3b0479380f122b206940458035088e1114233847d089203243318f9109ee1cb432e81950dbe20fc6d387c70ac6123a178c6d5012a097c032867d0d0e0e241919175034a29ec01a8111088e1114233847d089213dc178838d0bca032404580870af11796396859d907e1f1c217c65d09190e360328f310e5239f2178c1a7004a06843698f4b1d1e0bc47338f1d1e9e1b7c38a803f011609bc9358b19015e38d2191c02504be019436a86d31d6a3a048d88ecb01e211e4064872d0e621cd441f882f0fde1f1c3d9881d0646483c1dd841509a6138c2d18ec88713009403291591d6a46c476580f108f2032439687310e6a20fc41787ef0e2e1f1c3d9881d0646483c1e391f48647009476584791d6a03c423e86631d92283c0ca40a188fe4ab203cc6d500560434012825f00ca1b4c05080bd018a203c23e85a3241e347c26983bb078e456475e8eb51d823ac402182651b1e01e2050c10d25ae00940508f3f1d823c240789159085d0286086802b25ae093436a809504be0c8c0d280350142111a191d2d7049a00940328ecb1d6a3ac4908847901e209947be8707001e0922126c02504be019423f92d9241e00d41e391511d7a3ad47608eb12362010c078826500f21c5c41f872d08d60322015c3231f1200ac1268323004a06849378f950c263c9a126c3230b3a456412681c71d390936086802b0646294c2ce8a7b22b209346c98f3e849b00ac529810d064616748ac86890cfa0d3c1c4846924820a2404686d50122097c0d2810322ea069c53d915900ca03243968731107e20bc39187170e8e36cc1c6824d143a026c716807505462c72126c08d00ca0324398882f0ec61cb441f87810e460a2401281a104ca0bac8ab8623256a292c126842b000e0814192809f1d0a0a8c710438d80ca3a3c1c68ef8871317947ca43238056043401281a1064649bc6e6915914f61c146e686d50122097c0d28111243e3b6c03283890e922be47944749a43e019404680c90e5a20fc38b802503421b54048825f034a04448ba81a70e924afc3098b3c8713) (q (ReplayFast.packedGroup 6 0x118422385788ae710ac574444780d2070c04484690ae638d407a80c90e6220bc2238e428ae711a41b180ef089a15cc574828f02be3a3a2bcc4810daa1b4c2d184d325ae070c0448f1d1c6203b4289c46901921cc4793882f088f0f04945438d80d24b5c0e18389071a0d8c104844308d203f40448f4b01ea032439788410ea21dd413a828923fa21b40d38e7b020e06421c6c4431e5d0e2636b82ab08c20e241b1838d1c9a110e294817708231a2433e8347077209c21c6c6d5089a2ba4649828f0a523d2a1c4c6d50d1219f43698e311e5e14a42268c931ac60e1c0bb8347186d043696b81c3011200946f98df51bf201a407a846906c60824064872f10821d443ba827505120a3c1458ddf1bde023c02c886d01f2378c0588107034e0642015c0250d1219f436986870056043475d8deb1d620e2476592c90ac21b7c0e78179069e3a0476384f1064a1364625438985ba308a12fc02501bd06863099292831f01a494a415d864a042416080690daa1b4c1b18209181e3074127856f02ba1d9a0b3c6d5182e303c2158c08821b022401580e323c2440476d810d1ee23c047bc8f6f24960f042f181cf1d2a04240b386131e462a049368edf008e006437d88410f62475c8e0416781c644043c2852903a63dda086c67d0056038c88086850be6038406a86890da604347868f9b242e073c1a78ea1064a305462b8c5b06c60e043128f29184e144c62c410d8056074c344867d02ce0d3c01580e322021a142f991e10112038406a86d70342043493688fd05060a1c23084110512080c0848443088e17942948701258e09c20b3c1cf005504360868f2e805700ac12f81671d963ac47618ebb11fa1b5c34486850cfa17cc76085e3031e0d3c740832508c215e20c7c25f004a063a12fc02b04da097c540926d1dbe011c780806902ce49147b8808914a6024c163828704063dbc1e083891d2a04240e080190df6210439780ef01910e26012815f1c01097e0e1808902ce00ac34486850cfa17cc12f834f071a3c347508f9b242e0c941c4438d8dae23f4230809324da0b1c1418289050e02240e1838d0cfa1a142f991e1040609b422185e50e021c160bb8efc8e031b5c23086d3064a388474e844d259e178c1c38d648bcb23f413686d30af21c042f28fa08af31b542bc8c4e8e031b4c2f18e430bcb113461d8633187d15e662b842b1871110e0448eab0ee64aec7ca810908850e3676d91e10719097e0b38edb23c200ac04982c705060a2447e926d02be0e320b3c02b01260b1c14388fd004a1b5c344867d0d0e11842bc848104be3b247608ebb1d8637ac7588e2502ce11341a78e8109ee0c942718c3484bf00ac2bc84810dae23f42308093058e0a1c13680250daa19f4343825f1c023dc45408f771ede059c22685291d2a13dc2718d608af3024c163828700521b4c772865484bf022412f802b01260b1c1418289050e23f493691e10ebe4b741c681670af23c347508f891c8e3e5c16083250212167627180ef245515e6343875f0cfa13dc344834f2202034c8f080890dae23f42308093058e0a1c101802900420a0c144926d04da1b542088109088e14a4041857902d6108419281bd1cbe3c147d081a908a227722bcc6d50da6314462284e309b2159c7c6851d1899111e7c88eef1c9a110e1e08047089a03bc04f80191c7e1c9a208c6d708c21b5436991631c4211346498d63070e30da1c6c025071a38320b3c03300521a2433e868702ca0d1c0b38154871b00946f98def1bbe0b04023844d01de0cd6900809e80571a1433e802b04be0cd40e18f711e023c8c7bc86130be63dbc3c285e3031a333212fc25f1d761d7c407425f8ebe4b320aec7ef0e96051a015c0250056037e70081771ea500ae33e815d0d0a17cc1c683350d1200ac1a7836301be3c347508f9b242e0c9460a40df871a057419a86890cfa00ac1a781a101be1b5433e86d30d0e1ef206fc36304be1b5420880df181d104633e86850be6104478c861318523bf41db8c7488230c9474e8eab0606299206fc0d301be1b5c60b842b1812118422e804f21e9097e0128df31bce468470c41a186c61a2433e834f0d0e13dc0d0852904be3e921c6c15d066a1a2433e802b069e3c8c77a8e8b064a1a1433e8f270be623141c4c35b18290576344867d00560d3c0ae8ebb1d663ac474083250cfa1a1c3af8ec109ee3b24271835918190576015815d059a1a2433e834f0daa1a1c880875f09ee042c1c48f711e023dbc7bb8e9509c614a46228f53152a09146c6864321e50e26343867d0ebe13dc1b181a122c60e247868f891f2e0c942718c0c834309c40fe81a087131a1c33e84f722c614a478a8f91064a303426e81791f39068636a8c0f23123c541928ea682171a2433e834f004a1b546f98de71c0215c4085415d8d1219f41a78f231e523bd474583251d161b5433e86870ebe3c9c27b8f2f09c614a4622402b82ba00ac19a815f03410cd694d874285e310a466a425f8c2646da0d0c0250d0a19f46f98e011c1a38641b186130be62994704402ba2020094015818f82be37aa015c481004a063c015815f1c2900ae0ae80c5236200ac42087b102be14a48f0848108ce009436b86d50da638047048363078233040d08cb502c616c20d0c567082900ae240815f0eea1d442948025005638020b3c16709d9) (ReplayFast.packedGroup 6 0x11d60128e04888f00946fc4411804a37d2191c0251be50c0e0128dee85e300946ef4271804a37aa12fc0251c0106960e18069064a499a0d0c1d30b4506262cf85a10952151a0c1ce590ea906063f7879c82eb45e401541678e861b54369816705e21b4c0c48a0d140e282a0b3cdb70e3618a46d740df8f3e1f0a060c83f0e9d00ae06f8f5d0056037c7a9402b8056456406f81cd03021a2433e834902ea030493786d501220694013803304ae0b5c19140c180560604344867d22b2037c1a4817501820ee40e691950dae060c23081a081bf0304015802502ee3834700808d039a45d40d781a7232a45640128df91bce48c46ef8de3056e019c0e3804501be026c39288410e5e1c0206fc02505120a3c9208df481830304164926f00e200ac8ac8091004a1b54344867d039a4654080825f22ea069442281af0066007c2338bf304b20d241db8301060e17bc14485e5193e38247068de71bbe378c035808d038e03bc022844d0669031601a840c818300ac04886d5039a0694019926100564564344867d069e009406280df0daa02440e681a5020645d40809195030205d48ac816703de060c13880c10dae11841818f291f363a84723808b038e04fc23780ef239909c636a8091034a040c013818102ea456436b82cd01ce11842338481101e06847948ea11c8e3e5c7c4808b0b3906860d082708307060c7494327804a37f20b3c3b702ee09c401286d71be638346f38325085611840b343239e42184c7b4430384e20c0c2158167064a3bd43098f18834310ac0b34183864a3bf20b3c167183d04363308304819308ac87240c180ce01a4744402b830600ac7a9810d0057104401586890cfa0324060817702be0d2419181a11ed10c8e16b80710d1219f41a485ef04b9030606480c10a2503262088363018200ac93780250daa37e419380c90646297463682e115da0aa4221c20f08510c8e01283230ae10326015842900420322193c0251bf2383470c8663064d032693780c901f2023c0128df900e21b5416b8429041e37bc154828b01622bb40f191070ae110a616b827980e2249a064c0251bf2383436b86d50556377c1478af515da11842b940c1805649bc344867d0852327c20880c902be05dc1a48f69018206860d08f5c818300ac9378429193e104406481771eba00ac038842924de327c20880c90d1219f42bc8279055a013c0af810102ee0d245f98203011e07bc0f380b321de112423380c084f3040416480710d1219f418283010e1a0edc010844717e503261b181c324de46c40128e0d1c321be44208e090e5e205c1e080c9004a03bc6ef8e190c2623cc23a8101059201c436b86750d0e110c18083070512196c13c86390ef6176c3f782590f82008401b84330892112c0598c871c0a06e4300841f099610322bcc1770af11c361db8101059201c4344867d02be0d242f2825c885310a401540c18cfa1a1c0bc84f302ee0af40e1802b24de46c436a86d303fa07bc2cc91fd051249943bd87ef0eae1f0406092af078210c2382c1cf01cd1b9e01b840c8af301c4344867d173a111e0af8348888700941db8dfc88530b2436985ef251d1046015802524de37d40bb8f20875b083c11e438982960482064cedb019201ac47786131f2900ae01581839d7200940bb8dea82bb024c873402b8056097a086c02502ee3802085c2d30cb102160368053010500ae0128579010a00ac33186890cfa060c086815d02160d1c1d6865d0da631dc69d83871855042e01292270112070c01592d7010a198c08684750216057420881770da60094344867d0cba05841a78de7064a30641c08c6082bb057479a41678da6059c1c08c3e821700ac0428183021a1a2433e810b07120d1c79081a186c606821c4c663071204360868f6883074b5c0e1808907560ee4086847503060574208c177012600946f980f500d2032432e8b1f0e5a0a2441f82850f02084491482ee83070ee4086866303060e260bb8327804a37d41b18613249d060e33186850cfa0c9c9388cd50be610a20aec02502ee37e2086c0250dcd042e96b86d3064e3be478e92711e9e23bc66c8c7507061be4420876124763cfa042c025021602142bc410b8056042c04982d305060a1c10882af01f2080c01492d70d1219f436980e3039e196432a834f0bb6043438281d3039e00946f985711c2a48a46f38069256a092408483250f310216015810b01260b4c141828704220abc07c802925ae070c044818301ce12048f08443010a05dc0608410810b0b4c049828704220a0c14480250da637cc2b880f5245202147a39154821b00a401080250bca37e2085c1c30d1219f4369810d01c2038c32c85db02163c3479481cf03a60d3c750815d1f2d042e369810d01c6038432a8659019e036c0e781d30712111c382810a888f033c06d80250e0a37d21c4c02b088e0e240854705809e17962fd8082821b009408685799c1a05dc7ae451382ee0ee2221c0251bf2110c7a544479e5e14a420880250f050e3639980c884eb05941a7410d80560434382802b021a4b5c0e180890daa1b4c034838d0902167c223851306c608242f282890af209d43bd87ef0e6a1c0623492228bcb03f40f891fc8af305dc79a451389021b5436985a309a64b5c0e180891e3a03d4289444789021b5436985a309a601a496b86d70556)))) (q (q (ReplayFast.packedGroup 6 0x269428d89a10d0244fc30289a3090e26ca6f1cd6302461acc3578b7716ce378c5b287f103fa2daa6f1cd630ce619f40fe8de30db5379e2438b629bc72dac2ac8b63090e2dcc3028b609ac736cc35a86b30d5e1a641b683691bc6379c09a898712ee25ac1c3831103fa25ec92388491ac615342ac897912e6127441685b512fa17fc24389829ac719cc6b14de79bc60da41b681230d6a1acc3578de7130e25dc4b58975070e1f4c0fe897a9bcf07bc6f1c36906da0d9c09186b50d661abc5a2896f171e2dfc1c3813516fa1f4c6efc1f117051fc627d85670fe1374e2da85ca9b9b125427d84bc9b731d243fb47d3892a1f4a6dac5b5241936ce3588db51b6536de27d8567248e16a43ae884e9b6b0da41b68367170e07bc4bf47d389f6491c25e87d3109536ce3588db196de0ddc1b789af03de31ca6d7c5530991369e25485429b2704440ce4d8f8c4a1b8a6b1c67d0db5358625184c89a5f17243ba8810881f1b5436d4405880a008c2074d1f8d0a1b6a643c05b08ae0f1c2034c5d8aca16a262cc54d0946132a62bd2510ff2172433584ba98a3125492884ba98971a5436d4c3b829e1b0427b4c398d820d2261bc3f7185f12842664c2b8942132a614c3fd0bb1308e360814f0691186e312861a8a5f15942974c1f85a20e9260ec8330d91302609c84ce97e717042df8038973b140425d83d308c92d06046808b0c352a7e17a8a9e83eb192407341e583ea079407348ed826a132a45bc8b706d223b259ec2fb0cc50a061088280963f02340458b18963b20d44084b198b6e18721b2c311070e0d92582c4970a612be6168924295d3023c9704a95803e08da540c54f0a8d09ee13d85e894f7016c059439186c60e42532c7b915660f1c87f4a5380ba08f2527ca530382293a529ca53201607248224a53838e070c0e5900c949f07140e1902e949b48543d84a4b882e288e6a88074943b1a5411e4a0f81da113c024809e941b010c20b8a099aa201da503c04f016527762c584a90a81262e0ea8117033924be35c86ee81ff03fc493c05521ed24862eb8409081a107c2a684ca922f03bc0248451013d23f60ce9173023e1502477c0530846020a462c71700e921f6020807490db11b423590ca90a31b742d148478ab2211634b86da8e53098c39448438ab61b6a420c5830b6120fe2aa845c834b0c940d2916d048d20de32386ec903b0b2c080881c905f125c295482b840a4b0c884824690530dd4094481f82c2403a40ec3b50601206e03781db01cd205e35c85830de1205601e845100ee204e934809c901f0ec41cf410d859a0432382c06f0e09203615f91f090130d8c0e181908ffb077c3fe48078a12128489f4803877a10521a1c343067a1a423fec2d9220d1fee228809c842b085411e47f5828245b41274703a21e1c0a3f9c76722ba1c5c9428075001210523f7c6930db5051e27181468fd312e409547d58faa0e7a126c24d0e051f7e37583a08fbb00a411b47db8dd60e923eac2d90dd91f361de84168f871ae437647c187560e7a3dec09b069a1c9a1e5c3cb07921a423ddc1c50ecd1ece0dd86da8f5f0e7c1d082d90f5b1ae42c186ec869b486c03a4345868a1a0c1a64779a3c6105a1c5c77925460e2a0cac07103291ea623d92aa8f4b02248be4335810e0cd23d1c06914951c1e03587068f3f022c932479d81e6122a3cdc2dd25c91e66046928c8f0b01ac91d4783810e49aa0c2c46b03091e0604393008eff1b54885407580ca01d203dc06500f501de032807680fb019403e419181120642123c069048d027e043809e84ef022c13b41938112064a0cbc089032d10660358418882f01ac20b409b810e026a219c08d086510560358414883b01ac20e441b80d6106a125c0690495093e034824e849301a4124414780ce051a0a0c0670281050e0338142828b019c0a2413f80ce04fa218c08d08610276043809c8ef720dc4034775906e1fea3b9c8430efd1bfe41786fe8ee320bc3ed473d905e1cf23b3c83f1d311bde41f86f68ecb20fc40a4763907e1eea3b0c7a50f451d7e3d287708ebb1fd43f9475b8fea1fa23acc7f50fa91d5e41488128eab20a4404475190521ff2338c8470ce10836423820c8e9f211c4064749908e200a3a3c79f103d1d0e3cf87de8e7f1e7c3e647358f3e1eb2399c7ef10391cc63f7875c8e5f206c3ee46fb90821bea396c8410f511c26420875a8ce320ac338420d8eb2083200cc70900311c0e38180188dff1bfc00c46fb8df6006237bc6f700311ca60348f108e4b042403391968e3701c45f947158126447213fc09304fd10fe04a843e8173023c05c40b5811e02d212bc07104ad110604a8440888b0254222425b80e2096a12cc07104b10976038825c850f024c143428181260a02141c09305050a1604982848deb1b4c37a46f38da61bca377c6d30ddd1bb636986ec8de31b4c37844cb8d2e132a2a1c6d50a85151636a85448a8f1b542a345418daa15020aac06f02a902ce04780b28163023c05840b7811e02da2ecc6950bb1134634b84d0899b1a5c26644c98d2e1322267c697099d020e03680828da31a4c368419f8122067a0cec0910339068e04881a28a931b542a4470d884e05d2380c09324c11be62358b408ceb070c40745e580a643e22cec0251c3115e60128e148ae700947084571804a3832289c0251c11) (q (ReplayFast.packedGroup 6 0xc7a498c5b70b9124b60a786c1123924ae35d83950de1247625484f6923307446f946578aca195c33586670c2e45a437041718da605c416c86508caf159432b88c691af1b0427648d58c4a234e2db8d2f0c2d231e2b2852a917316dc3fb874f0c2d226e31185b90c2d225605782aa91130fa41fd8038818b007c06240b980b602e243fc87f1136222243fc87f118e222243fc88910fe0da445c487f91120c44442887f1d561a4c0178e73011e00b404986ab048a225446982ad0636180c2e986910926242c31185b904f522561228e95110a21fc44a88d3910a3a8406c80d70ca63a54444887f1d5600bc12b835f01aa024c35986af07521b3446b88d311aa188c83648d7a026421c84190850c46137448c48d581220e1c1b1907d123a401c26e903c912b3a8436885210c1521fe06b802f04ae22244428ea11d2a036404a808f0126194c15582ad05ba088c44a88d510fe24ac498824511a341ac83d86132101225606b802f04ae225449688d7110224cc12286232101225646886c710721dbc1b488951172434443a4e8f8eea209244dc36910e9222644d837703de2192442c8851d1e2222442c36b11093aee2aa8e809d731d6425d4eb58856435274ec55d08c13a6628884f09cef152c73b4e959d2a3a7474c888586d22212757c08f003a024c017823d05593aae750836911753a9e047809305553a86047809305f60aaa74ece9511123a660478093076e0aaa74ac36b1d1d3a4e04780910ab604d40de4e8f86ea226a745c6a10d8d3a2635e84f29857154c2838c2a9d0b0e1c86e48d18d421a744684e81812a023c2304e7d845239ee2db85ca9cef0254048857f0a8939ce06b80d5012a1b4c1d4802a9cdf0254048854d0946151a731c01d005e08da49aca1d0559234e46983871269241e00e802f0479217e254858d0a9120f6389883c86bf0d7c731836d06d2217a480c5650a59233601e807724d21e021afce63005a03540aa816302c239bc1af80d501ae07bc1cf48c786d222521afc1ef1ce644bc049809103e2231c846835f207d231e466850112020df446348cd920e0df44664e7381260244820908f06c642aa737c02d01aa058c0aa8e6303de0584733890986ce2422731ce6310ca07bc46ec8dd06de226a733c6b30da1398e1bb889a9cbf0b3c10b82589cb3458409f4e558592390a728c05b0169087e10e821f0d21393604582b324b1390e10782589c7f16b42d04e3b80d2081437b4e398bc6106a71ac1091ac538b604684730ecd08be1318205045d38a60eb819c9c4b1a8c3714e21820238660e880e69c2b0404708c1d301cd1cee39d88309c1b16dc8724e09a1c61b1a702c44d08963f6258ecb1d0c31282632f8711107119a65048414865f11ac511841a86530ca4334832e9c03113404e4dfd8a5210c23bec7470ef937e616583008fd3012c3f44df58c2618ea6f9c09305a2039a31bc4b90c6e01da6f7c10502123f2a6f5c2cb073d18de31b812a9bbf1a2436d4db78b5606ec1004db18df61c626b1c067247d1d4e0e081910ea6050263ac0610bae08f24a9c0610071213e35f86908cab034c06886eb0ca91fc61598207051609da3e7c1d5022e05523adc1d705a20e7a32bc75b109e1f9c3ab86250c2e1994370451b81f602d2272c51b06da0da4272865703fa1ac60f7897a8caf0da41b683671bbe25ba272c6af0d6a139428d836706da0da432b86b30d6219cc33e86810f9e2dfc4b78b45070e491c42492510f2a1fc436d4821890e2dea3f8c55b0aba15445be8b7b0fe22e023e7c36b06d20db43e781ef129d1f3e1aa836706da0da432b81ef12fe25dc4b58567070e491c426884f0e221d743e783b903ce07e46db85a9075225d427c82d1099a132c4b885591bd51f3e16e82fb18ea260a32bcb8f03de261a28dc6af0f9e20841bb86570a3607bc4db48218d5e1f3c0fe8b770a362daa3e9c2cb0751195e3e7837703de07f44d5451b8f9e1f4c1bb83750a3607bc4a9451b8fa60ddc3e783550d6236c435a86b30d5e07bc4d385670cae0ee41bd8db70a35195e4c482fb05e626cc49d825d0c52091483f90810902195a3e9c7cf06aa1ac42728db10d6a1acc35786990d022d9c2b381ef12da0de455b8def07720bec6b18b73104218a43e94def92da0de455b856706f6491c426884f0e221d746b181e703f216a46db83a909f22d941688b61099a44fc6f5c2ab07f202ca6b1c2dd05f62dcc63ac6290cbd1f3e35a86b30d5e19cc33e8deb0f9e0dcc1b7896d16ce2d0c1c18c7516d6491c42492510f2a1b6c2ad855d0aa22d945b187f116d131d63e7836f06e607c44b647cf8d5e37ac5af8c750f9e31ba63ac377133e1acc63586b11b621a64339867d0ace31d4370884924a21e546b186da9b67121c6334c758c6631d26b1c55b0aba15446348c6718da1fc624a84fb0976112c86a47cf8f9e2d7a3e9cd770dc11f3e1bb81f1133d17762ab86da89cb1abc6b187f11bd6048c35a86b30ce619f42728b6716862d7c1c1837312da04d436d8b650aae1f4c5b544e58d5e358c3f88deb1b66048c35a86b30d3219cc33e837706de267c6038c6b026a0c2c63486db092a15442ab8c6d18de158c6e684fb0f9e35dc3eb86710dc217742724deb98f60dbc5bb4de396ee0dd457d47f183de358c09186b30d5e378c1bb89a7136e07f44d587f10a37) (ReplayFast.packedGroup 6 0x38407191eea45b0d9c5b45229892e02bc8ff522786ce2daa912c36716dd488e5b5922186ce2e0a90fc36f06d231ba90cc36f18f5485e1b48c7898f70da463d521386de48461b48c6c99830da4660520d96d20d9c5c04cbb86d232ea905c30b063d481e1f98aaca40b12ac01c5201829e42aa8ffc501173a1b2a8fec6a707061b8a8fdc1e101cd2e762ae883324a22e728fcc36d12f13d0e2dc869d1e8547d63ac87fea3e711fc16991ef850e00dc55951ed92fe0dcc5c35175a2ea212a8f2c4ad0071478e0a784f4822f045c0cf51dd8cde12f28edc37706de272a8ecc98506e62e328ebc8330d8d475630d869b21e5464641986ca939b27348c851d38d4618a437051d186ee28128e7c5b721cd47366e9865f238f09842f44d8380fe018a6becd7d1b052e261b98b80938f271c5c44d7d8c5235f24e6c37706de27326dfc6250c6636fa6bfc6250c6635fa8e2c6250c662fd269fc4ff1a7d470e2568690a383315c41951bf86ee270a8dec0f525c546ee2b28f52a373008c11e51b788fe198a8dac6b70c1100a601480dd050d46ae8d591b186d20dbc63451ab96ca468e1b38b7ca3430d9c5bb519d8c46360239dc73b0d9146662b385a896e326c45b8519781ba00e28cac3f30bb1464e4c18373171546464c38373171d4636200917d846a17628bac835228938963148e24a2df0734073516b880211928b4c37706de270286ad0d51021458e1638306a23b267c88e516186da25ba8abcb8506e625f24ded15706ee0dbc4de515792ea0dcc5be4b8993020dcc5c4514d96e60db44c1514b8d5e1bc28a4c1110275352e28084fb1a95331e0e682009987330c3198cc6a28f451c4d5c37706d226aa8a3cb6b06da25ea4d2d13f06d20ddc4d2513f92ea0db45b2513997ea18cc60149b186ee26c24cfc36f06ee0da44cf49c786de0ddc4e3513796da0db44be511da1fe403a88dc50109f62f3a87fc37306ce25b2843c3571ebd42162808ba096e32dc41b68980a01f25bc1b68b5e9f772de41b38b609f4b25c41b68b609deb03cc77a492180c224827b4c6a31ed110f6079843c865f03cc1974391857a0e420d2c2c10349062e079818a9f0f040484244e98d3e13a27b5c0471ed53dde0348f768caf189432b4529838a14a26f9c6971be508be020822e9c7311e471c47fb81de1fea6dbc1d31b6d38861658e209c7f074c71f475382121d4a40ac0ef10291e7e15e879e8f3718843cd479988e21e623c2c2bf0f091e0e01e8782843308648434ecb80c2403a761c4691f753b060ec8fa49d6707647c34aad8aba3cb23c0c1db15591dfe0758780804b00943bf4eb1811202347618ec101163acc9378eb125b23b2c342867d21fd445636a81a3006a45cc0718ab303ae00aa29ec1d90a793e762f68f9c9da7013c769510b8b721872883c5e30e0d440624082d301cd43fe2f185f3116d43e625190f7826a133a87ac36f06d2236a879c81121e320d436350eb841e095a873c22b0b9543563ba85caa1a3142426450cb872a3b92855c51109e9423e1148dd2a11b0b2412e46698066007c11e46318c62000c0088668a10f0cc412d5085876e0802841c20f04b541b60788706a0ab1a3c1a54a4b877a1062383ca4b0e0d3b6e1048edaa08b1ae4254858d09d940fe2c68da6a07b017409d44e989fa1254274502f8aa6132a809c6a90d3e1a946ea47bd807a1ef2503ce8f0cbd14f608f853c81ef03dc503500f853e175c806c2110475364e0ec8d92a01703bc2378334a00f171401c4f898d363e227ddc3bf089610c238ac2170e291ef607587bc9f4b11f429f859e9f433e847d2894f045625827d2c227045225f27d0c937128e08b449c465183b60e9a327c64f01ca19427cec67f0cee1a14345821b1f370b2412c4f9780b602c27cad1e708293d0e7a186c69df3178c77c4f918cf219cc27b4f8d8d2a15548894f89a26e1b823d1c2050f453e1e29f819e9f0708dc2ec48798eda4a44726487386421d6a42ac87910aa049c4394f7d8392138c0a0401b803600a450e8ee28fbb006c3ee4f778116082437d4f758d820d3a7b8c68b099d3dbe35e84f69ed70a5c04f470b90721b2a247c70b091d3da631485e69ecb1a7c3644f5d8ae61b6a7acc2bb240d20ae131882a9ea71cec8a247a384c21e8a7a7c0dd019a0c1a7a5d2d508211c3638685709e8f1b147a1c67110611e3e3da91e7221e47c400681408edf1e3c3b7826a9e7f1a2c33f84f29e73184430785bd0bb13cd616092e69e6300f48d34f2f8d361b82796c0af08c93ca61e084309c6b070471a4f278dca1b2a792c54d0db5292e00b800714953c8e224840c9e4316d42e44a4d949a027278ac30b1e2928361de8a0c9e3b09841318fba9e334b041754f158b6a374c355886e9e231cb41ef4f0d8c0608f2784c29f060123a62a886da916323a41b488b091b30da446c4f0584ca098c82a443d8e3a1ed421e47a3856a1e8a383c70704913c061028ef985860922063c417018e092277ac48b069b0d343e547bf8f561efa556c2d515593bce22b8eef878e10fa772c6bb0ddd14f629e914e8a5314a40cb4edf879e1a4276dc2bb049d3b5e0da8d9293bb153c21c89dc9da703dc0414ecf86de2dca764c50d0b613b1e23f83cf08813af63ab87e69d5701c412c802f01cd3a563208e738d6e1bb26f9c4a11a5f1b04348466d8cda))) (q (ReplayFast.packedGroup 6 0x36429a8c19b0a8d305e60b82a91da61a5438687b2982b3054662c3671915307e8a28f891ea620ec1c0875d0b52330a60bc2a100b602bc60f8662982b45147a9883107020e0c6bb8c1725623052661ccc31989335e66b863319a14cde13382611f61307e60f86610551307e34a82d302160a1c071847f006e307c0158843080d303e36084ad06321a42371c6e3181e1b82098c55b21ae00e409884caa6574cac1b3836f145d4cae9958a309ab706f40f0914e9a8b356c9a88d44a27b4d4c1b78d4098232fa45ee8565266d303e8fe8381182215946074ca38d8244f25e1cbc31945301666e836918094d661c08b6aa6af053c1a247bd9f821ef47f853558d1e0d1a61dcc3b0a454d4e6768ce10a02339a9a8c5011aad3ee68378f051f714b6e96d8ce68c6301ac3185217a42e0dbc1b38b74a42f485c5c6534f815e3a729a6c3830702306a5e1c3691785486690c8ba298f731ec5c7534b8226045434853498ab64d1e0bd84caa68b074c2d051fb83da47ea9a1c16f03794d062ae8462a67f15442a0533d97322ffc5cf533b82020c1a99cc6db03760aaa99bcba322ea2e8299ac11909e5370655182451b814cce03780db074a0d12998c4b10a854cbe5c0856f16fd368634e8da0a65b2dcc1b38b8a94d30da4534532b86d22952994c245168545d68ba8f2ea64f0b1c1825105a20a299421b842ca64709b49915325852e1ef2991c4270c394c862db8616a63f11fc4eb43a785960e9a98ec6a11c1128263128a0922653a562c18e94a4f7156c2654d6989fe35a2803c2c5020e49ea2e1c6bd0d22170c803531b86ea287a6cdc4fd1b35285e1b78375142d0a5631282948e771a6c39d470b8e16172a98cc69f0d423112385c7510e150a5614a88230ff2459c73d829185224c523bac775262921e61598878a55f03d432e82b922a94aa635092aea1c71b148718e7a9b8f07cc0734a0785ca281c73d49d7812a275a6dfcdbf2552371a98bc49f062a20b2961cb2d06ea2fc294ed29d06ea4b0a94ed29d15a1435627d9240852b16dc32f828d052a435498a52db8aca4b6a98ac5b70c3147de31991f6a62716e43558623262309142f4530f87e24b7297cc59509e943ce23f8edf15653af675e861695fb43cc57e8b78a1e70dbc97c483587b2290c8fa85ce8fcf1a74879889a8fcb1f943f388350eae1b1c3328618a61b12042cd530b8d6e1bba984c4ab24714c1e3148d42a60b12ac1e8530388fa1ee2980c4ab0d214bfe31292d6a5fb109c1e9845ca5f70d743d852f986e22aea6b2c6231ac933ae2438ceaa5ef016c0de52ab8c4a47f2954c6231b85450e34d914325bd1dde23e8440862705ac212424d8d422d52094c3150626093409446ff840e1bfc3bb876ca2d70d446114f75829e3dd2842c49721bd35560108037080d213e34a85bd109d240624b8900963b2c743634d4ba5564aa2353c6a70dc502ae2ae80ab22d5350e17192d69a832e648428b9291ff11f42d048a591fe229269fcd411a9634fc6a14d419a82355427e8d4891ff0dbc47f52f58d361a8434e8c5a97ff121c5c84bd997fe15945ec52f389fe2e52976c6a10d3e2d325e8d2ed17be158c5e852ed8ace15945e252eb9752158c5d352e994620dc450852e78902440a972c02101694b861e38440a5bf189479746578856195a96ec55b026a146426852db8ace342a878d0f110494b662b78f2ea5af28248a252d58ace13fc7c452d38ade1b82565c3c70889260609a84d092c7258c565898096370dd458d4b2586ea2c92923c383248d4b46116822b143d4aa69548b8ca59f1afc2e28690a59708b41158a289b3315bc2b28d98a593156c87b52c58d161a0496252c78ab202ac1ff846495fb0dd457e52c584a617ca961c22914914afe87186c4a57b089c55052bb8a32132a95cc7b9088a11fc59e8f82a56f08b454652b58b6e0324538526787a6382670489309d733ae43ff495592aa499a93ec22d0456285a933d26724f925561b7837712a925861bb8960a277157489d496386ea0ddc4b152b384ae17ca955c36f255525761ba895ca56318cc35186e0a55f0c2c7a352ad87b2315a955c375160d4aa61b88acea54f2e041b88ac296134a9c1b7837516114a9e5688371171d34ae1b78d2aa54b0dbc68c52a38aaa16c2546c22715194a8655f837912e94a761158a2aa5370de44b5529986f225f294bc74910614a562da869d21c94a4e18586ab0ce14a3e2808be2a51b14044ea528ba1de198a944c36f12f94a0e602863317ed4a0635e84eca36746cc568527f8d5e1bb24aac37512a949f64a7837112dd49de34e86c6a4e318843314edf879a3b7a6cac4fd0a0236527c1c03700463e0a935c5b90c66185a933c37324cd49a61ba895a92c30dd44b04acb86f22b2a933c37915713e0e1e783c71f0549962ec92618c02101a92bc059016549561b7897aa4a70ddc5c1524f829e13da925c36f138949264b9837316f549161a883b893cf0ddc4f35243845624f2920c3d9223148fe27e89eea47b48f41bb836910c548f642e836d113148de0679236a477055c27a52398da61ae434851db8d7a17ca7d2cfa523b30ddc93b5125a3b64762298d1250a6148de0cf80d31f7700d45594c09a46e3eea408c55907fe30223bac8110eea24c291bc36f24670da4632523186d231da917c033006a0a1c0728ab2a3df) (q (ReplayFast.packedGroup 6 0x470e2ad8135257546a6188832aa32f140492d51358952163427b50f1a1e2197a71dcfb10bc63efa462c0411c762312628d315044609b4154484b98a220ca424c5b51092212c42687f90ef61c448e64f719ee2176287fc6290d3a226c2dc861925ae11cc2f4820901ea21e287cc5c70c1110f6235843c90db158443650c5815e4d02817c6d31895404e1b790fe9ed703b47b54db781f236da7f8c551218935862a68d608f530b143d44fef80ce46a23c7c0670f1d3fb625c83e28ef3178c3bc8ef89f83010c03b4e35811238d27dec2f905e6039a7aec7f90b9d3d4e35b864d0ddd36b602f84069b3307fc6624d918a2a40ba0fac64703e9335e1668e14998b0e641cb80e698f7053c288817e98f30abc15682f3050d318e047809508c5307e0a884f2982b410c8e14c1181ae465a452c68d0cfe0d220c7c1df074902d605a818f0ab63fbc0f788a5226a02d460a92050466063c74982350ab6304260ad135031e02d42ad83ef0d2a175c15786db01fe1b54222870c831f17d40c74be5839a453a371cd991b2236b20c7c18f03de3312200cc631a79063e05a818f0aba119489a80b5031e175c2ae8695055e481417e8401010642a401986db0daa0c9c0b68d5a831f07c405a9135031e3d4c37182330d2a148c69f8be5055617947ae4be5a4da31e2371d135016a063c7a9823318f21a542f2935b0db643e4193847d17c9063e89a8289016a069c2ab818f0dc6148c69f8ff1182a08cc63c85e50f063f0260acc1f24091b8e0c781ef0aae154489a80b5202608cc63d923318f2179472a85d70dc6328c36093570d1e335c92746e383de02d40d383a10dc6188460a85610dbe3ef47f65013a26a02d47a9d0a918ff17047a94c1f85120ab41578e5f0f7b03fc7e090610f7a098c83e418f98f644d405a901303de155c9198c1f0a4634fc902823318f20bd414f8e55031d31e663c82aa983f07bc2ab923306ae307c63f8d40983f053c2ab8c1f0ac205ec27a5205855a0abc2ec82f50b820a1a8d0c6c126010e260968388a02744d405a9013006e175c854418f8aae15442cc81a7036607840b0836706de0e940c78bd116d5404e89a80b5080e008411a90a89b43404c6d050b19772290c5e950a9855a0abc17a828698ff0da463f505383de302264cc367156d0e8e22383a305e12ece5d9836919313fbe1fe84649fdb42a485786df21613ef67f788151f79321604a8c849fd73fac8458fed052641627f5d05305160a5c7f550539fce0a3c8294ced888e00ac6768302a2e30da4635513583de2bf287cc6950db61b5490787b907da1192862c19b266134be2548d2e831306242a250979f061102823c0e5208d235e61d88d6a11303848b8504781a60c021d1c70f07460a3c20847fb80921fea0c7d0c5206a4224823818f212d075e0eb914e952b00cc54a4c85878e00e263fcc850a0231fa87bc4450b7e0f1c2ec4aef86ea2bba814c36b22693d4e010803724c93d2e5ee8369197d365e08281409a970bec157486d88e621b268fc2d1050d33b63878f4a991b184c13b40b583de02d263dcc8d06d22e8a120c03700661b548a7824101c62c26907802a881f0f3421f40dd80de076c08d920502a902d620781350d2a0374207855b016a133c34385dc81bb103c05a80dd121d260663d836f2341243e2ad86951a3e176206ec40f0ab602d40478059130208cc67680dd036a133c25390d701b6453a06ec0b5081e2604676823300b2023c48783a11612156c09a817b099e037486b4b098ab6132445290d6921f49d402c912f0ab6023c584890f1823435c87b4b098ab604d426790d700e230424c0c1b1016a103c67685f5205244bc6a58b0906f63d4c4c084f91b2e4b6a814c059046e33b41079275161244bc608c1a70b3226040bd81632052304496d49818ab62602676c55b21f133166628ceca6b33f0484d826520f94d361a38169069d4cfe0a78ca318724a0e16a825891ff23fc2a34d979b2e2ce46a5527985b219621c8c107101249e41c852278daa312a90cc69511d133762718e3498c733741be8c62a27b03ec60b4d9786ce0dc49ae4cd783be167c07283a4991710ec22e46e38d3645146cb86e298f30a1c169866297b315445ec48e98daa23a25ecc4b103362f643bb854697b3154499f85430882066c886440f83e244f434a85f50376103c5ec41998332150a608c36f17a2489a5fec5e314192f6690c923318222f6466b836925062ff25ecc36f183e31e45ec85650c662f5a608cc11269a4d62608cc1106d2322a919d23316f14d6686e836f26b14d3686e8f8906de0e042b28b68816b17d405a4fb98d7e410c3484c2da69a30b27d4c03f00ed3c167dc8fa91e0a412299bcb7d06d231a2728cbb906d2327260bd0ad0cc502d67698c1700b6394407d80b508ae1c34999c55d1895470e36091c29ca3305c34a9337190e0f1c22b8e5101a6483c4215043862e410a06ec07101ba4cca99bd3370cc54d76579863315e92bbe1b48aeea66f305c34a805b215a02d42ae935d01ca038c1d29336a6bb016c85680b50aba196416c933780561b6a856c0d101a61962848c4a9267d3ee699b8fb8982f175c60b5043863200e2814d09120fe40a4821818f2159330e16b8258982f02bc34a8c17190e0f1c2ad840f088931e61b38cc2985b31e41c38c2ca6b71c3436d4d918ace) (ReplayFast.packedGroup 6 0x50e34a8669003e00cc17e82f50286020c33085fb084603fc12c817702be3672322c6930d2e19149e184fb09fe2f029e1c6450d264f9c9e146458d2a1a4c32293c309fa36f41158aa28c8b1a54349869709f613fc3224d9d8ce619e427986951db23d547b38f5f1d223d5c77d83bd09ba178c3bc8bcb045636720a1c2fb003e4fa40a58de5006a00cc34a86730cf61a5c17a8143081617ec20f8e0704b2383c1a584dd02da045c6f0414385f60bf417a82891c064fa40a580330ce619ec3308e1708de050c2fd825906964fae0bd842482874fa40a58de50642040c34a86930c1a176c70383bd082e1ec43da9215221e245c39281431efa37746f484dd1c2606c466385ad1c1d4fa634983571bf54f9e27e8be8a7cb493424653e39cbe39541564935806e008c49a53e181e64e247e08ee09beb0afc6fa53df9ac61e3c9eec015082929d6518927d14e94f6e02a8082a7b3115429a938491470d9c1b488a2a7af035c065808f01260c1c15553d5892a13f425e53d38ab20ff463153d187ee43429e7c08f01260ab29e5c56112553af62158ebd0a55062636a80d901aa02540488188a78f0af47f749099d4e08da47cc90911f14f062a58546a77b12a42a4476f8ede0c7a6a1c6251a854db601b8035063500a615682af00522492540c035095e2a049b68540a76f25bc873893ca57f4afc49848d588ca11841e9842711a945f6201917ca7630ab407d80b2a75f17041198c288f8716343e152d18d2a4f1a945c3d912613b2634a86930c2135ee049808f055622126b3ce9b1d2e22b60798a0c90d30ee493c86628c6300bc049801d011e24d44424117822e1a4c34b88690c624b445da486990d213e4339867909e6045c6bd8ec903de22b42808d669d9335ec34993cf022e14049d84d7b8d2e4f2a502c53f220518c64348630929b04140a1424b840a098c125486982c2057c6fd803f01e601dc390873f0e2e45fc4348f570cb64edc2359205092212347ad85a708921ddc7b148698d2a1a4c30485db1eae11ac20d46459af608ac5484117822e07c40fe899e86bf2814115894c822f045c1af86318ce613e433c84f286bf07c40fe835e822f07c40fe8117029e0d7a08bc1f103fa045c1afcb7f06e625da08bc15f02c207f46fd84f903e221a40fd81e906be4ef43228ec927823d5c158857b08d6045c07986311d6e070c1d08f508c8b1a5433b86730d26183430893af01ce191494585f2a5a3446c5e352bd947a2f841148ac496474b4495e8b22a79f0dbc68a53c7854a08e295bd2b70d2a1a5c9e38a18a56f1a5434b92b6a79b1a543498608a7970da464d53c99da6179415553c784562c3a9e2c229157d4f0e34a86971ae62a2c1158bb8a7831b642d853bf9aa248129dec6d9108121be43785c89d931b6476480e6a7770814124c2b504911e9e8bf87a6a773115c2064a4d81de48142268a4ca76f0eec9dac46b08294ece0e38d96a7632f1c1b78d0c9adb03cc7e04d678d2635b2434cd6710d127be01889eea75f1b642c085b09adb2f3c34986971ada049c4f851cd8b2a20da764c5811d91359e339867900de13ca4f7c6d90d2a1a5c00e809508c21032489c04b239922b634b89ef178e049c6b348698d2e244c434812711594c463559310963b16e43118b1ca75b112c44d53ab81460aba9d4c2dd0ea1210e34b884298af315c60e53a78ab20ff42644c15982a00e266bc48119ad4e9635c85970de120f61c386a1235220f48a253a38a9e15028d4c24523511ece34a87b2a6ff11ac23790a4a6f74dec133937ea743079c1ca8ee503f207d29cfc4a1273b1b040a784f29e4b1a5c36a8f249e5f159479747bf877e10cc3df83e0a7372bc455b822b14294e660a7817ea6ab156c26750d189424342699c68126a9309e6998c73070e309a883c479220d4e5e0758074a72b193c32984810de14e4e1698286a7233314378538f8ab213429c6caa5148e08b4514538b844e08a45f74ad9a7162d4c1138ad8a71708ac1148ab49217184c485537b80824dea9c4c04100ed026e01e809aa70f04240a048458aa621129c2c47d1ddd4e0e10b8278a70314940cf537fa5820ba29bec5ed0d214dee133807484e34454138537989ba140a9bbc3c108e2105a9bac03d00ed4dce08d8154a6e3109c2a0536f86d22bda9b6c1d903391cd639a872aa6d7085c1678256904f18a471282e5104d4da67ce8e550bb14d9e1e387768e070cb49ae80670e0518be2a5857f0a8515ae317856b0dc14d9616b825c8afb15f42d84f1981e23c6403a53638ac616a211fc0610dce08fa9b0c46909194d7e34e86330dc14d76195832d038e05029adc47d087d43fe3148e8498a3382422593208eaf1d544264619895a13ca1c5c6250d3616e48a290dd22ea350c41988390396459c3aa86190bce01ac1ac90fe84170d84105838b0ed91d462db87510eae31442e553418b1a4242836c2b520d94cc63fc92510b9e0c7425f5301839a067296dc0f5085d45de0e8917680334a1400c52bb836a067a932c065234d496e10d825a90e3024c04782a710e11e2607a82eb091a1cfc3c4524f88ee200a919c46b09ba200a902c4710782105231bc03f0c6d051e0e48146a39b0ef425c83de91b303c403a48c584c6231244fd1cd11b2227a8e6c36f06ce225a3bcc479040a1de2476c55b11d921861b4837710c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140458341998aa2066224ec49d1d7920261b7837506d22b92394c55d08b91bee228844b1fb915f62be904f056e41422bec2b3057a415a1a6c0f3069a290200dc01b0afa1bec0b6817b02c237847078de5022e137470346fb803637ec2bec177034b06940bc8f5e834b05ac734811702be3a4426e8f568307380c5318e0a81871a541d6401b85f61a4c0c183570afa0a84047801b018619cc33d82fd05ea0a2432d816d02c206942d281e903e21bec394834f21de119c9f6479f81164f1a394c5a50ce61a5c19991770e522154710873b8b0e20da394c0410cb6098c3308f1708de4f9a37dce611ca61bec9808e568df7081c19087250e8a1d2c90482730f3e1ca20d2c1830d260bec0b0817b02da0d5c190857d0542006c17e8289034a39e47308e530c8a081c37d81a70362395c39287530e960d8c13987299cda0ccc3948e5c8df73e1c66381bf03a2395c0a28e6d0e8a48243cf41a583061a4c17d816102f60d5c190857d0542006c020806505fa0a246ce8f2b1d46022c10381051e1e04fc3a292090df606947c38cc703a23b143cf8f72834b0eec34a8697015202bc2068f81077a3e2a0c1c697018615f43e882a1011e006c17e82f505f60a2478f82071cd206940d381b103e2078475b8d9d020e3d7c0b1873b1ea21e7c0c188088e773a4475b8f1f0ce619ec32d839f074a0c841a586dd0e4a01c4877874b03ea119c41b87331ece11f46fa8f5a834b15f4047801b00820bf417a82fb0cb61cec38281cf08ce069239dc697018615f43e882a11e3e006c17e82fb1cd23a44039817f040e022c032828901e61cec1008cc7037e074c0e88eb71ec63d4423682bd22f61e7a39dc5ad0e763d8c082919b1efa3d5a3e8c1b917f915f600d80410446030c17e82fb055a03cc03b871723361f4471b817b02da386c72481170c8a07c43498357064205842be8e1f0e4a388a3e8c0f30036010403b8719242a030c14488cd0f06245c224844d0fa20bec17e82890f06006c11182ad018621ec0b682890f06069c07988cd089a112400d804100ee1c6490a891701861b6433c8e711cea0f1c754487b834e06a40bd81610afa3b1473f811709ba3afa2bec0931c520734663857d033d1f460d386950d2e3d547ad83c7081a017c73481a926023ada2bec6d90ce619ec349835702f605841a7857d21dd006e07987d11ace0a7c49a8695120e0bd432d8d5910f6393c71e8fc10e421cfc246846708da11ac725801b1c29393e3e88d67053e24d46ac887b01e61a5432d8061047a083c71586611c9e11bc2468e410f96178c8f3921b14d729ac0c2487b8d2a1a5c224887b1df30184206487b889203cc032865b1c7a3f0438b87210e7e19848bf8e2f0116393c43d846f057e392c72084910ece0ef42b484149ab31f446b3829f126a030c36c8679051235642328ead089a11447bf8783034e3aa26acc0f30d2a1a5c0308d589d5b03ac4664ea988821ddc22280e3033a150a6b3c7d11c4e00f407582fb00ee1c8439f82890f06069c46684490d2a1a5c17e865b089a11447738ee1078e1034771805f08d6396c24881a90b4a331c75647d18cc21f425fec05702751f461528ee308d603cc1508ed105fa0bd432d8ef10fa2298c773861307822ff42248d6709192ff634a8697080a050c53d85fb036206e412c8ead1cb63b3401f810700ee3ddc38c4a6380b61a5434b8a628fa30a941508ed11de20afc771846b01e6022c04782f50cb63b8402183bd1d523b9c3e8807117fa3b323e8c7d108fa3852754c44b1482184c6b3c7c91dd210ca3e8c6730dda3bb43e891771db91f4603281cb0fa1356679188cc9743017c09d4a63878e4ee2520c44b26c121ee727846f0eee12342258e448dcf1c6490a8916829329041b48a6282871a5434b80210dcd030e061816d0186050c17d82fd0d2a19a476c80410292009c0168a9f08ce196c09681a5840216949f3414981c6030c08781111d6e1a543348ed90286009c016803305ea388474886730cf60d247a882571df6098c10281a48187030c33d86790292073409040c3a10e058c08186950cd2050c013802d153e03cc2338035003e1a5c32d80c31cb63a0c01f80771dc61c5c390919b0e7e3df42468eed089211f42068ee708963b82061c1030d2a050c17a8027005a2a7c07993c3006a007c019869710f6102c23386950d2619843068d6701861cee38b938881871a4c34a860d08ce466c3b28ea90bb619dc339865b25660c8409f80c30392071c31e873b0d2a1a4c6ac8a7d04562e82754c5db1f0a28347c94d678bb6359a43dc1430082119c0818035003e00cc34a869705ea0a2432d80770e2e1c64390919b23161cfc2468449081a19842fd825910f63aa474d8e870bc6359a43dc87b1e0e3c0c7be844b1e2611f4785487b8e120104032869704c608141188ef91ef60f641ea887b0df53be67be8ef91f0a3e8c225847d1f31421e9e1814300e61a54334810305f63bac02090870642052c0bf8ea31e1e04fc887871d27df03cc03b4f0f8642030c05e81c710563dcc1998f0ea10f1a4c84353c382860bf417a82fb0cb613e434a8669004e00b436c8289278616942d88e1508ce4fb472d804127cd4fb601f93e781e612448d68076a7871a54334867b0cf24f0c09081611db2367473453c3998e069c0d887831c36389c6cec645022d) (ReplayFast.packedGroup 6 0x18fc407cb011fa518fe1468fc9032e3f3c2948fd5064a3f5c31f80d5101d14a62948fda8c7f3f6c23c828d1f92070404480db02060c843928fee832f00cc0cb863f02123e6c7e9463f832e359c0198a6b0839065e019819705aa2c1c12b41978e4a176c7eb85ef032e3f6c7f1852988f210761468fc90112070408180db1fdd065e7ed8fe308f20a347e481c10112019c06d8103006a00cc06a8321191a3f4c084825726d649cc92c915d01ca3f448c28733250a0d8c0cb852515663f741e086130a52107431f8fe109a62142003c075000e091a6f7d16d1db5323616480331cc12bfe9158a6b8642096a52acae5220e3e9a13cc47d1fb9036e52a82b10066095c52a82791fc60b1406d427994aa0ac4019827894ab3f3c15d8fd1056200cc14347a98c263f423b2c317258a4b3a229c1c700ce1c943b2878f0e2e486c8bf919b027e00547ed846b030a31542ed84528f1f1c9403b4765838e00240028041027e3f343a68e55250a176c0c28fda8e8f11bc16291f089073f5c0e381611f910e3613288d8867f11e41c681cb03923f5c7e482cb0eca0cfc2ed8482867f0b2c23c833f09070404392830702c6196c7ef84d70b4e43b420d433f8bc63f3c19f908c871b1c9423c806b057e022c1c6876722ba443c38b92850f1e120c2f18fcf1caa42347e68321008201d43a38fc909c64f740a3448381160afc23c806b0e4a120a3c7c06b0e4a457494287670e2e176c535474b857e323223dc78f0829035606a846d1d7906fe39f848a81ab1c9406a8fcf037e073c0e681d108f63f22392c0f315fd17e603b8009082d11ee7eb8fcb1bde0b041928e748303087c143410981e22bfa06ac1cf15ca035206dcb071fad03567e48fa703a23f5c0e98fe1039a3f2c07080d504b2095c75485db06423f8c392847b058a1d2c08481810e6603c43d440d583a23f5c0e68fcb0bf2038c07080db01aa085c7e8836323f6079c49d837314a917e657285f8985b444491945f9837e03847d385f91c86397c12e8fcd1cf23f441908c2d1fc6022c15f8fc91ace03cc0e68def1fdd17e62fc81cf1f9117e62f78fe31fb611e42fc8e7f1d7b074c7f045f99f4e033c0708257041e3f341338fd31faa3af418385f906ad3af67d38fd504ce0edc7e94e7f9fb6138c2ed81bf064205143a692851cfd3aa607082789cf33f341338e791fa51ea63d48fd29cff138c20d4e79819e17bc0868e5f055939d60448fee9cdb00447e8841d0bb6397a0cad36b01163f42084c109011206fc07081949cc30c8412b4e5781e64992727c1011fa5393626e817b1fbd1d1e1648e5504ba30b47e643bf88d20efc219424f8bb60b3c7e8808b05923f4c16b8fe300ce0ac407280e101ea11bc32e915d24e61d1c8c286390c7a184c36e86df1fba3f842d185250a7e3f2c6f78363032d004e0e38067064a1fd48f8922b246a004c12747f5801a003c3fa4e4b85aa39265808fce9c5b03d471a4e238cba46f26fac33f1fad367688480749acf11ac7ed4d5987621f7a3e0c2b305161f049bd4d3389a6138c1e64d0783923f240af8aab95563e9a663c80f1fa9316e7ea919f1f992e3626b8b8c98ab022c15e91f0985b098c7ea83371f9d254e1e58952984f071c7ea83371f911f1615882b3056a0ae47e88fcf27063f8a0bec2b501ea120423f8fe11fba0234235806b02fa479c8f881c90f892aae0358fd301ea099c02080750e2e45fc8c58aab1f9e0ad41028921048e3f8c190848108fe3f847ee8e2d240a07240e284d31f921f3c7e54aab9fa603d4133804100ea1c8439f871f0f0e1c5c8bf8aab0bb62c9c7f1848108fe3f847ee920509c6135c7e48b8d82c63f7a593cfd304ce03d415c865d1cbe0bac1458fd09557119c07a92ef1fba11fc7f1865d002f005c248481981fa3e9c133877d808201ea3b2c3b11fa90f360aa8fc8874b0edc7ea417da40a1f1426e817c86fb2c047e7820f01ea1d943e3881923ce1ccc23c806b0922005c2ed8e5f1c863f4416a8e4d1fae071c7e4825b066e3f5200bc479030a4bbc20d80171fba15a431d8fe084ef0afc13b877d0c710c06163830706021a3c14f926f1f9e3f343458681079a038c23f847d1fc63f6c2f98fe1106e178c1d28fd70dbe0df45558d33069e098c0b28fa6879b0f3470e8e1b088244ac5594b0786663f52580c92115ff3e9c572c1771fa905f67ef817d1fa9248607a82c304ca441a3e2c15f1f91194670e8e1b0db518ee235865110321d948f387c7082e4b6c1de84490c763f62328c47d012a01c40df82b90cba03d4235863d0dba1f1420b91e70f9612442d28ec11f96070c0e08fd71f920b5419f80e703f219423e2ce1d1c360eec3bb912b085918ee9c2853f1f96070430ecfc9051b05847ea401787823f741de8fd9001200441dd82b90cba03d4235806b22ba4964971873f0e8e4a4422480170c7218ec2ed85e31f9e0a347f093850a7624847e687f108a7397c7e8428d81ea197424882b90b4e1b7c7ef8fd702f20b547d38e4324ca099c7e6401787820ef41e28017002203d4235806b08a61f143a7861d051a2c9c1b38878939707d433149359a4a1404680490790120dac1b88b5e86fb309c669837d18b5233662a8d2d06fa332a1c0c381184a0e1c638438187060e046094401985a10022f5c5b50bd521ee68389cb024e2e3242acaff1602)) (q (ReplayFast.packedGroup 6 0x19402082670516081c03a87170e3e48743c387f10eda0474174837f0c4e1d9a139cae51f4e099c7e6820f18e9093e61392648497009c5728fa701aa387470d8fdb08d6092c2ed85ef0be217b47f182b90cba005c00482671f9a3f541be919f21d60cdc31e8fd706623f2436f8691038e3f840c58fdd08fa14ec4eb400982122b947d3807b007600240218041030a3f647e687b70bae083c3c3823b05120baa00bc65d08d62b947d381090e2e1c848bf873f002d092e7ed802705ba2b947d380d51c863f34020826700f61c7c3c38b2704b209ec755411d85660472013c0271fa5036e021834c804f009c7ed824b15ca3e9c06a872508d609cc7ee92ef23ce1f2c06d8fd1012624948778fcf049e0a7c32d8661091a3f8c70282c306c23b2c1318fcc849f01bc7e48ae51f4e09dc0c582c1049d09de0e3824e81b73f6c12582c701b63f3c13b861c81b73f6c1258ae51f4e09cc7ee92ef0f623ba401380d501b643bc7f18091057e184c3cc8fcb0316063447942c784e63f747ed802701aa0b1c7e782c91d56036c87783070bf6242c7f142c784962b947d392ef0f62482410482bb031601e47ea8fe309061d2c165929e84e73f6c2358ae51f4e1c94013824b00ca004c06a809521de3f3c13983a5053e3f4418380791faa0b2c7f18fd7090631548f3923508361e142698321064a0f3214fc0d51e9e249213bc46b15ca3e9c39280651faa0ec47eb8483064a315491a8eda84e7009c06a809521de3f3c7ed8ae51f4e19847f182c306c2098c7e6827305f61f7489042738cc23f8c70e8e1b0db62b947d382c306c2098c7e682731fa20cfc7f0846b0e4a092c9ec8a0d1fb109ce1638f08804f3f6c1258ae51f4e387470d80e508ce194413b83a500f20c1c7f1865b04e63f3c7ce93e304f217c42fd85f5053e3f7423e8fe1067e3f4418080270d210a7e5728fa70e4a035497791e70f961244520848d0b4a3f6422484050ab60802139c28908ce2b947d382c306c2098c7e6829f1fa20cfc104827286c32b947d38725220d09e69b58d37055909de1d2904684e709dc7f0861304f1093e1da8fd684970e9403c8fe304963f3c2f18fda8463098c102804100f608c4398871e8497176c572824f1f4d086e12580411b3905f610d8258823b0a2c17540bb88d61f32003cfdb1f9e001c7e6817d0239001e15a806b0e4a119c069801301aa2c047f1847f09023f747f0808d078202ec92c876723e209cc38b91e7082a34cc26b83211fbe001c4778fa6817707247e48ae5171a3e9c05d920482fb0b740be8aaa84f70b747f1847f1fba12047f083c1011a080c035872508ce004c06a8243041e085c7e68fd105660a2c683925923e221e494891e70fe2105420b86151a66138426f84e304f63f241b08df4887f1c9416a82cf05ae3f5c7e88fe3038e022c3a3424fa11a065e7ea8321066e0ccc7e484531fad047e1338e4e81bf3f7c8cf90831fae0cdc7e484dd038e4f7a06dc2d70bde3aaa013c3311fa9004e7ed846b004e1c945728fa7002602ee942872100f9004e7ed80131fc602ec7f0811f0902065c7e58035240a10547ee83bd0a7e10fc7ec84550ca1009e0098fe301be3f3c05d8fe1004e00b45728cd71f4e09947e940138c7e093c05d8fe1004e14a47e9811f051a3f2406f8fcf0e4a036c7ed85e300263f5c0168ae51c2a0ed40808fa708fa411c1838e3904c63f7432d87b71f9a1ccc14f87a90c7118fe7ed80df1f9e1c9406d8a548a533f6c06f8e48849f047c06f8fcf1fb60a347e480db0e4a093c7f185e300263f5c1658e4b1fa5093e08f80df1f9e0a347e480db02060b641698fd71fa2071c1928d22823f3f6c1468fc91c9a3f5208ecb011fc5037e06f828d1f9214a416a8fd7038e065c7e5811f023a387470d824f0d7a4df206fc529059e3f4404580db05923f4c084828d1f92019c16a8fd7038e457406f82d71fc6039405d8fe1032e3f2c7ed863f09a613747ef85ad028e440c7ee85250f3118fe29482c91fa604241468fc905aa3f5c0e382cf1fa2022c06d810300662bfa294c1971f96047c01a801f004e00b40198e1d1c36095c12c85ed1f71051e23e8a04817700cc05d8fcf028e0b5473080bb1f9e0a347e481c91fb6138c06d81030e4a48ac045926f1fa110762ed8258828f3f5c7ed8103051a3f2420e81470e9a4a148e580bb1f9e0724271806701b61c949158c551cd9107605d8fcf06420a347e481c90ac2065c7e5811f0066096c12b8f6f049d02ee2948fd31fb618fc7f185e3101e0a347e481c909c6036c06a841d01761fd4009832110a1203e7ed828d1f92040c16382cb1fa23f5c1928def028d1076392841c8c7f14a47e9828d1f9207247ed84e301b6040c16687251ac600cc04582871fa114a61468fc903923f6c27180db0206042431f8fe31ac600cc294463f96023f6a294c08b27263f4220ec28d1f92036c0e48fdb09c6040c6b14197883a14a47f181971f9e0a347e481c101123f6c06d81030e4a11ac7ea8cdd1fde3f8419083251ab23f5a20ecfd3051a3f240cb8fcf083a3f541928fd7064218fc06a83b3073d10767e981091ace107231fc1090a523f8c0cb8fcf051a3f247ed82d91fae0c94235841c8a53065c7e78fdb101e18fc0cb8fcf051a3f241658fd7064a1c94294463f8e4a18fa428ccc71fad18fe7ed81971f9e) (q (ReplayFast.packedGroup 6 0x2fb208cc119063513be30080b489c3156426444df894630ac283857b02ae13ba241c6291c4a1d5c2f4417d86920d2c16a817c88e716d4127434d869a1bc2233c311105911561b48aea88a711ac246443f80920f7c39a809c883b13fc7b2440584724a1c11e43cd86d2299a1d8c36914c10e96601836919b50dfe6448369173d0df635b858706c3192c376434d8772335c37741a3833a068c0ec854086832e441ec8b92867f11942a78ab308bd0cc63129314864b1adc37843018faa1bc2175c4731bf90ba65119204859f04440d142c781f2015e02b80b285831444279429f8dc63722146c3cf088909fe3fc878d0cda172a13dc6c717f609aa127c3d90b91079612781e50d3e1a8434c87ad0dde31141ca8ca506ce342a12bc05d00a605fa0f2c1e5049f1a6c5ef869b1981079612781e504ae1a846268cb5072a0d9c68c4257849e19340f2864b17a64a9434f8d8b274a247c4588dc713e60ddc5e941e58c96193435081e511964c646188583102e143427a81fb10350796326864b03ca095c2c1827b06ce320a13dc50d23c5095e326864b03ca1a7c1b38ca483cb095c35081e484e709cc6364277872a205a0f2c81703ca232c4648d99184107962c1892b120a240c63681e504e70db44df42578d3e32941b48bc4849f1a7c34e86a1189e36ac6c68583125634741b38cb88497025423e8e10848f07648a742178d021a3c1a441f385f60ee20cfc73b03f6039a038c071033d065625093a6823f0fc49c7411d8e7a04aa084c4f911d9037e27e924081ab3824066c3d3155901be56b837516a1005e1b58b6a802700e486b83eb26a9003e346867f068d003616c8e18800f115c565400582224aea001c003000e04043e28fd28007359c001800d1f9e0014583800715ca3e9c585811f1f99001600281090e3e1e1c38b917f051a3f240e48fe1000600347e780171fa6003c19d83411fb6004c7e6806f1fa2085c157827e80df001c074811d0cb6197432a8fe28027001c06880cd0196004c70e8e1b041e067c7ec841d0175003e0038005051a3f240e08fcb000600347e780171fa603a40688ae51f4e004c06a800f1fa21f0462d400f9c5207cc3ad4005801a3f3c037828d1f92001c0748ae51f4e01948d3800500823fbc7e68321001d01be00980d51c3a386c04680891fba3f2c8a785390db50036001800d07663f52006c0171fa60034001828d1f92001c0688ae51f4e035403780df03923f847ed89210fb63f8a084c00701d22b9403e8fa681bf003400380e915ca037c7d340bf8e2e01f2037c28d1f92001c0748ae51f4e022c04480bf1fa23f2c4399164801b001c5728fa704ca393a001c28d1f92001c0748ae51f4e01947eb81c700063f4c0068fcf064a20ac0378fcc801b000c7e9800d1fae2b947d38d371f9a0104003828d1f92071c074806526d63f4462a921b0f1d000e0068ae51f4e000c133826504963f341078fce8007001c0748ae51f4e0a347e48fd7038e000c79a8fce800700345728fa7000601047e6800f841e001c068825680070a347e48fd7038e2b947d38065000e03a48d3800d1fae0a347e4800701a2022c001800f1fa204247e682110496065438b918b048e43ac7e74247864a091a125c00701a22b947d3826504ae3f3a0cac00701d22b9403a8fa6821300341468fc91fae2b947d3826702123f3c192887682130654006cfd7021200347e741978b5a051a006c197001a000c190828d1f92071c00380e915ca3e9c72c8076832f0a347e481c7000e03a40688ae51f4e01943b391f10e2e479c0cb824b1fa63f6400482671f9a390c7ed85db0175092e1468fc9038e2b947d38065000e03a43b38717019a032c0098e1d1c36065c7e98fd506620ce40cf88191f99067e1078952832f2b940cb8fa682130c841468fc91fae071c00380e915ca3e9c0328f35105609947e68fd300df01bc3b38fef0e2e001403b406f800e0a347e480e915ca3e9c045800d1fa204fc765910f1fb21c747e0402789fe140467d40178202001e0038fda8013010c03d4007804e00247e782b515ca3e9c132810901aa2484003846b1fc6005c7e8809305a6039c0378fc9033e214c06f401780123f3c5728fa7004e099415a846b02121c1c2ed89211fc6001c00b8fd705b2092c0cf8fc9103602447e581c51fc206ce3759278833f004c06a8e1d1c3607040e48fcb1fc21b6c0d98537033d092e0048fcf011611ac5728fa7004e0ad4132810901bf01948d2401780123f3c045846b15ca3e9c01382b504ca042403291a5038e1872004c02702122b947d3806504960ac416b82cf05aa3f8c7e88fd7011611bc32e8fdb04ee3f34107837d0012176c31e86390dbe184c7f08fdd18ea18ec8f58fd880132b947d380270212092c15882d71fc60b3c7e882d51fae3f6c13b8fcd05ba0024237808b1faa037c36786630c1d002612582d71fc6009c1678fd101160b547eb82b101ae04245728fa704ee3f341398fdb08de04245728fa70012176c841824f041e01c45728fa7002600ec02180391fb20fa411e40098cba005c0044273804e3f6c1398fd915ca3e9c0138fd50212092c15882d71fc60b3c7e882d51fae09dc7e6846f01ca01941de842504f6420c19b83391f9210fc8f3841509a6138c7f086ef1c7d09ee5728fa700ca176c0c2816923ce10fc7e442778116) (ReplayFast.packedGroup 6 0x3ed2244c05f25ed11ee4b09299158d103e4b2837715990f96168818087c731f42438c888723156c268426b8c462a02121c39d27490806226877e80a30144041414996464af20a2c09122dd01b6036808480234f7c008847a827f14ec23e840e80db05ac036407388f2106a036c20f184e096406888ef184e420c1078cc325063b9409f806d184e014c107823d00e6180c30082230486052209fc26b041e309c6618e5f2106014c12c823d0b8e0ac4072832125063e6c1008421028a429480190c3212a432407a81050972012c0e3879f027e2f4c3a2872d07c60f941dd84490881051626e8145185a43048509093038e03d4045846b27bd05164a68145038e3ffa036c20f184e420c029825901ae080409e80c300da09ea135c20f184e096406b9083040204f402980c300da09ac13dc6c109e63cfc343868f04f509ae1078c272106014c11e85c706423e6c10084210446090c03986030c0212242a28391058e09ac5fd86c48913330c9418e5f214e431c8029099219e11ac07a81c7020a022c3a64391a5060e4432b81c708f2397c32e908b1ffa427c045810500960ef43a6813f09121d1439683e08caf197484e43918cba428a135c26b1551027e234844d0916493404f4339a1ae133a10cc3bd043109ee8d08c1482931514163814904f60e9431987a084f709ec31486231561052613d8148843301ac23c91e8840308043008b1c8403083c613825901ca31342d280e12106080435d86c10b421ad419c867f0d02057c15880d719864a0c72f8f9b010223bc21083911ac208621c8c6090b4a168437a803507a2453c3dc8a4f08924e9c61b83910cae022c2d3903717be40ca37ac5a500da08dc10ccc3704320e462d3901e846f04dc26642198b4a30c2100c15f189a16941078c2704b2039407080d719864a0c72f90831f360204477842100a6030c0368f0d046e08f42e9860104020e4410c8c4517b2167c279930923c90e462d280e501c2035c190806d120e242c1a4859b0b42410c6b087c10dba0f440a382ab01ee069c1c84657a0322e3480b4391985630c480a9009072205ac7fa4201841e014c61390832506057c11e8601046e3c3462685a504b2038472f8f9b010223bc21080c32156195c1d5817704020d2434493388caf083c66192830dea096406b90831f36014c0369245189e182432b85451a2a34f42b390388caf009c27f8d6121ae4e9c68b8d131a16344432b8cee989f40dc8169035203e197436f8d3a989b057c6138053041e05ac11e8cc30b8e3e6c04088ef084205dc80d80f5189a1eac3e58b27205531368129023204e31347fb43e38972012c1f14c4d80960ef47f64c2780a6309a622c6d50d2212be25884ae986f40d48108b8d207130c68158b8d204d30ae80e902d171a40c2257c4af0071309e107918e981713d4254859e97bf01ac5054bd98dde168a54bc4fd0a022a5a5e9c46b08de11a48664bcf808a06a47004b8d8cba2b92593c46f0cba12423cfc1c70f3d2c7602983ac960f40f45d085d89603116c53d4aff8d3a2c72575c059047923b6924836f11d926161b6836913092b966b58dc51b4a13ec6c34ad7812644023ddc0890f7517362da822b0b992aae2b285631a992a06225861694d70ddc1ba915e94c301542064a55895213c2511c57f1ce5282e2378e22940b1bbc66b86f093e744443ab45cb81160acc8f845458b9615124f7c1d908fa454401a920e93af11847cb845c937711fc77749b38d7615fc37849a7a74e1a2c614411f8a32047a4a9c1d922e52496280912c810b03f404249219dca330c7ba491f8b724c4248ec2230bb1242e36084f3120f085c16a873292072d0c4c48127181523f688b8ba091e712846d742a7860e0a9a476c377137523362bd92a2919712a42c6903f0d72262c27848c98d0613ca458c377141513ae48e84eb1316369a1c0c38111990606341867b0d121a3c0c04877a29a0da41bb89b28347068c2a3487397920da4654485190a2214e5b3836d12ed21461bb8369134d21266588369179d1af63718dba826f04bc09b80388a6f1a8c29b42c18d7a0b0221dc43b15011f3601987cc905711c479443bf88960efa1fcc51907f1200e235880283cb16940f2481b8512241a1d1d183074520660759374902f0bec154480f807a4e5a3fac50b273d1fc626b924e8f33142461b42c78d861e620dcc1b9058d0b3e0d782ce8fbb1ae48e647db811e27ba0eac1d522b51f5623792ae8f9b007c5ec439183860e423e2c13526911f062a78c8a8f531b5469747998d3636823c7c317259d1e166a38d530ace353a3adc0f914f51d5e0e093868e9b096c12c832105623fba04dc28f01351d1e29f842c8e6b0b4c14047338d024152394c3d90a02315a295c52b084e1ca2398d1c10d951b3e367925e8e4b1aac8d447078c82432a372c6e51ec91b3e0f78b708cdb08449c946558da6210a328c55b21a119361ca83b88c97069c5b8463f8d3e465a31ec4a323850fe609b83f9099918ee12982208c731a8c314884923a5189e2da93108c3b07a40fd81f50dda1bcc33186bb1bd5185628784f48be30f6492091f50b9117b605391048b97172c6e886331bad172e31286291b9d15166ea8ddb0c463762231c54f08760fb42314539810e01940758f308a6f16e431985e88a5323f42a241998b1e0662286c2270452)))) (q (q (ReplayFast.packedGroup 6 0x1ca45be4a6f94e22d845374a6d8b6e29b40648b78957349f453a822915712dfe5bf8b7b01be2df260acc4723fa300a5efcd95170d2bfe1888b5e8b2f165c6584a01a37e2e1231ad0e30b6e4afc11183d31bd5104e2dc86350826179a483caff182a241a325c64b14012f3e2808bde8bdb15fc2f64b2781de2f3a505c0f5164d026e075809a8877153c21d47cd806a1f32380c2af0e020ab23f9c06b0fe50af615c8a0a8437098c10d420b857a082a6f5cbd3264643126f1c1cd15d1353e66389cc93c7383436747379a9e140427f89e283231cdc0c843cb8796017c2064ddba28a331c41c4abf977e0da46504a17942e4ba222ac455157e0dac5b2445586ea11526eccbc906de343a6ebcdd724622e2a6ebc3671d9d3756692836f17c1373e6a38c7106d22e12623d1390d9d146e152851a956f00d4220494f956e373c4a74c43947a140451b4c419882311c6214c418a0213fc6204dd1977a13f45e54dcf86d625b26e4c3771281371e1bb926895930de45644dab8a0213f45e3495186ee36ac4a84dc58a224a024cbc377132d370e5f38501177d341e8f683772495270e6839289138530be2848c2e9b770ad478c4d9ba44a2e1a6cac36906de31ca623c4fd188d354e6a985011b3534be6ca8d2e98931a746244db19b0214046e14c99a51e2ef249bcc99126e0dd449c4c9986ee0de45084af1a052378a0a6c14d0581076e0ef81db09e92b1e5788b6d06d62b1a404c8091036326455c4ab786f20db455b4daf8a32358267cc3d919f136ae1ba929a98931a7c3508c489a9b35341544da7a05e02d26c6cd8d1b21369607c82aa9b17362c6d0cacd06d62dca479c58511e5366656f836b1831260e5218bda881f103c6cc837913052bc61b4837515e130b61dc81e718592a5e72f8a96997332e42c385b092431a342e089208c2b053c30a4d9d873619247724d8787de361a6ccc375081d3646564836b16dd36361ba836915e5362e1ba936e9ac749ac2b09370863f1b2441992510f1a477418f40719eea303c03843cd879a291254bcd6304b12a2e54b8a8a9b0f16f42018c84826f30ac09b8d9087470e8c0154d7983be167a6b9c3f725b935be1b4897e9ad32dfc6b3c36716cd358e16482a89937326c27f8c9c9ab345c45bf4d539af213fc6b74027804e343427e8cfe9a9f48fc4f24c1f8d82307a6a6d25705553526042817e832b142c0ca45898d760e742c44d4786ce0dbc5b64cd38a961b6a59acb3506d6334a69ec4a109ed06662548198942b34f41b483751429262e848898b277934f6517836b142134ee34b86910dae132a251c6970daa128c34843a38e1a0e8a642c6971856321213ac275068d34ce0bd8163069534be6b48d7295172a2427f8a8a89a3497436743ff8ab21294615813707fe1342691c2a915d60aaa68bc01b2111004e09a80129a2b0dac6674d13925612048654d118ace18fa685c1fb001909ee0a8827a997307a465c4ccb97e20da4665434d872a0d32683c37306ee2e1267dcc450d21170e25585c299bb048c9aa4cd787b23822479c55319ad141e28388f299af141c2d84ca98f0a15942b78d48881310240578ca8998f18945c646e589fe1b922f6c5870bd933168298fa4869b1aec1a8834c99834e54377474f8fee1d3c98a4cb983f6039a137c26f163113ae2c684ea996316540734ca98ab6316426584a71ab5315e4428c568b13162437843618d7216541b044098ab6316426584d1094e12945f2840889131bc497386ee8813122420440139022004a5ecd2f31731295e5ec8a56994b0aa415680fb81f60c1a646c3771319322e1bb89d493a327441bb8b9299130ddc4e7495792ae0ddc1bc8aba92af25c41ba895690b703ec05b433990b60ce256bc85b15ad051642d814484f7216c13d44af90b612ba11bc85b046d281642d8a04826f216c09b434d90b60d3230ec85b0c39092e42d824a8b87216c2e1419f90b6067a006c85b0019004e42d80129397216c4e54c8590b63ee25f9c85b17e531f642d93a098eb216c9c84c5b90b63ef262bc85b198907d642d81f498ab216c66b4c4f90b647ea626c85b190904c642d8130988b216c821488990b6222248cc85b123130de42d8e149863216c7104a9f90b62a7a574c85b15d11ff642d87fc985b216c89040e790b6039a01cc85b007130ae42d90d68dcb158c37249b9984e26e41bb8b78984f0dbc60ec37312e10bfe17f866289d71ae427588ca982b09b416e8894949f152c5274bfb8cd6093a5efc3d90e5219943338eb90b912d869568c1c93af08ac78a45ed90b63aec2c48a9f0cc617b40fa42d1850e4e4c16886ee885b275c058802308592b9e5b08ae697b30da45194b6186d60da455d4ae795ce0dd45b04bd3815e0ab25c6c7112752197a591d18105552c761b486ce95634ab48c84aa9840636c2527c57f0b6125962bf86ec8873163427843eb86664daa17ec3eb09c10bd642d80af0f3e0bd417e855d037a05149a78439215200cc5f249618202458a1efc3bd07bd1de61de877891931a3c464489f83de157a44bc46b141921861308df090b7218444b885a90c307bc44f485b90c2216a44bc36d06ee225a485d04b20e2099c7d949078d3a188c87847c189fe1b923cfc0af055d1d3605e80768deb1bd482e47458d4243c237ac5e320c91ad624a8f468caf154c2d8453b84ce) (q (ReplayFast.packedGroup 6 0x38241e98d61030d0f961b49160830f23b41ea87f91cf60134144872922ce1e544b7889d170210ac1f2849f030e437a1f1c6a104d604a489783e30d8e20cc8b386c306de0d9c6a0886709d248642fb8c99123a14045b5491d8d8635045db842b113618046e14867974a14045d544e98d421b1c41987f909d214049458dd489d30d9c1b78b6487c709ac094912f0d864d4c35083e30d8e48642fb912f0d864d4c41884e90a022e0c4338d2689d320e43aa912f14e10f8e35089350d8e16dc41987f9062a14041278cf0862b4ad45be426b901209ac18a83e306de38344768487232618044dc43e384d60a2418a83e30251119e28586a11ac20f4c1b78e0922ad0f8e86d883322ce1a841b9836f06ce23b44e189b910b216dc27492bf21c614441e9804d07aa3584184c97908564c5c1f2428d8b72125c949426b88ce0c5486d88390eaa0dbc4e4826b17562ebc5ff85f7183909ae4e4831506de0f8c4e4891d062a0dbc233869521b620c46bb88390eaa20cc92881290d421b0c28885f724320d5c5378497148610ac13590b917ea0a342228f43182a0c249844a6f97ae28ec9898bda9393119c4e2c6011811247618a891d0251119e18a8129123a0d9c1b7846716c526fe288860c923b0d9c1b7912f16c9119e3508b611a8d0c5623389b908ce1a8436288390eaa0c542fb86010c7924162a693d090cf16e494984971a31119e35086c510620c54094846715fe48643de84970ce216e45ef87d78bee30223ded21117011bfe9e78a9f2756039a328cb81120a482c5f9891c88cf44bc99b4315901204a4350831508ce2804274c9bd16c223b2233cdcf0d421b1441987f90ca10c561448129225e1a8447689c3257e0f4c4dc8daf0d424afc1ea90e3009a1b1441991670b6e20c4233837706da22745c0842b07ca127c18a867088cf1a8495f83d521c60134362883322ce16dc433896f137e0da4954842b093e0f9658f932116320afc37f41918d064e4c1f286ee825327240c8812908ce29bc57e8bd91ae627120c8c467202607c4094846716fe06444e486a10d8e20e43aa919306e625c41fec5f712fe4c4c49c419183220ff409488090d860d5c903852309cf139c2eb8aac89cf02bc14481a70f3e2ab413c87bc83232dfc233819106de2ed20c8cb7f17c61b0c1fe8523034e04a435084670d8e20c43eb883324a227241b38bb9178e446424a93d507a6048c5cf85db0b7a17641ab8d49027a1f3c27484e7208202ec0e2810703212e7e3508bb90d8e20cc9288bc722322e441358b9e97c72dfc1fe812908ce0dbc2fb86a117721b1c4199251178e44641b38b730d421b1c41c8755183a09ae13585b917c530765d69313146909ae363883322ce09ac5f1c48717c52f1e5e38ba7090e2f325dccbb9174a121c5df4b7f96fe119c4e48c5918392dfe09486c316fe24f62ae893c96ff0ff409484670d8627245bf8c5917220d9c2918b9708560d5c85c930321762dac2b18b6698b318040944b7f8d86154449ec6011b4d0ffe76980ff055d0ff62338a6f139204a4233893d16fe0ff41b9895507fe14644b843fd96fe0ff42ac8cea96ff2dfc5dad1931c1a121c4764b7f9ae60f8e1b383e316d524f64e4812908ce1b0c5bf893d0ab20dcc35086c7106235dc4bd8977248e40bc4c3493d8ab224f25bfc9c908ce2dfc1b986a10d8e20cc3ca897b12ee25cc7928eb512f12dfe09486c314db156c49ecd731b4d04a6233893d14da0dbc0948bc909fa2eea094c6a10b6e4394704804d0d8e20cc8b38b1f025207c457ecdab176a13fc5dc4a6d927a119c53689c922ae1a84363883322ce16dc95f90e3163e0134094c6a10d8e20cc928883106e626f442c812912ed29b65368dce825312541eb93d5025219c2536c93d0d42119c363883306de438c11192bf07a6459c2db8367101237ac53649c986de119a49ec467127a404c27c86a10d8e20c46bb813503e219541c883d31c12272249ec467127a29be0f89012927b119c80986a10d8e20c46bb8655127a27261b78a6f179124f632a86a10d8e20c46bb92bf07a60dbc49e92dd1732491c5d149c586e6383427f8976927b0d9c1b78b668c7b24f41bb863d17150ffe9e993af07fe4e9a233c467133d24f649e89c92626271231eca3126262e1a233c1f116fe339c5bf863d19c2119c57e80af23fe125467144678c7a2dfc2338ce11ab2125466f8b790bea0c2c7a18ce896ff119c31e93371ab212542fb8b7f092a2e1c57f8f4296ff17dc18583691e8631ca538c6011a0a29c42fb93131a05119e31e8b7f0d42009c362883319fe343469284950b6e119c6374b7f8d4218f45bf802710121b1441991670c6a02bc6808d0f092a47fa5bfc63d004e373c35086c5106649443fc8e7b16fe0c741b48c690d8a20cc9288b6127aa33ba31ec6a118b2434c8eb92dd07a618f43fc8795126233ca62cc6a10d8a20cc3ca81351c2231641c883d3257e3314679d30f1ae633cc6928d0f1d6a346a708c519198933ae796880899bf33ac66f4e0d86e649524e0d25313812bfe1858afe9c030dd43674dfd8aba481c6d349618f3e25845e94df586e64a224cfc99f201d37be84693650cc536ee1328dba99632ab4626934e988f0dbc8ab4a6f97e2491c5f04a6d96ca2d845b1472986ee490a328c93107a616dc3508a6d0ca229bc0648b8316f6) (ReplayFast.packedGroup 6 0x25c2515c3d306da28ac525c5f716dd28ae5c886c710661b3c3ca92510d2a143c5cb8497210a06ac25f4a1f83721b3c51b885b177a17dc5c9499186ee26424c4c37706d226224f6c96b06da2d0a4ecc87706ee0da48a38487134525f649c895986da28ba4a8cba514862ea249bcac306f225e2276c487169106e60dc83f7126e176434585bf0b820fe4276823692930ddc4a44937926e254494d8ab4926f06e42fb8601139224dc4be895913b108de28c823693b31b3c207885b1b2125164a28a3c8373255c88e89d91a9627b427c81958eb606e40ca49eda23a255c4ec881726d6352c76989ed05f628024ecc9d91912287a4ecca1f14560ddc24389d89457287c4e48c8a943f2d1c4e4911d12ae1a84363883322ce2e4499e85f5102e3c945cd826d172e1b3c215910a940310e40bd8f0493fb121c4b949ed946627b44f8c369127527b61bb8a32928b0ddc4a249dd97fe2e624acc40f06ea0ddc2438958939b0c9c62543fd83d60ff24e4c1fd22392706535894e937b1b0c307499f9b8e4a824bec93d12be0dd44bd493d86f20ddc56242c38586402a256c4ad0d724cd491c491d883e148a128ce5f04a23292483c85b15c5241607f8c1727b5210605b90ad108121c604784391fd621c247fc54f22250a9e049808f0196035c15344ed8126184a06ec0dd09d902664a58a85013228a23a7c74f1cf523ce2438c9491db121c64b48cd8b2e31d228dc0590a3522e66ba84871ab92276369821f05a1226e1cb8f5290cf07e42cb485b9d164a5c989485994ce297c426c48714b121162b1863e9083216c33147d795162a8c54d84fb15211ebe4fe89ed09f627c2171c2e321e11e6625492388f1b358c95847858a3a32e237dcab726011b8e0ae870f0ddd1b8689e80b08a5311fc29446bd88421322341c5b50bd1194664d84fd0a02329a31ec4810b4518d631a8d7f1af90f46340867f07a118d66c4919d1b09184e9d882a88a770064200450f8daa334a283c545217d13a647f8542853f1b8c14f86bd0ac636a2273c6830d1e3a62270d2f50d8d137e37d8e052001102e01a840a896b3cfc2ec449f959600ac8c18b3324ad119e2e085d887c70f8c2bc44459452287c50d92d5145510e621c8f1d1f5a099482c4439a0e614ec826442d80be102a1fec1ff03e90f968248fe9052641aa1f1cca90f0a2aac6ab43d7917239ea001c03f007a000a1eacfb71f8e184c7e2431581ca4722184c2cd0ca50c065f98c451be50a3635d896484e71fe48b3893125fa4c820f6c19b0071035606a8f70803300640f68b4506d2301a0f6c36f06ce2d0a0ccc4a90d7210e20cac5d90d16133200cc01909a104be5fd9330825313f45b040d5846a0ce200cc809025e035409480190d421b1c41c875506e60dbc8c983fd137104be00c812f01aa04a41b7836716e6241c3eb8b6e825306544aa812f060204a20cac12f003204a43618dfd202504a640480d5825e006480986a101aa373a092c54f11950066404899f03e204bc2ae8019244e07b4094812f0332006409286c3032a0a342fb935306ae139a0f6c6a1025204bc00c81250d8e20cc92880af0aba13e4288934303c207b413983091a3203345214309a4523392139c0af13ba066c01480ab046632c2092c195266d0066097812903320c2400c85550a1e1a843638839140221046a790d880331a844e08a010b6e436426986c30d8e3824872883310720f4c02687f924a2459c6638b8d163e27343118315137a14041eb89b90a2241141ab93b70e5209cc859889d146224945258225024a006218ac50b09421382184c129025e1a8418a8308851b1a843638831051a241c68e92291a4d0c5635086c71066459c57f8dcf0b6e382431a84b510590c2689783151a010c06361893c84d7143c2aa88cd254607ec2169104833320240cc812f0d8624f44cf4199825204bc3508eaf033209ac2878301254607a42b08581153e198c3108a01139a1b843a8884c84d709ac094812f03321a844e083e5140226f428090e30e522d7a135c129025e066440389b883331a8489781f103321b1c419826b1a4a346c9148d0084d71fe406689308333066475789dd153e1e7c11186a10d8e20cc3fc8e7b1b9d061e2dc8633262104be0c386a104d61b1c4188d771066459c094812f0a1e0f54184837306de23b48c992ab139a293c4bc89b9085617dc44d8d0687b717dc5d143d5830e09ac09781f10c02309a0c3c26b025e061c0f889bd11da1a8436388330ff24a2c623418784d604bc094912f0a0e119c5658186860307a435c85830601037606e84f484d70c2413588ed07aa28044dc85f70c021a8436388390eaa18f21eac9bd0d42335a146cd05171634841468d30861307c4097426b825e04a428383d3225e4c7450083ef09be11140c3c84511e61ebc015412f825e0f8c4aa412f87c60a2413581290d4223b4097837306de0d9c70686c70a0220e461389bd0eaa061c4be85f71a0e180449c93132325061e35086c71066459c3fc88590b8e16dc7048e7b08ce0f6c1ea8308825f0f8c476826b09f204a435086c3138214044dc89bd0d2e12841fc818714021e641fb85f722a62414091812f1a0e0d5c2dc86c710661e348b386510856185c44d926b0c42273435c86ed24b64c0c83d82450c0229e20c3c3e304d6270428089bd09f21a84363883307ca))) (q (ReplayFast.packedGroup 6 0x2ef20cac37506d62dda0c7c22b159904be1ec812e82a30f642e740b98d861832051c25d05aa0ee2013c1ef1381003e01383090b7a17642fb800f0172156c09a83ff10861a1c9a38326801f009c2de83090bb217dc2fa800f0372355435f870100b615cc30982a901460c1c03c82550be504ce3d484a90329018e2c18614804f02e4180802707ee243a013c0b906120c0400781b9067a04cc0dc80270d7602e4184833d001e094418083fb07d20a9c62280630066096a031c1b9004e02e4184833d001e094418083fb07d20a9c62281b7043e22245f9822104fa128c27c814f25f2313a013c309067a003c0dc825106020a9c0db84f9043e009c03183fb07d231144448bf3044209f40c740638d82054430c40279ad6009c6a98a8b06de018a12dc14b069e0e6c68f82ad0552028c18341b7867a02e41848301001e06e412d81338bb20a9c1288685189617642e0867f0d1a1a2c0998bf302960e241a781b71a3e0ab212dc0b9067a087c1e9825a831f053c27a818f1ee9096e90c825b0d95128e01383670ca10cf63008301937a0c0405c83090da6210c63f87b3215105f60a8817c826702a40998d8284a3094454b409f81de027a184c00f10110c0605c86c309de183a10fc1f10171065619e84f68173003c88e40638d9e0e2c6e8400f83de003c1da800f138202e4154400f80c606541fb85f703720d441dc800f0bb1065603185f703fa06e410f819508560d449ab91411f35087e03181b9043e17dc68990cb0c020d4418483b8843f018c2fb81fd0372018c300819505ba087c16386c510721c445b8914710ee121c32f8a091ac9087e1a89357029e45048b588a504b20c642ec80d71111065692281b880c707bc0ca806303721b0c4ab82fb05f23ce453d93db03fa087c46642878942307c20183ef060106560f7828700c613e44ab8195055d0a1e0f7828700c606e436182af01ee13e40fe8d3f119a053c25a428783de255a031c1ef00c5087e79c82f927b6087c30741398ab6007c09c8d5a80c7018c0dc864d0b7a270417c85d914f64f6c143821f855a024c2de85d90d7e1a548be83ef188a31e425190f70e1a130c10f4287938219342de85d900c60be453d82ad05e63554143464d80c61b0c4e082fb0c1d003e9b4800e8c774f049b385428ae71afc6aa926f272617ca031c1ef00c616f44e082af0eb6176221cc3170c750576142815d0ec9018e21c86c300c629b4307443983721b0c21c8ae68977074c574443986a2183c15481f3017322142338d1e80c707bc0dc86c300c60aa41a8860f18fe347c0f940638d86183c36181b90e7631fc14281fd10d2148c326884101721a542ec868b0d0a1a3433f85bf02fa052c1dc878102be055c4388063007102e636181b90e7631fc14281fd10d2148c05c8feb0ba223f41e98695058e2414362817f106649441dc85730f020d0c21c849309762862434c1fd03721b0c307835118fe1a5499f868f0d1a0c642ec8b0710d2157c6ef933e90d3053c485890502fe30ec2c588689217163449544c389861b6a466c4f91a7e23f41a8939888571cdc1b6865084b720cc12d925106d210aa442c75b055d1cee1a881b888571cec215425b90664944858825b12a11f9e51a8487147906e60dc81ef00311eb61b088cc8e7720cc928873b090e324c5218c8e8e7732d45218c9c885732f45218ca087fb0da432842ff86d22bb212dc48713062efa00bc017158906e60dc82ff12f60ff43d682ff0372372488e87e70e76352c30080f705f60ff43d682ff0bea06e463f825b0d2a1b0c78288850856451441c83770eaa27ac0c389e8885710ac6af488589f2444c0fe81611a7e06642af442b8bea1a546c08d851a8a09142878d71257210ac48547ad8fce06e488e86c30c0207f46a043fd8fce06e417f8c7f223a1cec6a580f707fa17d488e87ad12810ff61bb83fc8f5b0bec3d6473b83720bfc4cf43fd8fce06e417f8c7f223a28dc1fe899e85ff1f9c17f873b0c02323239dc2ff0fce18045a343fd9a9603dc48f42ff8e7644740dc87e718fe221417f83fd129e352c07b8a33123f0bec2fa87ad84b6280239dc6010fcd0ff636186011a810bfe44287e705fe18044b842ff910a1f9c3008a33223a1f9c44281b918fe0ff435086c51066494441c87550c021b3c2fa893f1736247c3108b3d123e18843d6894507a6176433f86ef0e760bfc62b4945a2322e5249fd11d0fce22140dc8c7f07fa18042fa825b127e0bec6a580f7140124fe35086c510721d543678ba3030e2b221fec6cf0bea13f43008a3317362e5412283fd1746451494b8536910b1f9c30091d887fb1eb432483fd050e205a1fec7ad110a0ff23f3c877127e25144c6837716921b3c1bb86950a1e2d3c215898f0fce2d524c7c5f7168d26364cd898f0d2a143c4c9842b131a1f9c4cc498d8bee26324bdc991169525164a2893f06ee13b62768b50928b24fc4c78487132924fe4e4897b0d421b1c1bb88390eaa251449f89e12626277c2fb89ce928b2754243894493ab25ec35086c706ee20e43aa89fb262627e42fb848713a927e624389f893f7121c4fd49dd86d226ba4bdca1f13ba25cc243897a93bb1b3c50f8a4f10b60db452589dc949f2514515c4871469287e3678a1f12fa216c527836d14961b0c79c4a1f943e1b3c350897d10b628ac527c97f0bee) (q (ReplayFast.packedGroup 6 0x3f9c7fc9059013221ec17083928f1f4a8c2d8854b043a26ec2ab875b047a170c32b878f0f8a170c32d85a50c020314302842117421a3c43687ab1f551f162d88557254608743ad823d0f891e3e2d284d70a0a1f648bf8307240a1e3c3e2c661055d1e3e30086050d1e207c82f421d83f616c42ab92a3047a170c2d286010c0a109410e81770cc20abc347905d20c6416c83084d70f1d137e00e802d10d6244445f89150276049c26f423d8cc216c42ab86572546180430e82391df214ac108823d0f5f014c21247ab80064f9a3c7c7f10f6a1cbc28247378a7e4d6a387c08b10191a3e347938c8d7f2ec45e08bdd106a2fba347c68f27164b2c567468f954a4e2c59543ef8d2a0fba321c223037117961c387248a6b2e541b48c80899f03f449344419012102611a823300710f3e001807684271cdc3d741198426046219cca69148d03fe30083390bb203fc33143398bca198a193c327078e0f3c19c93030a6a40ba19cc5d9067208cc379847f272619843dc92190a550c9e193844086732c8484b83278eee11fc37942bf81160afc10c42fd88a208ee395873f0e4e1eac8f383bd0176114c1f085db0cb643e20aec86514ea2e141138b0281532c3c5468bba8027210435f8f251082004c09a823b0b8e0bf427c86cb10661fe475780a9064e0f4c0ae43278ab6133c19c868f04a634ca17ec5fb081108ee2e38239037220220aec5cf1262088c36781b902630dbc1158a7680273c9488f815d1022156c2e38e8110820bf4098884700264d3c0bc823b0e1a33b2009c0130bde198c96480ff0f8a0c9a009c5c705fa156c74085f30c862acc01a801285fb1a5c01b878f04a60bf455986430be50bf6015934f0e1e0bf20aec55b0d2e171c343868f258e3a044208c2b04a6057487985f282bb4b1c2ad8e8118561a1c34b934f02ba0bf611c82fc927f0dbc869493b892a36d249bc69521c1247e60d836916b5243e570837516b511de234844b0f390c1e8cd917f09c611dc9ee8f7c81c303840678306920b03945ab440b803e102a47ecc2b09991af6032806b1f7d13a62a884e88a0f108c35e429f8c9e166414f8506919b12042f946df8dbe15e206ac55b026a0352465c8a90e0122d60108235015a31e20bec6c1188a05f401c48a98b8208cc2ec46a38d1645f4615452b9b4a3532201c6bb0da61a542e8840289071a8c24143ef8da643a209bc5530a2a04dc61583ef099113061e9852a8807100c26083ef19f50e4e588812712cd0d1611593c4831f0d140c78a26868b08a41168a4482a70e4c0a983448b37344c2cd892a914b26145ba83771369221657482aa90eb34ac5f4487197d2446c5e04869829e0e5410b939c90cb171c55c4853a38a1b3a09cc4ab007102a605481389083171400c48179b2a366a3d9c7b3096b140490f922109691ece8d891a309691e06666836b165d04c616a81308ecb3eec8a7474f884a1842326c22914290ff61fe8afc8c3b00dc8dc45c583de0c4225acb6b0a022d92089c11306350c46188911c86bf0ddc1af43118b8a0c442ac86970c9a444c251c4a304410c465b883110c3a0ddc35085b706d2032449d431183fa27045b8864d0c3a1a841889147227e0db43638b7710720c0443b8b8d0c42188c5b78e730ac2465a188cb710c3a1a842db864d0b8a25b44c38975096a0c443638cc5106620b424b89790a9e144446544b5a5da25b44b5897512ee0c4425a473b86ee267235ac36d16d119364e0914510722dc4663830110ed190649b837712ba24da30ec98913d9093601a824c8c270da44d145c58b8a0ddc2e285c304460db44f186a1168517162e285c304461cec4c445c592d61a842e1822313c512fe1ec84be8b8706e488e443993ee0ddc5f0421d81ee29ec212401795de005a0c8c21d0321104e3548412843f099410f42fd8b8a10e216ac4a505f9059e88a816684ab3aec30e419f83d2067a126c0310b8504260848d3e843f11ac83641b983de06e416a821f098621d41a6421f849a087c4ec81b9049a0b5410f82550d6a451a12ac8bb0699087e12a81b905aa432c3108d130b1209dc10f822b06d24a541bb89af10ca226c326421f843e1a7c429421f8d8e20cc8b3821f18a21b3a12ac1b905aa003c12a88b506990b5630982d51312190416a822b0e771a8487285b716e11ad6243821e85ab09340fe82d48ca3121c43b464d83fe039a320c00f0977095489b424d938206e46a5824d1256344c6ce84ba849b0934309c4c312f90c261b68938849b270440b826d049a0c241158b3d0c421d3c5b843098612093600781b913820bec89b85730c421904367875110721b1c93b824c8ae72cf44e044c386ee27c224ec5b9093912d627e86b489470ddc1b489b68713383c7a282671dd506e60f781b903fa27640dc838906ee0da449d822b13424a542fd89ae87130c240dc433d9cf6325a097c7f9025d0c26007825586d20ddc4d641b983de06e4110c98706da2dda0dcc027037207bc8a288311aee20cc8b387f90d360a240fe86cf1cf60c241108a35115225cc5d58baf044a0db48a1833125fe15ac12a42218ff21b3c49885b704410c268a2883906030bec938875085ab087c43b8487228d0a9e5b7827d86da25fa12dd2711e5d09562b682e710f108868b388770c4a2a0210fc97306da2d8a0dcc1ef001e44da0dbcbad07b2) (ReplayFast.packedGroup 6 0x98400085a5013e29ec6d68fe9078e206483d8721089a06fa140c51d000109d613080010b4a04446b691ad0f3903a6224845701d2122a04dd06b013641ba130c1f1000106be40c80eb1025043e57e887080a3043c5fe400182ae4044000846b20f100060b7907d0002137483c400180a241dc02f826120f200040e0903b035e45220a0c44d1fd100060b7907d0002050438b816b27de3ec20a0d17f2336105400a814080a305ac028816f07a61092138c9f31005044604f844908a2015c7f4405182de41f413080511a820dbc1bb935303de274494689da80a3044483b809f21fa09c473380510b3214947d88d6d0e2e1d8c761907b08fa4d12138d07f1cce41f40ab901109b214d2088c16f022241f414090788223134c088907904c20a647d8843d221e11ac13892850e4220643e88fe884e3044483c805f04c2481420a907b0776313421685c104ea09c214cc05f013e020a088d079021e0444808903b0532134c3ab910f087a0a7a14cc2610816043c80890791df63bf414c907d0a461b342e8934a8533137429a4275822206bc5834261a0f2055c130827509a6404414c829f82d63ec214cc43d221e1d5c167903a84c309d4269826108d6027c7378157202213d42c7858b01ce0ac40b58fb101e638d481d81af1b2509d6130907d04ea0a060f0853484eb09d4130831284eb098483e84b3013e0fc426283e708423ec483c82091fd2470c02b42098412078626e81e0841310f4104910f0e5e41ec28185a720fe1cdc138d03b02ae1d5c808426184e211241304271898e41dc25981731f62010c6b687190e5a0f7c83c4261a0f2131c83b84b3013e0ef409a817300ae3ec47f480431ada1144788871884134efc40c4201859a11fc38241ed81de4f9404e417182c6404207ec46f08da420462a907e81f3114421f40e988d241ea071cefb1dfa1b6a067c4dd02b2404204fc0fd01f23fa404f8fb1019e032c06980d1186e41bc40c8719242a0a643bf40cf8892027c07c8fe9089a41ec228936720ed03362699204813f027c83c80cf01a2034c83f8ae91fd2038c83d8209019e03440698ae91fd2040483780cd019e03440698ae91fd203f47d8803d00ca040483785a720fa11b4074877f0e4e1cac8f3921b0e7e203c0f6848d0cb60b7c19a85691006106c83b85db0bae107c30540e3820241bc06780d101a62ba47f480fd1f6211b41e0844d01c60804393872323ce1d8c90285630861038e06880cd85120a5c14781712091027e83f80f91fd203f408080cd013e41ea066c0fd1f6200f4080906f019a11b4074820909163bd43e48f05242a1dfc144828f01c50826069844908a24b8483b41e182ae4042066d08103c2282c3e5921b01fa03320f6cfb11e0a1df4824409f9f6200f4837846d01a2113404f8ef505120a3c0b88f0483c30404837419b82f23ec20c6d00d20d505c6140906a82cf3acc81d41219d5a3dac144828f2092038e39a906a819b20647d840a188d603cc24587cb23ce486c2fc4093815e2352036c4af26a200e2023c0cd0b91009652383771295003649b80078dae003400385d705461192003c00d24de04b488a8eb10daa1a1422482890bb20fcc1f683ff04e20c0c1918069000e0abc178870d008e47cc012859d038a0b0a003d26f064601a404986d508920a2400380a7054200ac2b8844708d203d413082b500da16743fe85130af20f0417581c5071d01b6310865d0faa198c54e818d14cd003634286d5001a0ab42ec82a9000e05d2006c6d70bae1194053812d23be1b5c2eb8c630512117403680a1001a3b4c0bb85f70c0205c41dc81e0801b47841388411088e144c07a83230b3a11ac104847f001a097c1b181c310f101b62eb812d23be038c31086630242223c036847504e21044223825f0a2603d41b181c30335048631086d70bae029c09691df0d0a1a2433e86d30d0e11242f98167024207b40bb8ed302be23bc283834b0c0618d41d0854503fa36fc2808f6083db188433e86850be6478488a8eb104e2111c2898323057a197421a85e32405048636b845d23c21884053812d23be318c88a8eb10d121a1c22482db01ce092c21b8409024209c422392cd057904860af816b02410786344867d0da63b4c13a85f70c02180c00c864f08023de2050c0a100da16720cdc79b057d038e36b85d70daa038c0cd8035156611720cdc6d70bae318c09684090336477c1dd844903a2074c0e781e103d21a1c33e84f70daa1a2436981ed0692006466285f70c02180c14f41ed8daa1b4c0bd8177084a0f8a0f0c1cf0d0e19f40e984f703a21fb41dc81eb02ee144c1388411088e097c2bc80f506c61e948c4419b8bae1b5c232412d83de02bc2ae81e101562ab474e8e8107da04b40de82f5046610240cd81ed245e039444a839326750bd617a8960825b04b41c9c5ff1bf904b655683ed0aba3a0409681ef081225820f6c76508c607b2170d1ef22a107761708cd0832349bc6ce81911a2624ac16886e3069e07741088ae91a950b861b48bf6847b1a9431292d2843b0ddc4e940c58b62000c2ab81fd1371000e170878f254616c42a5821d1376155c3ad823d0b86195c32d85a50cc2180415780c50c0a10845d0868f1f5e41a4833800308e24f9a170c5b10aae4a8c10e875b03fa08f42a586570cc2170c30082af018a18145d0868f0d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x47fd803f002a41ec83c83c108e203cc03b87170e4245fc3b1873f26ee20ac2198051091901560e9801520f611c46b680f30e2e1c8450687630e7e0efc7618a4100a3188c292930d2101013e3da9285221e1c843a68d96808b112400a907b089a112c7f4907701d21d6a011c2070e95005683c801502e211ac00a804500a2008c83b804f1f6235b438b919b243603cc032809f1efa41fc2d68147049640ec1588089038247c2028c0011ff604140b8404f82f20052022c02320ee005402287171ada066a022c4d3004641dc8bf880320f1008e00a80011ff603ac7f480cf20f2002c07781a9207605e47d883cf0e2e058c8088307032e41fa00ac0451fd20054027802320fe41f40008ffb013e41e426b80510166112422b907710061e9c4894051804641fc83e907900023fec02f903b020e01147f481a700a203ac83b4015804641fc21380148047008c02280551fd1008e04d80230eed026e9b3907708fa00047fd805f2076041c0228fe920fa027c05981a70fd21ce406087b90a4a064c05e81c10c6e4044039c15f1f61017e0228fe900be41fc29f81b112a5017e0228fe90362017c0228fe9084e005483e85a70ac200047fd80f708ae116483b938f097216c44f2405f808a3fa40d38427002a03dc02ac45901c500567d880f3002901160008ffb035a002a00ad07d20f600047fd8fb1007e01942d3846d00ee4f9c38b871d22fe1cbc022801520ee1fc483c40458fd645fc23685a720f611fc83c908109ae01cc2f08629276a141431686c70aea0f0c3dd8530802b41f42d38fb108da00047fd803f00ee1c8439f848b08923bbc2928fb120fa00047fd803f00ee1c5c3f5917f0b4e11b49f3907909ae4ed420d85770aea0f140e584828017002c83780cd1f62005402f80610bae1e0c144828f0319002e066809d05123ec400a805f00c200047fd8055020e40ec04881052022002c081809b01de011404f81af10321124226921b20f60f1c6268737042241fc835846d04022c34840907503961c3a02fc05f019b005404f892680bf026c02f809d8f063ec202ac015013600047fd804500aa3ec40d788190f06112438c828906ba04ac259805f0bae08fa02fc289012e027c07e932707c9015600a805f20fa03e40008ffb008a41e404e844900aa04ac3a0874326ce41fc26b85a70a05015604e8449002a015407c83c709661084203409da0f211ac00a805f20fa03e407780011ff6011404e87270e561cf439f812b091612cc27d8421019a14d207cc05f01de00047fd804520f6113404e87270e7a04ac0008ffb008a41f483d844d01de0274395873f08d2122c27d8a4d20f1017e0bc8fb101de00047fd8045012e0f3c02f8782802b41dc40a8fb100023fec05087fb0e4e1cf407784b90fd2005407c409b81de00047fd8045022241f404d907709721fec07c8727002a047204dc1110cb603bc0008ffb008a025c83c846b03da1124226907b012a0f1c08a93d90e6e04fc9c2903b099614940908fb101360f3a090c3c700aa49845304115a0f211ac83e865b20fe169c9f384911f621f1c183815f202104460bc865b01de00047fd80451f62205483b8819035e1c5c3908449089a1cfc83d8095019e41e423584910b4a044483f8147270a40ec292809a82230c1c0b840fd9f6241248378f05264903ae04f845714f603a60dd80e2819f107c0678fb10a160332067c4d3078e41e407780011ff6011403b87210e7e11ac38b917f082a00540b8843d221e11ac04a80011ff6027c3ab93b31efa40ec83a907f04961cdc3fe82cb08924204217906e819b321c7f480ef078e41e4235817902be134c04f901109ea092c1588e350e8e40ea050c17920f9026e0008ffb0352041c38b8719018248540c980011ff606a404f81c5038641fc83a847d123230c404d405f8e320d7441440518fe24bec3f440059ada46b423b4001a0f2017c050907d04c200042d280050966154c264811502ae404426e93790fb245fc8cd8307240a1d5c83f816720f5001613080cd1fd200140289010800b028483e805f09ba00141898534800b028483e84dd027a03347f4805f20ee000427a857b0b0a0014138903a819b028483e805f20ee098400085a508d60444077827509163ec43e5815923ce48cc808405fa0f2098404f805f0f96486c067907b019a3fa440c829e819b115c02b405fa0f2033407580a120fa11ac02f8261000216940b58fb101e603a42458fe908922064206871d0e5e175c2e181e10a0903ae23583c720f6033c3e5829f0002169407980e90282122a067c0a120fa479c0f09204819b41e4050846b04c200042d2809f01fa0f1c16a907b14f63fa4077844d01d6122c7d887cb019e479c06640fd896641e41308001013e3bec77e80fd019e3ec409087cb243620647f490e100ad048607980a120fa11ac00085a501d2122c7f484490411033e83c80a120fa033c210853481fb12cc83c80a120fa11ac00085a509a6140c3ec877122fe1f2c902907b247615ec23e935b1de611247f480ef091503ae40c87210e7e1c6490a80eb00021694245846f08d2420483d8095024203f483740e984c2027c02b80010b4a03cc07440a1800205cc7d885a51dfa41e4140846b01e609d483b84c7037e1124050848b0bb61f2c90d9389209215542eb87ef0c1906fe13a907701e6) (ReplayFast.packedGroup 6 0x423405140e98c524b5a047c57f011e0c941be8a231cee342a047c08f13660a342bf85891cee152c0f885291a15023e04780e901d603a40478e770c8e342a075c1d103fa15fc2a589650d021504317839f01ca09540f886fa81d315fc2a586f10ce6444a047c0c50afe023c8a58608811f031473b857f0a9603a416c85b10f0a023a074c54b0afe49fc06285b10a3a181a062c54b244d023e28f860680f330a4007406b8c8639ea034c2390b8501663138db91e41013e9b58b0b055100be2ff84ee803b00bc00e8908806318f4331400d8d2a00342ff86010062155436d8f8d1b4e001c02c4031809e00c42ab911c809f00c42d785ab018a155c2b94031801a1804042803103ee07fc92b8c4b0daa4ae41d14031801a17d42ff80310cc6013c1199393205e305c2778d4c809f1a5488985ff09de2552018c00d0c0202142eb85f50cb61694936866126d2146c62586d502ea45e464f847504be104417883232606114437c8675011603bc034848e804b001c625400d8bfe07f40f8800d004a16c40279124804b05e42d7817b1399003601281fd03d207ec0f885f5001a03ac56b8c55224a1a5400782a904d6143c31e400d804a07f43318031001e01ac006904680d707c40f4806b0d2a143c2d1406b8b023aec54f826a806307f40f89124804b07f40f481fb0bea00942b085830afe00c430080790dde3b9433f80191bde0d5c07f81dd000201ac0748a7c80f307ec0f480250ac2160c2bf80310cc6161c0fe8df9186217b400788f8806317d431081f51d76003c0ee89331222248c24e891a804b07f40f88255001e009437886ed106e342c062801d0062023c04a851d0a2a101c26f402583fa095400781e903f607c42fa867f0d7617646f78357099e009403c81f51e0a2202012c357000217d40ee806b0dea098c01240eb81ae036432c40598bae17d423280590dc103a613186f481c72b645168a13045a2942067d29d154e2cb41138bf0819b1a3c76c40c19cb6045c77540938aba024a05ec1ff03d6226c1be80e6816730fc2438c60813b2d641228a448137375c06080b30da61a5405e80c10166026c1f788768137027405980c10da6312c04d889e818303046019145106235dc5b9809b17b645d47428f2f25b215845ac8be70c2a2f32060cc03018202ca05ec5dd10ed026e05986950136143c5f3409b813a2efc28080b30136003c2d28d8b0d9620cc8b388bb046608d425786cf0daa1a5436188770aa21f348898409180634445e680bd0ac24244213926b17ea17dc12688d726d902f604e8bbf0a021b2c4188d770d9e02cc9af80bd17e9026e43b809b016702cc5f381fd1bad02ce04e8bbf0a022fb45e786cb175e20cc8b380b3019a0f4c36785b71b1637ac43b40cd813a2efc280873117d902ce04e8bbf0a022fb436588330ff2088c050ce7b0d9d027643b80a117da02cc04e8c028167156c817409d81422fb4059809d17ce4b54060c853017b17dc1bf40a1814202ce8978bcc814302841e992dd06fd028634f809f9c121b3a04ec1fd2659026e0968da080ef091400040739d5e0d32035ce3b1f85017e0fc81e703ea2cf202dc2fb072a344c49586bb1b3a074c0c8888480ab28e41148ac0809f15542ab85c2808b212c20e401594520dd4523400b805a00cc13d40058c2625ca000c045000203cc0394001802a41ec0029079240a4a14390804500023fec7d48072800b41e4027907d008a002c0af8fb100023fec01f81cf09a6005483d847101e6001403b84fb0e320d7402a81550f9e040c81d81ab0255015683c804f20fa0114005805b02be3ec40008ffb007e03cc03b87170e3248543b184d720fe134c02a9077013e3bec77e814b00be3fa458086da80bf01140e79079002a41ec0008ffb164e113481d93811055016e83c800b008a005483d84710b4a01cc002c01520f600047fd803f01e6001403b90770e421cfc2458449089a1d6c7f4404f82c60112005c04502c6013c7d881a709a641e483e84d720fe017c0f8907900163fa402d805520ed017e83c907d09ae41fc0278fb109a6017c0f88045039e026c022811b00023fec01f81a7002a41ec83c83c100d602340058fe9011e06c481d810701e6015403b90770e2e0f2437b82030071026e83e81a7021243f42cc800b09d206c47f4405f83de134c027907903e2069c02281cf002a017c9b981550f9e040c04d85510a8d026e83e84d720fe3ec40008ffb007e134c2cc90fd01e601dc38c835d025613ec27e887480bf0114027907903e23ec40008ffb007e069c00a907b078201ac046814b00be002c7f4808f036240ec083842501e60f2403b8aa90071017e0d3805f00163fa202fc00124f601140a5907920fa135c83f84d509b6013c7d88ffb007e069c269801520f60f04238806b011a023c0d88db72076151c083859921fa109408780f300ee1c5c38c872122fe1bdc1ae873f26ee080c2dd830f0256222433884fb09fa1fdc245824f1b79013e0af8045a0f24044027804509ba0282028c4810365011600a907b20f24044022920500023fec082801520f60f04238809f1df61ec43da8ee9221e10cc4a68f7d0eae4ecc190907f207641d404887fd11a214f457c86e91139013e8089079002a41ec0008ffb1f6200fc028804f240901467d88045202241e426984e309ba41fc83e85ad03a6)) (q (ReplayFast.packedGroup 6 0x24ac3108561032a1b3a0cec1810d420da4461836903ae060434d8667023a0224046808b11f6239447890cb125618842b081958fca14ca08ec181032a0474350889306d2230a0cac181010e45140ca819d118106560c08087032a075a0cec181010e45140f64195921605e4365411d810e1b1c0c0408783ae021c08e883303fe076a08ec69510661e54044808d023a065447a800d01d622640ce805b03d223ea0cac83306d2047434a916703021b0c046808b023600340ca90cb0e0e18840f588b70b72187a0cac83306d203dc3ca8089011a23042978195115d04763ca8797023a073c1b4889303f623020e7c695011202340e741e98a5e239447481f4839f23d447d800d01d614bc47288e92479067644383751131047691e87950112023432a9219023a0da44718b0511c90476044808d0401021e419879503ae0604044808d033a1714043811d039e076c91e81e90caa48641b48200839f20cc0c085c50f2e073c467892911d607ee044808b06c9073e04388330f2e073c044808b112623041b28898839f0da40fa811d03d1021e0c085c51066081c043888b06d623aa043d1670116023430d808703f6224444183ef039d07ee1bc837510ba0fbc46040878302003c11181fb22ce2d043b980870116197414e42079c022232100c8ab160a22ba0cec19d03ad07fe8b38b1f03d507ee443836911050676419819d03f620cc0ce86ce83f70da447841f586ee218a0f4c695025a1774470848701d506768b381e916821884865819c83db0da447d41e98302023404591d4830306040f441eb963a23c20f4d0f5114207861b3889883b723ac1b488b2833b067447d41d791b60da4450411d811a021c04586d51d62075c718811d1c8d075e8d78eb0823b48bc08e41cf86ee215a0c0c18103221484453836911bd06564748194833b0da4460419586da21720c0c8bd06d223da09fcb7b022b0d9c5b1411186d20dbc633410d85121b0c0868375228a20cc1b587f915ce044408d82950d9d0446517908f0bf62dba086c195103617141ba90cb0c421b3c2db80f90d961c2c4199167052103e627c815501af0d4443440cb8052331202bd287055d00ae18889c2805314240148313185d00a68978509100e00a42e1802b03222292015d12f223900a601483f709420fe434b82150d6644bc3fa83f7114a210425d40298a12201c3fa84a10da619f434286890daa1b5c69d90d1159600ac18a8b33225e032c02b81db0051032e36a8acb00561b4c08a81db0fa5029e17d8610814b0d4488e40718322447202ec0f92445014e02987dd0d7601c4970805d010316344c5913480bb01c4029805d048636743ee86d30bae020462586ff0abe100c143408180ba31f4404407180a601c419380a500ba029c04086d30d2a174c6078409138101c605380810bea014c35d86d30d2a312c03886630ba60144088855f09420d0c69e40718da6029c625805d00a6020412187dd153e425c54a807110be1fd42af40a79b3a01743ee8c4e814b16fc982408180a617fc040800f072a485a040c5d90d1a36742fa8f7504b2390c233407183ae4d040ce405380ba04fc02980a5014e2702029c6d32666017409f87dd00a6040403885d7055e255a038cd9d0d761b4c34a833f08be3b7c7c1818105550176065805d072a432c750810d2489017602e86d32666447202ec05300e217fc7508e63001e2432029c05d00a601c645188dc80bb014c06c80d7219617dc300865280a71aec30085f700a60e548658cc105ae0d449ab405380e2014c30085f700ba20242ec868d04a23dd202ec14f0a224be4038839b073a039c040842480a7014c1ca839b029e144497c8c4f2239014e02985bd1241014e0e7805300ba07841a88c7a83c308d440441d3825a44720e7c1cf09560746288939c839f1b4c34a8c0f188a00e41078f7480e31aec369869507d20fec62281d1039e175403841cf8c060fcc0e783fb07d231148b581d18da61a542e88c0f07d20e54301844107e6073e0079216839b01843d741398c3204e427941c59cd239ac36d41c185fa245a0dfc20f15d506ce1bb89a883230d540c841af849e19ac25f41ada6522dba04ec09d17e902c615480b082cf0da4655405582ce01545e441678456059a0d5c30b0d561e44949832d092604f4279419b848a0c2c35585b50456439c3fb88010f221d243af832b065a17a42f58269038e0b1431582e70021065e12384f483270ddc4ee419189ca1b420c6cc31140905e60aa81fd02eb05540b9c1f1223905c61bb809a82ab05541fe4167844e2c52099c4a7094a1024099415582aa07bc8a384ff10a105560aa8135223905560b9880909f2059c08f8155001e0fdc3008233046a05c20b9c93f17b105c69eb88fc82cf059c6b4836906de31aa0b3c4f909fe1a7c07b836f22d234a4933839082ab375427f8dd8829707d407386ef0596198a0a0c36d1add04fe3ee82431b3a039a099c9a7001d04ae1c386a68243155c625400b803e002a08ec6d505c1046e04d8c0081a746bc8c386d517ca1a248ac867d069205dc12f80351612039406981cd00564c7c2ce89ef0dbd045636a849e82231b04099410988420ffa083c54b0c75040e1b7872881ff370462940fd81ee03e61b480ea81ef488c075836d0d6103ae5b580eb03de26aa012c559004903ae1b78c6e8147) (q (ReplayFast.packedGroup 6 0x3a8402f40bd817a158c06440bd80f22d9c51c8725169901e60b38bca80c707dc0754007800e00742fb836f06d207bc632401d8bee3e92006c3511011001e2fb8063000e0dc45bc4007803a2e8c367800d000e17d404d80630b7a01e402988311aee4b7c55d917d046602f47378136800f17d4003809a80c703140fe800781ee2ffc07b801d0b7a003402988311aee4f4c573917d275e04b40038c8508761b3c5e892df17450076006801d0e0e026c03180f717fe00941f7895680c71b4c00685531895007606281210da616f400680791036007407b80d500c6447206ac4871579018e1198e931b0e035200ec6d300c5003608e800d003a17dc07b86c31a7e014c41d875d0b521584495812183a6202208ec00d0bee1b0c69f805310761d7407b8b9523322e8a00ec5f50136003407b801d023a2e9c5d28b6306ce18fc9e58b7a803b003407b8afd00a60f6c00e80c58bea026a00ec83b0eba46642438ba6801b014c00e80c507b6003404d88311aee04842fb8534824304842fb8b96824308f436740bda65e48b42b78d66803b3e34006809b00a620e438881752616188432f82dd0da6003c090911d003a02f20bac6d3072a018e090911c80a71b2c0bc87f50d96018c02987b281f314048d5406380c603e20a0c235231a003a07cc14100a7053c1a881fd00a61b2c27c86c70d3a1a648a286c301ae35146d88e890bee480430c84a90956085c3998d7904a6443403f81ef02fe2e843a7405381f207f4029415589564e7207cc0f9028345144c040f980a61b2c363869d01f205d474a881681f309dc0bc40538d96014c07c814102aa1b2a029c6cb02ea014c0a0c7f50d961b1c34e91450d8635142fd8db080a7014c3fa86cb0d8e1a7466285fb06de3262029c7f50fba014c6ce86cb0d8e1a743619353126a043442a8eaf0bf6313c0a08c72810f021c10c41e1810e1fca0edc0871cad075e04382bc839f021c38141b3810e23120d6c0870f45067604392e28337021c3b34195810e47c20c8c08722a9028e0518f5e828b304412c41019152347a07fcd2d19f23422077c51118b6233494040c9969e2f5c51d872516d1011e02380ef00b7498c023805b198a18147a5405b8192016c5cb81ef0439016e07780c90c0207bc07f85c500b6190207fc1ef028a2f52077cbdb06d232f2064d2132419011e93180ff01de0324023810106de31b2064c04701920da44738cb7069a1712064c0c9008e04040758377030326a40968487192503260238cbb019240bc2ab8369036503260f28369196e16dc0648a5c828b0ddc4fa40efa4c603bc65f810186d2011a07fd263008e0dd417f404781de2e5c07f8b81008e2ea424380f703e20402023c0ff17ba2e244bc8145008e1b2c20e8501178a201c5db404797ba4c3c5db92a710661fe4057812d173a2f543358046828b03fc5c4897903e2488a08ec48701ed03fe0f786b512f103be07f80ef245a02345c0410186e625e2077c36f01fe023407780ff14e633f4290860321fa17f468d83531a3a08ac610830b0d5624ec0cd40ff972e0da464140ef998a145c0c8920d0a2e064490940b7816e0a4c14b8f1a816f3b441478ed48147045c7344099a58201f2037c609232a183a00bc37704250056047806f0a9a154421586bb011e19cc47f806f0aa21a6400a80170a9a1adc022c6c91066451c8b380990d9e2694428804501460db44fe40a396c64eb45b7409986d221644c489b110b6064a037c0150d5e1adc8178608802f1abc08d86bb0b8a0da4664921910ed005635d80150d6e21fc1db81f903ce272a00ac6b70d7621fc33986810772040400a801701320bdc889854f064e01bc37985490c8e051204cc017002a1adc35d80a3000240bc04786af0d761adc34c854f0a9a154404c80b718821b24419925110ee03bc481836909d903be07e8487186a373461940b781fe30f42438c5e8133154435b8099048a064c35b85510d7609f40d640998aa2153c04783cd09861f9a00bc0150d6e1aec05180010772040435786730da6005c0f786db0a9e02640f9811c813302dc11c81b903ba1a3c12280991fc901be2c88c36802f1aec357891f0b8a2d4c1b48c12802b07f400b81f30d6e1abc00a83b90ce61b4c36d86090ac21bcc35b86bb10fe079c62d847f03de07cc357818104660a94340860f0bae065200bc6bb0d6e00541dc85610de60b34080887f060a191c616401587721abc077806f002a1adc35d86af0146000403783b901de067400b8245121d01be1dc86b70d7603bc0ce87c107721adc35d80a301de067400b81cf0002091403741cf8d761adc1dc80ef033a1f0407b83b90d6e1aec077819d0f824c6a00bc6af0d6e07740e780170dca2f5a0e7c6b70d5e077459286e516350676051819d162e0dd45e5419d8002067450d8375147106761228ad506ea2d3203bc369181a01dc52d4197a32a003a077c1ef03e61abc35b811d0c1e40bc17982890202060411991df0bae1adc35d887f0d5e1a04077824b032b0f4422f82370abd03be8578ff3216a245c024845101de08ea0c0c6af0d6e19fc81785d90c1e0fdc8ca855e823b1abc8da408d8a420642045c283050a03449724087810e0dbc0f08086801707540058196811308ac1e640878302021c3638181023a075c044808d0116199c350869b033a224c45788c12196) (ReplayFast.packedGroup 6 0xa2c71740c784ce236203dc0410bb6003403d871722fe462c20b80c708f23bdc2f78f4c818f0814063404d9c06381c6f687791be1006e00d8e03009a37b2054c00d0d2a083c19b936b1a4608e202bc6950cd208e4006869709ba045c20c8de10f6a294c81e910f00ae1d5c0da8de88037010c0208ee0801b33143188673001a02a407282cb0592063434980a301c20d5c00d8f512676035420040a38ce619ec978400d876e028c0068dfa8147057c211816b1d223d5c7af84dd014500360f783b70db21a5434b800d1db24b4411c8669207a38dc1449301038a1e0c0d48eb6801b07f41da83b7001a1b64339867b0d261a5c0668f5f123a05bc0b18f551eae07147488349077a11ac07981050366283400085db2119033634a86930d2e043c3eb8645045634bc6cf40a9a246006c99d400d801a053c33d80dd001a029e1db83b51871020634a869304720332006c695010208e408080fb01ba003434986970cf2029c060868f0b8a1a6c054928103fa15848cb81488183030476c40a78d2a1a4c288861081030034053808109a619e4160851101ad020605380810c6203ec34a86930a2203bc38d82790e9e050c05788a4814f037434a8693014d020606e86950d26029c06e8111037218c400680fb0b8a040434a86790a2203bc940936b0ac22f4c8ba864b0c4a0202088c0dd0b8a040407d800d05ba1a5433b8d3723b6188486e811116a60e1c5b641118b8a1a541b492d71991040606e86310202003417982f9022604442e286951995044e33987ac81df037400686770ce619e40a680ee82231a4c60240c189a61a5434986790c220b04288815b0181040606e86950d2608e4080868f076e3b62080c6950d2e02342e292c281f70034071c5fb1989037607180dd01c2006c00686770cf20b2c07d827923b63b243ef8dc481c70374070801b120a4f5c339818d01ba1a4c1ab853b1ea10386070869306ae1a5434b82391db21a3c0ae80e3011a0e9c06783831ea1038668b80e081bb19ec06e82cb05923dd206ec0dd0036448a06ec67903a23b22006c6950d26003430440d58ce619ec16580d481131a4c044811a801b003426986950ce61a4c33c860d084613cc06bc15902ca028a06ac3470031003634a801b01ae08e406a800d0d26198406e81dd0d1e3b3477885e31dc5037600d85c50d2a2b1a06bc0d5001a006c34a869304720d5c9f480011db2098c50b40d58d2a1a4c33c81d10c190036164801b04ba003433d881d184502e624b85650982290a046c08d01050116022882e811b023405c80d1823a0212046c0b9010a04b400a808d00ba375c243808e817302140468015235612d405c40bd81fa373c8d58bcf011d02e68d58dcf15621cc41e98aad011f044409f408d83e2020a042c0151011020e00a911c80ef14742124073802a0062037c0f7090e04fa023c36f06d2319c243805c808b12143df4027811a3312012c5fd198900560fe8045008e005401285f7084601ba012c045004e017c361860f008a009c0238ed3113616f40a0808305f22c8c1574015802a01cc0228027004a003c11980b9011e17dc1fb887f0d46146411b85bf00ed01ce0238045004e00540128085001d00560398045004e017c00a836901d60ddc05e86e5030232f205ec0eb008a009c02f8851195e0fbc2438c9080e701cc04792ed0d9220ec3ae80f7002a02f45b3936316d102f600a8045004e03dc02f809b090e02f44d2836d10a221144bc40bd808a00541f78ba7174a4bac31f40778d2a1b4c09983f70d22044c266407389f2011c022802702f201dc03785f701a901be022802700ee003c45a93cf0172023c02f869500de1a2c2e0889d05520bcc0398cc080ef011c05c808f008a009c34a8233046a0b449e485f710fe174c256831b261200e2023c0d7076a011a039c2f9072e165c06e404f991e0da45d2404781ae0114013902f008e003c15482af08b60402023c045004e08cc05c902f008e06ec16882aa808f005406b83b3004e0114119808f009e0e641cb837b00be1b0c08c8d1f055614ac574802500e6011c291935914ad011e36e85f7008e1b2c06891471062158c3c8807900ee02f2039c59506c201cc307411981ae13e40138045046a08cc7538399072e02e404781791a3e0aac574859501b9035e05c8027002a1bc40f784890196158406891470a022692068cf27228d02e600a86dd008e1ae40f791470dca2142037c6c300de003a047c3950d76005424490cb072a0d448a0842926ad01ce1f990ab0a22057c212404583de01cc022808f008a07f400a81e70b35023e28880d6810305c45014073808a02e436187070c21005600a802700e600542e281ef097501162e284ba802b048404786c3002a01142918601011e486409b914710ee121c0b38004808b242c3e18081008a153c1f784ea808b011400740818d720202022c6b90d2a3b1c3cc81192269005634a801512161f0c0cc858d131601140078ec702321e62022c3ef024900560e985f70c0240bc34a817911d2023c090854f002a0e54624804510ed00562a7869511d200543778cc101a20b4c1668d4d1381074e34a88e91f4905d6003860e82cf0db41bb8b62826f1a5447f41218a9a40ba08ec05f1389042602984e081ab042476988ca81931cec5ae405f8c02017c0178fa4818b0b4c8db865880bf)))) (q (q (ReplayFast.packedGroup 6 0xad4132819080070044004800d0cc6188434a86930d2e005c00180890bde397c15480550d1e02340678f8909c63cf41338e0680ab3bb42718ee28007003433186210cb61b64349869701c6008c0018a91148e077435485b50be22a145578273100a1a0c2f3841309c63d2477682b5045a1e22001c00d0cc6188407180230d2e023416386c510721d540018a8f152616d47c484e30bcd000e00686950d2e023407182c70cc61884349860d004604a402a85c30006003434b808d058e1b1441992510cc6188436c8693021a111488c82a907a6031422e40558d2e023400686630c421a4c02a810d088a1e7c54192d5150d015600686630007147400140238d2a1a4c34b8aa5147e0234553837725aa251c0f88aa0802f002407186930022003434a8697002e2a6454d8a3915120234163837716c2250c53f83750f3e286a00bc00d0d261a5430680670022022472f82a9002e107c0118ded1dda3b547688ee31dc203cc0e4846d0b96479c40140238d2a015200bc00d07110046004800d0db219cc34986970cf213e42d88023027a13c469f85fb0fae033400b8ed91dda3b5404481c909b237bc72f83330afa11b407a80111dc5005e27c86730cf2008c09e84f10d2e1b642d88693001a34fc08786950472187421281cd1df2101405780168077003401d4023801a008c01dc0f301ea37da011c03b00ae008c3e5921b1f5201ec0b681611ca501ee36c8e9102ae071202bcea502c23d8a01dcde502c237ea011c5a708da002432d84908013008c00693cd0bb6002401d80571bee3c6c77b80f300fa3d6202bc03b00124f34011808700f6015a03ed18b017d01ee079800d0d2a08e4691820300420aac30e86690bb601f438b918b049201ea02bc009001a1a5404382391a46080c155803b279a176c0118df104921da494280a8807700249e685db0046003434a8693011208e4155803b012e37ec308805707a64faa02bce03083e298c7038e0f1c160f0402b81611bc9025e00686950472348c01082ab0c3a19a4079826500f7176c03d8f031ada1c5c8bf80bb1e0d01ee34a869714c63be47838f0b015e4bbc09d928500f6397201dc009001a1a5401180890472348c01082ab0c3a19a49e685db0d2e37dc079803b1e763cf45318ef91e8202bc977813b250a399403dc7211f5100ee2ed800d112e3cf2004c00d0d2a01ec11c821124ea0a2450e8061001237dc71980971e750026004807b04222874030869504720a2493a8023007609947158f03012f1144756403b80f649d407a8211143a018401d869504720a2434980c0801301ec93a8211143a018401d869504720a249e680230d26025c07a800901833774701891708a208ec70340098bb60024781821f1ef500262ed80090e2e1c648bf92150176245c7204097801a37dc7198f3b0dce002203dc00d010e3b540118ef71bee0104079869301120f349e685db0d2e01ec144887d043608c438b871922fe462c3848f01045e1d141858a911e7a0cbc05d81850d5a12541e2886e810f008c04493cd0bb6003404380971be24eec3b4807b250a0abc054ce0726ee02ec0c14097a79a008c04480870bb60034079809700f60abc783887d0e2e45fc97780bb1e16298c7814097a79a008c04480870082176c9dd918b0e2e0e32043c5db0046021a044c089012e37b41328ecc812f099c4304089801a37dc76a82631ded01ee9e685db0d2a1a4c011800d079a01ec6fb8ed51dee03cc10d887d0d1e1a8438b90f123163c0203dc5db0cba01ec043cded1d9a087c771407b81ea1a5434986970d1e023406790dd22ea0adc23681cb035a37c402081da80471a54349860900461a54349807b0472021c6f685ef1c2e197408d83cd031e089c594408780f6008c04385ef198a1a4c34a88090472176c20f80890cba3bc47cf826700821a3c04b8f9309fa0cba04bc697256e28da044c3cd04ce3bac06086930d2e07f457240878d2a01ec40483ab0472008c2f7801b01e6176c0438f931f0a3bc405d8d51018d021e34982b90cba046c1e682671dc63b8405d87b70f0e0dd4176407b8512008c2ed800d0d2a1a4c33c807b0bde184470b865d023637ec04380d5083e37b41548e0f01124dac6e583371d1205e2043c65d0572381c07a8e0301761edc3c3836f05d901ee011869500ca01ec2f78f930cba0f341338f571dc603540df919f01523dec7208f6d1d3611440e381d680f717bc01185db0d2a1a4c308807b084a11ac07985db02f628347aa407b801a035415782a914c601ec7788f990082031c6a892ee80f74dac15c865d079a099c7738ed903160fac19b8edd038e3a0a011c5db001a37dc2f780f31e7a3d3406180971c66008c154936b1e660fac19b8f371d1a0b140e380870316035c79d4023801a176c6fb8f3d0bde3d3404b8e3301e6030c76a937f0d2a1a4c34b88090d1e02340dc80cf089201ec4568f3b14c63d0497787150f623c6c904802280f700346fb80411e7a331407985db00f6107c79d83bd01761ec4942872d0e420f84114807480f700346fb8f3d198a1a542ed842514c63d0497783c10f6201ec774850d1a8610ca04bc00d01e6030c76a86950d26025c15788090d1e06e4224829b1d59030e00686950d26035406181bf04723cec01d8e330512070206bca631e81035603080c2816f003405b8e331c4e) (q (ReplayFast.packedGroup 6 0xe61a885c3015a2a5c15783b526ad00a60018351005200ae18c933e8053000c014814f0d821b0c01c84ab137e13ca014ceaf001300640048003008200a42b0892d001a11ec029883324a20434015856512d22b445898127124900ae086893d12bd00a600c800300a620ec3ae804108f60434015893d0052267a015c95b12be00a628085a880331fd4001400980061fd404640038082000c0fe802a800701040018cc50052008c0344003998a14440208311011a000c004801900862eec5a98bf10d42465c2b08565001a12a49408beb011a2fc451f883d16d9010e0208311132e0104188800300120064662851113ce02348e8869b232e0ddc2b08565128e0034254928113fe20f44d6400986220024612404183de01044208dce808307bc897804301f20102024c08d09f2302c744404383e203f2020c1ef225e02347938561029e1b04662851114aa00342b28980801719748e340018002002a01fc00102f900f600083ca80770004474403780021ea2018c0012225008e28c83f10626047a00dc0010db500662e28438802f000417d825b11d2003600b800d0f79005e1b3836f16d100360f7800c802317dc662400d801a0da48fc400d93520ddc5b44009864200aa001c3111be9000600181770001000e0d280018012003433180030002077c37582d9075219e400d81d119890006000801b006e19ec34980111eea0152008c00d00023cdc01b8eff056a37fc07880110012196c1d5809905dd000600d8009006224bc32480010036000c0068d7b10cd000601880030036163400c84d3002e00dc006867b0d263dd49f4835701e63ccc75b80011eae3d6c23482b70386008a018c01b006e19ec7ba801b001a19cc33c8057077205ec0b084f280371b6433c80170036151c0018009001a198c2408cc50ce6440c0d085ad0c9210943ed819e8037000c004800d0cc6120404a801b00621924375859301ce2ba40068017006e1a4c05181f927d20d5c7998f511d6e00047ab8e37056e070c132846b0a7100c6004800d0cc6331401b85fb018a109c31080030d2a00ec01885ad084a0f4c53183f50556101404480b71442234c512403b80060024006866309024d12018c01b198a005c33c810700ed006e0018009001a198c24081a10033109c0018009001a198c2408621006e1a543498697011a2acc30e91f301120aa45528aaf0d1e0f5a00bc00300120034339809103b2005c23e853f0036298c00c803102964c0c89d92368037006400180170a7e11f453281468033000c00b853f0ce619e402d81d509e5005e0018037198a1584004800d007a00fc02180890036198c07984250c4201d4390873f002e0a2400c80410092134c174803b1dc5012600184810d2e38fc046817b0101006601e8019007e00dc0218089003603cc03a87210e7e005c14486d908ba022a021c019001200343368662807f006436c86950d2e010c01b808907a600641368009198a17ec001800d0d2e198c3108481007e02340854041806e0224004865b001a3d047858ee71c8a0ad402082971e3100f600c803704da002466285fb0006003436c86950d2e00f41e986630c421204085808d007e0224021c61d24ea118477c403f8d2a1a4c5578775154900f60048cc50d2600dc2fd8e0b00061b6434b8e03007a02240268e170902042c22e808d08962a1201ece07001a37dc34a869324ea08e46ee828901da0124507844f0475006600181d9001a1b6434a867900ce188400c803d047219a4155914f0362068a01ec0030ac200346f682a90075006600c800303b200f401b8089001a0aa450a403d801a1b6434a86970cf2018430e82390cd2101477c80af0346453a00cc0650012331401b85fb0006019c02881d90cb600f40798425007e00647838f031dfe3c2c23582b70896067400081c702d23a1a00cc0370012196c339867b0d26099415a838d0e3e1e1c17783ab06724d3400c403f998a109400480370bf6000c03380510cb6003479e8f3b1e6e3c6c7a08ef708d60aec225819d1e66071c0b48e8c807b00fc021803d1ce23b5c71e406780120034331405b8a22331202bc6950d2610044208380806f331400185610012196c00686950d2e198c2fd84430c42330c6f78e5f0552008401b803b1bda3b5477180f31da23b64032846b05660cdc1998e831dba071c2e5819d2436112420693e080771a5434986970d1e023401d405586ae3d4201dd175019d005e004865b001a005c79d8dbb1e05005e07980090cb6005c6dd8a411e15008e13281e08023003477f82651e6d000e001801100120034331865b0db219e4662802300ca03cc01d8ea51d4611b420f8e9b1d2e35b438b872122fe1cfc40184911482114c2b185670ad23a7c228805b033611fc70f85430562378a01dc163002205847af4023800600446f281631c1d005e004865b001a37dc06d8f40800704f47c88011001200343318695000608e4221801700461a4c42440238d2a21cc09e86210d2e02340118b391082014c00688390ea2368a011c6730cf60dec1a78840802f003400486630d2a000c11c828908860044310865b0d261a5c00b8e131e923e3c78982b508d6099410f87890076177c01185f1152100ee34a8697011a1a7c36288330ff245d45498473154d005e03381c909c6002432d800d1e7a381c783803b08da) (ReplayFast.packedGroup 6 0xe40108017002a00240008319006a007c01680330daa15447f884b100da11f4427803f03c61682000c015001200e40d38021005e014c41992510756005c001800d0022002c09680fd007601044928a4300960004023400b998a003400a802100a620cc3ca9251002e11545788a95092e1a6c00781970b6602e441680f7061a03aa004c1a7002a0084017805310721d54419925100720eac00b800300920034008800908aa002c5788a4300960006029883324a2290c24b88311aee1e5400080fd0076231c2b2844b25be0112004c64f001a069c02988311aee0eac096800f01fa00ec00482dd1d4e10241dd80428013014c41c8711090e197c5d986290011004600880168077026c07e836919b600ec6504049802a00840178017000600440248d8b15e236341c593070df901262a8818900a620c46bb883322ce04b40078233046a102407e84af0092026c3d083a506d21e3466740498776014c32788311aee010e0218047890e2eca021c69b0ad6010c42986290c4a0da466640438d3642f4878917525aa331421182e705be15b435e90b71f2a0652020cabf1786121c45c803d87160022005d25108aa12f4335866715e2362c6c680e907161b3c005831e805f00e400b805f002a00bc4e0403b8a02014c4188d7710661e549288321225a46ec7979007120100e601c89c5002d00e601080171012375c88e812d00de04b40234037802a128a014c62305c500860fe81728033153436a8c4b002f005c00084ba802f07bc00b40158106006400a81f100b90066039808d002a02140658021006e0064014836706de379c6eb403781a20082014c08d010a032c00a8073004200646eb80151b660da44104021802a005e0008dce8007000400b83b1002e130c0108029011a1b0c01b80b500060f3201bc0030c020f32001c003002e0da442640298042005c00186c306d229645368036802f005c0148023198900a601480170d8625f453683cd1456000a014c001147d005e0008a3f000600a451a8017006f121c1e64017811a292400185a5188644cc4188d7712b224e49958017142900a64ac8939004304b450a401980461b0c0ba40138c023312001d32b000603dc51781f70611000e995836900c6130a000c84100a620cc3fc80010006004c2e1400380321a1c42180028033210400080290b86000c09a80210006000401485c30032014c41987f926aa0f4c49881310d9d00a600c805310661fe400182230b9e0f4c964911c8043014c41987f90b9e0f4c0018e7b0032028413f8cdd138d006602988330ff2000c00081b90446173c1e9801926aa0284091827e8033014c41987f9000206e4009c2230051000e42085c700a620cc3fc92510032004c01081af01be054418e800316cd00860108001011d008600c8053106649443fc8021035e0f6412781510cca0c7404f4021800206e4000805310661fe400982230679004e00c801300a620c46bb883322ce000401080370d3600e401d836719ee363c1ac833080770d9c67a403980a620cc1ec812f013d00de010808d1a720084000808d00a620cc3fc85c712620d9c07f4021963a014c41987f9000201aa00cc0190002013a00cc9a5002646ac55f81f7090e3942009c05310661fe400c82231cf6004c26840198002170c0f880010026171c05e4013800206e400981ef1349004e111800100a620cc6628f5d07b21fe42fd8dd3001332541b48bac80033314009801900260024000884100a620cc3fc803680330064004c0011082014c41c800906022dc2009c8410002004c02988330ff2008401c91cf16e100e60008023011a004c420805310661fe400485c7129239ec6ed835e806f39ec4e340299cf62dc2010c0010026210402988330ff20f341158e7b11610066000810300250006009884100a620cc3fc80090aba02bc1b48001037a00641118e7b0036034c87d40198aba02bc0de801b04821c02000c02300262104029883324a2171c09181f103de00041b78d5927aa46aa009c84100a620e400486cf00260c0400988410d9e002404d8ddb002a014c367800910661fe449883d30142088c8b385b71bd60882009c84100a620cc3fc80a10446459c36780090b6e24c41e98deb2239002601488090b8a014c41987f9002a171c73d80cf1012171402988330ff239ec111893107a6459c0dc8013021a0dd473e8009107d004e010800d1012171402988330ff239ec00c88311aee1e5400a85c727360db47d0803701fa0da479791bb142246cc1ad801312020d1201bc1f71011008601d89c0803320242e28053106235dc41991670ff20c8400a83ab0032008401485b71cf6088c0dc929d0d3618948a183311b1e4c842b081cb0416109c33884930a4e4e8c006402980321bf2010c01915ee0da404d401990121714029883306ea1fe432680a08013109c1378a2e800701044e480018052000c0a786c10042016c01c80010e6613ca000c3b503ce002400c8003029e134c19d803d204e426c79f85ef006e42cc00090bd20820ae423c8e2c807b094c19d814f0d82012466280d909ea120409c807f084a223c0bf83f5007900e60a788c922d500a6001804101490026004802180824472004c0090006053c020835103f200a401083171946029c72f83ad01620aba014c00306a200240a780410d8600a401c89bf04ad))) (q (ReplayFast.packedGroup 5 0xdbc0124027804e18cc367402786de18cc31480050065006e1b480268017010400584cb0d0e006a016c177005901060b6802c80330064016403b8082121c01d402d805a00be00f8cc4805b0124017402586d200b2008c01117bd0006012800080a700446e740518022375a027c011101101360088980809749fc000404989ca0002023d127000101163598000808700446ac404180222dea01fc01112dd00f60088b86807700445c54039802228c201bc011170900d60088b8e8067004469a403180222d12017c6d1000100b60088c06805700445af4029802231c2013c01118ed008e0088c72803f1484000401d8c06000200cc3530001005e008932a802b004488e4013a35600460138000801f0014305400d8bfa0002005c55b00e20002004c6ab2251001e2ae8030800b00043028cc4800716340064001800207bc00140018002485a001c8a50003000400b8003000a1fd400340038002006400b800100161b0c536800d000a005c000800b0042014c07e88311aee0054001800f025a1b94004400f95e23cbc429836906ea47dc007400981fa00241b487f500f232bc659838b1959002e0058f250001002e01b800d000a014c41d875d000200843fa817918ba03f2002c0010072008400b80150006331401180110016017c014836903de0ddc00280ea8017005c0008cc51ae600540088017198a000c300800a801f1f8c36740018022000400b80150006003c00e8013021220c43c08b351aee007c68a8b30803f350c3128af302562b6a00ec00f003e005c0968193054d003e00f8015000200e400b8003001e017c0968877003a2dc2007d2f50026042441c88310eaa1e44016802f001e00ac56f85e5167d00be59b8b3b15ba43fc57a402d805a0dac66a930719b100b608488390eaa4bd40078d9906d600b200fc0150002008400b80030026007a015cafb030e2b4a00fc02906d203ac017801f005500be0178c18803f007c476402f821220e43aa802b005e23b43d0402f803e00b60c38cda805723cc66740298d8603dc08d86cf090e2eb400fc38b10b602ca00ec38b10b60322007c0290716241a005caf11b1a258c1c5840e8003005400084a30006005400b802f0002002c43b8b71071600740c940058ca20012005c6c302361b3c251838b003a0a9a000c03906a20002004c6c302361b3c243803d1765000600084f902f20024254939c8013005c0108001001202ac00782350015002600b80210002007c0bc84f902aa002200fccc50b82065c119800b81fa140422a4009800205e400b8021198a17dc00480150072051488681530b3e053c36084e706950026019802a8003) (q (ReplayFast.packedGroup 4 0xda4014400786de000a002c00b0026000c0028019004900160018005003e005c2da89d7048a125400385cd0fee0dbc02180450355001e4eb84950932126c122822b0d560c2c2da83dd096e482c3b7827f0f1601943b58793100a09a4004935d065a073c31385eb01e2472c0e3820d08f21c3a002c5db0b8e003a001c017198a0074029804f000a014400186cf000e024c00a40078016001c00186cf0c4a16dc01391311046459c30b8427066209b400288250ef6281c11283670dba0a240178341001a193c01088270c723da429b838504c61db494887b70fe200b41ea4021801606da003c003004e1b3c31289311d1e44c2001c027198a00341b38b6f004e000c172803100563c8440087f90ec2208c8988621008e0dec1d740038016009c1b98367198a0014018802101ee0064015800d177e02745ac887717ea1aac02c80071e4218845d787f70ffe011c02587e10f221d641bd856121aa0ca41958bcd0ea619bc2968002806300ac0028cc5001a009c6018bf91e421fe441191310c461b3a015c04d0056404c013402b804e001c01583d9022900ae0058012804f009c01080f7000a00ec003803f06da00aa000c0010c15009e01a8033004e000401e4027806e00e401380190062189c40587130bca00aa019c01d1989002e708800a804b) (ReplayFast.packedGroup 1 0x3300060dbc0018001000a038c00d4005800a0042000c003000a0da4000800d0045000632d8000800b001c01980050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39244 : (runProg 6 (evenMask 217) (s39244,get4 s39244 0) p39244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h76 h80 h84 h90 h93 h99 h104 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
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
  have good : Claims4 f s39244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,Z7146,(R u1 Z3 1)⟩,⟨(R u80 Z808 80),(R Z5043 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1757,(R Z5415 u90 90),Z1757,Z1757⟩,⟨(R u116 Z2704 116),Z5996,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4184 u84 84),(R Z7596 u28 28),(R u76 Z185 76)⟩,⟨(R Z1072 u117 117),(R Z5140 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5523 u36 36) u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6172,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4432,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1229 u84 84),Z5240,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,Z5611,Z2254,Z2254⟩,⟨Z3322,Z6416,Z3322,Z3322⟩⟩,⟨⟨Z599,(R (R Z4948 u90 90) u117 117),Z599,Z599⟩,⟨Z1557,(R Z5344 u90 90),Z1557,Z1557⟩,⟨Z2432,Z5782,Z2432,Z2432⟩,⟨Z3545,Z6614,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3826,Z7245,(R u65 Z22 65)⟩,⟨Z859,(R Z5067 u84 84),Z859,Z859⟩,⟨(R u116 Z1860 116),Z5435,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2825,Z6036,Z2825,Z2825⟩⟩,⟨⟨Z271,(R Z4263 u90 90),Z7711,Z271⟩,⟨Z1105,(R Z5172 u84 84),Z1105,Z1105⟩,⟨(R u121 Z2112 121),(R Z5548 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),Z6212,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4640,Z436,Z436⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨(R u76 Z2288 76),Z5629,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3359,(R Z6456 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4967 u36 36) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1601 u93 93),(R (R Z5361 u36 36) u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2452,Z5810,Z2452,Z2452⟩,⟨Z3616,Z6700,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z7358 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z5464,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2856,(R Z6074 u99 99),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z311 7),(R Z4311 u90 90),Z7775,(R u7 Z311 7)⟩,⟨(R u7 Z1146 7),(R Z5199 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,(R Z5565 u93 93),Z2164,Z2164⟩,⟨(R u121 Z3060 121),(R Z6268 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4911 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,Z5312,Z1385,Z1385⟩,⟨Z2342,(R Z5665 u36 36),Z2342,Z2342⟩,⟨Z3420,Z6510,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z716 7),Z4984,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5380 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z5845,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,(R Z6844 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4066 u93 93),(R Z7527 u28 28),(R u65 Z71 65)⟩,⟨Z971,(R (R Z5109 u84 84) u93 93),Z971,Z971⟩,⟨(R (R Z1974 u104 104) u118 118),Z5507,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u116 Z2911 116),Z6122,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4379 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,Z5220,Z1193,Z1193⟩,⟨Z2206,(R Z5588 u36 36),Z2206,Z2206⟩,⟨(R (R Z3232 u61 61) u64 64),Z6370,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4931,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1458,(R (R (R Z5328 u36 36) u90 90) u93 93),Z1458,Z1458⟩,⟨Z2401,Z5717,Z2401,Z2401⟩,⟨Z3500,(R Z6556 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5008 u117 117),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1735 u36 36),(R Z5397 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2630,Z5958,Z2630,Z2630⟩,⟨Z3733,Z6898,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3789,Z7177,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5050,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z5420 u93 93),Z1761,Z1761⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6004 u99 99),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4200 u93 93),Z7627,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5148 u84 84),Z1076,Z1076⟩,⟨(R u40 Z2046 40),(R (R Z5529 u36 36) u93 93),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u121 Z2960 121),Z6184,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4464,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5246,Z1235,Z1235⟩,⟨Z2270,Z5616,Z2270,Z2270⟩,⟨Z3327,(R Z6424 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z609,(R Z4952 u93 93),Z609,Z609⟩,⟨Z1569,(R (R Z5348 u90 90) u117 117),Z1569,Z1569⟩,⟨Z2437,Z5787,Z2437,Z2437⟩,⟨Z3551,(R Z6632 u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7254 u28 28),(R u65 Z26 65)⟩,⟨Z877,(R Z5071 u84 84),Z877,Z877⟩,⟨Z1876,(R Z5439 u117 117),Z1876,Z1876⟩,⟨Z2830,Z6048,Z2830,Z2830⟩⟩,⟨⟨Z290,(R Z4269 u90 90),(R Z7733 u28 28),Z290⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5184 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),(R Z5553 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),Z6230,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4691,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1362 u28 28),Z5300,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,(R Z5634 u117 117),Z2310,Z2310⟩,⟨Z3378,Z6472,Z3378,Z3378⟩⟩,⟨⟨Z657,(R Z4971 u93 93),Z657,Z657⟩,⟨(R Z1605 u93 93),(R Z5365 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5816,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3633,(R Z6796 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R Z7491 u28 28),(R u1 Z42 1)⟩,⟨Z940,(R (R Z5087 u84 84) u90 90),Z940,Z940⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,⟨Z2860,Z6086,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z317 7),Z4338,(R Z7802 u99 99),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5203 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2183,(R Z5574 u93 93),Z2183,Z2183⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6284,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4917 u84 84) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1390,(R Z5316 u90 90),Z1390,Z1390⟩,⟨Z2347,(R Z5673 u36 36),Z2347,Z2347⟩,⟨Z3427,Z6522,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4988,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5384 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5852,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3690,Z6884,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,Z7554,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5113 u84 84) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5511 u93 93),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2941 57),(R Z6130 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,(R Z4394 u93 93),Z334,Z334⟩,⟨Z1203,(R Z5224 u93 93),Z1203,Z1203⟩,⟨Z2213,(R Z5593 u36 36),Z2213,Z2213⟩,⟨Z3256,Z6380,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z582 76),Z4936,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5332 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2408,Z5755,Z2408,Z2408⟩,⟨Z3506,(R Z6568 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5016,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1741,(R Z5401 u90 90),Z1741,Z1741⟩,⟨(R Z2635 u52 52),Z5966,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3739,(R Z6961 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R Z7217 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5057 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,(R Z5424 u93 93),Z1779,Z1779⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6016,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4251,(R Z7649 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5155 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5533 u93 93),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u121 Z2964 121),(R Z6194 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5275,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2277 76),(R Z5621 u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3335,Z6436,Z3335,Z3335⟩⟩,⟨⟨Z620,Z4956,Z620,Z620⟩,⟨Z1579,(R (R Z5352 u36 36) u90 90),Z1579,Z1579⟩,⟨Z2441,Z5794,Z2441,Z2441⟩,⟨Z3572,(R Z6644 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z7264,(R u65 Z30 65)⟩,⟨Z887,(R (R Z5075 u84 84) u90 90),Z887,Z887⟩,⟨Z1893,(R Z5446 u36 36),Z1893,Z1893⟩,⟨Z2834,Z6056,Z2834,Z2834⟩⟩,⟨⟨Z294,(R Z4286 u90 90),(R Z7747 u28 28),Z294⟩,⟨Z1129,(R (R Z5189 u84 84) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z5557 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z6244,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,(R Z4712 u117 117),Z473,Z473⟩,⟨Z1369,Z5304,Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),Z5644,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,Z6492,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4975 u93 93) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1637,(R Z5371 u90 90),Z1637,Z1637⟩,⟨(R (R Z2501 u104 104) u128 128),Z5829,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3644,(R Z6808 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,Z7503,(R u65 Z63 65)⟩,⟨Z954,(R Z5096 u84 84),Z954,Z954⟩,⟨(R u40 Z1937 40),Z5487,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2873 u117 117),Z6100,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4352,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5207 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2188,(R Z5579 u93 93),Z2188,Z2188⟩,⟨(R Z3120 u128 128),Z6354,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z535,Z4922,Z535,Z535⟩,⟨(R u76 Z1426 76),(R Z5320 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2384 126),(R Z5685 u36 36),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,(R Z6534 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4992 u36 36),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1706 u99 99),(R Z5389 u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 Z2589 116),Z5866,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3708,Z6889,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4124 u84 84),Z7582,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R Z5117 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z5515 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6138,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4407 u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1208,(R Z5229 u93 93),Z1208,Z1208⟩,⟨Z2238,Z5601,Z2238,Z2238⟩,⟨(R Z3260 u128 128),Z6398,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4940 u36 36) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2415,Z5767,Z2415,Z2415⟩,⟨Z3515,Z6580,Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5027,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1749,(R Z5407 u90 90),Z1749,Z1749⟩,⟨(R u116 Z2648 116),Z5978,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3760,(R Z6997 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,Z7237,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5063 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u36 36),(R Z5428 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6028,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R (R Z4259 u90 90) u93 93),Z7684,Z267⟩,⟨(R u30 Z1090 30),(R Z5159 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2091 57),(R Z5541 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,Z6204,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R Z4608 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5284,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2283 76),Z5625,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3352,Z6448,Z3352,Z3352⟩⟩,⟨⟨Z629,Z4961,Z629,Z629⟩,⟨Z1589,(R (R Z5356 u36 36) u90 90),Z1589,Z1589⟩,⟨Z2448,Z5800,Z2448,Z2448⟩,⟨Z3609,Z6670,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,Z7291,(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5079 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1899,Z5459,Z1899,Z1899⟩,⟨Z2848,(R Z6064 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z298,(R Z4296 u90 90),(R Z7755 u28 28),Z298⟩,⟨(R u7 Z1139 7),(R Z5195 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R Z5561 u93 93),Z2151,Z2151⟩,⟨(R u121 Z3056 121),(R Z6256 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z484,(R (R Z4905 u84 84) u90 90),Z484,Z484⟩,⟨Z1376,(R Z5308 u117 117),Z1376,Z1376⟩,⟨Z2330,(R Z5649 u117 117),Z2330,Z2330⟩,⟨Z3412,Z6500,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z689 80),(R Z4979 u36 36),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5375 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z5836,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z6829 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4057 u90 90),Z7518,(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R (R Z5104 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,Z5500,Z1959,Z1959⟩,⟨(R Z2877 u117 117),Z6108,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4370 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5216,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R (R Z5583 u93 93) u117 117),Z2196,Z2196⟩,⟨(R u126 Z3205 126),(R Z6362 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4926,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u30 Z1449 30),(R Z5324 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2391 126),(R Z5696 u36 36),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3477,(R (R Z6544 u28 28) u99 99),Z3477,Z3477⟩⟩,⟨⟨(R u71 Z746 71),(R Z4999 u36 36),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R (R Z5393 u90 90) u117 117),Z1729,Z1729⟩,⟨(R Z2611 u118 118),(R Z5871 u117 117),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3725,Z6893,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4150 u84 84),(R (R Z7590 u28 28) u99 99),(R Z164 u36 36)⟩,⟨Z1047,(R Z5124 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R Z5519 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6154,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4416 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1222,(R Z5233 u93 93),Z1222,Z1222⟩,⟨Z2242,Z5607,Z2242,Z2242⟩,⟨Z3318,Z6408,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4944 u90 90),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5340 u36 36) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2427,Z5773,Z2427,Z2427⟩,⟨Z3522,Z6600,Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5037,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1753,(R Z5411 u90 90),Z1753,Z1753⟩,⟨(R u116 Z2697 116),Z5988,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3776,Z7091,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R Z7157 u99 99),(R u1 Z4 1)⟩,⟨Z811,Z5044,Z811,Z811⟩,⟨Z1758,(R Z5416 u90 90),Z1758,Z1758⟩,⟨(R u116 Z2706 116),Z5998,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4191 u90 90),(R Z7598 u99 99),(R Z190 u84 84)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5141 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5524 u36 36) u93 93),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2957 121),Z6178,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4438,Z387,Z387⟩,⟨(R Z1230 u84 84),Z5241,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5612,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3323,Z6418,Z3323,Z3323⟩⟩,⟨⟨Z602,(R Z4949 u90 90),Z602,Z602⟩,⟨Z1560,(R Z5345 u90 90),Z1560,Z1560⟩,⟨Z2433,(R Z5783 u117 117),Z2433,Z2433⟩,⟨Z3546,Z6620,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3827,(R Z7249 u28 28),(R u65 Z23 65)⟩,⟨Z864,(R Z5068 u84 84),Z864,Z864⟩,⟨(R u116 Z1864 116),Z5436,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2826,Z6038,Z2826,Z2826⟩⟩,⟨⟨Z287,(R Z4264 u90 90),(R Z7714 u99 99),Z287⟩,⟨Z1108,(R Z5176 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R Z5550 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z6218,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,Z4644,Z440,Z440⟩,⟨Z1352,Z5292,Z1352,Z1352⟩,⟨Z2289,Z5631,Z2289,Z2289⟩,⟨Z3372,Z6460,Z3372,Z3372⟩⟩,⟨⟨(R Z650 u93 93),(R Z4968 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1602 u93 93),(R (R Z5362 u36 36) u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2453,(R Z5813 u117 117),Z2453,Z2453⟩,⟨Z3619,Z6706,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R Z7359 u28 28),(R u1 Z39 1)⟩,⟨Z917,(R (R (R Z5084 u84 84) u90 90) u117 117),Z917,Z917⟩,⟨(R Z1921 u117 117),Z5466,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2857,(R Z6076 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z314 7),(R Z4315 u93 93),(R Z7781 u99 99),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5200 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2167,(R Z5567 u93 93),Z2167,Z2167⟩,⟨Z3071,Z6272,Z3071,Z3071⟩⟩,⟨⟨(R Z517 u12 12),(R Z4912 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1386,(R (R Z5313 u90 90) u93 93),Z1386,Z1386⟩,⟨Z2344,(R Z5670 u36 36),Z2344,Z2344⟩,⟨Z3422,Z6512,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),Z4985,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R Z5381 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z5846,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z6847 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z87,(R Z4067 u93 93),(R Z7528 u28 28),Z87⟩,⟨Z973,(R (R Z5110 u84 84) u93 93),Z973,Z973⟩,⟨(R Z1975 u118 118),Z5508,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6124,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4383 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,Z5221,Z1195,Z1195⟩,⟨Z2207,(R Z5589 u36 36),Z2207,Z2207⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6374 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4933 u117 117),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1461,(R (R Z5329 u90 90) u93 93),Z1461,Z1461⟩,⟨Z2402,Z5731,Z2402,Z2402⟩,⟨Z3501,(R Z6558 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z787 80),Z5012,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1736 u36 36),(R Z5398 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2632,Z5960,Z2632,Z2632⟩,⟨Z3735,Z6900,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3792,Z7179,(R u1 Z9 1)⟩,⟨(R u1 Z828 1),(R Z5051 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1762,(R Z5421 u93 93),Z1762,Z1762⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6006,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4231,Z7639,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5150 u84 84),Z1077,Z1077⟩,⟨(R u40 (R Z2052 u36 36) 40),(R (R Z5530 u36 36) u93 93),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u121 Z2961 121),Z6188,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4500 u36 36) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1239 57),(R Z5256 u36 36),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2272 76),Z5617,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3328,Z6426,Z3328,Z3328⟩⟩,⟨⟨Z612,Z4953,Z612,Z612⟩,⟨Z1574,(R Z5349 u90 90),Z1574,Z1574⟩,⟨Z2438,Z5789,Z2438,Z2438⟩,⟨Z3563,(R Z6638 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R Z7256 u28 28),(R u65 Z27 65)⟩,⟨Z879,(R Z5072 u84 84),Z879,Z879⟩,⟨Z1879,Z5440,Z1879,Z1879⟩,⟨Z2831,Z6050,Z2831,Z2831⟩⟩,⟨⟨Z291,(R Z4275 u90 90),(R Z7737 u28 28),Z291⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5186 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),(R Z5554 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),Z6232,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4700,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5636,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,Z6478,Z3380,Z3380⟩⟩,⟨⟨(R u30 Z658 30),(R Z4972 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1606,(R Z5366 u90 90),Z1606,Z1606⟩,⟨(R u80 Z2484 80),Z5818,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3635,(R Z6799 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,Z7495,(R u1 Z44 1)⟩,⟨Z941,(R (R Z5088 u84 84) u93 93),Z941,Z941⟩,⟨(R u40 Z1925 40),Z5480,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2868,Z6090,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z318 71),Z4340,(R Z7820 u99 99),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R Z5204 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2185,(R Z5576 u93 93),Z2185,Z2185⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6292,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4919 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1391,(R Z5317 u90 90),Z1391,Z1391⟩,⟨(R u126 Z2377 126),(R Z5678 u36 36),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z6524,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),Z4989,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5385 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5860,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3691,Z6885,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5114 u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5512 u93 93),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z2945 57),(R Z6132 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4399 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1205,(R Z5225 u93 93),Z1205,Z1205⟩,⟨Z2222,(R Z5595 u36 36),Z2222,Z2222⟩,⟨Z3257,Z6386,Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4937 u90 90),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5333 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2409,Z5758,Z2409,Z2409⟩,⟨Z3509,Z6572,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z794 80),(R Z5017 u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1743,(R Z5403 u90 90),Z1743,Z1743⟩,⟨(R Z2637 u52 52),Z5968,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3750,Z6978,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,Z7218,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5058 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z5425 u93 93),Z1782,Z1782⟩,⟨Z2735,Z6018,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4255 u90 90),Z7666,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5156 u84 84),Z1082,Z1082⟩,⟨Z2083,(R Z5534 u93 93),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6196 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4554,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),Z5276,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2278 76),Z5622,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3339,Z6438,Z3339,Z3339⟩⟩,⟨⟨Z621,Z4958,Z621,Z621⟩,⟨Z1585,(R (R Z5353 u36 36) u90 90),Z1585,Z1585⟩,⟨Z2443,Z5795,Z2443,Z2443⟩,⟨Z3574,(R Z6650 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z7274 u99 99),(R u65 Z31 65)⟩,⟨Z897,(R (R (R Z5076 u36 36) u84 84) u90 90),Z897,Z897⟩,⟨Z1894,Z5454,Z1894,Z1894⟩,⟨Z2836,Z6058,Z2836,Z2836⟩⟩,⟨⟨Z295,(R Z4291 u90 90),(R (R Z7750 u28 28) u99 99),Z295⟩,⟨(R u7 Z1132 7),(R Z5191 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z5558 u93 93),Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z6248,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4716 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1372,Z5305,Z1372,Z1372⟩,⟨(R Z2321 u61 61),Z5646,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,(R Z6494 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z682 80),(R Z4976 u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u80 Z1638 80),(R Z5372 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2507,Z5831,Z2507,Z2507⟩,⟨Z3645,Z6812,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3903 u84 84),Z7508,(R u65 Z64 65)⟩,⟨Z958,(R Z5101 u84 84),Z958,Z958⟩,⟨(R (R Z1949 u46 46) u54 54),Z5492,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z6102,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4356 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5208 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R Z5580 u93 93),Z2189,Z2189⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6356,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z538,(R Z4923 u93 93),Z538,Z538⟩,⟨(R u76 Z1430 76),(R Z5321 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2386 126),(R Z5686 u36 36),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R Z6536 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4994 u36 36),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1712,(R Z5390 u90 90),Z1712,Z1712⟩,⟨(R u116 Z2590 116),Z5867,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3710,Z6890,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4126 u84 84) u90 90),Z7584,Z141⟩,⟨Z1041,(R Z5119 u84 84),Z1041,Z1041⟩,⟨(R u7 Z1992 7),(R Z5516 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R Z6144 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4408 u93 93) u117 117),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1210,(R Z5230 u93 93),Z1210,Z1210⟩,⟨(R Z2239 u99 99),Z5602,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3261 u128 128),Z6400,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4941 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5337 u90 90) u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2417,Z5768,Z2417,Z2417⟩,⟨Z3517,Z6586,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z798 80),Z5029,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1750,(R (R Z5408 u90 90) u117 117),Z1750,Z1750⟩,⟨(R Z2665 u99 99),Z5980,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3762,(R Z6998 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7238 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5064 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u36 36),(R Z5429 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6030,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R (R Z4260 u90 90) u93 93),(R Z7693 u28 28),Z268⟩,⟨(R u30 Z1093 30),(R Z5163 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2093 57),(R Z5542 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3019 57),(R Z6206 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4616,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5287,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u76 Z2284 76),Z5626,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3353,Z6450,Z3353,Z3353⟩⟩,⟨⟨Z632,(R Z4962 u117 117),Z632,Z632⟩,⟨Z1597,(R (R Z5358 u36 36) u90 90),Z1597,Z1597⟩,⟨Z2449,Z5801,Z2449,Z2449⟩,⟨Z3610,Z6672,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,Z3863,(R Z7322 u28 28),Z35⟩,⟨(R Z913 u84 84),(R (R Z5080 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,(R Z5460 u117 117),Z1902,Z1902⟩,⟨Z2849,Z6068,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z302 7),(R Z4304 u90 90),(R Z7763 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R (R Z5196 u36 36) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5562 u93 93) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),Z6260,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4907 u84 84) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1378,(R Z5309 u117 117),Z1378,Z1378⟩,⟨Z2332,Z5651,Z2332,Z2332⟩,⟨Z3413,Z6502,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z693 80),Z4980,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1659,(R Z5376 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2522 57),Z5837,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3661,Z6835,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4058 u90 90),(R Z7523 u28 28),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R (R Z5106 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,Z5502,Z1968,Z1968⟩,⟨Z2878,Z6114,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),(R Z4371 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,Z5217,Z1177,Z1177⟩,⟨Z2197,(R Z5585 u93 93),Z2197,Z2197⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6364 u28 28),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4927,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u30 Z1450 30),(R Z5325 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2393 126),(R Z5707 u36 36),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,(R Z6546 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),(R Z5000 u36 36),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1731,(R Z5394 u90 90),Z1731,Z1731⟩,⟨Z2613,Z5872,Z2613,Z2613⟩,⟨Z3727,(R Z6894 u99 99),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4151 u84 84),(R Z7591 u28 28),(R (R Z165 u12 12) u36 36)⟩,⟨Z1049,(R (R Z5130 u36 36) u84 84),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z5520 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6160,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4419 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,(R Z5234 u93 93),Z1223,Z1223⟩,⟨Z2243,Z5608,Z2243,Z2243⟩,⟨Z3319,(R Z6410 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4945 u90 90),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1553,(R Z5341 u90 90),Z1553,Z1553⟩,⟨Z2428,Z5777,Z2428,Z2428⟩,⟨Z3524,(R Z6602 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5038 u117 117),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1754,(R (R Z5412 u90 90) u117 117),Z1754,Z1754⟩,⟨(R u116 Z2698 116),(R Z5990 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3778,(R Z7097 u28 28),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,Z7169,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z5046,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,(R Z5417 u90 90),Z1759,Z1759⟩,⟨(R u116 Z2709 116),Z6000,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z194,(R Z4192 u90 90),Z7601,Z194⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5146 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u40 Z2038 40),(R (R Z5525 u36 36) u93 93),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u121 Z2958 121),Z6180,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4440,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1231 u84 84),(R Z5243 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5614,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3324,Z6420,Z3324,Z3324⟩⟩,⟨⟨Z603,(R Z4950 u90 90),Z603,Z603⟩,⟨Z1562,(R Z5346 u90 90),Z1562,Z1562⟩,⟨Z2434,(R Z5785 u117 117),Z2434,Z2434⟩,⟨Z3547,Z6626,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3828,(R (R Z7250 u28 28) u99 99),(R u65 Z24 65)⟩,⟨Z868,(R (R Z5069 u84 84) u117 117),Z868,Z868⟩,⟨(R (R Z1866 u99 99) u104 104),Z5437,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2827,Z6040,Z2827,Z2827⟩⟩,⟨⟨Z288,(R (R Z4266 u36 36) u90 90),(R Z7717 u99 99),Z288⟩,⟨Z1114,(R Z5181 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R Z5551 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),Z6222,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z447,Z4646,Z447,Z447⟩,⟨Z1358,Z5293,Z1358,Z1358⟩,⟨Z2295,Z5632,Z2295,Z2295⟩,⟨Z3373,Z6464,Z3373,Z3373⟩⟩,⟨⟨(R Z651 u93 93),(R Z4969 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1603 u93 93),(R Z5363 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2454,Z5814,Z2454,Z2454⟩,⟨Z3620,Z6708,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,Z7367,(R u1 Z40 1)⟩,⟨Z926,(R (R Z5085 u84 84) u90 90),Z926,Z926⟩,⟨(R Z1922 u117 117),Z5473,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2858,Z6078,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z315 7),Z4319,Z7791,(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5201 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R (R Z5568 u93 93) u117 117),Z2171,Z2171⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6278,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4914 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1388,(R Z5314 u90 90),Z1388,Z1388⟩,⟨Z2345,(R Z5671 u36 36),Z2345,Z2345⟩,⟨Z3424,Z6518,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),Z4986,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R Z5382 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z5850,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3671,Z6870,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4068 u93 93),(R Z7530 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R (R (R Z5111 u84 84) u93 93) u117 117),Z976,Z976⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5509 u36 36) u93 93),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2939 57),Z6126,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4391 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1200,(R Z5222 u93 93),Z1200,Z1200⟩,⟨Z2210,(R Z5590 u36 36),Z2210,Z2210⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6376 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4934,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1473 u61 61),(R (R Z5330 u90 90) u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2404,Z5746,Z2404,Z2404⟩,⟨Z3503,(R Z6560 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z788 80),Z5014,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1738 u36 36),(R (R Z5399 u90 90) u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2633,Z5962,Z2633,Z2633⟩,⟨Z3737,(R Z6949 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,Z7185,(R u1 Z12 1)⟩,⟨Z833,(R Z5053 u117 117),Z833,Z833⟩,⟨Z1763,(R Z5422 u93 93),Z1763,Z1763⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6008,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4239 u117 117),(R Z7643 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1078 30),(R Z5151 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R Z5531 u36 36) u93 93),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u121 Z2962 121),Z6190,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4508 u36 36),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),(R Z5257 u36 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2273,Z5618,Z2273,Z2273⟩,⟨Z3331,Z6428,Z3331,Z3331⟩⟩,⟨⟨Z615,(R Z4954 u36 36),Z615,Z615⟩,⟨Z1577,(R Z5350 u90 90),Z1577,Z1577⟩,⟨Z2439,Z5791,Z2439,Z2439⟩,⟨Z3564,(R Z6640 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,Z7261,(R u65 Z28 65)⟩,⟨Z882,(R (R Z5073 u84 84) u90 90),Z882,Z882⟩,⟨Z1885,Z5441,Z1885,Z1885⟩,⟨Z2832,Z6052,Z2832,Z2832⟩⟩,⟨⟨Z292,(R Z4278 u90 90),(R Z7738 u28 28),Z292⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5187 u84 84) u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),(R (R Z5555 u93 93) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z6238,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4704,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1365 u28 28),Z5302,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5642,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z6480,Z3382,Z3382⟩⟩,⟨⟨(R u30 Z669 30),(R Z4973 u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u30 Z1608 30),(R Z5368 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u80 Z2487 80),Z5821,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3641,Z6802,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,Z7497,(R u1 Z45 1)⟩,⟨Z942,(R Z5091 u84 84),Z942,Z942⟩,⟨(R u40 Z1928 40),Z5481,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2869,Z6092,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z319 71),Z4344,(R Z7822 u99 99),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5205 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,(R (R Z5577 u93 93) u117 117),Z2186,Z2186⟩,⟨(R u116 Z3105 116),Z6350,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4920 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1392,(R Z5318 u90 90),Z1392,Z1392⟩,⟨(R u126 Z2380 126),(R Z5679 u36 36),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z6530,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4990,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1703 65),(R Z5387 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5863 u117 117),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3696,Z6887,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4121 u84 84),Z7577,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z5115 u36 36) u84 84),Z1023,Z1023⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5513 u93 93),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z2946 57),Z6134,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4403 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1206,(R Z5227 u93 93),Z1206,Z1206⟩,⟨(R Z2236 u99 99),(R Z5596 u36 36),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3258 u128 128),Z6390,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4938 u90 90) u93 93),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5334 u90 90) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2411,Z5759,Z2411,Z2411⟩,⟨Z3510,(R Z6574 u99 99),Z3510,Z3510⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5019,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1744,(R Z5405 u90 90),Z1744,Z1744⟩,⟨(R u116 Z2643 116),Z5974,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3754,Z6988,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,Z7227,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5059 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u36 36),(R Z5426 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2738,Z6020,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4256 u90 90),(R Z7672 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1087 30),(R Z5157 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2086 57),(R Z5537 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6200,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4584,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),Z5279,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2281 76),Z5623,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3341,Z6440,Z3341,Z3341⟩⟩,⟨⟨Z623,Z4959,Z623,Z623⟩,⟨Z1586,(R (R Z5354 u36 36) u90 90),Z1586,Z1586⟩,⟨Z2444,Z5796,Z2444,Z2444⟩,⟨Z3579,(R Z6652 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z7287,(R u65 Z32 65)⟩,⟨Z909,(R (R Z5077 u84 84) u90 90),Z909,Z909⟩,⟨Z1897,Z5455,Z1897,Z1897⟩,⟨Z2837,Z6060,Z2837,Z2837⟩⟩,⟨⟨Z296,(R Z4292 u90 90),(R (R Z7751 u28 28) u99 99),Z296⟩,⟨(R u7 Z1135 7),(R Z5193 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2138,(R Z5559 u93 93),Z2138,Z2138⟩,⟨(R u121 Z3048 121),Z6252,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4720 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1373,Z5306,Z1373,Z1373⟩,⟨Z2323,(R Z5647 u117 117),Z2323,Z2323⟩,⟨Z3388,(R Z6496 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z683,(R Z4977 u93 93),Z683,Z683⟩,⟨(R u80 Z1640 80),(R Z5373 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2509 57),(R Z5832 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z6814,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4050 u84 84),(R Z7512 u28 28),(R u65 Z65 65)⟩,⟨Z961,(R (R Z5102 u84 84) u93 93),Z961,Z961⟩,⟨Z1955,Z5498,Z1955,Z1955⟩,⟨(R Z2875 u117 117),Z6104,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4360,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5213,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2191,(R (R Z5581 u93 93) u117 117),Z2191,Z2191⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6358,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z545,Z4924,Z545,Z545⟩,⟨(R u76 Z1439 76),(R Z5322 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2388 126),(R Z5691 u36 36),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R Z6538 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R Z4995 u36 36),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1718,(R Z5391 u90 90),Z1718,Z1718⟩,⟨Z2596,Z5868,Z2596,Z2596⟩,⟨Z3713,(R Z6891 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4128 u84 84) u90 90),(R Z7588 u28 28),(R Z162 u12 12)⟩,⟨Z1044,(R Z5121 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z6146,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4411 u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1212,(R (R Z5231 u93 93) u117 117),Z1212,Z1212⟩,⟨(R Z2240 u99 99),(R Z5604 u117 117),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3263,Z6404,Z3263,Z3263⟩⟩,⟨⟨(R u76 Z588 76),(R Z4942 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5338 u90 90) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2422,(R Z5770 u117 117),Z2422,Z2422⟩,⟨Z3519,Z6588,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z799 80),Z5030,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1751,(R Z5409 u90 90),Z1751,Z1751⟩,⟨(R u116 Z2693 116),Z5984,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3763,Z7042,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,Z7239,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5065 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z5430 u93 93),Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),Z6032,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4261 u90 90),Z7701,Z269⟩,⟨(R Z1099 u54 54),(R Z5169 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2095 57),(R Z5544 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z6208 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4620,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1305 30),(R Z5288 u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2286 76),Z5627,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3355,Z6452,Z3355,Z3355⟩⟩,⟨⟨(R Z646 u93 93),Z4965,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1598,(R (R (R Z5359 u36 36) u90 90) u117 117),Z1598,Z1598⟩,⟨Z2450,Z5802,Z2450,Z2450⟩,⟨Z3611,Z6692,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R Z7325 u99 99),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1918 u117 117),Z5462,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2850,Z6070,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z304 7),(R Z4307 u90 90),(R Z7765 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5197 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5563 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6264,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4908 u84 84),Z493,Z493⟩,⟨Z1379,Z5310,Z1379,Z1379⟩,⟨Z2334,Z5652,Z2334,Z2334⟩,⟨Z3415,(R Z6506 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R Z703 u94 94),Z4981,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5377 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z5841,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R Z6839 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4059 u90 90),(R (R Z7524 u28 28) u99 99),(R u65 Z69 65)⟩,⟨(R Z968 u84 84),(R (R Z5107 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5505 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u40 Z2888 40),Z6118,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4372 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z5218 u117 117),Z1182,Z1182⟩,⟨Z2198,(R Z5586 u93 93),Z2198,Z2198⟩,⟨Z3211,Z6366,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z576 76),Z4929,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u30 Z1452 30),(R Z5326 u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u126 Z2394 126),(R Z5713 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3495,(R Z6548 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z749 71),Z5004,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,(R Z5395 u90 90),Z1732,Z1732⟩,⟨Z2625,Z5954,Z2625,Z2625⟩,⟨Z3729,Z6895,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4171 u84 84),(R Z7593 u28 28),(R (R Z166 u12 12) u36 36)⟩,⟨Z1050,(R (R Z5136 u36 36) u84 84),Z1050,Z1050⟩,⟨(R u71 Z2018 71),(R (R Z5521 u36 36) u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6168,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4420 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1224,(R Z5235 u36 36),Z1224,Z1224⟩,⟨Z2245,Z5609,Z2245,Z2245⟩,⟨Z3320,(R Z6412 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z592 76),(R Z4946 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1554,(R Z5342 u90 90),Z1554,Z1554⟩,⟨Z2429,(R Z5779 u117 117),Z2429,Z2429⟩,⟨Z3525,(R Z6604 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5040,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1755,(R (R Z5413 u90 90) u117 117),Z1755,Z1755⟩,⟨(R u116 Z2700 116),(R Z5992 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3780,Z7124,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,Z7175,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5047 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z5418 u93 93),Z1760,Z1760⟩,⟨(R u116 Z2713 116),(R Z6002 u99 99),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4199 u93 93),Z7604,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5147 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u40 Z2044 40),(R (R (R Z5528 u36 36) u93 93) u117 117),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2959 121),Z6182,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4444,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1233 u84 84),Z5245,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2269,Z5615,Z2269,Z2269⟩,⟨Z3326,(R Z6422 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z606,(R Z4951 u90 90),Z606,Z606⟩,⟨Z1566,(R Z5347 u90 90),Z1566,Z1566⟩,⟨Z2435,Z5786,Z2435,Z2435⟩,⟨Z3550,Z6628,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,(R Z7253 u28 28),(R u65 Z25 65)⟩,⟨Z875,(R Z5070 u84 84),Z875,Z875⟩,⟨Z1871,Z5438,Z1871,Z1871⟩,⟨Z2828,Z6046,Z2828,Z2828⟩⟩,⟨⟨Z289,(R (R Z4267 u36 36) u90 90),Z7729,Z289⟩,⟨(R Z1123 u94 94),(R Z5182 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5552 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z6224,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,Z4648,Z459,Z459⟩,⟨Z1359,Z5295,Z1359,Z1359⟩,⟨Z2306,Z5633,Z2306,Z2306⟩,⟨Z3375,(R Z6468 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z652,(R Z4970 u93 93),Z652,Z652⟩,⟨Z1604,(R Z5364 u90 90),Z1604,Z1604⟩,⟨(R u40 Z2459 40),Z5815,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3632,Z6713,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7392,(R u1 Z41 1)⟩,⟨Z938,(R (R Z5086 u84 84) u90 90),Z938,Z938⟩,⟨(R Z1923 u117 117),Z5474,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2859,Z6080,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z316 7),Z4332,Z7793,(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5202 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,(R Z5571 u93 93),Z2177,Z2177⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6280,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4915 u84 84),Z519,Z519⟩,⟨Z1389,(R (R Z5315 u36 36) u90 90),Z1389,Z1389⟩,⟨Z2346,(R Z5672 u36 36),Z2346,Z2346⟩,⟨Z3425,Z6520,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R Z4987 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5383 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z5851,Z2560,Z2560⟩,⟨Z3689,Z6880,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4069,(R Z7549 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R (R Z5112 u84 84) u93 93),Z982,Z982⟩,⟨Z1977,(R Z5510 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6128,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4392 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1201,(R (R Z5223 u36 36) u93 93),Z1201,Z1201⟩,⟨Z2212,(R Z5591 u36 36),Z2212,Z2212⟩,⟨(R (R Z3235 u61 61) u64 64),Z6378,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4935,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5331 u90 90) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2407,Z5754,Z2407,Z2407⟩,⟨Z3505,(R Z6566 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5015,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1740,(R Z5400 u90 90),Z1740,Z1740⟩,⟨(R Z2634 u52 52),Z5964,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3738,Z6955,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,Z7209,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z5055,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,(R Z5423 u93 93),Z1764,Z1764⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6014,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4240 u117 117),(R Z7648 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5152 u84 84),Z1079,Z1079⟩,⟨(R u40 Z2054 40),(R Z5532 u93 93),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z2963 121),Z6192,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4510 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),Z5271,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2275 76),Z5619,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3333,Z6434,Z3333,Z3333⟩⟩,⟨⟨Z618,Z4955,Z618,Z618⟩,⟨Z1578,(R Z5351 u90 90),Z1578,Z1578⟩,⟨Z2440,(R Z5792 u117 117),Z2440,Z2440⟩,⟨Z3568,(R Z6642 u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z7262,(R u65 Z29 65)⟩,⟨Z885,(R (R (R Z5074 u84 84) u90 90) u93 93),Z885,Z885⟩,⟨Z1888,Z5442,Z1888,Z1888⟩,⟨Z2833,Z6054,Z2833,Z2833⟩⟩,⟨⟨Z293,(R Z4283 u90 90),(R Z7745 u28 28),Z293⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5188 u84 84) u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),(R Z5556 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3045 121),Z6240,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4707,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1366 u28 28),(R Z5303 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5643 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z6484,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z679 80),(R Z4974 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5370 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2493 80),(R Z5828 u117 117),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3642,Z6803,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,Z7501,(R u65 Z62 65)⟩,⟨Z943,(R Z5093 u84 84),Z943,Z943⟩,⟨Z1931,Z5483,Z1931,Z1931⟩,⟨(R Z2872 u117 117),Z6098,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4347,(R Z7829 u99 99),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5206 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,(R Z5578 u93 93),Z2187,Z2187⟩,⟨(R u116 Z3117 116),Z6352,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4921 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1393,(R Z5319 u90 90),Z1393,Z1393⟩,⟨(R u126 Z2382 126),(R Z5680 u36 36),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,Z6532,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4991 u36 36),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1704 65),(R Z5388 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5864 u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3707,Z6888,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4123 u84 84),(R Z7578 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5116 u84 84),Z1032,Z1032⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5514 u93 93),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z2947 57),Z6136,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4405 u93 93) u117 117),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1207,(R Z5228 u93 93),Z1207,Z1207⟩,⟨(R Z2237 u99 99),Z5599,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3259 u128 128),Z6392,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4939 u90 90),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5335 u90 90) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2413,Z5760,Z2413,Z2413⟩,⟨Z3512,(R Z6576 u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5022,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1746,(R Z5406 u90 90),Z1746,Z1746⟩,⟨(R u116 Z2646 116),Z5976,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3756,(R Z6992 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3820,Z7234,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5060 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u36 36),(R (R Z5427 u93 93) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6026,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R (R Z4258 u90 90) u93 93),Z7682,Z247⟩,⟨Z1088,(R Z5158 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R (R Z5538 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6202,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4603,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5280,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2282,Z5624,Z2282,Z2282⟩,⟨Z3351,Z6446,Z3351,Z3351⟩⟩,⟨⟨Z625,Z4960,Z625,Z625⟩,⟨Z1588,(R (R Z5355 u36 36) u90 90),Z1588,Z1588⟩,⟨Z2446,Z5799,Z2446,Z2446⟩,⟨Z3591,Z6664,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z7289,(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1898,Z5456,Z1898,Z1898⟩,⟨Z2842,(R Z6062 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z297,(R Z4295 u90 90),(R (R Z7753 u28 28) u99 99),Z297⟩,⟨(R u7 Z1137 7),(R (R Z5194 u90 90) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,(R Z5560 u93 93),Z2145,Z2145⟩,⟨(R u121 Z3055 121),(R Z6254 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4904 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1375,(R Z5307 u117 117),Z1375,Z1375⟩,⟨Z2325,(R Z5648 u117 117),Z2325,Z2325⟩,⟨Z3390,Z6498,Z3390,Z3390⟩⟩,⟨⟨Z687,(R Z4978 u93 93),Z687,Z687⟩,⟨(R u80 Z1649 80),(R Z5374 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2512 57),(R Z5834 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z6825,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,Z7513,(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5103 u36 36) u84 84) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,(R Z5499 u117 117),Z1957,Z1957⟩,⟨Z2876,Z6106,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z325 71),Z4364,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5215,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,(R (R Z5582 u93 93) u117 117),Z2194,Z2194⟩,⟨(R u126 Z3198 126),Z6360,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4925 u36 36),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z5692 u36 36),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,(R (R Z6542 u28 28) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4998 u36 36) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,(R Z5392 u90 90),Z1720,Z1720⟩,⟨(R u116 Z2602 116),(R Z5869 u117 117),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3716,Z6892,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4131 u84 84),(R Z7589 u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨Z1046,(R (R Z5123 u84 84) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R Z5518 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z6148,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4415 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,(R Z5232 u93 93),Z1217,Z1217⟩,⟨(R Z2241 u99 99),Z5605,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3317,Z6406,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4943 u90 90),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5339 u90 90) u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2423,Z5771,Z2423,Z2423⟩,⟨Z3521,Z6592,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z800 80),Z5036,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1752,(R Z5410 u90 90),Z1752,Z1752⟩,⟨(R u116 Z2695 116),Z5986,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3775,(R Z7043 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,Z7244,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5066 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1858 116),Z5432,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2745 u61 61),Z6034,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z270,(R Z4262 u90 90),Z7708,Z270⟩,⟨Z1103,(R Z5171 u84 84),Z1103,Z1103⟩,⟨(R u57 Z2102 57),(R (R Z5547 u93 93) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3021 57),Z6210,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4624,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5289,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2287 76),(R Z5628 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3357,(R Z6454 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z647,(R Z4966 u93 93),Z647,Z647⟩,⟨(R Z1600 u93 93),(R (R Z5360 u36 36) u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2451,Z5805,Z2451,Z2451⟩,⟨Z3613,Z6698,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R Z7353 u28 28),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R Z5082 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1919,Z5463,Z1919,Z1919⟩,⟨Z2851,Z6072,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z308 7),(R Z4308 u90 90),(R Z7767 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z5198 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5564 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z6266 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4910 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,Z5311,Z1384,Z1384⟩,⟨Z2336,(R Z5663 u36 36),Z2336,Z2336⟩,⟨Z3417,(R Z6508 u99 99),Z3417,Z3417⟩⟩,⟨⟨Z705,Z4983,Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z5379 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z5844,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R (R Z6841 u28 28) u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4060 u90 90),(R Z7525 u28 28),(R u65 Z70 65)⟩,⟨Z969,(R (R Z5108 u84 84) u93 93),Z969,Z969⟩,⟨(R (R Z1973 u104 104) u118 118),Z5506,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6120,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4375 u36 36) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1189,Z5219,Z1189,Z1189⟩,⟨Z2200,(R Z5587 u36 36),Z2200,Z2200⟩,⟨Z3231,Z6368,Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4930,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u30 Z1455 30),(R (R Z5327 u90 90) u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2396,Z5716,Z2396,Z2396⟩,⟨Z3498,(R Z6554 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),Z5007,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u36 36),(R Z5396 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2629,Z5956,Z2629,Z2629⟩,⟨Z3732,Z6897,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4180 u84 84),(R Z7594 u28 28),(R u76 Z182 76)⟩,⟨(R Z1070 u93 93),(R Z5139 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),(R (R Z5522 u36 36) u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6170,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4422 u36 36),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,Z5237,Z1228,Z1228⟩,⟨Z2248,Z5610,Z2248,Z2248⟩,⟨Z3321,Z6414,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z596 76),(R Z4947 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1556,(R Z5343 u90 90),Z1556,Z1556⟩,⟨Z2430,Z5780,Z2430,Z2430⟩,⟨Z3528,Z6606,Z3528,Z3528⟩⟩,⟨⟨(R u80 Z804 80),Z5042,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1756,(R (R Z5414 u90 90) u117 117),Z1756,Z1756⟩,⟨(R u116 Z2703 116),Z5994,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3782,Z7144,Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39244 ok39244)
