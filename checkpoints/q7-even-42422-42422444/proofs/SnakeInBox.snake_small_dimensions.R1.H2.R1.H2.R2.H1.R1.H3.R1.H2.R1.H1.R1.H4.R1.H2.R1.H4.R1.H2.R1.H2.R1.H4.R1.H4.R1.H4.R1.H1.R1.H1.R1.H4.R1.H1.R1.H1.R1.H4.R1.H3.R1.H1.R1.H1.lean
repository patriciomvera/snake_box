import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s27586 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116992772475125814) (lf 13289062470) (lf 155653)) (node (lf 11611185285) (lf 954857684774584364) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 123152416636986) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 16845537300) (lf 1859763) (lf 1859763))) (node (node (lf 1400971) (lf 1035951066443415563) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 8486367063997741006900) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 8486529200181396406336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 1130525564072607792) (lf 3211535) (lf 3211535))) (node (node (lf 12147925139) (lf 1026904284635545624) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 1116991672091082804) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 981896876067078220) (lf 14832804045) (lf 14832804045)) (node (lf 3424599) (lf 122054918258696) (lf 3424599) (lf 3424599))) (node (node (lf 120956615032972) (lf 1035911484293300248) (lf 120956615032972) (lf 120956615032972)) (node (lf 105015575691422) (lf 9150593966940080570422) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407143297191) (lf 1117012562409242714) (lf 131407143297191) (lf 131407143297191)) (node (lf 83571944112152) (lf 12349292570) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 1597579) (lf 9329000506) (lf 7969885257028256448574) (lf 1597579)) (node (lf 12282290339) (lf 981879285223211052) (lf 12282290339) (lf 12282290339)) (node (lf 130305886822541) (lf 1117024657037197370) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 1130493676758532122) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 1117024658312331376) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 7822338320538517733428) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 1117004865827602504) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178789) (lf 16443277380) (lf 3178789) (lf 3178789))) (node (node (lf 47830836387863) (lf 918817891968155672) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 1117009263874195540) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506533) (lf 108861046964236) (lf 3506533) (lf 3506533))) (node (node (lf 14966579351) (lf 8855247897879028072492) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 105558888153146) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 1080989263351119972) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 864785690750451723) (lf 108862657576996) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 10000343173) (lf 9060401224) (lf 130855172161606) (lf 10000343173)) (node (lf 1450121) (lf 7084369478396991160372) (lf 1450121) (lf 1450121)) (node (lf 16040714443) (lf 8265060184905422045248) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 1130514568150859812) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 810731499703140376) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 1008905279020646452) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 8456421448) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244337) (lf 5534653800828964536328) (lf 3244337) (lf 3244337))) (node (node (lf 1261056275853262868) (lf 954846689658306584) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 16711688377) (lf 1035927976699035702) (lf 16711688377) (lf 16711688377)) (node (lf 7181459523) (lf 1080980467258097748) (lf 7181459523) (lf 7181459523)) (node (lf 3506545) (lf 118757188632596) (lf 3506545) (lf 3506545))) (node (node (lf 2617548835) (lf 94563771826220) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 7114129466) (lf 125908377182341) (lf 125908377182341)) (node (lf 110620845065368920025317422) (lf 1130494775062216712) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 819754091852234759) (lf 828759099868315690) (lf 819754091852234759) (lf 819754091852234759)))) (node (node (node (lf 1237127) (lf 119855827861590) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 98961818337332) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1035933474257289280) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 1130534359494672422) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 819738699897421848) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1008905279691817012) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 126452293746760) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342663) (lf 96766150443016) (lf 3342663) (lf 3342663))) (node (node (lf 7969822186296669536392) (lf 83571340132376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532525) (lf 8855392018564662329398) (lf 532525) (lf 532525)) (node (lf 61029808365639) (lf 125352782102614) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359103) (lf 909828289865531414) (lf 3359103) (lf 3359103))) (node (node (lf 1351717) (lf 864785693569187884) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 116556688949306) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974931) (lf 1130507969470382092) (lf 974931) (lf 974931)) (node (lf 1035926877187244043) (lf 104465416306736) (lf 1035926877187244043) (lf 1035926877187244043))))) (node (node (node (node (lf 286739) (lf 112155286781963) (lf 972888582535184458) (lf 286739)) (node (lf 15369281669) (lf 954857686116761644) (lf 15369281669) (lf 15369281669)) (node (lf 981896882577490058) (lf 1035953265466703930) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007269) (lf 1130493676490096662) (lf 2007269) (lf 2007269))) (node (node (lf 9887797105876965343236) (lf 1117015862219309152) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243499) (lf 864790092957876276) (lf 4228243499) (lf 4228243499)) (node (lf 48934106587207) (lf 1035933474525855808) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326223) (lf 2007224) (lf 3326223) (lf 3326223))) (node (node (lf 14295441557) (lf 1116976278525132824) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091751) (lf 954863182198292534) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 9150611993433217990732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490139) (lf 82472767504396) (lf 3490139) (lf 3490139))) (node (node (lf 6375596059) (lf 6715425585324827770924) (lf 6375596059) (lf 6375596059)) (node (lf 12953575609) (lf 8855464076158700388406) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 8486529217773582450784) (lf 1892581) (lf 1892581)) (node (lf 1035911486239457304) (lf 828753601907441700) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 7158066364012550996100) (lf 8456192011) (lf 130854635290686) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 8486529189186280128556) (lf 12416508069) (lf 12416508069)) (node (lf 1062970472097464460) (lf 954868679756546112) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577781943) (lf 138001058578458) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 7084324427007554584600) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 8486421107193269551156) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 1008922871206674504) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 16443293766) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546404981246148614) (lf 1026904284635660312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614297269) (lf 8412580088802280210486) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556818520) (lf 8855446078252865290324) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359083) (lf 82473304375316) (lf 3359083) (lf 3359083))) (node (node (lf 1843359) (lf 7084369473998944649260) (lf 1843359) (lf 1843359)) (node (lf 8338874188302428700867) (lf 1035933474257109050) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 9150666050922397696102) (lf 15906676941) (lf 15906676941)) (node (lf 954857684640038923) (lf 909828290939273254) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 11074117765) (lf 112159246434380) (lf 122060286967896) (lf 11074117765)) (node (lf 58827831877675) (lf 819754093999734836) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998051014) (lf 918839885556187200) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941725) (lf 1130534359360454692) (lf 1941725) (lf 1941725))) (node (node (lf 11879456909) (lf 7822230218754297856024) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 1080962874132316212) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930389) (lf 1117012562409111624) (lf 136904298930389) (lf 136904298930389)) (node (lf 3359031) (lf 6051207670890045292552) (lf 3359031) (lf 3359031))) (node (node (lf 10268893333) (lf 8486457120597125791768) (lf 10268893333) (lf 10268893333)) (node (lf 4228341811) (lf 100064014434358) (lf 4228341811) (lf 4228341811)) (node (lf 15504007331) (lf 1035947767908483158) (lf 15504007331) (lf 15504007331)) (node (lf 3506547) (lf 828752501456273430) (lf 3506547) (lf 3506547))) (node (node (lf 3422871587) (lf 1035922479140782124) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276495052932) (lf 954875276826345530) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080995317645164718) (lf 1130512367248523272) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 98965375107124) (lf 999900283755282474) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 40133852209157) (lf 131950455947350) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055082509) (lf 1035926877187293236) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522515988) (lf 105561572687936) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 1130511270018580522) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 8412535036313332006936) (lf 12013723795) (lf 12013723795)) (node (lf 3557187621) (lf 1026919678201331764) (lf 3557187621) (lf 3557187621)) (node (lf 1558295504352788506) (lf 1117024657037197384) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375437) (lf 972878683709308936) (lf 3375437) (lf 3375437))) (node (node (lf 10404368998033136959498) (lf 9150566928849641881624) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956091) (lf 1026920777310191670) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 131949851967574) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473791) (lf 1071957876451164182) (lf 3473791) (lf 3473791))) (node (node (lf 55528357404677) (lf 918828887084433452) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166964805) (lf 7114244154) (lf 48933166964805) (lf 48933166964805)) (node (lf 1666396739890462770) (lf 16845471756) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1116991672695062580) (lf 7969876242132420296752) (lf 1116991672695062580) (lf 1116991672695062580))))) (node (node (node (node (lf 1204357) (lf 119852807700491) (lf 15973417070) (lf 1204357)) (node (lf 8412526040113556504708) (lf 981879282807259180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 182524098199620) (lf 125352782102586) (lf 182524098199620) (lf 182524098199620)) (node (lf 8523817079) (lf 1130507970141470742) (lf 8523817079) (lf 8523817079))) (node (node (lf 11611021453) (lf 125352782102539) (lf 11611021453) (lf 11611021453)) (node (lf 7449600047) (lf 981883680853655604) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470535) (lf 105561572851776) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162391) (lf 138003608961118) (lf 3162391) (lf 3162391))) (node (node (lf 14295408773) (lf 7822284261949826400280) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 1026920777309962294) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701855) (lf 1117004865827848268) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440993) (lf 7969759128750899150860) (lf 3440993) (lf 3440993))) (node (node (lf 1302683) (lf 7527082324569524437036) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 1116992771199942710) (lf 1597507) (lf 1597507)) (node (lf 1974501) (lf 1035951068054077536) (lf 1974501) (lf 1974501)) (node (lf 1116976279532273688) (lf 855785095276511268) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 2483101701) (lf 1026926274868150279) (lf 108864805060676) (lf 2483101701)) (node (lf 1450151) (lf 8855473077860397006892) (lf 1450151) (lf 1450151)) (node (lf 5302214727) (lf 1026926274868215872) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 16845586458) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433735) (lf 8264916047727113371672) (lf 1433735) (lf 1433735)) (node (lf 62125695672337) (lf 8265096207105371308084) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106505241) (lf 1117009263874179144) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309863) (lf 16845979722) (lf 3309863) (lf 3309863))) (node (node (lf 819738705199775878) (lf 83571340017688) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 15101321433) (lf 9150611997831264501844) (lf 15101321433) (lf 15101321433)) (node (lf 3506539) (lf 855785094202769428) (lf 3506539) (lf 3506539))) (node (node (lf 1581209) (lf 8043600165833586163756) (lf 1581209) (lf 1581209)) (node (lf 55530505183301) (lf 105561572507706) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 136347898544234) (lf 1957999) (lf 1957999)) (node (lf 1008900880973791243) (lf 7231979452087373643814) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 13221798021) (lf 112159515033676) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 8486322028001467220020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 8486457142587358347328) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640382) (lf 1130507971215212582) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1204243) (lf 8412526029114077249560) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 8412697181293080428596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136354476007636) (lf 1117015860944044104) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244351) (lf 7305586267904576503816) (lf 3244351) (lf 3244351))) (node (node (lf 119309428007063) (lf 954846692342661144) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638576115755) (lf 8486421108292781178934) (lf 34638576115755) (lf 34638576115755)) (node (lf 195719848542244) (lf 1026943867054456918) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424633) (lf 7969741119849947774998) (lf 3424633) (lf 3424633))) (node (node (lf 12013838499) (lf 94566456180780) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 1035940071326974010) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974385) (lf 1130522262853320712) (lf 1974385) (lf 1974385)) (node (lf 918833285130780683) (lf 8781505956480817807402) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 684626317392527492) (lf 1035947770123173978) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739076749) (lf 98964502691892) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 981890278997311552) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 1130525563669954602) (lf 3211529) (lf 3211529))) (node (node (lf 29138736029715) (lf 819738703521300504) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973625493) (lf 8855473082258443518004) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224362949183415074970) (lf 8486457149184428113996) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490125) (lf 7305766411889671651336) (lf 3490125) (lf 3490125))) (node (node (lf 14698111123) (lf 8855446045267516456984) (lf 14698111123) (lf 14698111123)) (node (lf 96114251527134608588390430) (lf 1116992771199778870) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13208400238163494748198) (lf 1008926170412744794) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 125353386082315) (lf 107762206408726) (lf 125353386082315) (lf 125353386082315))) (node (node (lf 10773348923200854310916) (lf 1008900880974020652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1477229061188665412) (lf 1026940568519524410) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2056439) (lf 1130494775867523092) (lf 2056439) (lf 2056439)) (node (lf 100064886734902) (lf 122057602613296) (lf 100064886734902) (lf 100064886734902))))) (node (node (node (node (lf 1335431) (lf 125353654517818) (lf 7305793463174249873470) (lf 1335431)) (node (lf 10847144907794593103878) (lf 94566456410156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 182524098150412) (lf 126452293746746) (lf 182524098150412) (lf 182524098150412)) (node (lf 8523800679) (lf 16442900502) (lf 8523800679) (lf 8523800679))) (node (node (lf 13758734477) (lf 1117019159478976523) (lf 13758734477) (lf 13758734477)) (node (lf 16040468655) (lf 98963160629300) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 981896874993221704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424537) (lf 1130514569895690302) (lf 3424537) (lf 3424537))) (node (node (lf 1237015) (lf 864774698452910104) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1116992771199549494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269373646) (lf 1026937269984608340) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375461) (lf 972878683977744396) (lf 3375461) (lf 3375461))) (node (node (lf 10671579287) (lf 8264952087519248678956) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1116992771602710582) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 8855473108646722584676) (lf 61030076604459) (lf 61030076604459)) (node (lf 810742500255236140) (lf 7231979450987862016036) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 4630618117) (lf 105560230330379) (lf 8781623064364780814404) (lf 4630618117)) (node (lf 12416491657) (lf 94566456573996) (lf 12416491657) (lf 12416491657)) (node (lf 7449731143) (lf 1116998268757803072) (lf 7449731143) (lf 7449731143)) (node (lf 136905775325369) (lf 1130496975964553252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695919) (lf 8855211858086892765208) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 8855392017465150701620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 125351037157448) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260715) (lf 16846094424) (lf 3260715) (lf 3260715))) (node (node (lf 13745439023113) (lf 8265060162915189489688) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 100061330079798) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 1035944470984310868) (lf 6913040483) (lf 6913040483)) (node (lf 3408241) (lf 107762072190996) (lf 3408241) (lf 3408241))) (node (node (lf 1843393) (lf 864785690750566444) (lf 1843393) (lf 1843393)) (node (lf 117111747289283) (lf 119852807815226) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574767) (lf 1103464381204840456) (lf 69826572574767) (lf 69826572574767)) (node (lf 94567328989228) (lf 7969876236634862157862) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 188423) (lf 1008922873824018516) (lf 188423) (lf 188423)) (node (lf 95668988559498) (lf 864790088797077556) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107586579) (lf 954868682575216704) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 16443031590) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 9150395792063801491480) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 9150566944242804670516) (lf 3959840787) (lf 3959840787)) (node (lf 136354476007576) (lf 1117018059967332424) (lf 136354476007576) (lf 136354476007576)) (node (lf 3178821) (lf 90169080578056) (lf 3178821) (lf 3178821))) (node (node (lf 119309428007061) (lf 1035911484024733720) (lf 119309428007061) (lf 119309428007061)) (node (lf 532539) (lf 8265096208204882935862) (lf 532539) (lf 532539)) (node (lf 15906676933) (lf 123153758814294) (lf 15906676933) (lf 15906676933)) (node (lf 3539321) (lf 7969786155846221561878) (lf 3539321) (lf 3539321))) (node (node (lf 15235080355) (lf 864785692227010604) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1026937269984591930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194349) (lf 1130493675819008012) (lf 16175194349) (lf 16175194349)) (node (lf 981883680853491723) (lf 12349472816) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 352267) (lf 119855828156506) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 864790090273521716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237781) (lf 1008911876761583680) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195149) (lf 1130512369932877872) (lf 3195149) (lf 3195149))) (node (node (lf 46732801155093) (lf 954846689523875864) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296204436) (lf 1116991671688314932) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810651) (lf 112157300277324) (lf 1810651) (lf 1810651)) (node (lf 3473749) (lf 7969876220142187741192) (lf 3473749) (lf 3473749))) (node (node (lf 10403094669) (lf 1026904285038542872) (lf 10403094669) (lf 10403094669)) (node (lf 105565935550638) (lf 8486484158687564480566) (lf 105565935550638) (lf 105565935550638)) (node (lf 16040911015) (lf 1035947768177016922) (lf 16040911015) (lf 16040911015)) (node (lf 83572212318232) (lf 122055857782806) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 15369281699) (lf 1080958476085690412) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 1117012562409111610) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 1103489670777962516) (lf 2056419) (lf 2056419)) (node (lf 954863182198259723) (lf 999903583229689918) (lf 954863182198259723) (lf 954863182198259723)))))) (node (node (node (node (node (lf 286725) (lf 105557411708939) (lf 972886383511928902) (lf 286725)) (node (lf 15369347237) (lf 8265096202707324796972) (lf 15369347237) (lf 15369347237)) (node (lf 8043708269824413548682) (lf 1080987063388209210) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 1130525562193559572) (lf 1728691) (lf 1728691))) (node (node (lf 1663115) (lf 1080987064931844192) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 864790091615698996) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 1026926275271098432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 138001461477438) (lf 3244303) (lf 3244303))) (node (node (lf 14295408787) (lf 1035911484024504344) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 864791188308705334) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810645) (lf 1008918473831350348) (lf 1810645) (lf 1810645)) (node (lf 3391835) (lf 130851011411976) (lf 3391835) (lf 3391835))) (node (node (lf 1302559) (lf 9150620972045170425880) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1008906380545622070) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 119855224012890) (lf 135805189808295) (lf 135805189808295)) (node (lf 83568655269899) (lf 972878684917268506) (lf 83568655269899) (lf 83568655269899)))) (node (node (node (lf 1335443) (lf 131948912001035) (lf 8191246185913173721150) (lf 1335443)) (node (lf 12282355879) (lf 1008900881645305900) (lf 12282355879) (lf 12282355879)) (node (lf 1062970472097464516) (lf 131949851967546) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986667575) (lf 1130494776270176282) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 136348771008632) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 918833285802065972) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 112158642372680) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195173) (lf 16845930564) (lf 3195173) (lf 3195173))) (node (node (lf 47832447000599) (lf 954846689523990552) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 864791189785149494) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610177917086) (lf 116556688965716) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359079) (lf 7969885229540465754124) (lf 3359079) (lf 3359079))) (node (node (lf 14966841503) (lf 9150395803058917769260) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 981890277923356730) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 1117018060370149476) (lf 16175177957) (lf 16175177957)) (node (lf 94567060275244) (lf 118758262374436) (lf 94567060275244) (lf 94567060275244)))) (node (node (node (lf 11074084997) (lf 123154362794056) (lf 8191327255104513048646) (lf 11074084997)) (node (lf 1515657) (lf 819754093060210740) (lf 1515657) (lf 1515657)) (node (lf 14966972615) (lf 8486421113790339317824) (lf 14966972615) (lf 14966972615)) (node (lf 2056413) (lf 16443015204) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 7084360455804573614104) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 1026919677798563892) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287234073) (lf 1008926169741606984) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309873) (lf 76974940848136) (lf 3309873) (lf 3309873))) (node (node (lf 10330573011789929414664) (lf 8043735262827291246616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136902151184537) (lf 100062672257078) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789635) (lf 1117009264277127252) (lf 15369789635) (lf 15369789635)) (node (lf 3359091) (lf 122055723565076) (lf 3359091) (lf 3359091))) (node (node (lf 2885984291) (lf 981879282807029804) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839618) (lf 131948912115770) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 110621361574202983892762670) (lf 1130496974085505032) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 819754091852234763) (lf 7969786166841337839658) (lf 819754091852234763) (lf 819754091852234763)))) (node (node (node (lf 1368199) (lf 123154362794070) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 981883680853540916) (lf 3020251173) (lf 3020251173)) (node (lf 14698569875) (lf 105560230510656) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 1130500274902138922) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 7822239225953552613400) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8855446060660679245876) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 131948912394312) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457353) (lf 855785093397463048) (lf 3457353) (lf 3457353))) (node (node (lf 1269787) (lf 8265123213309972791320) (lf 1269787) (lf 1269787)) (node (lf 434221) (lf 9150539923744552026166) (lf 434221) (lf 434221)) (node (lf 61029808365607) (lf 126450951569494) (lf 61029808365607) (lf 61029808365607)) (node (lf 3383707) (lf 12349259798) (lf 3383707) (lf 3383707))) (node (node (lf 55528357404707) (lf 8855301941074556616748) (lf 55528357404707) (lf 55528357404707)) (node (lf 126457193447558) (lf 123151745466426) (lf 126457193447558) (lf 126457193447558)) (node (lf 811091) (lf 1130512367516958732) (lf 811091) (lf 811091)) (node (lf 98963160465419) (lf 7969849220534656024624) (lf 98963160465419) (lf 98963160465419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870163979) (lf 999910180299456586) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 8855392013067104190508) (lf 99517413499013) (lf 99517413499013)) (node (lf 981897982089117834) (lf 125351439925306) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 1130494776001740822) (lf 2007253) (lf 2007253))) (node (node (lf 81000834017446539126980612) (lf 123154631475296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 918833285130944564) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 1035933475868033088) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 2056376) (lf 3178773) (lf 3178773))) (node (node (lf 117108257235077) (lf 83571339903000) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091735) (lf 100061329965110) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034767) (lf 1035940071595622476) (lf 53332690034767) (lf 53332690034767)) (node (lf 3318163) (lf 828752500785184780) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 810742494819418156) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 1026920779055136822) (lf 12953575601) (lf 12953575601)) (node (lf 1974503) (lf 8855464099248444571744) (lf 1974503) (lf 1974503)) (node (lf 1035911484024225803) (lf 828755800930730020) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 1089541) (lf 105562176553024) (lf 8191327250706466537534) (lf 1089541)) (node (lf 11208532105) (lf 1026915280154820652) (lf 11208532105) (lf 11208532105)) (node (lf 8707854107422429315212) (lf 105558888218688) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2039929) (lf 1130507970409906202) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 7822194189957278826520) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 8855355988668131672116) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769431) (lf 1035944469373550664) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 16845946950) (lf 3211559) (lf 3211559))) (node (node (lf 84023517546408279781031942) (lf 83569997840408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 8486367065097252634678) (lf 12953526455) (lf 12953526455)) (node (lf 23623114846) (lf 9150593983432754987092) (lf 23623114846) (lf 23623114846)) (node (lf 3391851) (lf 90169885884436) (lf 3391851) (lf 3391851))) (node (node (lf 12953313433) (lf 819749695013699628) (lf 12953313433) (lf 12953313433)) (node (lf 1613893) (lf 105560230330426) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 1080990362862747750) (lf 15906676909) (lf 15906676909)) (node (lf 94567060389932) (lf 12349390886) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 13221601413) (lf 1008918475777507404) (lf 130856380121176) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 8043600170231632674868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 954868679890862144) (lf 1728595) (lf 1728595)) (node (lf 137455329968348) (lf 1130496976098770982) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1187977) (lf 810731501582188568) (lf 1187977) (lf 1187977)) (node (lf 132504104607917) (lf 1116991671688151092) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622493337) (lf 119855223881800) (lf 123709622493337) (lf 123709622493337)) (node (lf 3424567) (lf 6124994647185017716744) (lf 3424567) (lf 3424567))) (node (node (lf 101715094462613) (lf 954846691000483864) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228341803) (lf 918834385313693750) (lf 4228341803) (lf 4228341803)) (node (lf 1035953273856082082) (lf 119853881704534) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3252619) (lf 90170020102166) (lf 3252619) (lf 3252619))) (node (node (lf 6644097059) (lf 94565114003500) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276964839556) (lf 112155958018106) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131957436039342) (lf 1130514566271811592) (lf 131957436039342) (lf 131957436039342)) (node (lf 864790088797028363) (lf 7453340383171314171946) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 40133852274697) (lf 136348502523990) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292645) (lf 98963160514612) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544182333624451366932) (lf 8265123235300205346880) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3547567) (lf 1130512369530224682) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 8486322012608304431128) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 8855464075059188760628) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029675210) (lf 131949851967560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391821) (lf 999900281473581064) (lf 3391821) (lf 3391821))) (node (node (lf 10404369013426501148682) (lf 981868290106933272) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 69823350956087) (lf 1035927976699150390) (lf 69823350956087) (lf 69823350956087)) (node (lf 65427854647335) (lf 136347898544214) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506559) (lf 7305766419586253045782) (lf 3506559) (lf 3506559))) (node (node (lf 55528894275589) (lf 954857684640268332) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 131948912230458) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 1130525561656688652) (lf 2023669) (lf 2023669)) (node (lf 1116991671687872523) (lf 108863462883376) (lf 1116991671687872523) (lf 1116991671687872523))))) (node (node (node (node (lf 1335429) (lf 119856096297018) (lf 999917876880851032) (lf 1335429)) (node (lf 1368103) (lf 1026915279752052780) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 126450951569466) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 1103489670912180246) (lf 8121147495) (lf 8121147495))) (node (node (lf 13758505101) (lf 126450951569415) (lf 13758505101) (lf 13758505101)) (node (lf 11879702699) (lf 1008905279020531764) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470487) (lf 9150666030031676768320) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227927) (lf 138004682702958) (lf 3227927) (lf 3227927))) (node (node (lf 14295670933) (lf 864774697110732824) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322663) (lf 1035927976698921014) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 112158642618444) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473761) (lf 7969786150348663422988) (lf 3473761) (lf 3473761))) (node (node (lf 1302679) (lf 7822230229749414133804) (lf 1302679) (lf 1302679)) (node (lf 4765294659) (lf 100064014712886) (lf 4765294659) (lf 4765294659)) (node (lf 2040037) (lf 1080987064327864416) (lf 2040037) (lf 2040037)) (node (lf 83571944439832) (lf 12349374500) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 4630585349) (lf 1026926274868150283) (lf 118760409858116) (lf 4630585349)) (node (lf 1515687) (lf 1035922480751755308) (lf 1515687) (lf 1515687)) (node (lf 6375989323) (lf 1035933474257174592) (lf 6375989323) (lf 6375989323)) (node (lf 25233924184) (lf 1130525562596212762) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695879) (lf 8412490000317058220056) (lf 1695879) (lf 1695879)) (node (lf 62126769446929) (lf 8412670159695316156468) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426882073) (lf 116556688949320) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162411) (lf 1130525565817438282) (lf 3162411) (lf 3162411))) (node (node (lf 819742003801809030) (lf 7822338305145354944536) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 136901614297241) (lf 864791192469504054) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305049) (lf 1035944469642133588) (lf 15101305049) (lf 15101305049)) (node (lf 3244399) (lf 12349243412) (lf 3244399) (lf 3244399))) (node (node (lf 1843353) (lf 8412535047308448284716) (lf 1843353) (lf 1843353)) (node (lf 55531042054213) (lf 112155286896698) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 1117024657439916144) (lf 62129856929895) (lf 62129856929895)) (node (lf 1026915279751708683) (lf 7969849215037097885734) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 7231862348606289805445) (lf 1117004867103031372) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 783720904639398026) (lf 819754095341912116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151171) (lf 954868681233039424) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563509310) (lf 1130511269750145062) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1543675923) (lf 8486313005409049673752) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 8486484157588052852788) (lf 1466419) (lf 1466419)) (node (lf 123159866671256) (lf 123153758814280) (lf 123159866671256) (lf 123159866671256)) (node (lf 3277119) (lf 82472499068936) (lf 3277119) (lf 3277119))) (node (node (lf 10268876937) (lf 981868287690981400) (lf 10268876937) (lf 10268876937)) (node (lf 34638576050203) (lf 918834386655871030) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 1035951066443415638) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3449251) (lf 7453250300183650320406) (lf 3449251) (lf 3449251))) (node (node (lf 15235063971) (lf 864785691287486508) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 112157300195386) (lf 56630151028807) (lf 56630151028807)) (node (lf 24696987758) (lf 1130525561388253192) (lf 24696987758) (lf 24696987758)) (node (lf 954862082686615563) (lf 108863060230186) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 1138699) (lf 1035947767908483083) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 864790089333997620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 8855419045659984740416) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 1130534359763107882) (lf 3227913) (lf 3227913))) (node (node (lf 46730922074131) (lf 864774695634288664) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098979476296319140) (lf 9150620987438333214772) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305051) (lf 954875278302806092) (lf 15101305051) (lf 15101305051)) (node (lf 3375445) (lf 104462731952136) (lf 3375445) (lf 3375445))) (node (node (lf 981871590588432522) (lf 9150593950447406153752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372719) (lf 100064014549046) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911075) (lf 8855446081551400173658) (lf 16040911075) (lf 16040911075)) (node (lf 9060565003) (lf 108861718052886) (lf 9060565003) (lf 9060565003))) (node (node (lf 10773348927599370608644) (lf 1026915279751938092) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1477229061188648968) (lf 1035947767908483130) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2023651) (lf 1130496974890811412) (lf 2023651) (lf 2023651)) (node (lf 100064618414134) (lf 909831590682116158) (lf 100064618414134) (lf 100064618414134))))) (node (node (node (node (lf 1597575) (lf 126450682773515) (lf 107764890763326) (lf 1597575)) (node (lf 10847144912192639614982) (lf 8486484153190006341676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 131948912394298) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 16845553686) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046280383705464964) (lf 126452293746699) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1080962874132201524) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 1035940071326974024) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3490073) (lf 16845881406) (lf 3490073) (lf 3490073))) (node (node (lf 30238247673875) (lf 8855301930079440338968) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 100064014319670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 1035944469373567060) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391845) (lf 104463000387596) (lf 3391845) (lf 3391845))) (node (node (lf 12819095707) (lf 8412526040109193527340) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 105557948629050) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 1035953267077333092) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 819749699509993516) (lf 7969849213937586257956) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 2483200005) (lf 112155286896651) (lf 111063962566726) (lf 2483200005)) (node (lf 1515685) (lf 1080958477025542188) (lf 1515685) (lf 1515685)) (node (lf 7449862223) (lf 105561572573248) (lf 7449862223) (lf 7449862223)) (node (lf 16711884985) (lf 1130500274499485732) (lf 16711884985) (lf 16711884985))) (node (node (lf 7600842271574581133446) (lf 9150359763266782461976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491191824) (lf 9150539922645040398388) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426865737) (lf 7114244168) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 16846143582) (lf 3309867) (lf 3309867))) (node (node (lf 48929945346069) (lf 8412634115505134338072) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622837) (lf 981884780365283382) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 1080980466318524500) (lf 7181475939) (lf 7181475939)) (node (lf 3441009) (lf 108861583835156) (lf 3441009) (lf 3441009))) (node (node (lf 15101075609) (lf 94562832302124) (lf 15101075609) (lf 15101075609)) (node (lf 125908377182403) (lf 123151745351738) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324327) (lf 1130485978969063432) (lf 69826438324327) (lf 69826438324327)) (node (lf 1116987274648551468) (lf 108862791794726) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 319495) (lf 1035944469373550603) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 98960878813236) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 981890277923536960) (lf 14698586323) (lf 14698586323)) (node (lf 3219847) (lf 16845684774) (lf 3219847) (lf 3219847))) (node (node (lf 3422740499) (lf 810731504266543128) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 981883683269722164) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454554264) (lf 125352782102600) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211591) (lf 91268592222216) (lf 3211591) (lf 3211591))) (node (node (lf 12416393353) (lf 83569997955096) (lf 12416393353) (lf 12416393353)) (node (lf 483381) (lf 8412670160794827784246) (lf 483381) (lf 483381)) (node (lf 15369543845) (lf 1035953265466703958) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 855785094336987158) (lf 3187075) (lf 3187075))) (node (node (lf 12013887651) (lf 8265006130714777223212) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1035944469373550650) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194289) (lf 1130494775330652172) (lf 16175194289) (lf 16175194289)) (node (lf 981883684142137396) (lf 972878686393663536) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 614411) (lf 119856096591962) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 8043645206227906461748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 8855446067257749012544) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 1130514568956166192) (lf 3244301) (lf 3244301))) (node (node (lf 10182981044251920580612) (lf 83568655548440) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 98964503085108) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1080976068271849548) (lf 15101305045) (lf 15101305045)) (node (lf 3490133) (lf 108860778528776) (lf 3490133) (lf 3490133))) (node (node (lf 1220749) (lf 8855464059666025971736) (lf 1220749) (lf 1220749)) (node (lf 105565935550622) (lf 981884782781349942) (lf 105565935550622) (lf 105565935550622)) (node (lf 16577781959) (lf 8855473103149164445786) (lf 16577781959) (lf 16577781959)) (node (lf 864774700399067160) (lf 828755800259641370) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 99517413499043) (lf 1116987273641525292) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 119855223881786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056403) (lf 1130512368053829652) (lf 2056403) (lf 2056403)) (node (lf 1008906381149601846) (lf 1071961177267748926) (lf 1008906381149601846) (lf 1008906381149601846)))))) (node (node (node (node (node (lf 548869) (lf 9060286522) (lf 999907981276201030) (lf 548869)) (node (lf 12148056197) (lf 8412670155297269645356) (lf 12148056197) (lf 12148056197)) (node (lf 927853687049044106) (lf 1117015860944044090) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224480056518695862450) (lf 1130534358286712852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155085) (lf 1117015861950873696) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 8855301945472603127860) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 8855464081656258527296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 138001998348358) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283283) (lf 83569997725720) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 100060390441014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810637) (lf 9150593979034708475980) (lf 1810637) (lf 1810637)) (node (lf 3440987) (lf 8191327221019652587528) (lf 3440987) (lf 3440987))) (node (node (lf 2080595991) (lf 1035911485635477528) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 8486529194683838267446) (lf 4362592305) (lf 4362592305)) (node (lf 9076870067985174806694) (lf 1080983765792981082) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1008889888475185176) (lf 999900282681540634) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1597587) (lf 136347495383051) (lf 7969903271426765963326) (lf 1597587)) (node (lf 15503646887) (lf 9150593961442522431532) (lf 15503646887) (lf 15503646887)) (node (lf 990904631520952460) (lf 136347898544186) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 1130496975293464602) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 6641602569237720039448) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8043699249423435006004) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 116554004594760) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227941) (lf 1130522266879852612) (lf 3227941) (lf 3227941))) (node (node (lf 84022336846697872777953286) (lf 83568655663128) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 8043645207327418089526) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 8412724220483030745172) (lf 1843297) (lf 1843297)) (node (lf 3424615) (lf 118756651761676) (lf 3424615) (lf 3424615))) (node (node (lf 1302681) (lf 810742499382820908) (lf 1302681) (lf 1302681)) (node (lf 14161633475) (lf 1008911876090232890) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 1080990361923174502) (lf 16175177933) (lf 16175177933)) (node (lf 94562832187403) (lf 122056797306916) (lf 94562832187403) (lf 94562832187403)))) (node (node (node (lf 13221568645) (lf 126450682888203) (lf 8781650087062056714310) (lf 13221568645)) (node (lf 828759099600830600) (lf 7527091336166825705524) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714439) (lf 918839884214009920) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 16845668388) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 810731500642664472) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 1035926877187522612) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769369) (lf 1026940568519524424) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391797) (lf 828743704423596040) (lf 3391797) (lf 3391797))) (node (node (lf 1261056275853262856) (lf 8265096191712208519192) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16711622809) (lf 1080963973643829302) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 1008926169741606998) (lf 15369789603) (lf 15369789603)) (node (lf 3391859) (lf 828747003898052630) (lf 3391859) (lf 3391859))) (node (node (lf 3422855203) (lf 1008900880973905964) (lf 3422855203) (lf 3422855203)) (node (lf 954875284410613892) (lf 136347495497786) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957436235982) (lf 138001058430984) (lf 131957436235982) (lf 131957436235982)) (node (lf 819754097556504628) (lf 12349423658) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1630343) (lf 126452897726550) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 1008905279020417076) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1080969471202082880) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 138001058709546) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 819738700836945944) (lf 14161191059) (lf 14161191059)) (node (lf 819754100241744018) (lf 9150593965840568942644) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1558297154224275482) (lf 136347495776328) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490121) (lf 891813890416492552) (lf 3490121) (lf 3490121))) (node (node (lf 50031738740763) (lf 8412697165899917639704) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 954863185017077814) (lf 1564735) (lf 1564735)) (node (lf 56631493189671) (lf 1080990361923141718) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408255) (lf 972878684648833046) (lf 3408255) (lf 3408255))) (node (node (lf 55528894275619) (lf 9150449846254446313516) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457663250566) (lf 125351037157434) (lf 126457663250566) (lf 126457663250566)) (node (lf 811059) (lf 1130514566540247052) (lf 811059) (lf 811059)) (node (lf 98965375500340) (lf 8781505959779352690736) (lf 98965375500340) (lf 98965375500340))))) (node (node (node (node (lf 1106053) (lf 5771837451) (lf 14497022040) (lf 1106053)) (node (lf 125906229502117) (lf 9150539918246993887276) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 1080989262411497530) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 1130496975025029142) (lf 2007221) (lf 2007221))) (node (node (lf 9887797121270329483274) (lf 1035953265466703883) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4228243495) (lf 954862082686779444) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 1080969471202246720) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 134704671424600) (lf 3195157) (lf 3195157))) (node (node (lf 117110136316053) (lf 864774696171208728) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 981884780365168694) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 1035940072937799756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375457) (lf 7969732107153134878732) (lf 3375457) (lf 3375457))) (node (node (lf 6375596055) (lf 7084360466799689891884) (lf 6375596055) (lf 6375596055)) (node (lf 12953526449) (lf 1035927978309894198) (lf 12953526449) (lf 12953526449)) (node (lf 2040039) (lf 1035951066711900256) (lf 2040039) (lf 2040039)) (node (lf 83571944275992) (lf 7969759141945038684196) (lf 83571944275992) (lf 83571944275992)))) (node (node (node (lf 872488965) (lf 918839882200645639) (lf 8781623061066245931070) (lf 872488965)) (node (lf 1368229) (lf 9150611975841031946284) (lf 1368229) (lf 1368229)) (node (lf 1062970472097415308) (lf 981890277923422272) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 206716307161176) (lf 1130512368456482842) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695883) (lf 774702704563159064) (lf 1695883) (lf 1695883)) (node (lf 35737416605713) (lf 918833288486420532) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348761) (lf 116555346772040) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227943) (lf 1130525565549002822) (lf 3227943) (lf 3227943))) (node (node (lf 6715326495144419672198) (lf 1080947480969412632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184567) (lf 864791191127326774) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818520) (lf 1008922873220038740) (lf 193520556818520) (lf 193520556818520)) (node (lf 3441003) (lf 91269397528596) (lf 3441003) (lf 3441003))) (node (node (lf 15100797081) (lf 7822239236948668891180) (lf 15100797081) (lf 15100797081)) (node (lf 55530236715075) (lf 1080969471201902650) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906480301) (lf 1117019159881777254) (lf 15906480301) (lf 15906480301)) (node (lf 94563771711499) (lf 972878685722574886) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 11074183301) (lf 1026932871938015243) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 8264961099116549947444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 8265096213702441074752) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 1130500274633703462) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456905) (lf 8043591147639215128600) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 98964502921268) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762026649) (lf 1026943867054456904) (lf 136903762026649) (lf 136903762026649)) (node (lf 3522871) (lf 6493929528659879837704) (lf 3522871) (lf 3522871))) (node (node (lf 10268893321) (lf 8855392002071987912728) (lf 10268893321) (lf 10268893321)) (node (lf 4228341787) (lf 8043699250522946633782) (lf 4228341787) (lf 4228341787)) (node (lf 1876069) (lf 1080983764853276758) (lf 1876069) (lf 1876069)) (node (lf 3375481) (lf 7969732112650693017622) (lf 3375481) (lf 3375481))) (node (node (lf 3422904355) (lf 1080958476085575724) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 981896874993221690) (lf 1630279) (lf 1630279)) (node (lf 1080995317645164718) (lf 16442785800) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 98965106786356) (lf 104465013653546) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 9739988966106397196292) (lf 8456421387) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 1080962874132086836) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 8412697187890150195264) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 1130514568553513002) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 8855256894083166552088) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 1026919679543509044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029675162) (lf 136347898544200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440973) (lf 1071957875511640072) (lf 3440973) (lf 3440973))) (node (node (lf 85232590957989897410068490) (lf 8412724187497681911832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 100062672371766) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400242012121219142) (lf 8412724223781565628506) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 83571943604235) (lf 7969849206241004863510) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 10773132750418740527108) (lf 94563771940908) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964745) (lf 136347495612474) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 1130534357749841932) (lf 2007251) (lf 2007251)) (node (lf 1116991672963498036) (lf 7969885249331675054128) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 1597573) (lf 123154631229498) (lf 1071975470918910040) (lf 1597573)) (node (lf 56628540137507) (lf 94565114232876) (lf 56628540137507) (lf 56628540137507)) (node (lf 182524098199564) (lf 1080990361923141690) (lf 182524098199564) (lf 182524098199564)) (node (lf 8121147479) (lf 1130512368188047382) (lf 8121147479) (lf 8121147479))) (node (node (lf 11610988677) (lf 126450951569419) (lf 11610988677) (lf 11610988677)) (node (lf 11879702695) (lf 1026919677798449204) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1116998269160849472) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 1130511271360757822) (lf 3277079) (lf 3277079))) (node (node (lf 117110136283269) (lf 8412580072309605793816) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322647) (lf 100062672142390) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 1117004866230616140) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490145) (lf 909828289194442764) (lf 3490145) (lf 3490145))) (node (node (lf 1564831) (lf 810742496698466348) (lf 1564831) (lf 1564831)) (node (lf 5033746499) (lf 9150666024534118629430) (lf 5033746499) (lf 5033746499)) (node (lf 2040049) (lf 1117015861346893920) (lf 2040049) (lf 2040049)) (node (lf 83572212875288) (lf 972878685588357156) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 1409392645) (lf 1035933474257109003) (lf 122058944790596) (lf 1409392645)) (node (lf 1368201) (lf 1080958476085968940) (lf 1368201) (lf 1368201)) (node (lf 7449731147) (lf 105560230395968) (lf 7449731147) (lf 7449731147)) (node (lf 16712130777) (lf 1130534358689366042) (lf 16712130777) (lf 16712130777))) (node (node (lf 1433759) (lf 8486276976612030644248) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 8486457135990288580660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 119852807929928) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195179) (lf 1130534361910591562) (lf 3195179) (lf 3195179))) (node (node (lf 819742003734659206) (lf 918817892639277080) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526453) (lf 918834384642572342) (lf 12953526453) (lf 12953526453)) (node (lf 123709958095064) (lf 8855473099850629562452) (lf 123709958095064) (lf 123709958095064)) (node (lf 3285391) (lf 972878684514615316) (lf 3285391) (lf 3285391))) (node (node (lf 1581201) (lf 819749697295401004) (lf 1581201) (lf 1581201)) (node (lf 55531042086981) (lf 116553870278714) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574827) (lf 1103463281693196296) (lf 69826572574827) (lf 69826572574827)) (node (lf 1035922479140667403) (lf 8781505954281794551846) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 1105927) (lf 116557292945492) (lf 1105927) (lf 1105927)) (node (lf 95669055742090) (lf 8855256909476329340980) (lf 95669055742090) (lf 95669055742090)) (node (lf 5839151123) (lf 8855392024062220468288) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 1130512369261789222) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 810731502924365848) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 981883681927544884) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454554264) (lf 125351439925320) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3350935) (lf 7969669054559328321544) (lf 3350935) (lf 3350935))) (node (node (lf 12416393365) (lf 1008889885857857560) (lf 12416393365) (lf 12416393365)) (node (lf 32439015923739) (lf 8855355989767643299894) (lf 32439015923739) (lf 32439015923739)) (node (lf 195719848296484) (lf 1080987063388209238) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473785) (lf 8191120063133374562326) (lf 3473785) (lf 3473785))) (node (node (lf 11476983971) (lf 7527136367765052981292) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 116554004594746) (lf 56630687899719) (lf 56630687899719)) (node (lf 202317723713584) (lf 1130534357481406472) (lf 202317723713584) (lf 202317723713584)) (node (lf 98961818288135) (lf 882806693846089776) (lf 98961818288135) (lf 98961818288135)))) (node (node (node (lf 106507) (lf 119853881704455) (lf 106507) (lf 106507)) (node (lf 1062946280693907620) (lf 7527136372163099492404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117112149942421) (lf 981890280339488832) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 138001058758704) (lf 3293449) (lf 3293449))) (node (node (lf 29138736029701) (lf 83567716024344) (lf 29138736029701) (lf 29138736029701)) (node (lf 1098979476296319124) (lf 1035926878798266420) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853205) (lf 9150539935839179931724) (lf 14832853205) (lf 14832853205)) (node (lf 3391829) (lf 7969849198544423469064) (lf 3391829) (lf 3391829))) (node (node (lf 1269909) (lf 1008889887871205400) (lf 1269909) (lf 1269909)) (node (lf 106115691372703) (lf 8265123229802647207990) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577847527) (lf 9150593986731289870426) (lf 16577847527) (lf 16577847527)) (node (lf 136348502523915) (lf 7969885235038023893014) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 11611185315) (lf 1035922479140896812) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 119853881704506) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 1130500273425743892) (lf 2023635) (lf 2023635)) (node (lf 100064886849590) (lf 12752191550) (lf 100064886849590) (lf 100064886849590))))) (node (node (node (node (lf 1204363) (lf 7114014727) (lf 7969876249829001691198) (lf 1204363)) (node (lf 10847144912193109417990) (lf 981879283881033772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871693) (lf 136347495776314) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800631) (lf 1130525562327777302) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 131948912394247) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1116991671688036404) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215052822) (lf 112157300195400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3522841) (lf 1130525565012131902) (lf 3522841) (lf 3522841))) (node (node (lf 47830433718291) (lf 9150449835259330035736) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076626847213796245654) (lf 864791188845625398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373598) (lf 116555346788436) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424613) (lf 107761535320076) (lf 3424613) (lf 3424613))) (node (node (lf 14966579355) (lf 8486313016404165951532) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 918839882200645690) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 1080989262411546724) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 94561892663307) (lf 8781505953182282924068) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 4630814725) (lf 112159514787912) (lf 118760544075846) (lf 4630814725)) (node (lf 1351817) (lf 1116987274044571692) (lf 1351817) (lf 1351817)) (node (lf 13893198023) (lf 7822338327135587500096) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 1130507971080994852) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187857) (lf 774702707247513624) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 954862085505450036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972287513) (lf 131948912230472) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178801) (lf 16846274670) (lf 3178801) (lf 3178801))) (node (node (lf 48929945346057) (lf 918817893981454360) (lf 48929945346057) (lf 48929945346057)) (node (lf 136901614280857) (lf 1008906378532159542) (lf 136901614280857) (lf 136901614280857)) (node (lf 6778806339) (lf 1117009263874359380) (lf 6778806339) (lf 6778806339)) (node (lf 3457393) (lf 7969885233938512265236) (lf 3457393) (lf 3457393))) (node (node (lf 1008911880251703440) (lf 918828887084318764) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 125908377247941) (lf 125351037042746) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833839) (lf 1130488177992351752) (lf 61030076833839) (lf 61030076833839)) (node (lf 1116987273641295883) (lf 118758396592166) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 581639) (lf 1117009264881107028) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 918833285130829876) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1008911876090413120) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 1130522264866586662) (lf 3227907) (lf 3227907))) (node (node (lf 5570224147) (lf 819738698957897752) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 8412724202890844700724) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 126450951569480) (lf 1794139) (lf 1794139)) (node (lf 3227975) (lf 93467615510536) (lf 3227975) (lf 3227975))) (node (node (lf 14563877001) (lf 1080947480969527320) (lf 14563877001) (lf 14563877001)) (node (lf 483373) (lf 8486457137089800208438) (lf 483373) (lf 483373)) (node (lf 9003074083391570215076) (lf 125351439925334) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3219847) (lf 882806692101259286) (lf 3219847) (lf 3219847))) (node (node (lf 15235113123) (lf 8412580083304722071596) (lf 15235113123) (lf 15235113123)) (node (lf 127007486173379) (lf 116555346772026) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507124990128) (lf 1130496974353940492) (lf 132507124990128) (lf 132507124990128)) (node (lf 1026919677798285323) (lf 999900284157935664) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 1155211) (lf 1026943869403299936) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 8265006135112823734324) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 9150593972437638709312) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 16443113520) (lf 3293453) (lf 3293453))) (node (node (lf 10182981059645083369476) (lf 981868287690752024) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307680295) (lf 9150666023434607001652) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305037) (lf 112158642454604) (lf 15101305037) (lf 15101305037)) (node (lf 3539285) (lf 111059801817096) (lf 3539285) (lf 3539285))) (node (node (lf 1810581) (lf 9150611964845915668504) (lf 1810581) (lf 1810581)) (node (lf 105565935485086) (lf 8412724203990356328502) (lf 105565935485086) (lf 105565935485086)) (node (lf 15503777959) (lf 1035947769519194202) (lf 15503777959) (lf 15503777959)) (node (lf 83571943997464) (lf 855785094605422618) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 125906229436579) (lf 94566456295468) (lf 125906229436579) (lf 125906229436579)) (node (lf 113813212455107) (lf 1026943867054456890) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056371) (lf 1130514567077117972) (lf 2056371) (lf 2056371)) (node (lf 1026920777309929483) (lf 13154844740) (lf 1026920777309929483) (lf 1026920777309929483)))))) (node (node (node (node (node (lf 286731) (lf 4832313355) (lf 13557497930) (lf 286731)) (node (lf 15369412773) (lf 8486457131592242069548) (lf 15369412773) (lf 15369412773)) (node (lf 981897982156300426) (lf 123153758814266) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040053) (lf 1130488178931875862) (lf 2040053) (lf 2040053))) (node (node (lf 9887652990688889487364) (lf 1117015860944044043) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 9150449850652492824628) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1026926276613275712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293455) (lf 138002266783818) (lf 3293455) (lf 3293455))) (node (node (lf 12147957909) (lf 1080947480969297944) (lf 12147957909) (lf 12147957909)) (node (lf 11437512780695877238806) (lf 918834384642457654) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 8486529206778466173004) (lf 1826911) (lf 1826911)) (node (lf 3473755) (lf 81373255860236) (lf 3473755) (lf 3473755))) (node (node (lf 4228112411) (lf 1116976278525526040) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 1026920777712959542) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711999717) (lf 1117012562812010586) (lf 16711999717) (lf 16711999717)) (node (lf 1026904286984699928) (lf 6272640672762163413028) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1597603) (lf 136348770959418) (lf 118760007204926) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1008900882987483180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062962225558880396) (lf 918839882200711232) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130743) (lf 1130500273828397082) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 774702702684110872) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 8265060178308352278580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106603545) (lf 981901273039798344) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309861) (lf 1130514570432561222) (lf 3309861) (lf 3309861))) (node (node (lf 84023517438318590189256710) (lf 1008889885857742872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107974297) (lf 8265006136212335362102) (lf 101717107974297) (lf 101717107974297)) (node (lf 193520556818520) (lf 1008922871877861460) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457383) (lf 828744804740546580) (lf 3457383) (lf 3457383))) (node (node (lf 1581215) (lf 819749694074175532) (lf 1581215) (lf 1581215)) (node (lf 15235375299) (lf 1026926274868150330) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 1117019159479009382) (lf 16175177901) (lf 16175177901)) (node (lf 918828887084204043) (lf 7453250308979743342630) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 10000375941) (lf 136348502523976) (lf 122059347443786) (lf 10000375941)) (node (lf 1400875) (lf 7822239241346715402292) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8855355995265201438784) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 1130525563267301412) (lf 2007261) (lf 2007261))) (node (node (lf 1187981) (lf 7527082313574408159256) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 98963160743988) (lf 12953460909) (lf 12953460909)) (node (lf 66526426767385) (lf 119853881704520) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522869) (lf 81372987424776) (lf 3522869) (lf 3522869))) (node (node (lf 1261056275853246472) (lf 8412670144302153367576) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9150449853405433594008) (lf 1116992771199664182) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15504007363) (lf 1026940568519524438) (lf 15504007363) (lf 15504007363)) (node (lf 3424627) (lf 6272631657866327261206) (lf 3424627) (lf 3424627))) (node (node (lf 2886000675) (lf 1026915279751823404) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 8456306746) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957436235950) (lf 1130507969201946632) (lf 131957436235950) (lf 131957436235950)) (node (lf 98959939239947) (lf 972878685991010346) (lf 98959939239947) (lf 98959939239947)))) (node (node (node (lf 1122313) (lf 126450683002891) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 1026919677798334516) (lf 3288703013) (lf 3288703013)) (node (lf 1531272257522516036) (lf 1116998268757917760) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3482023) (lf 1130507971483648042) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 8264961083723387158552) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1008905281033994292) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 8456585288) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195211) (lf 12349145096) (lf 3195211) (lf 3195211))) (node (node (lf 10404224882845061103626) (lf 8486484142194890063896) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 1008906378532274230) (lf 35738356244535) (lf 35738356244535)) (node (lf 65428391780391) (lf 126452293746774) (lf 65428391780391) (lf 65428391780391)) (node (lf 3441023) (lf 999900282413105174) (lf 3441023) (lf 3441023))) (node (node (lf 55528894341157) (lf 864785694911365164) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 126450683002938) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 16442818572) (lf 679987) (lf 679987)) (node (lf 1080962874132037643) (lf 107763951239216) (lf 1080962874132037643) (lf 1080962874132037643))))) (node (node (node (node (lf 1138821) (lf 119855827861562) (lf 14899675230) (lf 1138821)) (node (lf 125906229436549) (lf 954857687458938924) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 1117018059967332410) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 1130500273559961622) (lf 2023543) (lf 2023543))) (node (node (lf 9887797121270128132100) (lf 1117018060974129252) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449468967) (lf 98961818452020) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 1116998268758081600) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293461) (lf 138003206307928) (lf 3293461) (lf 3293461))) (node (node (lf 12147925125) (lf 7527136356769936703512) (lf 12147925125) (lf 12147925125)) (node (lf 105015642841239) (lf 1008906378532044854) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 1080976068272013388) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408225) (lf 828755799320117260) (lf 3408225) (lf 3408225))) (node (node (lf 6375858207) (lf 810742495758942252) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 1080963973644107830) (lf 106115624272048) (lf 106115624272048)) (node (lf 16712081637) (lf 8855473106447699329120) (lf 16712081637) (lf 16712081637)) (node (lf 1080947482513244184) (lf 7969786163542802956324) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 1409359877) (lf 954868679756480519) (lf 8781650082664010203198) (lf 1409359877)) (node (lf 12416589991) (lf 1035922479409578028) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 1008911876090298432) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 1130514567479771162) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302663) (lf 8043555118842196099096) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 954862082821095476) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882121) (lf 1080980466318344264) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 1130534361642156102) (lf 3260711) (lf 3260711))) (node (node (lf 711652314142883974) (lf 1116976278525247512) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416639129) (lf 8855301946572114755638) (lf 12416639129) (lf 12416639129)) (node (lf 23623114840) (lf 1026937270387376212) (lf 23623114840) (lf 23623114840)) (node (lf 3457387) (lf 96766955749396) (lf 3457387) (lf 3457387))) (node (node (lf 15101075615) (lf 819749695953223724) (lf 15101075615) (lf 15101075615)) (node (lf 46734412161093) (lf 1116998268757737530) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994217999302828) (lf 1117024657037197418) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 94567328825388) (lf 999900283486847014) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 13221666949) (lf 1035940071326973963) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 8412535051706494795828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 8412670166292385923136) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640414) (lf 138001058676774) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1450129) (lf 8264952076524132401176) (lf 1450129) (lf 1450129)) (node (lf 16174817457) (lf 8265123228703135580212) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930329) (lf 123152416637000) (lf 136904298930329) (lf 136904298930329)) (node (lf 3391803) (lf 828744803935240200) (lf 3391803) (lf 3391803))) (node (node (lf 14563877015) (lf 9150539907251877609496) (lf 14563877015) (lf 14563877015)) (node (lf 3959775259) (lf 8412634131997808754742) (lf 3959775259) (lf 3959775259)) (node (lf 195719848542276) (lf 1117012562409111638) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408249) (lf 91269531746326) (lf 3408249) (lf 3408249))) (node (node (lf 11476967587) (lf 1116987273641410604) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 1008918473160097850) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407076245678) (lf 16845438984) (lf 131407076245678) (lf 131407076245678)) (node (lf 98960878764043) (lf 7969849217236121141290) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 9740205138888510980100) (lf 1008926172627337306) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1116991671687921716) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 8486484164185122619456) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178761) (lf 16845717546) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 9150404799263056248856) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 1035926877456089140) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029609626) (lf 8265096220299510841420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457357) (lf 7231979435594699227144) (lf 3457357) (lf 3457357))) (node (node (lf 14698143899) (lf 8486511163792654336024) (lf 14698143899) (lf 14698143899)) (node (lf 96111964126363120197550110) (lf 1080963973643943990) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012121219110) (lf 8486511200076538052698) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 9060401163) (lf 8191210135125922136086) (lf 9060401163) (lf 9060401163))) (node (node (lf 10773348927599370608674) (lf 981879282807144492) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933166948361) (lf 8456421434) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007219) (lf 1130485979774369812) (lf 2007219) (lf 2007219)) (node (lf 98964502642699) (lf 118759067680816) (lf 98964502642699) (lf 98964502642699))))) (node (node (node (node (lf 1204359) (lf 125351036928011) (lf 1071978769453793374) (lf 1204359)) (node (lf 10846928735012479320070) (lf 1080958476085805100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495237412451287052) (lf 1117019159478976570) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 1130514567211335702) (lf 8121147447) (lf 8121147447))) (node (node (lf 13758472325) (lf 1080990361923141643) (lf 13758472325) (lf 13758472325)) (node (lf 12819243183) (lf 1035926877187407924) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 112155958018120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 1130512370872401982) (lf 3293463) (lf 3293463))) (node (node (lf 7822230218758660702340) (lf 8486367048604578218008) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 1080963973643714614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451359) (lf 1008922871206690900) (lf 69825364451359) (lf 69825364451359)) (node (lf 3514795) (lf 12349177868) (lf 3514795) (lf 3514795))) (node (node (lf 1826975) (lf 8043591158634331406380) (lf 1826975) (lf 1826975)) (node (lf 13356277955) (lf 1080963974583681078) (lf 13356277955) (lf 13356277955)) (node (lf 136355549855972) (lf 1035953265735155812) (lf 136355549855972) (lf 136355549855972)) (node (lf 810742494416699403) (lf 999900283352629284) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 2483134469) (lf 105560230330375) (lf 8191327254005001420868) (lf 2483134469)) (node (lf 1450149) (lf 1116987273641803820) (lf 1450149) (lf 1450149)) (node (lf 6375989319) (lf 1080969471201968192) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 1130494776941264932) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695903) (lf 774702705905336344) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333678124) (lf 954862084163272756) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526963769429) (lf 123151745466440) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244331) (lf 16443441240) (lf 3244331) (lf 3244331))) (node (node (lf 1253401) (lf 8043699234030272217112) (lf 1253401) (lf 1253401)) (node (lf 136902151184565) (lf 954863182198407222) (lf 136902151184565) (lf 136902151184565)) (node (lf 1859683) (lf 9150621005030519259220) (lf 1859683) (lf 1859683)) (node (lf 3375473) (lf 104463537258516) (lf 3375473) (lf 3375473))) (node (node (lf 1843345) (lf 819749698637578284) (lf 1843345) (lf 1843345)) (node (lf 97926090784102505085681668) (lf 5771952186) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826572574823) (lf 1130484879457419272) (lf 69826572574823) (lf 69826572574823)) (node (lf 94565113888779) (lf 107763280150566) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 73735) (lf 116554004594699) (lf 73735) (lf 73735)) (node (lf 94569476931722) (lf 819754096684089396) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107586627) (lf 9150539929242110165056) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 1130514568285077542) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 8855247886883911794712) (lf 3422724115) (lf 3422724115)) (node (lf 3959873587) (lf 8855419039062914973748) (lf 3959873587) (lf 3959873587)) (node (lf 136354006204568) (lf 1080989262411497544) (lf 136354006204568) (lf 136354006204568)) (node (lf 3547567) (lf 84671522357256) (lf 3547567) (lf 3547567))) (node (node (lf 14563877013) (lf 1026904284635775000) (lf 14563877013) (lf 14563877013)) (node (lf 11584834533905444192282) (lf 954863182332723254) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369789637) (lf 1117015860944044118) (lf 15369789637) (lf 15369789637)) (node (lf 3506553) (lf 96767089967126) (lf 3506553) (lf 3506553))) (node (node (lf 12013854883) (lf 7822284272944942678060) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1008922871206674490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 24696987696) (lf 1130485979237498892) (lf 24696987696) (lf 24696987696)) (node (lf 98961818288139) (lf 891813893100847152) (lf 98961818288139) (lf 98961818288139)))) (node (node (node (lf 221195) (lf 1117012563684425818) (lf 221195) (lf 221195)) (node (lf 1062946280693907596) (lf 7822284277342989189172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237829) (lf 8412724209487914467392) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 1130507971886301232) (lf 3178765) (lf 3178765))) (node (node (lf 46730922074117) (lf 918817891968040984) (lf 46730922074117) (lf 46730922074117)) (node (lf 1098977826827436180) (lf 1080962874132480052) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853197) (lf 981896874993303628) (lf 14832853197) (lf 14832853197)) (node (lf 3424597) (lf 107761266884616) (lf 3424597) (lf 3424597))) (node (node (lf 1269901) (lf 8486529178191163850776) (lf 1269901) (lf 1269901)) (node (lf 864796144030826654) (lf 8412697182392592056374) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911047) (lf 1026940568922259546) (lf 16040911047) (lf 16040911047)) (node (lf 774702707851493400) (lf 118757322850326) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 12148056227) (lf 94565114118188) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 1080983764853276730) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 1130507970007253012) (lf 2023603) (lf 2023603)) (node (lf 954863182198259719) (lf 972881985465417790) (lf 954863182198259719) (lf 954863182198259719))))) (node (node (node (node (lf 1335435) (lf 7114014731) (lf 108864402407486) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 8855419034664868462636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 8456585274) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 1130534358420930582) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 136348770959466) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 98964502806580) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 1080976068271767624) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 1130534361105285182) (lf 3195163) (lf 3195163))) (node (node (lf 30238650343447) (lf 864774699795087384) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 7527136373262611120182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 1080980466318360660) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457381) (lf 7969876222341210996748) (lf 3457381) (lf 3457381))) (node (node (lf 12819095703) (lf 810742498040643628) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 954868679756480570) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 125352782151780) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 94567328596012) (lf 107763145932836) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 9463472261) (lf 116557292929096) (lf 122059079008326) (lf 9463472261)) (node (lf 1515697) (lf 819754092120686644) (lf 1515697) (lf 1515697)) (node (lf 14966972619) (lf 918839882871832640) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 1130512369127571492) (lf 2056411) (lf 2056411))) (node (node (lf 1140957193) (lf 6715425574329711493144) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333661712) (lf 981883680853770292) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526426865689) (lf 136347495612488) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211569) (lf 1130534363252768862) (lf 3211569) (lf 3211569))) (node (node (lf 48929945329673) (lf 9150503878454858579992) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526425) (lf 1026920777310076982) (lf 12953526425) (lf 12953526425)) (node (lf 7181492323) (lf 116556689129556) (lf 7181492323) (lf 7181492323)) (node (lf 3482023) (lf 111060607123476) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 954857684640153644) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 126450682888250) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324303) (lf 1130493675550572552) (lf 69826438324303) (lf 69826438324303)) (node (lf 1116987274916986924) (lf 122056931524646) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1122439) (lf 1117009265149542484) (lf 1122439) (lf 1122439)) (node (lf 3288703019) (lf 954862082686664756) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 1026926274868330560) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 1130525563401519142) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 7084369463003828371480) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8486511179185817124916) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 1080990361923141704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293511) (lf 828759097586614280) (lf 3293511) (lf 3293511))) (node (node (lf 14564139161) (lf 1116976278525362200) (lf 14564139161) (lf 14564139161)) (node (lf 532533) (lf 954863183674900534) (lf 532533) (lf 532533)) (node (lf 1892455) (lf 1080989262411497558) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 891813891356016662) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 8486367059599694495788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263053914246) (lf 1080980466318344250) (lf 113263053914246) (lf 113263053914246)) (node (lf 974947) (lf 1130500272888872972) (lf 974947) (lf 974947)) (node (lf 1026919680415924276) (lf 7231979457584931782704) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 1269899) (lf 1035951068658057312) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 8412580087702768582708) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 1008911878103760960) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 16845766704) (lf 3162383) (lf 3162383))) (node (node (lf 117108257235091) (lf 1008889885857628184) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239992635415) (lf 1080962875072053300) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843421) (lf 8265123241897275113548) (lf 1843421) (lf 1843421)) (node (lf 3359063) (lf 118756383326216) (lf 3359063) (lf 3359063))) (node (node (lf 1810573) (lf 1026904286380720152) (lf 1810573) (lf 1810573)) (node (lf 864796144030826654) (lf 1008906379203444790) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 127008828350631) (lf 1080983764853407834) (lf 127008828350631) (lf 127008828350631)) (node (lf 954846692946640920) (lf 909828290133966874) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 12148121765) (lf 918828890439909420) (lf 12148121765) (lf 12148121765)) (node (lf 120410282221763) (lf 1035951066443415610) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 16442884116) (lf 1859795) (lf 1859795)) (node (lf 1035927976698888203) (lf 972885284000301124) (lf 1035927976698888203) (lf 1035927976698888203)))))))
set_option maxRecDepth 524288 in
private def p27586 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec02d8a3b1b96027405e80c32262370a6e5c07b00b61a04341865b0cbe1a7c356821918e300240b4487581020a7412a912921de018401f90d28a23067c0488a2f14763af473f8285061214443618599113a388c43a8e5e913b01e402d81c72236093435588938eba1ad243acebd061239fc048819f0a221b0c2cc8435048e01e414286410c7e062426f8875143a09d411d823d11260274341865f1c9e1ab488d489381863712361c079033e28bc31f9083147601847178e571d6606240e3843b21ee02f406180c11b9643546f245c3807e01c2288c079145e18fc8418a3b050a224c15782b10a2238bc72b8eb30312016c88d843b2191145e36186ac8a2318fc2cc8ebb0a22016c89c88748a2310d42cc8ebb00f2144432f86ad2236396a288c63f0d061ccc04e85c30a22145c6b881b918e1224e5178a3b050a44d421a85990b821ccc32f86ad1126397c02d911a912718fc44e858b112644ec6bc489d8c7e22746bf913ba23644e626f8e22a26b18fc88fd0831d6128be2218a34812339fc89a825f0121198e142863f22660ac41248d7900f2448472d8eab1c62446c21c86630d5902460cf8a3b1c62190489a8247145e09d489c8079061244842f885f90b0a3af473f82850c7e177489d8eb1012244cc72d8eab038e446c21c823d0d56440c32d90f70d6a05941268dab8b6a35f2048c07d033e28ec142863f1b4a35ec60a8dab012244c404c85bf2206101c05c911ea27716641a78c12945f0c242f885f90b0a3af432085dd145d44e68779135061217c42fc85851cfe3af432085dd145e09846f44a2f945e28cc2da8a30a26b0c2489a91291cdd44de33f875b0ced44a6040829d04aa44a4877513580c239bc040829d04aa0964877801321a703148695133983216d4609513180c2434c321912f807e01040c0512d886a10e475346638cbe059489540058d521ac432b86630cde1b7c002512b8d060272894c07d033e0a7412a838104de0c2c1225127813a19fc34186570cbe19bc36e8005800a01ba892c74b0db9399614e8e64a23f067c51d837d07020e0c17d82bd0d7a195c33f86a9013a087488f51238d621c2c36f512180b6017472a511f82ca388a88ec1bf04b1446e0e38218a2330e5424a83daa22f008c12c50c19cf6420c73c507d808241f251dc07f218128d631f8522946328c451a85bb147544568418eaca227034406c90e11c49444671690831c5d443e036800102490aee15d809ca21b021c15a867922171d7435f51098e961a4a883c6930d871d2c34142bb8d0e0aec33186c29c0f441c719818d1c0d441e0c281891c39001600283d8a20b01dc03c8e24a207030c6e74309854206541c083091d1544062dd899ca1fb43f487f825d1c4e061470750ff9c4a061470650fd9c12061471046918eb61a4285dc06d013a42ec33750fb892a04aa87cc1d504b143de140805b013a42fc34183830cbe0de435682fb042d43d6862838305f60de286cd0d90d5143ce15a9081042d43c63ad86a8a1df190413b827b01020a740e78258a1db10fc29150eb8eba1a02874c195052e0e2c1be50e78cae19bc03650e5832a438e1c4837ca1c3066c85950df81be04b286ec12500da436e34890d98eb619ba346c75d0d19435e3b18742a18f020486350d5807e434e0a68070a1a302e42914ded82ee37b2867c697038e085c866c6630d61432e3b2872b8ebe1caa864c6b1013a198c34350c18c7e4302863c29d04a943160e38216a187148c75f50c181ce05ca85fc2b5217b027435e90bb8eb619fa85cc63f086e10cc75790831d691cf623d81168ccf199c39e50b78c32423e8478650a16b0314038466d8c2219b432850b38c7e42c603f8172a15f110c291505f8c22417a1bdc6110c5d0de61bd80b506f11b3615285cf016e0df2335c4c12119076633586cc83af075c0ec8604a15b1bec31886698cd21d5a855d09b0cdb19b43b04093812610b2854c6110ca51b163af86c4a14b1834852466d8cda1d3431850a78c3e0f5424b50a585b60bd2851c1a306fa02e429049dd93ba0d644e350a18c4e181c196863ca13f1844318509d8d9611a284dc61d0ca51b263b186c8a133048c18247478c0e0d0431e46f78e8e17a2365c7530ded1a6e334869a8ccb19943658304a12f125c37986ff8ec61bfa84ac5d90c95424e01180250a951b6631184ad08b3048c24c43b7889e11641db800b0db21d6c32a50918c9e423e2e987610ec61cda846c62d2117149c844c7510ea61c42843c4a3210b11342335083810610f41cf840aa1031aa483fc75b0d790f7e03283dea0fb017c065815300e141ee39a869483a702b4059802883a307440e98604a0f3019421e83dea0ef18ec0af84daa0eb13f4214452b8a1a14aa839c0cb00be0574038507189fa10b2837c5ad0c9541b66e584df1ba51476032839707c1146628e80b70a3141ae10781fd005141a630b84c50c61419e282864aa0cb0a7c12a50638c5e1544830c74f0e371d7c38d505f8c5e194482ec74d20b71d8c3b045ed8c2a12cc31844cf8bea17b419984cf0c7934a682d8d29094a355282dc4ab096e347a82cc6170c61282e62a83611415415e22e845f005141560ea829b044d414e284845109c54146254904ca09f413c25584af185d413e61584c118b92d9e8278b3909822d9a827c4ab095e2cf2826c3d507e1) (q (ReplayFast.packedGroup 6 0x389c703882104b608a411c8dbd0186370471180b91c56389c141881f103a307c71282a7038e094435b86b50e961d7435686bf218a446c1b5855f057a17442e24e0786ba208412d82551c4a097411d8e20946335dc51890e51c5128c66bb825b218e066c51890e31ce9370e30d850f0ca508be114822f1c7a097473b4da580fe36926e0c1cf04ad36fe6bb819b0701369612b8255004602d48594657848e0e340bb86571bbe099471d4a3b833228ea6c0c02d005e37840bc8df69aef0a94638c297000928c60cd8a3b0bfa17c41548005054a438c1c0831d02ee08b432b47618ec61d848544a1d9c4a16647174733a0da36f2366c5770b9d19761548005054a1b341c1819507020bec11283110b8e173c2e88445088e08b411a91031c360afc360874b0cba1a4c50e827f0e65287602c8e711cd6444c0c690fa8e67016415285cf088e111422080790e66381c0c690e11d5a374c7238eb301a2070c018839500151b361bc82250d99059621b843302c921d62e7858b0b951cce2e385cf0ba210bc15d46c3849a027487586b48caf195c6388ddc8cf318fc73690831cd5198e3a586ac8cbf38346f98dc30cb704e4092465784d2098471c45c18e9619ca159c05b143905a62cc8e5682cb395c8418e548123016404e9107025500d631f84950a46397a002c1651d1608ec01a863f223e090c72280351d623af473f80911c360c242f885f90b0a05a432080050ad216cc2ee864121ca0a7413a8e6b04ba28c2002ce7f2206020c0e0805b1d7a0a1432186410c7e086435486570cde00146e4803100da04e46fd90e50172102c203817b073210b2002cebd0872373c041863f000a0fac75190e5073202e42054169806a024475e8e7f050a0c2431f85fd0be2198c1bc831d056605a47058e17210608ec70a8e090ad2097444e416982ca0c242f8863f1d7a39fc01a866306f20bec2fe8091063a0acc02c85c12106091c03c8285038e4314355865b0d6a093412e8261048608ec6ec8e3f1b7e05dc21c80c321fa05a22e0c079050a395c0e390c50d56196c35a824d04ba08ec72042b38d8619e402c837905f63af4142863f0bf217c404190830b0a21d405c829d0816392c7358025087215a48708c89112a087487f86ad0cbe1a0c399809d0566170243ac63f2106020c1be80b70346102c013825910ea392a361c63f1c2e3834041829d04b20df401380b70815198e04883090cc63604331803501220c2475e863f0bf217c433c90830b0a35dc3618e4a9aef17f42f88389063a399431f908301060e0405b81a30816009c12c88759cd639c42b484951ac519e63618e6c8cc700d41c48e87061202441c48355017202ac75e8e7f0c7e102c01290e11c9e17c42fc863f2106161432085dd050a3a142b48da50cc622722e1c63f0ac7420c75540359d160e242e18875006a071c75e85991d16016c21a807b1cfe0a141bc82fb0662431435586ad0cb6197c35a8733049a097415682b1191e324464685c10c2216442b190631905170e75e80350b3235dc7458875086a01ec73f828502d206142e1825d04c208ec71081771bb1170e0e3805b049a1acc35a86570cb61af435590f5056905a60e3825f21ed00d675e8e7f012201ec21a88751d1635dc6e085c3006a431c889805b050a065487280b902d205dc6ee82690cf105a603d863f21fe389404e86810cb61a7c0b484df0a4639c22e1d0c7017a030c0608dc31bba017c0ad85c2806b431c753803521fd3a9e87b81c10cf308ec71c4035a18e066c85980e11be6016c142838902ee0de46ee82fb006a021c33b86790cae196c35486bf043a0ae42d985b71471370674586411b8208ec13a4dc181220c243614d779d1621d475e80911cfe0c246bb8d818d8638326bbc07b050a19041238599038e090c11d8dbb1c1209d4061825d113a093451c85b70d6a442c15c4c7184ba376243ac30910ea393a50ec02f00d921d675e83091cfe02443618e4b0b3219041c4823b04ea38dc12e89cb06b22782361c29d06ab17f42f8819521ca0c741c04091861221d4048434f9cae15a475340918122059215bc75d0cf1093e85e82b882cb0c2472d40919d7a0c24048816518e239fc31f824f21061b0c12e8e4104763a1a127cebd0ad23aaa0b2c19f147638c475e8c71033e024473f830906ca0d5451d91050b32093c72f8a2f1caa15848908599086a0a143208a1d04be0d3c0b289cb183e195c13a81ff0b6e1af4535835f056d2876320863f1aee078412e82751439093e320863f09be360c2db85dd1afd059633f86b3049a093c0e181651c6e027411e80c31b810d5675e8c71033e28ec88280911cfe097c1aa4d778c7e360c2db8d7f0b2a16446c08d770aa242a42b3d05b0e3113867558a2f1d750d562b18567038e016c2cc82850c8218fc12686b30d6a195c32d86bd0d56431417d837907060adc2db8a391b06307c13a820309c20d540f08d9f0aa2372e2f490d70e3131c60cf8a3b220a024475e8e7f050a0c2431f8e4b1c4a016c2b48e6b210628bc8698e6d1ce210d40c484df013a19fc34086830cae196c32f86bd0d3e1ab4638821705f60de41c182bd0a2316dc2d98d828123067c51d8ebd1cfe0a14184863f0122420c517851110ea392c7388e251cda10ec6e550d380c202f406180c11b8643546ee4dcb833e28bc73884df0312) (ReplayFast.packedGroup 6 0x399631f8e971d3a420c26f8e989c8f19e426f8e709c83166474c4e2b813a19fc3ad866f00dd381e09c8126943b08bc50e8e349bd70a247324251813a19fc3ad866f00ae00cc1f5806e82cf1664128800902cd31d624a864d17dd2dee02b91269463420c75946d1892a024234bd12d1d5e10c475a45bf8cfe027228acea70506399a285ce410257064c095443b838e06921b8c63f086610dc88842ad855a0a3c1488e50855b39841468e9e835f445475941ad8ad2391a0d5c59917e9069686482188257386c2fe85f1023206ac0d282ad06ca0c04190850b0876065c180851501b20c0414680b7016a02a402b81ad06a604ac10e82170abe06fc2e782591ce619340d38b328257060c31f86b10d5a1c2c3a586970da204ac1b8850f0a262c940d78b748a2b3a44740838d0a2a2c0a21dc1ab034a0ab418081190bfa17c41b283210a160a3402b80c3146210ec0cb8ebf00ee0a345bd8e7106a62c6c2df8b1496f7060c05b80b5015218fc12c8255004e096c20590bf086a3aca21dc057051a0c040618a310a1601dc0c18ebd0c9a10ec7154a31816e02d42e785cb0abe17445bd821c8a170a340c88183016e02d4054850b14621aa4356875b0e961af436883710c9a38d42e585d118ea389c06182bc835b18fc0d68b0c98eb02dc05a8e0696f7420415e41a5834a0ab61568e9a8e8b1d7c3a285e8855b046405a8354834b06ac08c8191030602d405480570bfa17c43208365051a0c0419082ad034a142c03b819716f63a040618e3b0272380c2df8b1b06a639c412c825502f6073c13d45bf830602dc05a8c75043a1ac43858687013a16fc43a8ebe98eb02dc05a855f0b76173c75f4b7b847e3a4228ac077051a02d4054805706a639c412c825504da06fc12d8deb042e02fc016808705370a6c358450b832e38ca0d2c301051a06940c88e30834b2dec0c1807701b206b41b481a5035223c45c185090a1602440358b48835b036403b818316361454286851301222c3c0d688dd00d62c120d5c119032202dc05a80a90c7e17f42f88e2306aa065c1908e511cbe06ac15d84df1cae420c2058e55004e125412c8e4b06a62c2c1b58bee857718fc5bd836706d62fea0d5c1971cbe059405a811906aa39442fe85f1064206447118077030602dc05480570c7e06ac73085cb0ba242a4725825904aa009c12d840b1cae137c59282cb1c9a030c14182ba964b18fc5928c7506da2e8a854c1971cbe02d408c83551ca20644711863f06a6069c5d88ba30a262e820d5c1971cbe02d408c83551ca217f42f883210322388c32690a91c960d4c58d8bb10356242c0918beea153065c72f80b502320d54728864d052205940c88e2300ee060c05b80a900ae18fc12c8255004e096c2058e5709be31d4727838d1c9a030c85f507f80ae00c40364e499ce609ac724506d80ae42ea753c28904fe39da714c0571c513a1e2c085ce9d0716647594e75805a00bc6ed81791be1059631f81649ccb0a447394e4787d60f62720c0b7016a38f62bc85ce9c77015c33a870b0d62085c004800321b919d602b86750d2e443a71cc43b2171145e28b821c96f718fc5bd8369161938ae04e83710d0a1b4e39a86d29c53439c33f4e219cee0c0470746e180160274875865884d7073c13546d58daa1b82136c07d04da0952708c2991c0f176c2e54df7a26e02726f0c6810139370604081d484d7020413582569b7f170433d44e588a214242724dbd852e0df2125c079049536061af882186b229aa40ec35b0ea30d7c5d546cf8ebe1b3a14dc70b0cf907560ea829b04b11c0e38586608cd319a437d46f58ebe1c0a339c7530ea11976343809c8caf1d7c37a422f845e195c32e86731c611ee61218dc68ce73a6c51d86410ce61ee44108d81071e05dc11d827a8f731ee42fe85f10c820c8418d822321f208a419582751b7919ce3dc85fd0be219041c18dbd055a0c8418d822321f219ca156c383103a0ab460f46b38d6641fc15a4dbd939628e41b489e09b0320745d548219042272a3dcc641010201f413b87b89463016c8628217223a389232ec657045e19747184673845209d232ecd770bfa17c403f8a3b1b7e066c87090e300460c7412c865d1ce9195e11790e90cae17f42f886731c563604163881d047e28c26c0c6731c56195c2fe85f114720da41b689e1136a0cac518c2310631208651c836d1369207640e836706da324240ecb9306d22cb2339c23f1476195c2fe85f1063619cc1638a39103a26d2339c5fd0be20c6c32b8673165a324440ec36d1d0519ce2fe85f10636195c741836906ce2e4a32bc5fd0be2307c4e582c7175643a432b8a3b047e0c6c6de422f855608ba32bc23f1c510ab61b58b14855708fc745422f86ba307c2fe85f11462208451d8dc1045e39dc15682ab17550ab612d8da51cc628ec7078e771b820cac58a8657060208a4726422f9b8208bc5d5833506c629aa117cdc11476307c2fe85f1045e0aae1b58b1504660c82117c2ad0556096c6d28a3b103e20747088e67045e09741308e511c7a37840e3823902f209446e38df70d6e360409c874b0ce601b26e0ca3b183e17f42f8838f06362eac6decb1506d63a0a410ce291c4e0d745188e2b183e18fc70380b501722084710825d1c4a0a7c71a864d1c66147c6de8c1b055e06e45d54dbd8c821772410c35d1462))) (q (q (ReplayFast.packedGroup 6 0x16d473882cd1af509460c3808d00ee015c31f80ad01721b9c156809d0cfe1d6c33b8ebb1d7a19345fd83531cde09b412882548bb7061c03b8057013a1a043ae869f011a176a373c0b90166061c03b812b00ae17f42f88441088a3ac475d8e5b1d560e54146809d0d061d2c36e812722320f6470d83ed1d72053c11f831902651b6e36d875d0dcd101e0418406945f0a4c43cc0cf01751cf631f85f90be23ab475785850c9a35f45fd8d8310f216cc1a98d851cd60b36149808104aa0b3405d46b58d021d7434f8187011a01dc2edcc7108770d4c0b541278abe176c2e340bd813a441c093408d811a18fc09580bd0a450e1e188838084fb43a474d41ad8c7e059e041840a817b02f404684471d36001409580b9017a3a6c1be83871d1502f6046812b017a141c270414b88863aaa05ec08d02ce02fc6f4807d018639fc1368353017a04ac31f85f90be20f3413e851f087638440d68ebd0b0a101c72d841b0a6215a40a58bbe8877018c14a80ba84fb023421f827c835b38447588ebd0b3206b2136cde904da39ba13ec167017e030c046844705223ac473f8de904da39bc1a98599046206b61e685f90be209f472d40d5810618fc21f840b07320e44012801b01a9052e1f683eb1d49035614480770256015c72d8ea3038e00cc1f5806f0cde1d6c32a86a90016431406a80d905f6380470d812d02963a2a0b3c63f011a04ac87681668193020c31f840b0732006c2038641052a02ec064907082cf0234095863f02ce10bc29141ab80ae06aa0b3c1ad051201dc0c38057013a1a043ae869f0d6a391c0b38eb0858b0d3c21d416786a60a240c3807702cd0a5e1518e3c8523111c75e41ad811a06b431f812b21d906b6046812b058a38ac85481ac84d704ac51a41ad9c8e0a440c3808d1cde06b4135808d030e01dc1488057013a04ac31f90d1010204ac31f825504b2096c0df81cf215e19fc3ad86bd0d420a4473c8e3f00620a2e0f6835f056909ae040829100ee061c02b809d0d061d2c356867f0eb619bc09583cd04d6395c1a78219043a06fc00182fb060209640368e1701620a2a135c07700ae0274095863f072a09ac86880810d021d7432c867f0eb61a84337807700ae095412c825b0026008c0df81cf1c6e00c4005806d03da01bc06a813705ce0fb41f58df11cba1cf4729426b8102015c095863f0ad2148c05c8259037e06920d6c08100ee015c04e808d02560a4c135826d04aa096412d81bf035a28bc33f875b0cee01dc71f8de30062021a0d6c07700ae027433f875b0cee06b40188297010e376a14bc057052d06b633f875b0cee01dc0d68dd89c8f02341628ebc9c5728bc34b4c718d061d2c356867f0eb619bc739808103aa39841b282ad0256015c7248293038241fc12c8217026e006401182fb060204b470f4b7b9d5610c475846cd85060a347264643853e1b32162c63f0256111c29142978ad20692145c137026509f62c28569182509b6149826c811b023475d425184b606b60168086811b02341198e8a811b023474b825105160b140d680c31d360a5c73f41ad84a23a5c046828b058a020c31f80b908160e641c8827d1c72062403b8057013a1a0c3a586dd18e2094475e80571cca39440d68e94858b18fc841824706ca0d4c15385f10bf21614321864d1832307c2d982c518450a2e5bd828b01863a6c8748e7e8517094471c8077031202345bd8ebd0516015c04e86830e961ab431f8e9721063aac145812b00ae396c74d81c70ad20e0417d821e96f7094474b808d06a63af43268c1f0be218fc84185f90b0a30642d98c230c82177432685f10c7e420c2fc858518322dec2b48e5a96f708fc7424643847e3a4a046c643011a37041848e66811b09443218ebd1d2e020c71c818900ee18fc737808d017209f414e8293081639947288e77073215a40618b7b1d29023673782511d7a3a5c0959081011a0ab4142828f06fa39341c38e4e811b18fc0418259004e1024206825504b638e40c480770119190e74b808304a238e40c4807700ae18fc74f80b904fa102c1cc86431b820a547238e691cc600cc1f580c31c55190e74b80830c7e3a7c05c840b004e3a7412b863f1d2e020c2058399080e190c32090b9813210b274ec2511d3a39ca74fd0811d3e42a66e08e6ea103030c05f8e6f1cfe09b46f44e9f84a20d94156863f1d2e020c71c818900ee3af474e825504b2009c204840d04b6023602b809d0cfe1d6c33b808d013237a274ec64d04a217c431f8e97210617e42c28e471c9615a41a68c1884a3094475d4e998b8a174412f824e9c830af484090c49bbf030c05f8dde84a3390414c827d017202ac26f818900ee015c31f8eb12106102c1cc8e7f1d563a8c061843704a12dee1f58b7a9c83390474bc4df1d61390622088748a17020414f8259004e18fc220840a8357157c0d2412b832238c409580b7016a18fc0ca81970a16170c74b8e871d32390474e8eb31d7e0d4c0d54e419d323a5c28585c3032a18fc74f8bf517f642a43268e40a15302d405b812b0a163a1c75e4e9f832a3a641a98e9a9d3302dc095850b1b8202bc735857d07c93a5e28585c31d62137c0cb8eba9d0f3a1c7554c759d7e125470f450b8a16065c0c98195025637047378e1b1d360d4c75e8c751d753a4670f8e9f01b20d4c0b64e838c9a3a0a344c6890139) (ReplayFast.packedGroup 6 0x3261ca843100f61b3431f807f025605cc07080d11476015c04e867f0d021a0c3ad875d0e9619bc32c86930d5a03240b680359c1637c401a8e0682db18fc03f812b02e603840688a3b00ae071c005802f1bde0c0486240c98c7e01fc095817301c228ec6f98e0d02da392a033c0b9015a18fc095856302e6008c51d80b300ce15e406441d59d4e145473140c98bfa17c411382330635019e05c80ad0c7e04ac093856302e6008c12c80e101a228ec0468447019e032421780570d9a019c03c809d0cfe1d6c33780c91cb6386c700816d82720aca093ce9b0256145c093829503aa158a093c517011a04ac31f82ab024e020c841840b1c5a00940b941278556049c1568517025618fc2fe85f10cbe28ec0ea83210a4605b210fc0571c3e39cc730818b0602433c0d7416d852618fc03f812b02e603840688a3b011a08bc02b80cf0bb61a1433c816d1cae385c6fe81c70c9a0c0409c8b1b024a092434a89b70e6a0b0c3578b970b66087a342c63f00fe04ac0b980e101a228ec046822f00ae01ec21a85991c9637cc70681390602049434a87350d0a027405f868782ee37722edc08d019e18fc03f812b02e603840688a3b00ae39cc75f81af00f238e434a87350d0a176c04e465f811a04ac71685c300ca020451742ab8a2e04ac31f85230555196e31f807f025605cc0688a3b011a033c70f8c751cc20c0404885db817e37b20eac63f03a9170e0468a1c8a2f08c428b4563811a38c228bc08d0522033c05c80ad024e04ac31f82ad055638c451d81730046034407082590ac603242884291817202b4046822f025618fc148843f1c623ac40b985990046096473742ab8be2049c2fc83cd0b0a023475e8e311cb63aec2b48a3b0c9a386c24a8d6684fb17c42fc83cd0b0a39c4155827c8a2310bc046822f00ae019c03c809d0d061d2c34981af0b32395c70b82cd1bf906be02b8e1f1c0a0b347304067885e02e4056805700ce06bc7258e0d00f60c0404e91070cbd13860c58e1f1c2e10ee2cc8e0c859b0c0432d42ab9ce615a4725427d9ce6392c706864d06022e32135c4951c0d049e0938e9a83ab01fc0b9801710f1049e0648e11011a111c0678445085e02b4093828900f204ac02b863f013a19fc341875b0e9619bc34981d51c6209ac51d81731c360344070826d892a381c70041d5811a04ac02b863f1c5a28ec0b98e1501c237ec0dfc02f02d304e40364127a15238440ea8299011a02b42208447088a06fc0b481af019e0a3409341d5817e09b2093c07b085e0a640468057013a1a0c3a586dd1c6209ac0938a3b2232386a0b4c08d025618fc71681691cd506fe046812b0c7e388c0b48e4a835f0234095863f1c5e39b40b4d11702e5033e0c5818f1c3a28ec719408d811a032606182ab1cfd023606480cf011a001206ac0571c81023604680cf085e0a9443a40cf82d2033c046812b0c7e3a6c06a8eab21063ac421984e081ab02342178297086210dc75880d51d75061e15d8b24819f033c0b4416d8c7e06ba0b4c08d0c7e3af421c8435223e3aaa067c08d1cde10bc285864316f50236064808d000a0234373812b054a0e04067827f02d20bec03b8e5b06220a5c70d82cd04d603640c286d082d31b9c067827f02560234152838105f60df41c1807700ae431435886a90e161d6c34386bd013a0af40c485d104d6172a067c08d054a1b9c095838105f60df41c180571cde02040ea90c704b2396c12d81bf050243ca046c18700ee015c37380c9019e370428a809d0d021d7434f90a91d36023403b843a819f061c373807700ae145c156809d0cfe1a04341875b0eba1d2c33786bd0d3e1ab413e80cf1d360234156863f06a62fd42e1816d02d239820b6c18700ee02341a9816d0002034431f880f17f604ac02b90c5223601b417d8511026e04b474840cf9d36396c0c3807700ae145c15686e70192023406745118c7e16ec2db85db17e9033e31f86411cde177475e873d0abe1444067473d8102027433f875b0d7a052c0d282fb037e0aec12b825b056909f604680c90a2e17c42fc83cd0b0a18fc3208e5b0bba3af42b4827d1af5061e0c38e9a8a2f1cf40648ea70dce023431f85fd0be2396c74d81c7030e0d4c28b825d1c8a08ec18c838f05762e8a39ec6e71cb639bc74d828d01020a7c12c8255030e06fc12d85168dcf032473f46b58c7e43022edc3690579145e03b8057013a1a0c3a586ad011a42fc10b82fb057509f66d58d7882d73a0424a8e0e819f18fc6c28d7f0b7635ea064c12b019e0a540b5842f04fa3a1c71c8ebd086a032213ec42f086210dc064c63f1d763ac4064851e82d705ac0c3827c859b1114755416ba1d205aa135c4471d7505ae0678dc1011a015c03b8e9b02d639ba128cd831ae2143c6a5416b86a60a2404e86810eba1a7c0b540cfa1d2033a0a5c5170139033e74d808d025618fc067842f0a4610bc31f814b1c723afc21c843514621cf20a5c42f1c21033e067826b011a18fc2fc85f1015a02e42218447087e0a440a58e5b1d6216142b48d7917e635f42cc83690b6a39bc6378d7b05960952067ce5b030e01dc02b82511c220ab404e808d0c7e0b3484185db019e0d4c5fa8e8317f5033e75d8065011a04ac31f864d10f6033c05d82931cdd0b36046812b0c7e17e42f885850e7a1ad42b488711af22fcc6be83530c9a)) (q (ReplayFast.packedGroup 6 0x93a33cc39d0736181233bc04904e2108404d46758a2e149a330c281063f030401b826908ad0c5e18b85f7063d0f6689183d886df1ae4369836e849f09fc127445780ea4432046c0750119069602d81a4876f115c1db465f808201c206ac28101a9196e143889c8cb300d4399406f80ae01ba036c05700d9085e02d8216811701d4045408f80ea023a126c07904990f6602e83d8810f01d404343d780ba0f5a1edc05d07b5086e02d821a843b016c10e412980b204a2092c05902490fe603d83f8811301d404443fb80f60fea32ac7530ded190e3a987248c7b1d4c38045e98ea61a622edc7530e39170e3af86ea8b7f1d2c35245798eb616fa202c75b0809158e36b86c68abb1b5c34e45178e2e1c5228ac7170e11144638b86fa89e31c5c37844ef8e2e1b92276c73f0e5d13ae39f872689c31cfc37744878e7e1b8a242c73f0e3d102e3b1840a89071d8c39444818ec61c8a23fc70b0d4d10263ae840888771d7435144358e9217a2205c7430bd1002e330800a8813196400544058caa002a201c0830805026e03e809a85ef183417b43e7810610121f2c0830811089e031822684b3020412c42538102094a12ac08104a9095e040825687c7182c24043e18c7e13b21b8c63f09dd0d5631f84f0869f18fc275412d80c204b209ac061026904be030812e864318242ae431b8c16121a184c60b09050be6305847e85eb182c24242f38c1a0bd2166c60d05f10b1630682f28587181c31e42bb80ca0f8a159c06507c90ab61cf907885570114839429f80c6415214bc0351ba90a5601a8dd2852300d46e8427d806a3722137c0351b7509b601a8db684d700d46e3424f8d66093210fc5a90c950866030814921bd075606f813180c204c20dfc0c3056506be0c9813380c204ca0d5c24d0d761c2c33e808682e700fc02f90b482db01941f3416b8c7613620b4c1970a4105967d483011ec1052e00587030d6104ae01280110791049e01a8dc481a3020483240cf806a1ee2064c29f0b9d019e745824300cd027602d821880e3017c038408d9bee022a033cdcf006b00d418480350ac635dc51d8355006b3a6c093808d025618fc01a80671b820754064863f21063aac31f80830256015c067856302e605b401280d101c2102c217843f0296027403c80750d0d052e02b86830e961a4c70d826d1d75033e51d856280cf18fc01a808d0256019c064d0ed019d019e09386cd0c7e00d4841808307ea023409580670d6a38b472a80c3147605cc07082aa80cf00d4033863f010604ac2fe85f10ac628ec0b98321004a102c21f8e1b1cb63af475d83010c9a12545b94067811a04ac22081ad004a42cc7184035811a08bc03380351b82170c51d84e100ce00d46e085c30c7e01fc095817301c2049c0b68a3b1bd6015c0648e171bfa39b4017813900f238a404e842f1c72148c75940c980ce00d46e085c30c7e01fc095817301c2049c0b68a3b1bd6015c03d80c9013a10bc219843521850326046822f1b82052c02b867f0eb619bc0648599037e37ca064c67f0eb619bc02b81bf1c0900d601a808d025618fc2b18a3b0192062c06790af1c2903260938067055a158c31f807f025605cc070816d14760c6c03382ad024e158c51d85fd0be20c840648165086a3af20b2cda500f618fc03f812b02e60384068816d1476015c04e867f0d061d6c3a5866f0d2606bc0b2816b1cea382c0b48df082d701ec02b809d0d061d2c356867f0eb61af433b825b011a08bc15c90bf0b660aec0d2821d07ee000c0e08301011638241378dd682cb015c7078df5059a3932064c63f00fe04ac0b980e101a228ec342821e806b019c093808d045e00d46e085c3147605b42708deb019218fc09582910a4503262e1863f00fe04ac0b980e101a228ec1e68697011a08bc02b80c900f60274341874b0d26052c0b2859918ea381c702416580ae37cc1358e70829710ec70f40c980ae39b470b8dfd1d6601e409c8495017900d60468035019e0a4414a4035824e019c15685630c7e01fc095817301c203440118a3b02da05942918067055a049c2b1807f147605b431f812b02e6008c06880e102ca0f3434b805703560274341874b0d2600d40338127055a158c51d81ab0c7e01fc095817301a217f42f8832102da0f3434b80c902d6369412d814a835717c41e685f90b0a01ec75a8e171d660d3c24a886682970f342f885f90b0a015c32d90bf049e15a48998367029505ae73d8e211c1e05ac03d80908193158c03f8a3b02da18fc0958173004603440708165079a1a5c02b80c904fa176c03c82c482cb02e412c851080cf019c14b8067052a019c095863f0a46049c033851506e201fc51d812b02da18fc0b980e10af20a7c36680570356392c73a8e0b1be2397c03c813902ca42ea0d5c12700ce14541b8807f147604ac0b6863f02e6005c0708579053e0094366851705560f8416181c700f2015c2af81ab223610cc3588e1d1c061c2c18081390ce915e636685cf0aee395414a82ab9c2a0aac6fd45179be60aac70643718d9a0234095863f1c5e388c291808d1c5a190c71281c700f6389c0618057019e38cc1b881ab1d311456033829700ce158c51d8295024e05b431f807f025605cc07086cd10ea0a7c064831b9cae0b0e70b8dfd05570c0409c8e3a852b0234095863f0a46033a0b6c1771bbd) (ReplayFast.packedGroup 6 0x1cd43138b1317ce048c1af8ba9026e0d8c4e485eb0be203bc2ae8bdb0a06040c39e864b026218e423d85ab0b5a3d745df8c0907622f422aec123089a11a437e855d02811cf6313810302620d047b2473597ce12c45df46e58e7a305c24f85f70f16240c39a86e517b51e2e19e875d820e0bca39ec73d17b612ec5df475383fe0b123a4c10706720bca39ec49f0bea140c1f181090e791b962fa85030dc91cf648184c7177d1cd62538be68e4f17d4389c50307c51c2e27d864a8e1313ec17c46eb8a1e149c389870d0cce416c2eb8dc305520d941c2838f1751163e2da8650836f06dc2c78873113601dc03d849f0dd61c2444046eb8b1e21cc39a86eb1132226c03b807b0e162204264886710b6186c28986df0a2a1dac329836910351c2e44d849f00ee01ec384c50d09ce1c0e37a874a8b3f116c17c458f89f218fc37588990c0e163c38488968b1f13e431f86eb1132181c325858f0e2a1c2c427458f913601ec03c86e909061d72267c34305850f2e1cf816c836f211444d807700f601d42cf8881036e1c9c42d850109ea213c2678872836f0f2c0db86eb1132163c42d82f90ea617d43a388348b1f167c44087030f6a0f2c42286eb1132181c2c784b510e618fc32585ad0b56213c44683b12065167e39e88450e920f2c37588990c0e1e2c44685ab0c96167c2fd82f910b51e2e42287490dd62264303807b00ea1e2c32585ad109e2254209c3b108251e2e1e588450bf61e2c17c83b310b51d2627d872710b50f2e1e5874910b60ef444683ab0f17225429d86e70a9e1d6e2ed872c8e930f2c38187b50b5a21142cfc7270dd62264303858f10e618fc325458f80ee01ec3ad86de8797213c1e583ab00f601d420b86e90906163c1dd87491119163e1d5807500f6213c0db84170dd2120c02783c70dd6226444d807b00f222542cf858e8ea70d7c08987e08797213c1d5884500f601d443c885a87870f0c00a83ca8827104c3a986e6836f21140db885b0e4e1bac44c860700ee01ec3c586df10e618fc3ff864a913b180419047ff908a06dc42d807b00ea1c2c44e478b836e216c3adc6eb11321d6c1d9888d0b1e1c1c276889b00f601e43ae475b8ffe1c12393c75b11021c9c27e8705109e1b2c1d7878a8eb701dc03d80750eb61b7c43984f7113b213c1d7887988261bb43ffc6cb0f17421c433475b80f601d438384e10eb621cc27b884f075e104a3adc6f50e1e12d443c889a836f226c03b807b00ea1d0c43981b70a0213ec4278881099f139c38384e1082906de3a1887311360f8c22581b710ce1c1428a86f50c36144c31e876b0e1e227424c8653099e149c44044cf8bea1bac44c82c30dd62264267878b02460cc43ff458f8b1e225a267c6eb1132226c26783430eb61ffa44ec89b0c3617d43758899095212c4440878b099e0b0c3ff8343106a0dac32948798a1a14a23a1c4f508b60f8a375c6eb0e9e1d0a375c6eb111a1cac3a4c6e711291c9631585968e47195c38d854f0bc6119a375c6eb0e861d3c37a874911021c9c43c884f0e461cac44e86090c951c8e03b807b0c7e1c9443983bd0e45287622d82f490f31d0c3a7872b10f2227644d807b00f2168c3ae889690f31d0c3a786f50e92220439385c30c121bac03d8075082e0eac392864a90eb083417b472580ee01ec2fd863f05ea1c923a4c7430e9e1bd437585c30e92216c407c4b70ebf1d5c28b852e8e93226c03b807b00ea06dc273887309ea0bd41d583bd0826213a3a1c89b0c22211431884af10cd1c7e1de83208dd71c7c375887301de044c083885b0f1612fc3a446eb80f601d43a1880f112e168c37585a50b4e2234398884f0f6a13c43af47438e86220440d84f30c7e0d6c3f088718c1a192a407c89b00f601e444a85b50b3e1ee639587638e72174a3afc41706c60ed43f0811310b51d7644a859f8b6a167a3adc36b10691d4e24186e88e971c3c29347438e86216c089871e89cf143427341b780ee01ec225845b036d1d2603b807b0dbe113c84e87048e8712dc077889b0c2201ec03c862d0e9e195c39584690bc6168444a473f8e9e18c210fc609043d151608882f48a8715142a180288e7b1ed41b08735837220d20dbc4e910e506a60db81a901751c26384864a8e67044c17b472f82120f8a394c20705891c9e03b807b09e613ec392c8730e471b7c42d471f8fc20d6c40d471d85961772384c5a70e111c5e0e782528e2b01ec03a84148dcf01ec03c86e68e1716b4384c7b50e070d7440d4701866a0b3237dc6730e591bde163838e8de313e432546ef8ce618c2375c07b00f2168c44688950dcf14ec2d046e582260f8a371c2d706da0d5a36fc44f09d1001e02d86df224a4334895800701391b7627b835480730304207803901151b5e2d6842a8da7062c18081248da3067c097451b89ba146a366d047086e40ea363c5030c950e8e1d183a10c091aee27e84228d73436404e416582ca3fca35ac17f0c951ace0e0907f21b2085a358c2db05891ab6030819f01751aa62d2864a8d4f19e41e446a588860aca351c0df025d1a7e28083e28d3b0f242d490748d33009c1e346978c0e192a0d5c0c304fe01e4130802d03551a56280864a83a307441084043808601c2349c2a506fd1a1e01180e905e60842342c55b07911a0e2e0806c8d03156c33fc3970791093e03c825d0386)))) (q (q (q (ReplayFast.packedGroup 6 0x16942ac83c69c0304dc0de4dfd8b4a0f9a6fdc5390a9d37de22690a69beb13dc438411f86b6201208dc11f02361b826f7c0f908dd37ae6f583451bdd1a4e057806500c23ddc81e83010ad2409c349904a9bdf37bc05780a1037937ce6f98df510c6130c4204df5895a12c44214df38f0a1df425487809bdf0d046f5c05f1bde3bac6f58def1be537c6030806520923de46f8903e9be701840329013200a3d9c6f8c3ed091e21026f7c0b3015e14826f6c1391ec537ae31d80b3015e1484807488191021c326f4c7350ca51a562d286948f131e243be83d50f0122762d5820d113a0b123a5cdb70e95001e1408006834b0a040d24de38bfe180c0ef428f851e02726efc50305f1376e0e9816c870f0a841c34dd984b609841298edc9baf01640c6865c9bab0e9c3024149829204ba6e9c04f078d04d607581349ba318348374dcf8e9e1c6c2a74dc988ba0f1a6e3c62706620b0a176c5e505d937161d98dbf8a76153a193c327214936ee1d8854e8a2b143428a85e30bc2166c865864e8a2b143428a84e29b6f12d46d5c3b30e4531d616f810505ed138e28684e2911716cc29f859a90f716b404c8276902b0e3c15485d48fe3176c39d47ed81de0bb23f2c07d010216ac10682788f9307fc13947af83fe0b323cfc4cd05851ae635c806e86a70d4c2b1879f00fa020478b8fc504c209947ec82371f250d4e0dc83528d3b020c03e8021001e1a74212479b84d23c3a1a9c35306ba1eba1a9c3530a0e1f24041807f09f20dc21a9c3530f351e560d884d286a7158c59280ad015602a41c085210362020403f8f851ff20db41a9879502463d523e4c7c910de143c43d47c98a12144c44547c582463d9a3cdc35d0f351e662888466886b144421a47798b46192a3acc5050851158e1a087ed1b56158c3ac833506b61e623acc2c700fa020413b82730b56078419a87590c5e1d3c38d835b0fca31c43ef47598c2e1f122b1cdab0f3e0d043f687f1037231d440a81e11b6e03bc17887c905aa0bb42b1875920d20cfc3bc4db780fa020403f8181071a192413b4dab86ba0cd41b187c89b4b0db482f4d8387ee166a6bfcf4706023e1a6bdc3f709c535e622784689a97020c03f84f51a95188e31190989aef113425384688fdb1fb44134d7184920fdc7e58f5306023e9a3f6c3350fd9352e22d835498eb01f4040838d04e515ce2b9860498e314ec2a84bdb83fe09e25bdc61716f51996332876683b307641824b7b860a18c40ecc1d90eb11f161ad87c48fdb0d6c3f64b25803a02a409a4a3b8caa1d9a0eed0db0249076e0ed81dd0c090fee218839507b61b6c1fd4a3180b607042024a2f838207b2514c6190ca1282622282b2917f0d8451447618ec21d3244dc53b20c522662aa8897a0c218ba44ac53b0aa5223602886a690f3314c1b08a0890e71bec2ce48458baa20d633387549037294c1af8b2c8f170d7c45f45818b02089a341c6830cf51c1e6df80868bd7030c03640ed81da42c205ec059017910f62a386290c090f2e21e83ca8a2b14543b5870709da16d42cd85df0c9d157612485b51fa10cf61b690aa821b04342ae85eb03620d6c1ac85f7067a206a2f5c627021a17dc19e855d06b20d6c1ae878b0c4a183c2f585f103622a0453c8a41131a143c1b68dc30ed6145c41a864b0b4e1ffc54248358a06158453b478b83622a222aec1b10c4a04342ae85f7067a189c30785eb0be221cc3c5836106be262c5308a3f06d606cc532850f1b861dac28b88450c96140c2b08a5e8f1717dc086833d10e6296444a836313722e84312855d0c1e17ac2f8850f106a193c3b585170f16192c2d387ff175920d62dd8baa8f17140c5cf85618942149a19ec33d05e5043630780ef021a1e2c41a81b110e6158443c835f17422eb408485b7173e223444ac1b3174922363da850f0de6220682d864e90f315843c58835036221cc08680ef0c4e183c2f585f114c228fc5368a5906d616dc1b0865113161d94084865714be1ed42268a6508da13fc32585ad0b5629741da8a668ac31e2c41a81b110e603bc31385eb0be215845308a3f14b20dac1b0898b0b4e04243258a5f09fe18e453245618f1620d40d88873021a03bc313860f0bd617c41b1835f13722c0c5d081090b4e0b545cf864b089a13e427f8ba3174a14243da84a10de6416c37f840b0c9e158424b48739762219e1af8a7090b729c41b189d0909f0d8c4e248458b4e1ffc53648358f1606c41ad835901de189c5208a8914f20db40848a770c72206e0d98a7c8fff16dc848478b8bee1e2a3f0c5390aa11ed622684a108d11cf624087188c73113431c46e58eca14e438d8550821b18942fb810d0f161b9239ac5290dfb145c3b546e586b60d640d88a808c7312846e184690d961d9a086c6250c72189437e810d17b518e6534835f03622ea22aec55d0dca29a41af87350e7a2ea22aec55d17b618e439384cd120515763138b1317ce1bf4534835f1752157439ec1b11205157607c855c8dfb17dc37e833b05e51bf63728be7089a189c5898c190c1e03bc23486f30cae416c37f870f0dfa126484d812306d6240c5d481bb0a522ffa37ecbe7183217d428385130a1e2fcc5ff84f30dd705d41f046398dd629a408985f705e618e439346eb97ce30642f585f106c61bf44e487270a0618e4264864b17fe169c3758c148dfb) (ReplayFast.packedGroup 6 0x2cc05880a100ca006c00680190b2e16a42d583e70b9206ae129809b207641047e981ab1e41072e000808d00ca40c20d5c599035501ae24a878080030fac046812100c2072c0008781092a3dc2000c08d07d601847b8806b017a069431d83eb024210dc046849f00c6063424a876f047608fc7db8f9f1fce070400041cb817a02341f58f3902b2069604680db80ca387a000c00107a20692046c00d003602341e38559017a017c1e2847b04da11dc3fd408d839602f4046847b043d0246319886a811b147c0908061011a1254794408d8242147c21b81cb017a127c0318061065e18ec7948f2d031a0234783841b1e7e0e5411f8f2f00f6000614080c300aa0004895813700d2449406d83db00120854048408d881a38c405f802d00c63cb402a808d1c55147e032851f1e7521660e082168a3f019402f827d039602f400d800d0a3d11f62db856c81bb03741f841cb817a072c23d8f32839711f402f812703951fee425864a88fb017c09386490036003405e8477078a212c83341578c2a18c205ec0bd02fa11f205ec12100be055c0a3847d017a3bfc28385350ff502f60a3806500c202f442c8f73027a12340aa878090b3019470885071fda08ec7d085351c7502f60a3850700c601841f68fbd1eee3fbc11d80bd1f4614d471340bd886e01540c684950ede000606182810af202f4337800100d91fee0aa8df28acb20d41bd447d80ca0cbc79d83ed1e81055e11f814780ca19ec80083ed201904863fd814702ae159442c83eb07da11f4090823f201911f623e90328243159442c87fb02ae0fb41f5803500c6018402a801b001a3ef475b9033201a3ddc7f7864b0476030c0aa85591f460f1c018840d0b5a108479282690242023242cc7fb028e055c2b2803500ca018400d800d1bf20fbc81890011ee63aa423e823b027a3e840aa864b047e15647f583c70b5a10843bb82691e4115960ab81470ff6019402f8efb00be159477f41218eee04843d545658cf6017c2b2885900c20fa47698ef7091e11f402f8dcd0162006c00680190c96156411f83c71dc210842d687ab1bb23b0a23ec01b001a11f443ec4fd078919ee02f8ee687a7169c325408d85020704134808d01160f4c33d86630139216605980af1469212e00d800d0c1618241e4456580be3c020abc15700be3c042988146843f18ec0ac84d682af051c0ab83eb00ca14c481f41578ff6051c29880350036003481a815708f60f2410f83c48a3f11ec1e483c502b2087e2d485648397006c00683c9043e0f120a3c1470a3e072c42c887e83971fec28f884b0396017c773884b1bd6381c3fd41cb8036003443e847b039521f61f580651c3e38e411d8f9e909702cc057884b0a4237c2425c84b016602bc02f8e370a423c1242cc3d510c5212e0a38deb110a017c42c84bb1dfe051c6f5888510b212ec28f83eb10b23784319451f828e37ac44280650a3e216425d8e0d2079147e71f87fb1c7a11e430581470212147c425887d0ef2388424f8deb11062212425ce21093e37ac442884b1107220c31987550cce02bc050806500c63eec2eb823b1c0206f40bd83831c51212e6f5849f110a147c2c5887f0c2614e4316874f0e3636ec354884a9c7f1fec71e8deb00ca017c7038ee49c7b019471b903c9c7702bc050806502aa06f40bd83830cc23c8a71bc1471bd622143fd84c702121e12708c06500c63eea3fdc0650ff63cea6f0c74f0cae11ba3fdc32f028e37841f680af0142018c0308f291e663cb47a08e11037a0e241958f3706021fea708c33f1c11378619783ed1e8614c47a0485d803600340e5c589079107260e581c908151fa631685e988161d32197c05f1d8d051e02f8525065e3b1c2928146800f001c1ed452d8c661e420a3c32f1bd6217429687110bd2051c33987e90c66055c3c847e9865e37ac42e865d80be3bfa2b2c017001a045c08dc60d20cd0376277875681b70a0402a8de10cba069420490cd0ad6159406d80dd042e102c08d874d0c5a1e42197ce110fd238dc1974e399bd6382c0318fb7047e38240bd8fe70706198478e4e379bd6381a714c6611e4138060328fa0865f38041f68e29065d38ce11f8fee8d27027417d8692865f38041f687e91c2237ac0318fbd04763e8c01881c1047e3fbc06182811c4e1e4403686b3067e0cbc337869321e20272713c0631f7a0a0405780a1026e06f40bd8383063e3c92700c7e91bd637e442ec4c1096a130c42e81090f2137e6032903c8fd3019479d8e11003600341f583ed1bf23ce47a08e2708ee38041e387e91c5708ec79547e99e82147c6f58e0920de38a419a87e89c1302bc0508e089c03018c7968deb015e02842a683bd0ab63cac01881c11c56096c0f885bf08761b04338823f1e5e030c14082b500da0e0c7004e2b8142003404d8f071c5609a4718c23f1e5d38ae3dd8e29a11618ca713c3ed1c1a3d026fcc01b001a182c30483c91bf138467998e1102ae3882708d00d1bd63842710cdeb00ca136c23d8e1fa00238761f58ffc8d0b006c00686848d071a0c0444e1b8842192a70bc5590c953856308864e9c231304254886a9c1f16b485c4e0d9bd61342705c15908f6136a704c15f0379381e0ac84d89c0b02cc00d8dfc87f30e541fc488f89ea192a28fc0b3015e017c31f851f05291fa63dd87e903ce223a701c01b001a)) (q (ReplayFast.packedGroup 6 0x9f43f384150dd2120c3f1888b079f16240db438d80f601d420a86ed0bb6099c2aa43898f9e01ec03a85ab0b5a1f743f184130fa10cbe17c85f505850a6e373853b0e5a099c2ed855084fb01ec03a827c84df01ec03a826f0fce09f62d285a30fc61f443ee86e70e6213c413e841684df1f8c13781b705361b9c2c487dc85371f8c39587390baa16d43f7426f8fc601ec2d9826f11150a3e1ae87c684fb0ec43e7426f8e561ce42ea426d8df618c210fc5d7106a18ca0e5c603063906fe1ad835911850696252844d093505ae27d83e2828b187c30a861b1b5904963f085510a76342a090c0db19c216cc67340db8b6e16d466e40bd99c20ec4686406d805a01b2059c1c1051a085a058c45b07c102be2a4802880db02fc383806c814313fc1e94091805e17aa046c5c50172171a045c43b0d55022625384ad096634aa022c04500e101ae30985391b9e18ba00cc5e90c5d001e2b4828e800301840588007000202bc1f68f768003018402f800704de0224058806300360034000806b1b723b2c704801907060e347669077047611dc764864b0cc215640928ec080d7018402f826f003600341f5806b011602f400c408b87d61414045806100c63d3c784823b1c1208fc7a583830cc23d5a045c06b00c2017c1378e1b003101ae030884b1c25000624f806100be001c04480b10036003400c80010c76057c11f8ecd011615641e384210b5a08ec7608ec904d21eec3bb806b0f55022e030800700be09bc058801910960282035c6150c5a1d5c34d8144800302c4003801901120004017863b00c2018c7a7808d1096006c006823b1e96070411f8f5701860a040358e030ab20f1c2cb840d0842157c784809d0536022a035c06100be09bc325401980c202bc1f58f70800f02c40908091000e0fac0358531003240d2035c1210162001c0008139034a036a00cc001000e04e405881a500d5001e00080ef0162022409081a5012205ac31d806709ae182c27d82f508b614c4059805f00363c0477b818d086e12541c98861000e21242018efd09be103c76b81771d85001e00c805f0c96169411f85a90b5a21a477085970f56157c158800681b7072c26c409184da0224090863b034a127c05880010476024409c885d01b6087c844852c81b704e43b6802f01a6018c29880db079e12547df8fa5146219bc0df823f1fe102460448067024218ec1d581a5093e02c402f83f3090e1d5413e85311e021254048427d909608ec02f8ed900c63b6c31d801b001a136c70484770c9608fc1c185591dc219841e384211d8509b60448067024218ec42581a504da09f426d84770c96380c2ac859684fb048424f83ab000204e41f984870eaa018c044805f1db618ec05885311e021254432886b0ad618b2136c1a50f1202c2129c44f08cd087e24f852f0f09072e0358dea834b04840af808882b3433404e4121816204841f68001011238cc0318fbd0272034c06181bf050219bc34890f104761b4c7d190270d6607041c48692828f1d7c31941218002197409d80b1091e02243c081b310c613041a2886a81130004044805f00c204846f68ece8243000404481390cf5022602f80891dcd036e2658780817b0f141e384771c2d0286046864a811302240618fd9028e019470f8089017e3c5c05e800100c23d8c06980631f563a24017805f024e08dc7c981c11c36028400d800d078e026c0e5854d04b61a3c23f81f0817b006c006841f01790226000802f00da19c406d8121000201847b180d30d1a0adc017801b001a0564206841b01123c5a090c001016201847b180d300c63eac338868d0cde00bc803807b072a28c47c981210d0903ee80b900b0b323f22058c0652002019411f8feb01f60004058802f00ca006c00681a50272034c70881bf0ce21a3421d823b1f42070409083c90a9a099c0f841cb803600340acc1210789049621083c681f702c403281590c76057c26c80b100ca0564754805f04fa14cc32581b90162019400081590a6618ec0af81a502721e44069849f005e03bc3bd86330e9a072c37f877f01f60bd4345844b0c061e043488615092e063409282fb068e08ec17b41cb8c661d3c38d81cb06c21dda0e5c5ab0f0e37143c641a580ca01847b94159a07a0fbc818412188ca03ea05ec477078902c602f80651df5023600d800d09f621f202ac4fd0d51005e2ff82f48003000402f8ee700020cbc05e815902d6000404680bd0242019402f81a5043e3bec02f8ef70726005c21b84ff039602cc058805f00aa0cbc057818d092a192c0bd8ec3047e3b8412986d507b6157c2b48f030bb21732129c07505020304344421f800219ea057c06100be3b4a00bc507016602bc030805f0036005c31f826f035a42cc24a865910c1072e02f8017001a18343058db502b2045a0d5c8350ba50696000801980c6017c76d400180ca018c00080191f7500d628282f4803300640008035017a01948008f3b1d52056431d864b08f213fc26d4019800201940d28019038208ec7d04019817a18ec11d823f000201947d08feb039601840008065017a3dcc019849f0242141c059801b01860a0400c821f0abe162404e86ab219a0adc0d58dd708661b341f3840d083a3c84045c269011506ae3ba87710c661d3c39586e70ee5006605880a100ca003400c85a50b4e176470281aa843f) (ReplayFast.packedGroup 6 0x22042944e538a1a143c6a64e51821213341f14e4f8a1a143c4a945818b02393629d859c99bf0d8c4f1482b86c2284a410c82119bd1ef63de882a99bf337c5394a2b86c228aa410c35f1041392e077846e9c9319e41e34047808e045a71dce3b194a12b44914e3d9c7a32dc25389269a5718546954e1f9c3e0d52723c4d30585391663183611429390600087a29bd716d46f54e3f87ea0eac2114e3d894612f44aa4e3b8952130c4a04e398e0a1b2c1294e378a1e1aca71ac4a1096a32f23a0c5170e8138ce02581809c63114428486d8855f0abc2ea448189021cda717c0a70a4110fe21f83e694ef0ebc84344e1889e0fdc25a83af08ce104427086f8945f03e449740c78302031c04d48738b6a174a431c8730c5d218643188608fa31f445178a769a5b34b42608cb297032e0425a8b469c5b16d482f4e2b9c56313255dc61315e9115e22b8a9d15ca12d455d44579c5a115c2608a8c9c5b2a4c25d8ab09c5713046144b5996b212ec59e4d2b8a7e16cc425468f80021df224bcd2b092e1a3c71540899a56125c704894f01123482695cd2b1c5e38b2695cd171a5612bc6544e2f894a12ec65b4e2d99a2128c6ab4e2b9a4212a46584e298c22185c3098b8c9c4f04bc18b4e2589562a3a711c4510db1388629f85b30b39387e21f85209c37386c46284ad151d386e26184a91195385e70b8adb0a122b3270bc50f0a1a2afa708ce11119e12cc5604e1393420d845424e11898a383625588ca9c13131425584c11249381e04f80a90379381670284b3098e32da702c927095e2552701c07f00fa0602700c6170c2a2c8a69ac5031a6a0be26fcc181018e06f23bcc6090ef137ce2da8e1488270fdc20947038a121c0c8294df18356427a50fc363143d37b622582f89bd721141bd4de18b6e174a274c16309d137661ea84149baf048c1a08f669bab0e641f24dcf8c22185c5c947bd86be1ef26dcc5a50d2d36d61b58dc290c321845434d538a2614346ab4d3585ea042426c4ce382f20bd266fc36313a52fee1b189de9507130465c4a7da0c218b251cc4f508b628d6028804d05e91c762d3871c9463422c84f4897912e36fa517c361132520ae415899e94530ecc6e287998f321c82049c5050125221654083611339220e1da83b3193921fe1b18a3890fb12d41d9846690c70d7c431486b87321a22434c5bb0c32193a3f4c2d50fd121961da872290c70d8c4f2486186c2268a42ec4fd0a691eee3dd8720909b143c327484b87aa12bc318875509d615b2424c5390c26418a310c2d50c42102a423c53f0b76176a421c2cf071d20ee314831c90570d84541482186c2263a40ec2cf0bb9203e88089a48ff7184c31747e7874a37523f1c53f0b76166a0f6c5bf03d91f461af836313ad1ef61b189e08f77144423747b7874e152a3d9c3b521091ec610182748f5b000442147ab895e18b23d4c81d0cd11e9e041905705f20f8c1cc810300511e963d28ccd098e25b23d2c4c1098a24a23d0c78d0865151628083bf0a891bbe30886ee8f230cac18b478d86be0d6c5cd478986b62f023c3c001108d1e16000882a82cf008c01282590172059a3c0c35b18011ba605a80b70dd11dfe0cd837c8cf70d6c33d477b804a005408b477786b2298a3bac4b7101e18ca3b9c35914d11966532835914f917e62fc835b0cb11dc61af876f86b62e8a3b6c35b17f51d861af8c54843f0aa410f475b83c2171a398c2c904f51cb628286968e0f18741b586508df7144c56040198a7e184c00c46ed8a221c82374c259004e059a136c61304da222a2b5c56b0ecd1b5625b84bb199d1b363a786328d6718642db864e8d5334ec2db8d328d3b16d42dd8cde8d2716d42dd8d34890712e424146918b6a16ec578468f8956130465244e3889e138a346c5131aa51a2602883c8888311042ee4687a15a11ba33dc35f175d19a64108a828cbb03e4482465986be2e7a2fcca5f06b229da2f6c0b5037917ae2d98d388bd31d8431845db87aa15b22e4c3b3210d171e163827a81b7036c67145c58b6a19b22c0c4ed0ed219422b5c67306f515260dd84d68a5b16dc514451f832202ea28ac75b0aa1142e1d9889889e3000441f4497896a12dc2508cbe890712d4250892488fb2bc42dd8afe88f3184430b8a5688ef00043e64457896a12dc54e443394e60d6452d433d8c3a0cf220fc0df0d0d105e0608456882b186423e40d5818603520d2c6150349104e2da8514880f13f434e43f3806228ba1edc5051c1d05260c9814886870d0c3cf4387833e0e1a151c2a30b010e2603b863f00f638bc8418e2d00f238946e08e230a1638d42fc85f107110f4e08383268093012410843d1880e0f9c22d839905e90e262b48585036d09f61af835b100509be137827d06b6207a197c29b0cd217b213ec35b06c609f42d5879c84fb0d6c13e807b00ea01e419785a10e6213c420a432f8a76205a13ec27d0b5616a4197427d84fa21342d683630f650cbe1b187a684fb09f41b1832f0b5a20ea197c27d0f490a6e07c8d7684fb0d8c13e85ad0f6e1b9c29d872d0e6219cc2ed85171b8a153c1af87a907561e8414d87bd06820cbc24f84c90a5e1ec2197c649065d0a6e31786150f5909f61ad880884df09bc1c4879704fa1f442d487dd05361f8a1c6c4c9058509f61c487970f9e09bc13e87dd07620e3213ec07b00ea))) (q (q (ReplayFast.packedGroup 6 0x113484b4d7b88a235ea7f6c5b50b390a2e355866308761b041454c8b8a060bd2358c3250d6119f62db86192121179e6458ba906da2caa21cc5e709350f6621c83d888ff11fc33e40878c161c2a016c02d010d3f460088fd09fd726847f3c35b13993f4e0d081329fa300941e34fcb804e009417286789f8701e413f825d217d0af613f82bc9f83032c0c981bc8333064c6fc40e781ce06627dfc0cb03793ef60b982449f77169c13a429b8cae0a6a7dbc05104211bbe25586ee9f53044c8524fa78c2616ec3274a3b9476194a7d2c63f09f21a5a512cfa5116212dc4554a0d941a289425c88ba9f4b131425f8a02887b183421e48158b6e20527d1c3b10fe3174c3f8854e86530b6c1944f8b8e9e0dea6facdf50b1d3e1e275876881bb0374316452d8a5a17546fac3651f0d20563f086e50e360d9439c88148dcb1b94296436f864642921a8c3230d6107361a881cd06de092a276c53b090a13b47c585508f7318fc6fa459b8f72166a786c0511e193e8638d86570aaa0bac23643d788620e541eb40b189ea02c2397cfad06023fda332c61b0cca370a23bc5030e5d047e23b8001023d3e7e25b908c8be718042f9831c9f1f0b4c2054f8d8e361cac3f08f8b9c9a078412382749f0f0aa41c74f798b56005c1904ebf83b609620a5c1c1029602ca36bc0990dad1c7e2d4871e8b3f13e475f442789ea167a0a4c0df02911096213864908490f662b483d9000d3dce58a835b14a53dc616f82f29a4f349c0dc8b2c9a4f0d6458a46d58daa32b42608d269ebb3cd477481391ec93d5e286909a9eab029405385ca9ea702d405b85ca88573f6c7ca8f190cc23eb2062c07d010610aa04dc0c5013531d6227846c91bb0da446e4b8183460df25accb5917010f061e08c749e5b116c22f90b09dbb140c70181091c0d35d605285ec832306448584117809e045a6a9c2e32161353e6a98d4f1ae93aee7968c94828b051475d4e39841e3b72271ce3909c510f616d843c99df1314677498b86b2262a753cea7094a12ec6154f438776117417a4f139e0a06f23cdcfc10f363e2a788cfc71fb6098478c4f0d81063d0a132cf0d1f863c4c1328f8e9e1b3c3412e82691e213c3678682611f193d3e1b58369134d3d2e1b38a569d7f05c475f4199833204ba7a3c1cf04ad04b60cc80e70259066e0cd90b09e870e640144f219e422eec25d8bd69e4312dc7904f3f86c60d6c4e24f3b86ba0d6c4d24f39859609ea79bc29d04b13cbe1b68bb49e570c74368831896b32d642608f2a9e5b30941b38b98887f10fc1aa416f82de0f82795cb37167a12dc5a341d98c22076484f4bb186ba0d845d84edda0d63bf47954ec99d923b72795c10105e53ca61b48b049e4b0e5c77e4e059c123812791c45b1b713c862608bb49e3b3f8c7cd825d1f9d3c2618e8f0781d61812782c0a501460df2781c10100513bf616e82df005131d61dd8c749dcb27ec51284b5141928865138a210a12286263ac11318e93b86281845b06aa05e43a14edd975e0db45984d4f8a1e353a727cbb106b62a2263acc7505ee0b740144c17983a16ec60b4d4382260b3262bce9f18ad34b66a18e4f1a593b6e04c87589db3041c1664ed78a262eda769c36906d62c2a5c0cb8116c53b3625b8b089c5738ac25d84b7185d350e6768d43096a3652727c4bb096e334a71dc3671215255672789630a262552241c4831c7525ae4b5850912c13b2e5cf836d16413b261b5836916313b1e3138ec081cb13fc34b40e381c603943024e7f8c2239fa761c0a7016e06f2760c2e306311b5e28286d69b7313e41a744039b721a5c27c84029d7f118c1f04ebb8c26359a55dc62f06f62aea75cca4106da296275ac4ff0c953abe7578eb5097a128c4894eaf989630a4258891098af3abc62b4e9f9d3e129474f84bf12253ad648684a718553ace289856a9d6312cc4a64e9f989612cc4884e9d9d3e3a7425e84a7197d3abe63384a7123938b61b58e2c9d573aac25d84bf1255250625d84c712813ab675684a5097e22b2756ca01096622aa755cd1d0966252a753cc29095e312a752c4a3097a232a751c36308ed3a7e690894f096232c274ec92f0946257a74dcc2b163a048c4864e99965a24640918c629d2f14ec6dd414387d6050a74ac6110c2a35a2749c24707ea1682748c39705753a1e29d859a9d070d8c4fb44598a261162709c1231ec9337e7098cde9d0339ac162445988a2116273bc3b51ced176e2d985da8ec71c6c3b14e5b9cb6094a73fc61b0c3a2dc273dc1e715fd39e66e587e09cef0ecc6504c99876a326273ac511210932661d98c9884bf16cc12f4e739162131c4f84e71898a2312057c547015d37b61d58dec9cdf35642578cd29be70ee417a456b8ad637ca3b3c5b504bd17a630885e88ddf370c37787669cdb13641f14e6b83ee08140144e698b4a10b2733c35f149d098e10282f684bf097c39c871b0e5631c41318e4c9ccb0d8c4d747e98c2e1fa2731c62d20c231c272bc71b0cae31c472b84689cc316bc3254e5f86c222da72ec3b11525396e376889486530ca472d43438a060d0a3a5c4b50e9513be27787209ca3159c6384343868617d47284db98a0a36e250fca1f15ad396e08982f29caf03bc28ac1e105ed099e0f082c484bf14ec2ea825f04ce14547264e1386be384a72ac3ab0aa5337e66f8a849103) (ReplayFast.packedGroup 6 0x36b23dcc5ad0f71296612d8a5895ef14046f94aef8672420235dc5a50d752b861658fba95ab05347e041458c560512563c5a71e712ade1718f08880737f42014a998c2a212a22cc61b08b11e9e28187a6883f004420f41458c220512369c9251d39106e65a8ccb0a1e330a004d1090cc60024369402d84c200b2025c04b0732106c1e341cb8bea072a529ca531c9e0fb41f48ef694a740f481883ef1df502be0888103015d145628a855491ab0ed425b903a8de318fc37846698552175a267c4cf0cd113be2779050911f169c363466b86ce43e2267cdaf15c22b1c33584ab095a2be426788d48cd72a6457d888f15f236bc5708ac70a1e186c335488f95f62b1c4478af71b5e2b8428785270e1a416c71b9088899f2b1c57d8daf15c2143c4478af7099e2a624cfc123028119d60918674911f36bc570899f0b4e2b1c4478ab7219206c446a8aef0a521c44339863d02ae2be41968fa514a6388c56a4aef9b5e43ec5704ab7958e36bc5708aef15aa2adc87dc50f15f52ade6d7899f0b4e3e9457c90d3156e2b1c5748ae095df2b1c4478daf15c214242938ac71b5e2b841b2870d20b6370c57d4ae98c2a3e7a447cdaf15c212a454c474b8b4a223a33ac36d05ae1992267cdaf15c219d43b58e3715de133c2c384cd15d21d2c55b46759b5e2b842548674a1f30b5c3114dad89920f8a10ccdad0b9104d609a821907c5132e2658476a16f16b43634845908a18ba725c3ab1c951e461128790a113163457746258b6e42da267c625099d384e2598e129b5f06e433447b3876a1ecc6d6c6ed0a9d29ae29c856c933f267c1ae8a6a8f6316ac16387b09b5342241084da79b4e36a42dd8dae9b4f16d42db8da6851736b46d985b31b6109a60e08269018200dc1454e3d8a7e16ec2b74d179a4612fc4b049458a721acc7c38414928316d43b18dbe8fe316dc3f84925924a12bc4a04925924a12cc25f8ca4924b248c25289248907120c71e8ca9128a12c468b50f78a020be287ac47b21c91b0e03c86c2931f0d6c4c750f385ca0e8a150c35b1375089e12282a1044d43ae0dc84d2a1d30b142fb82c2939f0d6c4e750e7a1ce43ac87450ef85ae1d12875c4a113d943a64f590e7896a12a45004f91898a427a7c4cced19a612ac6604f499f123e441808f489e4b019479250e5809e1dec1e450e3810a09843cd50e187460f7a86fca9521bb2a2c1da8a8ca1b7043c08080aea1b3013c35345678ace36fa86bc5b51c9943561b3836d1875434e2d3888ea1a3150c1068320a19f0e8c15d50cd9da62c8a440c50d110136566a78d94a197009c12b4f5d86723b62426c61b0e6a2132176c71b0d8a0bb42a847318b4e080439843bf876a153a01ac3bf00693c9e1a8804d06dd050631981410d361d5a767c1ff0d6136162d6827a9adf3d8c79981391dcd35a65fb835b15ad2b6e2848d688edb1db456d4d499a92143c6b74d739ae6394c6c24ec59eba3b14793813f1d9d3b1609e813b1d8924e64998939096e24fa142c285063d4326165838ea18b08c41c747f18a721fc2861c3ab14f921d616f810110e943062d985d2864316ac19046b980621ae285fc1b1174942f61d583f50dad07661b682d7024612cc0ec50bb894a1eca783c5f70bea3c1a85cc35d14c93c1e08982f703c2322c1d585549db70d6c6034e3b83461482479c5ad1db5237646e8e3b06d60db4479458381a60c040a545238aee282226ec4dd0a4515fe2bf85830c09287600a807081d303a478340098012085a32dc503143915d612e865a84970d6c12545738aea15ca727d03307d63bfa433ce4f06b2219a692c4bf098a34924f2c9e506b2273a7a7c5a7059241d252cd0af06ba0d8452c45e78bce30641b38b8c97172e2c643836718213b267648b2906da2e9a764c36b06d22c424f3c5e706d60da458949b7936e26a44dc836d13cd26de7a789b706ce274271dc8dd1c76247a46ec8dd11e13aee7648ebaa16b2c9c1b68ba4944b0d644df4a0d944a28320b7c4f902dd42be1af836306b626e2211c505084506fe0df88f306be2302855c90106b62342854c193025d19fe025867ea13b0e641e448dd91ba237a84cc36906d62c3a794c36b1e5131a65b28be106ce31625f7cbef16e60d9c634509786be2a5a844c027079114ae37e852aa0cf044c2818e028b53041c7014469889a129423440c58b520312756c32521492f6e03e808117b5031628083bd01890d4e05580a907020d4a74fcead06c23a7a798c5ad20cd158e09c8f3086a7158c1a95087813e003c03843538dee0d4a2b1c32b0ac510a61e5842885cb009c01282e49cab112c2f18e551915420e0b9827aa10307fc76c50798b4e1a5a00bc501077a005c38f4a7d94fa36fa83bc63f17e941d60ff8274a0e30ed46df506f8196010a834c5850b2d41960618e7c8253034c09450618e36155282ac4bb097e2312825c35f1221372e6e5854e9d430fbc750504983822bce140809c8cff1824305867e93072b2c07c895e92d7260c07c8af292ab25544b589749ca339442c748638a7e16cc431504786821bda820c2a909d91b1e30586c6a07f0c6418e819f1e1204ba81dc7230e7d1a660098698a01714041de82f89da3277c64482491751385602b805900ba3b42447c60b0c7e223a04dc50d1c2900fe01f809a9fe7184444b4ff19b8a12ec53e4fefa10a)) (q (ReplayFast.packedGroup 6 0x3cbc6594ca7994e0db479081bb11e92d6659b8b59097e06ec470434d8dea432486a836d06ba0d346598ccb13fa1b7c391886507ea0eac36b8ca2a1ab1bd432b8bb517862f1c5dc872310ca113c6bc83ab176603bc27489bb0ece2f0264cc6b90d1e3262653c931036634b264cc6b91e521d3482d90ad0e9e432430b8c9921a913a628284e899330d7486d8ca713de1c8c16381ff1b0a326286dd0db19663d5c0dc8ca8a1b70cd432b844f1af243bc077853b0f5e27da86acbc3178e43462c78bc0a1931bd432b8b37160a2cec711872306ba113c6bc8505075626ac07784e8a15b336c66b8bbd167e18441b6858f19a93ca6317837b0c2e2d22711cb370d0a2cd235cc6b9067206cc71146b99e120de436984d70d723fda784cf091e522c72711c49709a20de47118f291fed1ae62cb823f0466090c11d855f1fc63ecc77a8f9b0502070406186b89e533c2486a8b9a9c472d245a38b1d160a2cec59c85131c453c2678483671e522d220edc1db04ad1e4e3c9878ea1170d744fd508986b62c12840cb4709662ce2835c3ab1131082e17a908908be117410581fb0051415e281874307c6117c0c8440f9e2e401c2078ffc832306440c04e338a061d0c1f1831b08be11740c88e32a08306c426c503189b2147a2edc5db1779408e54e88c509662a3a6e4c503022643ec28f816b00a23722786ccd9125212cc65c4c978966325a781cfcb078d38ce71983c68f1f1e3c4dd485590aa2f12712ce25152506660738198825b04b40cc4efd8f5a2f12724ce49000121ee226887a80030004811407f800201fa751c0012061118e00084629cd7000473541f5800207d2057c001015d3a0600090d09cf3000486d4e4180023c322a1c0010a8538e60008e38997f000477e43c180020f023d3c0010f4d06a600081a8952b000483540bb800202ea014c001005127b6000905693a736fc1d583da933f0ed4490498fa07a176a46ac9fb13d242ec4f6487b8a72187c73c485586b230e2420c247055221ea41fc5e3077d20162d686968f330ed446a85df0bc21e642a7473f90ca1cfa3f9c4bf0d091f360d880888f5b0d6c54e44e981321b5c0c083f509d11e8e1af8a948f270d744c7478f86c6296a3c3c3650ded1e1679889aa8efb06e45dd47418b5a026413c46db8cce41042ea468f892e06ec369468590ca1b32339c4a5176d176e1ad8a948baf175c1ae835913a5175e4dd8361173515265de8359186113c61ad8a90867f32c473b8cd8865f0004740420d8db632fa08fc7410ba503a6000810f1e05018e0d5862c801b03a4097400180021e14006811f066e420410640618a7e176a006c78503721e1400682c700c20cd47518e4080c31eb43c3800d0f0a0b3c87382a900c21e3c3be84c10bae1cec339909f0f250186000800d0f0a0e2c87387ad0f0e13140308063062e1fcc26c806300c21cba106c7a306ba2012032c38b062d017e259899e8037083413d400d867e1e140068335023d0036278832f00ca018402f801b001a439c26c811f1d8a0b34179877d0c06081c52983e30a020f1a278c32f0226047a197c787065e1524077833f0f5a000442a883f1082185485687b4867f06e43c2432f8f0a0004278833f066a1a3c3e6832f10811526030805f0a921a1426881608d0b1524032806300c2017c26d8ec50efa09143428a528a93018402f90c900021df476285490f093e46262908b1f2143f622690eea113422417b4acf82262b3c39950fb82261ccc30183e2a1cf06c43c250818f0a018c02f82c7210108661d98539043143260dd8784a137044c64542af8b660aba844c60305e93dbe0ff8732908b184c2d98844892b12547b74d8581323612840c1ff04891cbe3978f64a0d3044c645860305e5215683484bb095e2152834c841094a20fa82ec539089a187c1d98dcaa0a314e41ea854f0e7a10523c2c78500020d64402503d8b4e21c27b6c4951ed938ce0278e32a077143c8464e17845a41a2567c6031915147e281831a80ff01fc28f46fb9c2e1bec56740c19e2e03047ec4ee586b626fa4f8c9f11dc9361e30a8d86a047415c17a4495a04612542469020a047408c247902a84ef370413b50318c7e1814231c46308c200a221ec3a508793f062da902c9f77065c29a479f8666189c3cf425d8c5e1d3c395884504ba1672431c61310c53ac626384af12b9341e1af8a9a8ac7158c7714cf1894a3ac264dcc9b19e20ecc68346fb8df62b9a6d3c50d0a1233025b8d05920ba1c1a1fcc3f913e312ec25b89f094070ab42c2492f925e280c4778b63894a2392501c4a7097e2dc2497c8e316ae12cc5b1437786ee3fd236dce0519a212b449743f9a1ce280a145cda705150f5e1fc86db07ad39ae301845d08be39ac3994f6b876a1eec1df4cbf9c0a257c65f84c31aad122e245848d1ed536ee29c8dba9e97402c2ff871e9e73186428686529e133ca45e34efb896e35e277bc07d04e51a06028868083eb07d410080289d930dac1b48a3e94e33d2c5384e9d86b62f12677c4bf19dd393e6428359181938f61188dc104e5388e1b485e897173b245c545ef8bee17bc2fe86031d7d37f62608a429be70db46e14daf86da426a6d6c35b17d12b661ad8ad89b0f185c3088b728d2b182c34a4cc38a1a28c265acd4f1b0d2bee6b683b119fd10c630c8e3c87f310c41fc4af989f6) (ReplayFast.packedGroup 6 0x2954290c35b162d06760ce85209407280c1ac83611399280e4f1835d175927ee1b5858e93e728fc1b189a693bb18ac084492793ba0d8449349f186c226ca4e3c35b06c6271a4f7ce67165123d61ad88f48997132c69a499d933a0d7453449e986c60d6c4e442098412277e4d0835d14d908261b18fe683f308240fc8028803716ac00d49d3840e1ac24ddd09301c51ae61ad8bbe8c631ae4318499b86be22124c7c9df06ba2ea2493c35d174d23861ac8c1091ab25b425b89468ddb30441ac8c868aa71bb42a9489986b20d844e4489586be2b12279c4f30c9521ae0518e2e8617010417a411586c2271206fc2db061604bc06f82f2820b04540824855898e33023facd17094a12cc4a846db88b61b6a3e6c3231f511ee62878ae88f1f0d6c48347618ec22ae23bec77d06be0d64536478586b6300a3becbad06b62a12399c35f1591041608280288e470d6c608470191a20d7c48a46db8c1618fc51c81d08d730d7c1ac8a668d6f299c1ae899a8c6318c45d3468f83c23612339cc830b1e321a318c35b14fd16e61ad8c0c89e32c741af8a4288af3614479886b07b507b60f6810919b22d1c5e28ced08ae33443d684f1196216e466490d3211516e62788cb119ca14ec08982d706da18747ab850d06ba1d9451d89fb0e36169c3638e550bfa078439944f185ae0db42788cc90c7e13e481e908a89e31874286844f147614ec672445783720cf60848854849b3f4c7b241098b7207b4339824d067a127c7c48b6708ae382408484771c6617ec34a4457977606c43be433d8c62427c3a6905b0d1e115c1b686db0d723d5c19e84f121a61e4a19ec36d213e1d3482d8f57067a141c3a785c30a06044c35b863f08b6434c1ae8f230d2a0bd44f483f50756104235bc611198e14ec35b90ee8d73427c308874f199e14ec87786b706b62a4a35bc44b0a06044c86182f488af18c484f874d20b62ef45dd8bc10d6e06c422b88f48d6f1e3c8698bb90a1a3e9c2c58bbe88af140c5e0909f0e9e1c6c08986b71772116c17a83ab08ae225235bc50d1f211a3e582868f21a60d744d5468f967a184459d850d211918c65e38cdb1692339c30b853b0c621d3c38d90ef0d1e044c22b8e54849b19cc2dc87cd03da16e433986b90e0209340d886b68db70db484f874d20b633347ab8cc50c7e13e41ae898f13e51ade19e86db0d6e13e433646b7867a427c3a6905b0e9e19b431f87230efa37cc35b477d924e076465b47238cae40f443885a506ba23544f5424d8ce61ae4380861717762ed41268f9e8e03185c6968cd30ddf1d7c31846b98ce62d243088b3d166e3e7c2878b388d6f0d6c547468f86b62a7a339c1b90b7119b620d850d0a2632da332d0671cd505ae08990671cd605aa2dccf090b7219b43328359185e1bbc61546658cca07b2336c1ed1e1216e43328bbb0dde2eda332c7a109fe175c2d3806710e116e65e3835918750d362d2811a83db0d340f685b91789179609186648b730d641ae835b187227ec28a8a9c8a9339ac1f1451582261792181c2c71f7a171a126c50f176d07b6339834d03da1e843c9824d06b62a7c54d8303093e06e41ab8a93021239c2181c36d0d1d09360f687930f4219cc1a68bc3178e0934181849f06ae042447a84c50ef90d5e719809920ad0c0e1bd87570a2e1d543338bc303722eec293864d0ba509361bd874d20b6185c86841ed869a140c339861702261ae42a4830306b20d740f6849f0e4507b608981ed186e17944fc41ed86da0b5c833811305ce427c33685e90b8a1d3c2dc85070e361b3c380878508b602c47918c8b02c60e641d583570aaa14540e1824d197e1adc01581ec8f0b30b42f289ee8e03144c65d45e5866a1eba181c34d0ce61ae42a481130c2e1e1424f909f0e021d3c5dc871b08b63c1c64583ab1bf615542a78bbf03c214dc2f282cd06060cd47844303a13e1d3436486170cda17a418185b10a0e084c5018f228f0b044c2818723a1f6147c0f0906a8e03427c3a686ff0e023c240d888f508b22eda380ced70bd115265de854903621b6e49481d919711ae61a690670226140c3398617178e336c1ac835d187627f410583ab08ae2262339c34d160a0d641ae835b163a26ac52181b111c242043fa85030226082c1d58b49167e427c3a7871b0aaa115e0f08700869b0d3477e834d0f4219cc1ad8a9f1536290c1b684570d1f171426744578372115a339c34d0f262ef45da8bc3160a2f1c30e837b0e9e19cc395873f0e462ecc1d586d707ea2f042da8e868d0b16d436d434d869a1a145e2835906ba30e44fd868f03722bbc044468f86ba27ec6768b4706da18746748cd919621ee473b8ce50e461d942c74685869a1a3c1ac835d0d0a3a9c0dc808915de27c44f5468586ba1a1435c8785166e32bc1b685c519591e16308835d0c7e183439f8785137627e47988c9e93770db484f874f0e460d7431f860d0b8a220c79889f68f0b18fc3c28e228d73335c59f836d0b8a3352342ccdb196627f434287b919451a3e5de8bb50ce62c1430b8bc71786427c39f874f17661c6c5e0876713a626ea274cb37097e23821a6c6b9069a33b46748b47178a33241b6835d13f62d643b2868f09d12d6630e858f19c913a6658844f19b2195c37a87231af20eac19f80ef09d10d3635c8f290e9e1d3482d90ad19320d345ac8ca7097e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8207ac1d50259002e2c5800a80bf0d7c1b189a88017162400581090c6618ac2af81ed00be18c406bc35f1c021d3c395871b0e9a14ec6df8c711d2e1b9c0f5898b0756078417480fd0e8a2c7c4878c3f105a275a02fc63308f2017c06b863080bf03d452788d100be2b0a07ac6330e9e1cac38d853b1b7e31c474b83ab03c2262c07a80fd1546017c46340fd8e823a4c36b40d781de1d3437f874f0e561c6c232853b1b7e31c43738357075600f4645844b0816071406b80fd0d16101402c805d09361f5207aca55043e2912005c5890212133c319874d0d921d3c38d862b0abe07b41af8e011d32320c48c8b2d06ae0b54183814101de0bac07a8e550392002a078c8b7136a285433589ca801718cc3a686c91c023a6448c8b2d107220dc5bd830701e2002c146815886af0eb429e854e843f087c6c2420f95da293c575820f14fd0cbe5558a75148a083c5564109821206c40b5410982d6042416ec1b91c09042636882dd02d60cd4197862b08d2135c1ab8477021216245d6851506ba2f947098b108a2b284c70989b288ef11dc1ae8b0911f2384c5ea4477940226b470988aa86af0d5c1ae890517d2384c58a4357916e26d47098a14865f05ac315811320ce140c19783e303721362084c62b0a9a0d5c084446983aa3dc409842dd82d60b1c0ff8d851d9e162431582dd021105ae31580dd08d2127c5778a3b07a61d24301847702d60762234c0dd08d2129451d83d31eba249c4c681e10c2e398a234caef01b90d5e7f885e1145107665a38361144905ae25d810881bb03740b584a50da21fd424f8e9f1dba044c735871282d703747028ecf0a2a07fc2c480dd0abe18ac316874f0e9a195c37f816b09aa0d5c0ec8c7718be24545948833106211a46418c4f174e048c71880ef01ee03cc16b8c6d0a8213e40968f4c83b30d5c06e855f0b123b3c0b585150c5a1d3c395871b0e9a24bc0ec8dbf18e21b9c29d8673007a2e7c5908911105e32ba0ecc5150c5a1d3c2c4862b11c20762497cecf0a2a18b43a785890c56312c470cdab02110d5e06e85891d9e05ac28a862d0eae145c1ac83570a5e2ff21abc3590a2a18b43ab85170e9a416c3a7835711c219cc5eb8b091b6a2f82339c53b0ce523861ac852f18010d5e1ac852f17c505ae315811309b20d5a06ec0dd094a1b440b587f48da318a416d8225064a429418c831d02021b423fac7f50b12249a1e0d06707811fd628a862d0e9a1b243a7898d14fa398c29d83ab03c22b3c3fa88e106ba2e7c3398ba091c326fc4ec90fd13711fd628a8a7d0756398c0f08acf0a7618b43a686c90e9e26341b08359137e2704339c44d1f1e395a252c4a513c20d745d544a586c20d644e540dd8b1603720b5c62b093e05ac62b83590ce6129425f88fa8ce723e42598bd48a2b185430b8e0106b22c2a160c6730bc2185430b8a2916ad07665ee835918a5037676781ff0b12037428a81d9058217be11f8d848a2b326428a8eaa83b318ac0848d870c5a1d3482d81d90bde19ce316874f0e3629f46d58e9713aa0d6461e41d99b0e18b43a686c90e9e195c0ec86731b5629dc6ae46739a7e2fec5af40dd9d9e361c0ff85890c56350c7b7816b20ce2b3c3e48109093e0eac317874d20b6037444b85ef9c9e2e2c339858f11c103766c3862f0e9a1b242c485ef03b203745c589791aba302c87c8b8683b3344c49e8cf917a607645a945ef98360d6464645158c561fd44978e2d18ad0f3626384af12b5037630085f70c5a1d54333874f0b860ec42e980dd083216c41e680851c7a161216ec335058e162428a83c30372136c2f742c183fe1d4c16e8c6884f309ec160827898d31d046c282c1858209623e4c60305de32da2f7c7af021e17bc2be823514a517be3a981ff048a05cc03887c9014a17ba5e4c13911b9022e045809c92670ecc1d88932967339ac57b80e893ab0ecc1d88bc88d4f2ce44ea4053812e014a1b5cc691d960dac1ac8b0884c7183486c82630d4d2fee5fd894a840b081402782cc9973180c65bcaf7006932be16b90ef13af11542a04549a0ce152201ac2dd020a00d465f49bf93ae26fc500866b11552fee5ee8d1d06da43e2311c5b50e721d946fa85d48873048c21c862297bf3474091894a8ce72e2c339432f866a180c22f845d065d266e55c835b17bd264e4cd899306ba297a4cdc3631dc922164cd8bfb1109329e1af8a548e031c04315834706be2b0c64fc1af1c2511a662f8469189d2dc66a8896d18ee19ac5fe45418d92048c311830703820a3404e86ab08121504229840a841f16d45b841fd82262b3c645820f03f911f623e84ce993333c468f84bf12b9312652684b7148d30e62da8d9a98233d6c09e8ee28e671ccc6324bbd95860d7c62f49e78ee62a024c7c35b06be2ea2398c0950e61179e4f385e6913322644c74bb981f223c2346cd490a1a1a325d6c90106ba22ca46acd2511a91526089854896cf0d745d2485b9e76216a4f9c9f306ba07de1ad898881d32d6410281f701d10fe61b083f896b30b14166810f197d03a60748cbf05e5269e4e386b6931b26341b08359134d2636581835d1351262e8578a59131626325a3c9d706ba2e7a59cc35d17392c5e5f184b311fd2c161da8c4895d316440844a9593d226720fec1fd13d9299e28181131e8643ec1f1845f152928ee1038f5c9473) (ReplayFast.packedGroup 6 0xeac07e416b86be291a0a1c35f119503de1b08359138103ce68f90c11a35017e4a490c1129901763a4905880333804005862d0e9e1c6c00c8b21163a37145948589163a2c8c700862d0eaa13ac10a8b2a8033002c3158e010c5a1d3c26b871b003205ac1a3858913ba017464f8c4b1b8a317a02ec9111b8a245200cc00b0032312c6308e010c5a1d3c38d8c2b1b8a317c2c885e08033002c700862d0e9a1bfc3aa84eb00ba244448b890d089a14fc00c83d50ae20bfc0d2405d80163804316874d0e9e017c306862b09ae1d5c34d86ff0d921d5427586570246327c11f82330476090c148820b05b211340d2805d060e06dc6198a77188636140a180ef01e603dc17b8ba91da2180c16985f705be43e42a081db026235fa0a1c14308d50c1e700862d0e9e14fc1ea90ef17350b666288c5500c230a2105c591024618b43a686ff0e9e1c6c10581a505b230cc6e28c8085b30f544ee420b989e3144614853b109616ec62c405f8c56135c1a38c9f1222245c461844d00bd07f63068eb481eb0d7c52840d78cca426a02fc53f0c41002e0058e290c5a1d5433384eb0c56035c02f8b1d16822d0c4ee816f068e03d44d582af0b222d1207ac2030b22021e1098b4480bf035c0058e290c5a1d54275808701ea07f402f820b164608560308591165d082e06b80f503fa002c714862d0eaa13ac043805f06be2924030859114a9017e714862d0416017c29f875509d61d3c38d8a490f861f04527898907aa2a64638835703c607a42b885bd147e085c355840908aa0b643a2420b8a7e18ac1a38e290c5a1d5433384eb0e9e1cac38d860b041608541ec830706be212c2dd8b3287b30eac7488dbf16d20f54742900301421362183c72b0e362da46388e9703c203f45a542158e561c6c5278c711b7e3a5c0f083ab01fa2912105c51518e236fc74b81e1075603f423b41fd81ae021c40d40f581ae021c0058a5106be2caa043c503001638a4316875509d61d3c38d862b0cca044c0b78c8b07c60eac26c8d271b7e2ca428a808713e1035e06b80f5104205bc4ee40f581ae002c71480f508fa262c316874f0e361994089816f19160eac6df8c8118be14fc42585bb190d03d607a80d7131503d607a81fd0a7e035c0058e290c5a1d3c38d8665022605bc64583ab1b7e20ac54c85bb0dd907f607a80d7001638a431688850e9e1c6c332811302de322c1d58dbf117d03d606b800b1c5218b43a686c90f7a19940898c8b0756160c07a816f840e07f207ac06b1455035e281800b1c5218b43a686c90eaa13ac305862b01ae05bc61a8c3318563a6c486853f04160d1c53982d50c420c1c2298215080a169c164859101ea30c41ec84ec880b277461b82030425082e0ff81fd13b905be06b800b1c5218b4315816f15d21d542758e290c56277410181fd068e061e84b82131a0d05be4ee820303fa360206bc503001638a4316874f0e361d34305862b030e11f4105834702de169c164859101ae14fc20283d5109603d42dd891e880b317c6388e9703c2361461f40d79c5218b454080d7190105be315800b1c5218b40c3847d04160d1c3a686ff0eaa13ac2b782d5080a006422585e100c20f54228891b18e6048c24e85071b7205bc2cf82ad025e3d7a2f0c79918c910160058e290c5a1d54275818708fa18ac105898f0add082e281875509d61d3c38d9067022607fc043820b03fa0eac6df840488fb38a4316874d0dfe1b2448c8e9918c632241ea8439093612742f1884b0c9a32420c3c503001638a4316874d0dfe1b243aa866709d61d3c38d860b0c561784345834708fa169c16485910da214fc1af868f07aa2a642dd88db01eb1bfc364862b0246126c21c8451030e3ad407a468f95861f943478c708fcb2b0c74b8aa28da30d7c3b940f589b203d4709447d8da218ac0058e290c5a1d3c38d875509d6199c3a686c90dfe1784345873306be14fc3aa84eb00c211f454c47338f321cca3eac863108221123ccc62d0e931d5433390c08da318ac0058e290c5a1d3c38d875509d6199c3a686c90dfe178434586d106be234a368c6d1001618ac714862d0e9e1c6c3aa84eb0cce1d3436486ff0bc21a2c335835f14d11b46315800b1c5218b43a7871b0eaa13ac333874d0d921bfc2f088950d17199408981ff010e322c0fe83ab1b7e1a2c368806107aa30344bd836708711b468608d5e8d1725dc6ad866b18110a7e13a827b053e3ef2043c5030cca044c0438e6c8bc3002c714862d1b021d343648755090e002c332811303fe322c0fe83ab0b0601ac8268d5c8b07358c4c0866b182515be53c8a8100c22a1229ec99500c22682043c5a700ce021a109c53f10c616cc42282470ade0aa413982131f7914565c48b85170e01845b4447796aa43045a8446985760e8417c4405990232140308c5e806b180c01a43c1896e1e62016c0bf005907f61e0906703f9100e8338a66875b140c87d428988ba2bda134c28104d1087e02d85828297016c0a5420f8552438a0e6c289039906b60d6840283d71f9474040618c3e01820e2ce3916b10506319874f03d60562084c109001618ac2c5858903da0504319874f0abe07140f5835f189e245414d8c5e83d7035c31941c58c661d3c0acc35f18a6246414d8c628283185c319874f0e561c6c267820f025b14ec6df8c711d2e3fc41d581e101fa)) (q (ReplayFast.packedGroup 6 0x2e078800b1d5603c408e89190016127c079411d81e2002c25f811d098e32b208ec00b098e03c424f80f5099e0d7c0788c3481e703d46c040f181e603c4005811d16c6238a08ec0f301e2002c46f849f01ea1e2a079c00b098e03c4274800b093e03c426380f509e103c607880f31d3e002a079c11d01e603c4005849f01ea0d841af88a4823b03c407988a90016127c1b180f5118503ce005849f01ea03ca084c935095e2482078c62b0016127c07886d301eb140c2a440f1801618ac1a380f101e603d40849055119104261af80f081fb232425b88ce81eb185c317874d20b603d41af80fd11a2164446b89fb11b503f6317874f0e561bd424f853b112e418c1d581e10a3e1c2421380fd03aa232c22e88cd07ca231c6bd83f7091a3d8207ac35f1c1a233a079c00b01e2131c315835f204503c60df800b098e185c07885910c5e185c3a6905b186e3c242c78c3a81e3002c26389dc81bb41a483383bb038902d608881030a85023e29f90ee810f19a46c2405f9a6633cc6dd8cac80bb302c39f8bd2806f1a9c1ac83611379006e26d8e8c80330b242d3829e8017006c00c800b16be1dd46938b7e8037006401b8e45006e006c06e8e29003218b43a686ff001621e402e8e5f1c5218b43a686ff0d92048c33581a517820f542c1405d81ba3a6464481a507aa30d201bc019006e318c1ac8be8806f002c00c801b01ba38a4316874d0d9200dc10385ab00be18ac26b805d12320d64482405d889a096c316874d0dfe0b9c09181a5193e08fc121823320ea02d476a8f4d1eb23d440618031050207241f986a1087643c4338809d07aa01ba01bc00b0032006c06e8e290c5a1d34364805d00be00dc714862d0e9a1b241b080f0806f18b401b874e80bf252c6298d1d0cd62f7202ec01b01ba0064005808700ba358c65d8d5d076601aa02ec00b0032006c06e80871c5218b43a7865700ba24ac2e4897880bb002c00c801b01ba021c31584d71c5218b402e874d0d921d3c335812300bd021e714862d0e9a1bfc364875509d634bc4a58d1d195a34cc5ef83d514d610e424e864d1a7d017e0ff805f0e82361405a823f1ec9017e605886517a501763a78e2918a600de6448c63190614e422690ef1755006e00c86330e9e133c00581588033006c4c68019006e0374714862d0eaa13ac3a7872b0cae006c00585ab0b22021c02e8109011e2dbc02f8b6a811f081c53b808f0bde2d42047c53f153201842dd8b96810f2d045a2805f908a3884154824720e9006600c803701ba38a4316875509d61d3c38d801b0016021c02f89dd011e37144f8408f9c5218b43a686ff0eaa13ac3a7871b11c61fdc3fc8b5716b62d744d68e630a760d5c54c83d503d2078c2de8571042e1aac2048455023a126a043ce2913ba14547f8805c80bf07fc32b871b0b4e0b2402f80871b8a2da453b8d85169d021e2d38b5b09da16c42ee405f96822cfc7c685bb169100de00d800b0c5600641a386330eaa199c01b85890b22017c17f8087194e18cc3aa84eb00c203d2043cb4113560abc5a2405f8b1238a42c8854d0c661d5427582030b56017c5b7821316d5017e319875509d638a402f862b09ae3e5412d829f048208c47748fad006207040f886a121e2086c42c853f0b7a2a6202fc0871681017659b8b5716ba34ac5b04037803218cc3a7871b0016006c4ee816b1b8a293c474829b16d1006e00c80f3006e037400d90590eaa13ac1ac836100ba03dc5018061139101764fa805d13f1006e00c805f01e600dc06e808f0c2e41643a7865706b21cac00d4109840e0b34725889c8037081c084823f10ea16ac00d8275012a091c0f583ab210a119c2f1859d17ce16cc5f54109859a227407783ab0d0d023e01b80dd01e61c9201bc0190212162407990590eaa13ac01b8821110a0d7c1b0853c806f002c31584d700320d1c08485890a9a03cc02f905904063e54096825b0c560d1c82c874f0cae135c1af8133081a026478c8037011e11fc0f941338c2e0cbc53b8733158904b63aa84eb0c2e061a084c98b01e618ac084859681e71644079805f0c2e27747f8892681e703cc0ff82c9001618ac26b85a704f605cc148860d0142164402f90590eae145c3a686c90c2e27747f882d881e7262c00580190b22017c39880f307b6427447940f38c560d1c26b83c31ffe185c31584d706be437c7f8870080bf006482c87550cce185c005862b09ae04b406e82c101e6017c0918c9f0476090c11f82330b2e04cc50583610282281a099c2e704b616ac83a8247060e02d60988133004602d412c43079e9a3d647a88ed503820a041f980c30d4216fc87886c1013a218c15c42c18582002c0ec42c1825a006400581ff0592164431584d70b4e09ec0b9829120b21d3482d81fd1b0a0b046528ca91b6a32ca160d0590eae145c3a686c905820b662978b70825b002c09687d0828314fc15785b313d6212c500412d80160064315834705b241643aa84eb0c2e04b42c482030ec20d7c1098ab4825b0b64005862b068e41643a7872b0e36185c2cb89dd07b2157c0a0812c85b3002c00c85910c560d1c1ec90590e9a1b243a7872b0c2e0c1c16c89bf06b20d8c52f43078c2e18ac1a383d9060e29f21ecc62b09ae251c64f8d18860f18ac0f6835913a90bfe5b78b6b055e26ba16cce630a7629f410ac1e10417) (ReplayFast.packedGroup 6 0xde400580d19d7606741c0408381060e7c074406d85a2019c1a684f301ba0de420d806705a214146e8811b001603447aa8f531d760a642238421037a04dc76c823d1f9a3f8478d8ef304c201b20dec0dd0379111e223875d020e180c3008e03075203a2223d06909aa11da168c2d10b2a13c20cec4f91b720d54223819c88d72e2c1b585e7090a113429c855308d5074e07481d30156173a1b3cc0718fe0d9c5c144f189e60b42274ca530bad029605280a70b990b4606e854105a2002c75d837901ba3b6451d80670c1a0cf42ec84f1042e192a24ec0dd03be1272168c5411db22bbc51d80670c1a0b4410b8e6085a30374274429985320b422a0c4d901ea022406e853d86f21456813850b80163aea20dc41b0b2a13ce2c6808c8837106c76c8a3b010603a41cc80dd093a020c074839920d21342278c23d04b113a619e823d04cd12162428bee893b0cf411e8a528837020c074849d073241a406e848309960de420d44cb820a294a24ec08301d20e6483484d2890b43341b68ed317410ef66a085eb1a7d0eb61de83ac8703134424b8519070240aa237cb8b1d760dac26583b308de1be428884850eae18b42ef854e8937126c24e8d3089973aec25d836a85b307c406d902e842740747e782d90936084c24ec3af0766342224dc3b1076633d2246d08b178911fe45a88b911661b9445e4439811a10e223ecc111fed11de0448ff688cf036c7fd445591da23ac47486e511e1114e8128fcf0b3240b221fc63f09e510ee75d843985163fea20fc91d06b22422066c60d06ae05cc06680a5068d106e7848ff68817107c09843eb9dea0fac8104409831a3e12202cec511dd0f9628c83e487b314641ec44038b6630e21fcce1f07c10f961c0901287b307a480943bd8d1a35f42848d66875b1a346c843819a9e365465a85091ad50d5e021807100820b321a3cebf04e501f6041807d081e20f219bca2d06ba303a19ac5631eb50cbe03e808308490ca67b18ff506023eaa157ce0b09b61f2417b429b92f60ecc4a64259a036068e77983eb203d0416837829a81bb0abc197833703620374875906704b241a206ec1b9065e06c419b82af09a60ca4281811320d2350c06e82f31fa21a642fe810510e206d433b81911e4608dc0d1838e865f0abc0dc9040855f0abc19b81b903620b0c2fb82f30226081201ad067022600d2157c335036206e4124c1212019077e10b85490785043e3068101021e0bbc87082af017209540ef42178a0614141e1420589064032082c20501060e64082420d842e4032090c2490419036e09080da820b32fc08242499c0a0922027c04f07910c1e7eb8fd507d63b7a17fcff91ece0c047d742d99a7a0ebc68842c1930e24ac4a589791b9e142a157c3a303a6438214fc90906ba22ea0f8c66d0836369c6694121824207c2113c227071d0a6e83e82cc852716d48474267a0023874773425988f600d61dc80348493092426184a912bd09264b984b11aad086e80890070b323f1210bcee707da40020f5c1c104d22bca0f4c1e903d5085630083a8820b041417941c983923ffa109cbd9049228120f8c69d19d507ae6aa8d930a2635ca0f4ce5315b635ca0d1c1a31c7602e41c041c99dd20fac80141718f7637ea06dc0db19cd051e5e58509179d04ce27e885d0d763eec876411d898e12bc4ab410b8e361cac6df8e3f1d0d03ce22d80f307320d5207fcd850e820a4c75f40c582e200a2005c1330015018e1ad84ce8017002c0318b6d16fe12ac30a903b1725002e099800a802f031400b871f01fe042c2a1400b823a018c0058aef131904760e481e9023a018c4c581eb042607c41af8591028d084e3ba8b2083d304740e483bd07b6262a0e4c1c900c607ac26084f08393047403186330e9e1cac38d89ef131614ec096c12d1b7d04760f4811d039107c60f58c49096e0d7c59041eb964e0d7c52641e980c607a4520835b16050726031898d00162bbc0e4806303d30d7c1ac8a3e8393018c58f8b29164e2c8c70084ab14fa0ec458e406380c612940058aef0392018c6c041d9907e3e820e4c0630016318c0d9806318f2324430b84ab2075071629d8897025b08546384115825a0d6408a41a586b62e7207bc76f14f503c62d586090de1018e00581b3039203c403183f901ee03c424f8403038903de0e480f1038a018c00581b307f2127c30b80f7075a078444d40f78c2e18bc3a6905b034903c60e2800b1476002c03181c501e22bbc30b862f0e9a1d3c0ec89270ce603da078c00b038a03c406e815f080507260058aef038903c60058617038a03c4577892681e329f40788e62838b07140e4800b0366078e71284c1095e2b020a3c1e30faa16240a38ade83c72b8c3ba8ab8839304cc0e2806306b2051c53241c586be018a0d2c1a5150635420d2c4af199a36d466d418785a6099a0b5c53b0a9e37b4205415985d631c20a0c36d0b89018e03181338366002a031c0631c56185c316874f0cae04cc6268c5d185e29dc620908507560f6c09641338c2e018c71586ee825b2d9c4ed411d9476002a031d04f00c500d601a82f281e7116c21f80b081e307841d58ace80c7002c30b80f301e2164463d80630b6a31fa078cc2f01e231da079c6170ddd03c630b862d0e9e1c6c281862b0a76398c44b8e9703c20eac2658acf0896262c3f48e0f14e9))) (q (q (ReplayFast.packedGroup 6 0xd406e8019067608fc11d82330c1a0bdc30185fd0bee076c0058ebb067a0de427f8e0304b215dc1538e6100a632fc1ee81a8806b006406e800b0676035c19c823303da0de401a8ebb1cf2135c13582f1006e15ec08740cd80320cec06e8339047e08ec06680d10112136c29e40d1959e03d46c28035055d033600c80dd06760ce4066808909b60f0c0f68379204e0dac5c583b32065033600c833b0672136407a406d80da2792063cf2312a902b6491899f1251027e0c98134806f027c01b83ea81570f54050c4b12005027e80c8eef07da407201ac00b015602b401a405589ae1b4c813403787de0fa477840198032183401b809f00ce015204fc019006e028410381ff0366102c7a380dd0b2a0de40058ebb013e044c8348dc905560cd414f40a181ba0de400c84ff0c1a00dc00581b3058a350c30185fd0bee028402a87790b2a076c75d809f87860cf426b86d3042500de00c84ff019a03a470180ef003e003c03381b320ce02b404f80dd00160de401b816d06ae03442c980e50792031c082816f04b201f2082c4070b5d034675d83790871033600c860d019a164c0828461087e03443d782f30b5e17dc1ff82c30a6236e2068c0dd006e03342c980ef020e044c06880c7818e061c0ce4105803206cc00c80cd0b26009406e8379006e13fc09881050f5e0b34179819103c2180c2fe82d302e62be4072822d0b5e067420e842103a60acc35280b721620cd422a8f7d02ca0bfc26f895312ca259c43d8942820b03741bc801909fe033408280370b2604540778113058a0784063826b0c1a068c35283a30c6a14d20d1c019019a045406e8379020a00dc2c9875301de044c16281e1018e09ac07285af046e009c12b808d045a0a9c0128131034611fc22a81bd0e5e0d8475741bd8b26041413581130c6a098c046825908cd068e010847d0a6206a41fe8448833b0dac5c585e7090a41747844115819a0b4c08980ef0b26037401b82d101ba03461bc8ff4819b00dc04680dd00160de421d40c786d62e2c78483b301a101b61ae8361175d00de01b82f302261d4c16287290eba102c06e83790b1a08f411686d309ae1cbc00583791d7611f44774037803203742c4858d067a06cc01b80e9001e027c056906706ae0f7c26b83c914a500d62e58034806f163416f80dd06f204c401b83970afa15dc83486d309ae1cbc1bc800b1d762e445ca8fc1173100de16f8131004216342c486010bee03741bc8019006e1ebc166823d045a385c0058f5300da031c59c86d309ae1cbc20240c78c1a16bc21f406d81ba002c75d82cd03c21ebc16f8131002a008419e8379003213fc85880c71672068c19a86d30582253c4be8e5b12d100de2c6858901ba044c077837909ae1b4c19e846f1fed00d60408379113e1efc41388a311423aec2ae4019803203a406e8edd033a13e4282864917b6003c0058035015a0f142ca858d006e05b40de4035913e21dc429888910be13842464019806a006406e806d001603342ca858b06f240a408a889883df305c6124115894a16ec5d88a3c8033162c00c40cd81ba165428540838a7215b439e8550806b01b4066802702de00d404180dd06f204547fd41df877a1a4c35441bd80da03741bc851905b241a412c823d1db2134c265408381ba03340058ebb0b26009c0b78035010505be0ff8c6881072e2c2f389b71406097c2524035819a162406e806d00160de42c6833d1d7600d404183970dae41a424b84d121960cdc229901d076634f201ac0dd019a002c2c68ebb06f205bc01a849709a2409a0b7c58d0a8e0054010802720d205bc1d48463070105be2c683ff0701033603680cd072e41a40de816f03be2bbc0ff906909a643a20efc06d019a0e5c83481bd01ba05bc2c985af06f2183437880372052045650184a50b66226201bc9b717620d741b08a03022a129401b8413174506f606e83790b1a125c268851481a30dac24288dd094e11aa066c06700da1834068816f0b26033410b83c302261ebc73040cd819a03740e98753058a06f411e84e883a7180c10a41bd80da03440b790690b2603741bc81bd03a505be06e800b06f23aec2cb828b02de28ec26d8089205903462c6854701a216241e181df045a350a001c1ef000607ca066c06d069a16341cc9069074a03741bc82610ea607fc57785fd0bee033424184d314a63c2406d902c84c30e6401380dd06f2095c13082650bae096411e8ed90995099683480dd136e3c245298241047a00fc14c826484c30d342c985af073241a41fa80dd06f2183424f86f10546074e13081d2869b0e641d3806d01ba002c75d837901a20a2c81441df81a216140ef85f70eba1362168cb8b06d6179c24288dd0a72113430f84351aed0a8e5c5836b136e3c241d9835d06c22ec408a84e317450a6676c848284c308f476c84d283a709642eb41bd97160dac78484850432179a08dcc9306b23082068d06901ba162419e80d11c2e161476c823509b6294a068c5f7058a134424e406d81ba01b40418067023614140ce80e9072e41a41a680dd00160e841bc808d0b1a034208dc06d010603741bc811b01d2007c040800f003a2c94151819d0c9213e45ed800b03a6163444f887710a61efc4138d71100106762d48e06803307fc5778018823701b408d84450b1a0aca08dc06d072e41a41d0808301ba) (ReplayFast.packedGroup 6 0x3b6c31987570a2e14bc573405d80ba153415189dc80bb01740dc82070f0a04043c04207837201741bd87550cce2b8c02fc873099d017602e805f0193019c447405f90b615340dc89dd00be27cc2c58da506b6133c1ae880e80bf0dec3ab85170eaa121c3a785c30e36017c1b189cb1d2e26f202fca65042a297202ec1b9036218ac26d80890a9a0f0c02e873113ba06d4038858b0e3a4034529823b088a0324570405d836206e4103854d13ba18ac044837b13e61d3c02e8da50b16017a02ec6110a9a01744ea889680bf1c6c6d58a950b76017a103c20704c90abe5c184c116910a9e2d8810a854713043af837a853f0dec3aa866710e6273212ec37b0e9e1c6c1b184cf0a7631c44ef86110b6a097214cc5b11039041e1d9810685171a647db426d876a11b2074c0e906c63842135cfa3152509965738abd07822ab2131c3b11955098629c8dd884bf24ec4a383af125102b649980ac84b30aec13341479e7e051a079c4f501e500261808008843f000c4ef41d18006074201dc03b043d094e1168e3c80130a34004421786b62f5a0ecc71b03b1081e1b18206842b36ec109c4c10a4e0ec474b850d0a1e10441fd83f0840f289c4ff83c1141d07661da81d883ff0ed41d88cb283fb0ed42aa414585ca1f9a03ec26700f9014e2c4859100a6000c433800300a61df40a2862f0eaa199c029800310e61ea20f9c35b183106f61ac8a7483430d6c5e1419d833a12cc2578930833b21544b040b58bfe02d46454053833a014a0cfce911baa11220cec1b105b904d673784ab0982330208fc503002204440c8405380a60b1c2c4811e81e306f426740538b12014c08f85ab04ea09ec19581b102e603c208fc591000618cc3aa8667021307cc10440f19b82091206bc1a10161021608484c7192d014e001808500a6164406b811f1ee628e4078835b163604062b2887281e304d46fe8a4c80a70214001819d0b22035c0788a390b1204041ad80531625067630484ff01ae16ac033864a81af0214047c00313e502160018617033e07f42d5800b03fe023c2c8862f0e9e170c2c487b10b8e0d4c1238085033a0eac06b820710c61064554835b17a1081e267841906b62f4a06bc6170c5e1d3482d80d7040e0d6c57f86911b49081e60a8bf71806308c2dd809a81af133c1ad8c1a811f07fc00581fd0b56067c30b80030b121ec42c885c7048e0214317874f0e56023c06b83210a6e081c4318fed0b42084c1fb8d7c840f133c36a835b0fd22f742278bf481af16241d5874f0cae170c10a80d6811f185c317874f0b12000c694820706b6023c267421590c61064109c7550cce21cc68640d78daa106406b8cf2840f308c5fb8cc3180507fe07881fd8c2e000c2c88589041218bc3aa866703e707cc1ad836313d243044e541f3899e43044ce41ef8006262a002c2c70009076e1b189ca837b0d8c0b741a986ba298a0d1c0030411067e0dc800a833b140c19080b51ef1061e1ad89c282df0d6c4e5408f95722b5c5368af1089e023a0b2c99106ba29720a3d0b9133104d623c8a570c5a20d4439410194aa291452884cf0202292a08fc5ab0c12019c385411b9d6232f4259892c822b121478483d50bcd044e0e08269000d043e34685b703d1041e25d825281ff007c010854a80a72c34583805301fe2c52080c53f020104166828cf5097224fa080c5b307ee166a07ac0f5162d017602e8bdc81ff0fdc13640f5898a12ac47d40e99ce6037e26284ab1159035e1298d00806f047c297401988c60ffc36e81790eb1000e01b801905b60f4c75686b10202035c01b80191d9e000a06bc627045a3caa041c3d5010501b66908d3707aa32c202ac49b067d000e06e806d00aa3b3c00140d1828e2f3202ac05513a6000a067c77f17020f82066c62b023a3c3202ac003006e3ea4066805501ba3a7a066c3d30005022e1ce854a80ab000c16d803707a60154314822510760c640cf80de80ab000c16d8037058a078406e86cd0e36249c3f0889880a73b345874037864a000e01b8591000500de00c833b01ba142c001803701ba0de400c80550b4e014a02ac0dd00320cec02a4053819e07f201bc00300320cec06e800b1d76014c0368f4f048e00dc1ac8b19181e309430e85810b1607ba01bc0dd00320cec0058339083e3aec5988c95175e31f416b85e518cd00d61b390992169000e00c833b01ba002c08d80dd00320cec01b80dd06f200d410380190676002c75d808b051602347ce854d05ce015412d8003047e08cc3508fe51f6a43c414088590c3a423a045c58900690156005806c80a7323c1ac8c1c806f002c6128359192900d600c833b0b2e00641218035006e18340ff805305ee17dc2fe860301fe0f0c00c80cd1c66037419d800b1d760b7c300833d09fe380c11f823300aa025479285850b62022c6d18db31b62345429d8fa2811739fc32887690cce174c08d405581fe13fc1a381910a6202e41e88f2280a700dc0ff80350032044c2f783c2806f00d406684ff00320ce419d80dd0c1a08fc11d80371c060bdc2fe805319723982029c37900163aec02a40378c1a0bbc089804f07360e64033857309ae1b4c005837921963aec2298f1d146d00d606e8019006a002c0ff825b01ae157c19d82e7047e08cc6c28379067a3aec24d8eef1f323ec47ef83f303820a040454035819a)) (q (ReplayFast.packedGroup 6 0x24e0578c8a8123073c001821080df1284036c50f1099019627e85a5054e1772024c48b0929010666d81ff194500b615982bb014e2872008cec5032604bc008802501d60b341e4400580920012006c2810059001603680050b1a0922002c06d000a00e4032806f0242165c1f28e8d09f2003419f809121ca3ffc02a85a51dfa072402080928123035c18b8091019d01be036806e80cb01bc09083e500ca400c27c833e80df189c161406d89b2163400284d9054600e40368095008201ba04ac4d30556322a037c07101463c14062406d8072001426c806d0c4e05042ca84d30a0601bc87a8111020600a479581d3012a035c20083170396024678285ec80df140c31381410546181c6458199062e17cc18e8195156e37e48518dbd1aa63c8c720824480db0acc05c80b706fa0312002c005009318ac26c8e0520190016024803900da0b242d380970b2a136409082c91fb6169c12d83e50ba2089411182211dd2030c00284f90e620cfc23180cf1fee0a0c15c86c10b8202448728fff039200cc037409184421e9c7708276800b0f9427c800480db01242ca803910c101963a18f3500da0bc44b583d51305012602482250b2e189c7238039044608942cb8091046a08c411680650c4e181c110811113da088c0bd8346812b099c04a40658c4e391c31386070a060664032845b0cb60d1c0bb80f280cb35bc03240978456420a048c231045a3612002c1991eca00140c1818b1e263fda032c51912aa403a024c98b007306e419580010b26048426c900c805b09a442c400d8bea0992002cf651dd20bec7628f350122034c0ee40018372000419584d90242001400685970abe18a4112814106563eb41b9838305f60e2c7ed8281043a198c360802d02e641bc215402d9f5a3f6c1408ee9048a030c15a825b0e2e0124788400d86ea0dcc1958383059e06d47ed80bb001a3ba40b9906f1e323e54563831f218e09fc7e3400d885e3f6c2e88e8d0706030c0068fc7218e096c44785a71e620afc1e186b508821afc7ff8f1920120adc01c400d8186015c17d807901aa09fc15e8fad0d7e1af41c382b70af23d9401681851e3205dc7c14005865600144218596800b0cac0fb400183720cac31381410b2a1634850860709a60bbc1b2837306ea000415186c70a0606d405d8019011a3cdc006831d05c6019412d82c7000a09140f0827103ea025c200821b099e0d6c6058c1318361b9460f409781820234217851901da067c0c4809504ce0f2c04b86fb081e0d6c06840979f5e3f2407d805b038d025628c808d01b607c480b4065865642842698503036a006408f8064803301c4022830a80030bbc1ba83732142134c1958627028216542c68607061a0e1c11a822d0462140c0da80bb011a08bc000800504e6058c04a8e48800308bc046842f0d8e140c8678e1506ca0e0c00c85af0a320004302854b0f6e424c1448679033605ec0c4824f03e207a404b830714420ac4107879b1f863c2a127ceeb1fba030c07d824e85df0cac177424f9fba3f241278f96850f18543d541c7838e0a1c36143538c7e13dc402434d9b0a014a18cc3190cf629ba19cc50f06710c0e2d582030f623704181419f8a32067a19fc6a507960aec1d0834e867b0f2c74884228677189c1c643398c3621a47c38846802f005c02943378a1e149c37e86b2816b155c05a411f8c4e1b6c0a082110092047a19ac5b71b3d0c964a090bd0b35006628186f1003216ba190c1e710290c661ac835b150d0bfe3f085b70ec50bde140841685e328bc54e4005a08e00142d6872c801b0034849812e85df069c86280c59d8e389a000c45f08e211cc0004097875a18940f4401988b6069c2a2801907f20ee406240018002025c0c842e189924282032c0650489020e0f3808285bf2584498895104322612151c6270c0e09962ff8603207d035e07380d704c9006632d845b09ea1514081802907fe00641aa82a308490b761d98aa085b3187c6e2873d108d072e78286ad0396033a16bc5b50ace1942168c3b109de36ea166c69f078e0c22162c2c513460d7453742c586c6273a160c9fd03ce2a7a030c06121810abe2878944853f12d430c83d50a1e3fba030c48100c1098e2a68c9b076a098a132c4f508b60fe2026c04d0421097634884ce84a7025408f422f9e6e370418c41f7844a18a43c88ec1215106061b980ba82c705ec129408181023bda0a0c02305c2088479540f1931e279a074c00b00bb000c0dc82650e9e07dc1d5871b1b7e017428280f10c1603a42d68099028206040b1822f0c950506077814083ef01741ed80e8828316b404c84cf0eb60bb2074c0f100ba03a4033869481d306e40d882650e9e1d3482d871b01d20abc42d8c7104ba0a7c160814103ed0b067f5825d1cf5024e0498070855f133c1b18a23139628544da8df310fd0a8e282842119c506260c484091e8906260c281891ecd03f60618ee681e301740dc80f1036216b404c85c703c2099407e874e84cb0dec319862f0c2e0aba07ec71b18e2133c176835b0cba2f72078c1b9036203c407e826510b6082412e829f028227ca132c1b9036203f402e85a501e214142c58e290c5a1d3c15385a51039081e2da885a81fb18ac506836301fa12fc2628ab0835306a44cb41358c5633bc49c405d8372017409a86330eae145c29781b900ba) (ReplayFast.packedGroup 6 0x239408088e6833b063c0b5858d21422d7407c81b111d5063e0778727058505ae2ca811b058617dc07782f30c1e17d42c690a114a229542db816b15f21d0c37d909082d7428416185f701de0bcc52390a10b1a0b0c2fb82f314a2292452182190267164c527411d87663ffa08dc2c30bee03bc17990a114ae17d438981b117722d92080c0f9214203cc0d888ec81e716dc0374085800601aa029c0850366014a066c265010d021602981b10006078c1af904e80a70a64029819d02020332029c29900a6096c4928e0509f6021429d80e905f6127c0ce861106f616d46f5856b0e9e1d3482f871b0e5605ac0c78385039a3fb2029c08500a61d9c0ce405380a624940428e0509f6127c07984b3115e3acc45e40f3943218441bd85b50e9e1d3482f89c10e360d240b540859c0a14ec3158925093e13ec0428e950c5e418c3a7874d0e3605ac17480e1800609da042c053010a225c308819c810b127c1d5813302360ec40424053924a0a64153849f1a961d0c21383ab01e6038408d819d0c22225c08e81f900a50a9e14c8925093e116c213900b0756046c0ce8ff302390a661e6811b839212cc06140cd8236164406642898c320a4a10fc26b1b2e084e254821e842312a419b420f810e12b4293870d20b62bd46d78a68837f31c4267416382c603d448181bf0b2a241a0dfc1bf0446242c107867d1215083e28788fa837f06e40df41638b1a03d60b187550cce03d4483890b10e6241207ac59111f624244858611041e088c07a903a841f2404482820f02c61d3c38d82c900ca072474b88f6837f000c0df416392160dec48440df85323e2c38d80df01d20dec638875503c2058c2d3821305960d44276819f0b1616ec10842139f161cac06f871b0c22058c0e28c7103c214ec2a783ab037e2b3c10983c111f20d64488421391ee0d6448741639f161c6c06f8c7103c203a410988a706b6067c1a883591151037e14c821302c622cc30485a30de20a2406f4163854e058c00190aa85630d6c48042a78006067c1ad811f12010a8e3c7819e8533000c0cf81010f1d037e06f8a30841f000c10742898a1a22bc1ae88fc850f0cc40018004839323d40e440539e96014a141c50f0ac109fe289867c822f18fc08b427780d62bf209ac11f08ad041609a810484e7113c21a8c7484e309ac2c98e9d05ce1e4c06787a084d709ac61880dd0bb509ae00187a284cb0d6c11142538a7e360a043c24f15ca19641238ae30b222b742c58086849f091c2ca8ae2848f133c57385b5048e2b7429d824f04d62a9a127c14715ce091c0c28adc848f162456f8659028e1ec42c9824710c62b92124c25313d908ae10c819a810f2b7c55d87550cce21240f0862b0456051c04c8087158e2b8a115caa715ca2b9c3088e5d03fd088e1248c050446000c1158ba5019e051a124c59304450896799863b1e81088e0018a65044623fc1af90be8447000c532822504ca000c532884f00062ff41278c0504920cac11185a50dee301c1b2829920bd09961278c051776131c0018bfd04462994601863306c61d544e285ad180e1a14600424f8446000c5328bfd0b2a300c79f8c01030a301a111cc07049e30145fe8bbb179e0ec42ca8c030fe2088a130c0f91ed5093e5fe8bbb179e0ec46038611112e3002124ca6500ba0892115c00306be2992112c35f1749088e2c68bfe843f16d4036421d86b60722109c363039108461ad8902841f067c1b188a68393000c0cfc2110392236c0cf88d7041e233c4658e1b066d083e10888c5041e067c46b88db0992084c468858d11a608742fa870911960eac828421d8422083c2648747037d085e2db82610902174a109c20f0422067c46b821311b5084646c88c5033e084446b420f833e235c10b820f11b1085e46588c9118a3a942c988d10766085c73a8720842f23142c988d111923714267419f8b2223440cf859511b1084e26482130b0e234a109c8cb0c3613ec3ff85070a69067e315819f11a6083c2c588d683970404267419f899e23640e588c311b616ec0cf41cb91b623643fd87550cce1d3c39584cf0a76184c83181e1039616ec2ce824715c2378446b421184220a1c465420f841e18cc108c7550cce174c26785b511b5083e46284af119507de82588c8830b16d40c241dd85be25fa0abc11f02c501ae0ab8cdf00d62bac0ee816282af01ac57580cf041101ae56481dd155601ac1d880c480d707dc57184ab02ae1d5c28b8755090e1d3c2e1871b03ba2aac0358a9b04262bfa0ffc897099d07e61dd81f883ef06e43be41dd95fe0dec3a7872b0e36184426781dd15d6071410f41dd86f61d542758611099e2a6c56488470b122bc20e9c5b51be1072e452835d118107262c688d2833f067c46041c7804e005410841a1972e2e342d98b92833f0da482f419b8006085c55841998d4604bc0758308817f02fc34141438286244a0c4d03109b5061629d832483030cac0da8181071d060e0018ab282c7080c0294121894637da08fc60900ce3cc208bc6e92165044619586f68207156c1e1404980923db207dc4b1214d03b623d8116804b0aec01281311eed035e08889ec81a30d9482340c58342000c54d40c381860312067c2c704060d32062c003151d030e1ad8bb68177290c0f389aa815f2a7c051c35b178d025e317837b0c26338204ac28110b1)))) (q (q (q (ReplayFast.packedGroup 6 0x197c0dc818900de022421540838746075c2bf854a807f00fc2078105085501be28f8ddf1bc6035a012c341004901861df85e304d9013e2ad888c804b1654001806121420094099808300c242840128a57009e292410b8a42804b0184012810d033d0096030804f00de163485080a3159a009454f40a38106028c091808300c2428405581b9048d02ae09b850f0235028e02780610c4a0db45304025826e048c01240838006028c0418061009e01bc2c690a114aa067c09180c5004b0f5425880251eea075479e40a3800601842678aff0106013c0628339014306ec043408380c2000c56440618372165404182c300de013c05080a300c2031468f85931abe0ecc29c82d50c1e35541398e3506c635347b58a1706a633ea030c0830b2a031405080f3009e02ac0dd8061033502ae02780830b2a031405182d520ba020c2ca85931b42031407980ab009d028e05085950106013c8508b9716de2d842c980c517120b645c740a18b2a028404182c30bea031438484270a3207a405e80a3206a0fbc78040f381420b0c2fa8ddf01e606e424140f38372020c2ca80a100de0b0c2fa858d07b204740798f34823b031443586a514a6197c7a040f389f21baa051c709084e0f62050c5950146020c027858d0b263a441358d5f1b420f54050897b015706ec6c583391b39028e04180a32142165429040a387560d8c16a804f0a72020c161860f06b6372c6fd871920b61b240518365060a02ac2ca8c2281570d9404182c30c1e194c249859517d5028e04182e70b2a1bdc7f54083809e020c1d580a30b6e02ac0d880830b2609ac2c68e91041a06d402240ab9bf61c6438d905b0e7214b2051c0a30106013c037858d21423a440dc81b101e604746ac80ab12e90476850858d00de028c0418e91037206c4079804f023a2584261900c823b0f54254900281e7030c0e48cd3024612b47b281d51e69028e850835b1635020e05190a101062dcc2e8804f058617d42c6908907aa03cc25484a317061c245b240f3a00628240d090148107164c02780a32142020c31283650dee3992041d0a1009e028c0798083023a06e459e411d809e0406287867c81e709c45b4821103722df2041c04f07aa16dc05182c30c1e42843129051010625141b283b30a261bdc4d884271359028e02780a30b260b0c079860f023a084408083630c4a1e1c5094101814603cc02782c30c1e17d42c9811d0422174417381011bbe04c208ec2d504d6030c29c82af0a1e38dc3b2876b0e8a145c24485288147028c2c980f30ba20b9c08e84a92019047602782c30bea3584080813121ee33f41d88ffc820312d408e40f38372099205ed07d0611013e2c982c30372013c07985f10b1a0d8c0808d671b3636445198ce1095214bc3878db71a7242dc21380bd0a320eb481b410181e606e413280f30b1a42841ad81610dee0d940808b4101860b540d885e5039104060808be6809f013c0b0c0f30b1a27a2027c3ab03720b0c307858d0b2a164c37b836502d6013c6c88d8f05ae3632027c2c30b1a1bdc1b2804f00de17d40c78f41095212d40b0418f99c2030c31c8dc30a1e1dac28b818f0e2632aa0c7c4a90a4d05ae6c48d5b1b3609ac080cdc30a1e12a439a404f8dee0d9416385930b2a0eac0dc80f305ce0b0c30785f10b1a428483e804f216e1a6411381e102d6063c0ce85550201067638c905b1b8607ca0c7cd911b1e36247288d8c82d7359c6ad8d6305ae3592080cd99043e366a027c04f03621dea079c1b90006163408090a114a22bd40798ab5049e143c1a1820f033d04062c6810081e71634079810180062b12079c0032142163457a8a51089a01bc0dc824f0a1e1ed437986ff03621b640cf406f858617dc2c680ef05e603cc080818f02d62bd455a85950372093c12e806e82d704340c780f30b1a06e4080816b129225bc250900c82d703e40cd84ad2019043608682c2820303cc16180ef0bea163408081618e26346a080c2c30bee03bc179858d01e62b1407c81b112b103ce2ca810101e60b0c2fb80ef05e617d43898131955e348c2c98d1f1a3218941b286f706422802080c0f3058617dc07782f30b2a164c0808131153e2a34062874304fe2a42098c2c30bee0bcc2fa858d07aa04c457c87430612093c28c86fb1d2212a48214131957a2ae410b8ab28203164c2ca80f301de0b0c2fa81b902021a7c0cd813100c305846a080611a7d058610883391a7504c665980c504d60bac17f41018372164c08082c301de17d42c690a1036208143a183091d223f44098816107aa14648019005096225520b0c519039207c43e2411b895a046a079c46502c203e4079858d0b2606c40ee416181e60b0c2fb80ef05e62b342c98a9f04322bb208cc3b320a103ce0dc82c30bee03bc17980f302c216542c98ac901860464561416181e603e42ca8593018606c44ab895d02330ecc3f840f381e6046407c81b108ca07242ca859312e20a6c14f411982020b0c2fb80ef05e6428412784a10a1e04640cf81230237093480941198a1e12842268101058603bc3078119093218f43888528823304640b08de9060208d47d640f3858617dc07782f3023603cc127411b81f206c42c981c9043208444b64101833a063c2ca811b214206e40808b5716c2066c1088b36820306e42ca81b1033a05ac08d90a101f2) (ReplayFast.packedGroup 6 0x127c06e858d00ae09ac54f80db0a760d8c4fe85ad194600dc66984c901861ecc65940578b26010201ec041007a164c135403d817a00f406e80410b1a2d0454b861d06c60a4c06889f4807b14ec2a685b50ba202f406e80410abe1864046828906ca0d0482388150c460e3c2d780bb0e361cac1548241046210346df888b1c9a17547768fab007a070c39d873700ae0bf4321865520b6105404b864f09220f5a05ec6490c82010405e9079018a16340888365023a04845e38289177d048605e811106ca0104320864920f2163406280dd06b62a7c3128a96823b037409840bd81ba1e4a057c0030f2501060208065800602ba020c06502420474074809b0e9e1c6c0998dbf075618443aa86670e56000c3c981c5017a21cc02080c51a6a17ec44740658242047404d874f0e3604cc6df83ab18e214ec308872b00060d6c174874508961e4c3d081c500ca06e469a4133800604c63c484ce82430474001879302ae09aa020c09b0eaa199c43980c5008206cc0e4404d8362013208ecbc500061eb208dc0030c6103ee00180fb06be069208bc003134d04362958f388077000c01d8ac482170d04008410581361d543338de081ff180c16987ed05e903ee0de8a5c80770d6c5f34029805200ea07ac02920d903ce014814a81af00a437040b3805244aa04bc029076d01965d981d9176901062c580d709fe153400180970e9e1d5438d84eb01ea03ec0f380b31b7e01940798040816727dc65682c90fe604d464e406581ae07940f3872b0e3614ec6df80b313ea019413140b385f616ec218905f0b3a0a3405986ab1126092a07dc0970e9e2a7c54684cf152e1fcc2dd8a8b0b4a042a07ac0970e9a416c3a7872b000603d454f84cf152e21a43f1850707ea3c8c0618513152103d606b81e701920a82079c2c119ce0196164806481af000c06b874f0135035e38d81bf18e21e2200dc17302fe049c35a9079003503566438b0518b102f686e80ab87620b72054c59312c9028e00187768123000c50f408b89920092041cbf900062b6203dc075035101e6568835b17e101de00180f680eb0d8c0c340178406005a037c0030ed901360018000807f087407a4029807e000c0458028807f0d7c014c003005200fc1bd8074805300a4037804c80e70d8c267404d8e9e000c026808280df01bc001835b007e18ac2c8827680df1644411402980de00a43a7803f00ba1b3c03987fd1122205c03b80790dc501ce039874f0d9e01ec001807700f21f0c3f786e30f8d01ee3a785c306b602f203ac7ef06b620a2039c07300061e5c1ad879c80e70d8c001828e80531d3c39580a90dce00a41b18003099d00a603780a901221d3c38d80a90052013639586e7014500a6026807300ee01ec03a8f2706460d441b781fb03c21f842a881b70a6e00a47bf81791e2900a6314860d01c610f401440918a9a01dc03a80790f3a0d6c3cb8f2706460d441b780911e1e05e47bd40a9800602a405580a2817b047c38a8808815700fc03c8863079d02a600180828137014c319403f807e026a051c063103d026e001827d0f96022e1ac87c68107205c1ad87dc80df200c1ad80030f95013603d807500f218fc1c4806f1bba01346f2406f82ee0e2201fc1b9007d01360b38116807f020c01f804d0006009424f80770116026c05187830392114428484e50e0a18f4853806e8147028c03d80770152414c273886c81531c1431e835b0b1a06dc40684510a1203ec40340a3804a127c03d87030fad022e045809b8fb20d6c408408b804a1334045835b0145022e04587050c7a1b2c3eb87cf0fa61144284887d0242026c3ee40a381161c1431e86cb10162034403844f0a1221f409088170137161c0db408b80ee01ec36f905310ad020e443800304ca093a037c58d036d0136001804c807f000c01f804d8fd60d6c412403f800609bc7d24027800617e2009c003004e00fc009805d04b61f340a3804d06f61d5c28b8755090e1d3c2e1871b06c6096c1ae8165042a296a026c01300ba0dec3a6905b06c600fc12d87cd028e01341ae8a630136133c3b385bb14da162c54a404d802601741b1803f0f9a1d2c0358767099d00fe12d8003007e0d8c0a3835d13261ee4530403f8006009e12d885a8027000c52c4011859e0e0c2e881370b2a16440098027007e0bec0dc88430022125c26d8ec51fb63ba41878311062a3eac12280d51f8e073c11740118372049c09b803909b2004405481991d8900fe09b85950026009c093858b0b220b3c0dc81af1d8a136c0c48695111e1a641458226804f00fc0dc817d004e006e305801a804f16440f681270b160b3c32585a50b4e013411380270d320962026c1c70516096201fc04d007e210a026c60b0372006e24b801a807f049c2c8803f02fa192c2d3804d003e00e201fc17b02fa0b3c122830d062606541b281270b1616441c1864b212a169401f81b9092e136c78c8f951fb60a1480a403f8442049c01f806f08ea00e4867807c80df181404582f8807f0884093849f08f611cc30280ff0f6e020c0c08449081e099c2838ca10bd2328a009c13702e6032c02280130a0a39a2009c23d026e05cc56380cb00e2004c12b8015008a028c2ca823507ce41f40b98ac7210e0b3c1c181b9031201bc01f40a3826e165411e8173158e421c11a82cf070602e40538255008a)) (q (ReplayFast.packedGroup 6 0x2f7200dc01b01361d3c32b803700e60014083802680e702bc009401b806e004c04d874f0046000c00d81e120c202ac1ad89d480370b2c2d3827b065606c40dc801a804701cc0118dad01361d3c395853b00261c6c096402381361d3c32b80370b92008c039871b00260264077815906b62f7404280df0cb5026604d874f0c2a01cc395871b00260bb41ad81c50109008e039835b0026026c3a7807301c214042d6809901ca06442168023075609e40f0906081cb0264280871b0b5a03bc176842d075636fc04240e181361d3c32b8037000a041c395871b00262f745f086110389037e1d59060810b07846c282c70ea101ce001809b0e9e1c6c0df81e10e56133c009853b041636fa009c01300e6000c0b784ce80e7000c039801383de017404d874f0e3631c40f08351010a036c00980e1134902160f7805d01361d3c38d8c7103c20d44042832b0022036c00981b101be22c206dc1b903dd021604280db00063faa06dc08501b603944e540db810a026c3aa86670ba6036c2da80e081cb0d6c06d40e3869e0012070c35b13a1036e001808503962692042c36301b602140018207099d02161b1808481b70d8c31580e10356026a058c0b1000902be2d380ae81a3294c01b406580ca0512067c065137503160328f02809f019402740bb80ca43ca057c0650de102a60328ea2814701947e540a180ca3cc2048c0650d69023e03280e280f701940eb407980ca192a03bc0650c0901be00180cc801701bc0ab800b036200dc001807700f2133c0cf84c703a6216a03cc0770006023c30b835b0c5e0d8c3aa866710b621cc4e5407783461644037c0e900dd01d60328a3503a101be08d806f037201740d887a500ea0d6c1118611211a143c5f2407580ba1c8a037c05d01ba00dc5278aed0c2e01bc57580750c5a1d54333805e80df037402e86b7006e037402e8077010e01d40378aec80ef019401b80dd00ba2bb41bd874d0dfe01d42d38a4f037610fc0cf800508b22b0a03ac4c7098202840cf406f80ca169c66186f1000b001403d8076800b00140488137037206bc0378b751a8a048c03a83411ec501be03781b90a3201d403c80a30a1e0d0480740a380ea164c6a3407980f200dc037809100ea03741d880a30b1a042c01d87f11a99028e03c803700ea01bc0dc8519000a143c16880a30b1a2de2051c005012204dc03a81af1bad02460d8895300f206e44b18075006e16344b382d1015101e60dc80788107099c01b407980f201d43ca802480f301d41a185030106164c2c68341036a1654057880500ea0d0c03780a30122023403780dd035201e433e8a1b06ba2fca03cc06f000a01d41a181af04a21a342d988151ed2079c03c40af8bf615140378519011a01c414a810f052d028e6b6800517e22ddc4b286751a8d020e03a8343000a2d345e68cff126e33dc33a806e800b01d4001858d000a2b4c1ad8bf2800b01d42ca80031ad2020c001806f000a2afc312836306ca0444508400580de020c03a85930b1a0cb4001803707aa084405780a305c20d0c828886f000a2bec320833d1d0902be04180370422028c0dc822a814701d40418593037235b2041c075006e01ec0418c6f0b2a31cc62d80a3004e164c05d8c6c814701ec62d807506621654639808318de00dc19d8c6b042201ba041c58d00e901ee1af80a280f326c44578123142101d600180790eee01d43b84079800603dc03ac00300f601e40dc808300f6000c0628075015d0316041809b0eae145c3aa84870e9e170c38d800300de0b1c062808701a207846c280ce81a3000c041809b0e9e1c6c0df40cf819e2a92062c0c50106017404d874f0e3601ec06881e106b631c483b804c81a30b1c041809b0eae145c3aa84870e9e170c38d806f1b0a0d6c1118bcd019f085401b40c580061f6c1ad881280f7020c067800300f5030e1d88036817b0ecc01b40bb823201ba057c99700262b4204bc00315d90196744824300ca02bc01b8dcd07da3aa2032c09700ca191429185dc815f181c3058e891d6e057c26b4097806e373405d80af00ca182430390651cb202f47508eb70b2e157c744823b012e390c70c904903d643c46f3866f20fe04e40bd8dfe817b02f475483ed1d6e030c11d8e888187182430385970abe02bc72c806520ca02ec3058e43209243c4337907f026e135a05ec6090c160f0c0578e590176191c32283970cfe1a242148de71c86157c0f540bb80ca39f2057c2331d11025e303860b02a2135a032c23f1d11015e6128c210b6a307201ec03d0b7616cc6d040419b2e100c6cc403d866a367201cc003007100de04b803700061ae454b4037808216542af8037011a036c0208331202100de2af8057011a036c75e803700821cb4020803701ca00f42af805701b6031403280af017602f42af80db011a01041a09010817b30d46168c2f0826309a05dc06506be1c1c3b2872b0006133c5458253152102be01b8fa5008100f602b80c500ca00dc0208607168600f459a806701ca2cf420986f1167500f60628065015e047c0c2826a806f00dc01e8003086500f63c680378c921904020803d017641e42d585ad04d6339c01b858d19b900de0628041004a127c2db87f1110632b401b84c9199d02ee01e80dd099e00f474140978b1a010201ec03d018a015e2ca8040807b00f42e88041004a) (ReplayFast.packedGroup 6 0x3600080031d1600747fe8635001a00142c9858d0d4a0f2c80780110992031a008c01b084a033c023400d80063a2c00e907d0105001600181371d1600340028d6f010e00441568083003b03b487a80010c6a155c0474011800a00346b7808702fa00442988175002b020402a4011801e00140068d6f010e05f409b84d31d8611cc044817500d6014a002c001032600347738e8b026e039c0a4812f035e3ccc00e80eb05c6189c09f8077201a001426480b5050d001600086271d160b8c03b800d026e134c2988533000a020415680830aae04aa006c01105f604dc8378173046a09047c98f171f5600347ec40118002032c09b803f035e41bc32f817300e201147b18f931e6600540158ffd00b204ec069900d0a62403c0c6804100224002020c393086e08d41208fab1fb203040e0828101ad00fe09b80cb007e00ac038403f807e08d47d5403f801e2b547b1803f201a04ec0438f32807f003c56a8f63026e3efc0ca8ff51d86032c6ba807f1f0203641558ffd007e010c7c9403f860203cc1c8839307be400201cc5031d2211a2013c331000100960078026804302f40b8400f8362003a00cc5930001003e000800f21d60092007c001004a140c26681b5001e006403881a71e5a44ba007c001001e009401f863b0b1a18d402080dd010602ec15d400f8002009431a863b0082163401f84cd00720504007801d00420cbc6ed807c8083000401f8503004a13342fd82f5036a021201fc0010a060094266803f0d2e18ec0da8045024d00fe0008595000215642c680250c6a18ec320850308f6380c23883ab01ba133404581b5007201140d78041033e01b401f82c704620e2c03a807b12da25ec4bb8957020225fa03dc1e7117222d43f888bc80eb3d2447888e911da2054475406d8002009426686410a0611ec70180390ab218d423880dd00ea080485b80c48083000401284cd0c761904281847b1c0600e40d781b5008a35ba01fc07b044d00f60ca837e803f1634000401786be245a008c58d0575000601f81b90022000c00b835b044600f400f800100d9004600180108017002c020408988e605d4040804080a3156c0448051000616b43cf8da881130ccc093850500f1021e7b1900d027a41f4773407b80f60912040c081200d021632f81268037006c12f4081a01e137c7c040418082038a036c05700d901ce005804107c501ae0cb851a806f0fb401b406987de00da031c4bd006d01861f4803680bf12c401b405d87aa00da02bc4a9006d00161f0800480ab0dc4002405386aa0012020c4f50009008e31f8004803715340564017802e010413b40178036014c0dc8087002e00dc1098022809b1654001804180a60046008804c807f000c0294011837203242c885a7036200fc26d808900ce028402083c301220b2c7f480dd002200dc1c1825b158e3c7c11c82291df23ee403482f68003000402b405380020c62026c001058901060008054807b00045f6402380022b2a00fc0011849006e0008b00802f000460e800300c5004e01e80408017116c00240018016055c00081ee80170134000c0130016000408b400b81361d5433380010b22162400181088003002c0d880170006004c029801b0402000440c835b0fbd0006195800300023a3c839812680370cac16380030102000432085f10bfa09d40a0822e802f0cac00d80170605006e00d8157009a06e400f80130046235404d87570a2e14bc111401f86b6007a011c01b02ae007c1af835b002606c45d3401b8136007c1ad8003003601743aa866700461644439820880bb000c42d4023803e004c4e3401f8006007c011815710b5007e01181570006264c00f802302ae036a00fc003003e01ac04384b703a6133a011c0030026060c04b8023010e1ee4561404d8026046a011c01f0026025c001806b0026133c2da8deb20be06e41c28a7e803f000c009801f0b2206e4318401f803e06c4001819f00220cac005401f8006021c00985910306025c25b909f0eae145c1418bbc8037076c26740138026153400f80e9009a00dc04d874f0e36000c00d8e970f51007e00d81e101361d3c38d80c30aa9006e00d802300261534042805d01361d3c38d86c50a061f34033801f009a07842aa8c71024a06fc1d588510c5203fc030404d858e019c040804c803f007c042809b0e9e1c6c00d80230026117422d845f058e017c040824880bf07840fa8c7110a1007e042805d0a9a007c02f4061812601da02fc0670099006e074809b0e9e1c6c32b805f003601cc03090bb03fa1fcc07782eb02c60c9c530407380e6021601180fa80e7017c001809b0e9e06e40668db7006d006e02f801b01361d3482d874f0e56008c03980850c2202640548359188e163c1a590d681530d64622409981361d3c1da81d9000607fa042c073010a0d64648408580e6008c04d874f0e3615346df835901a901ce011805f00e6026c3a7871b010a31c483881e106a20d6c556408581361d3c38d80851a2607840fe40738046006c02f809b0e9e1c6c039808503c20d6c0df81fd06de03bc00981fb1e4e0b6c04d874f0e3607842a885370cae343c42881051a1618a405480051df606e4681408586a2018a039c05f01361d3c38d8dc5006d017e001801b01361d54333899b00e6017c55e407381361d54333801b0006266c1ad8be110e6))) (q (q (ReplayFast.packedGroup 5 0x1201fc233000900f6002800300ce00f46e9803f014501b603981750161004e0098004804f009c002406b800a00a4068406181420182034c0bd0fe100be1af802e806f140c04f402b9de6407c01b9026801b0034538802a80c3000c027405d8886140c0b6851d08ba0be2007c00f0229016e0078d7480b3003c0fb4035801e00d202ac00f0909014e007863080a3003c3be404f801e262a025c00f0bcd011e00788dc8087003c4334041801e3b0a000c1ad000100fe6e38000807b18dc00040338c6a0002018c00f188d00be007891e805b003c540402b801e2a22014c63b0001007600789e2802f1334000401589920002009c34500010046000800f000a18ec1128011204e2f247bb40118002001431d8efe801b003c7648eb88013003c1bc4007801e03c2002c001001a001c266801100120014009808300a2040a002c011000a08f47734005800200a47ec8017002a3eac1408011001a001c26680050b1a1a0415986a51ffa10bc807803301ea001c006818d00390026008823d000200a40048011001a001c2668e8b000618d42c685930566020c02782e50d1100a611b80108013003c21780b701723f641bb8017002a3eac140805b000e003400280290166002400e4029800e00340c5801d829e3d8a00bc007001a057407e4015845a004600085950002003400384cd0b1a164c00a85231d22004480840158002004c0038f931dce00c400684cd002e020a008c0111ff9004e006815d000f00042c68001000e00e42ca8013002a40447488ffd0b26004200ac4450b99004e05c82b28023004c05e81de800f0004806800d200200dc0308ee71ffa09047ec80070b2608d411e804b1f563e4c803801500223fd4152829d20223f1410d85690ae90056007900d006e3b9c006801505f6053401e8328802b403401b8ee704823f647d5800d012a1abc83d8005029a054c7b18f33091e04a2008c395029a054c7b180291e65001e000900d006e3b9c2ca82411e2e3f6411e8f93046a3eac0e08269000e0234808400d80020034806801f0022400401b80611dce3ff40b9804504823c5c2ca8235047a02947ec8fab1f26044c8084011803e00440168ee68023007c006900d00d23a447fe400d8002164c0008005002200347fe801b0b1a0054041823d0039005628283cb0d4a0054212401d9f260014001819f02e608d41208f171f563f641af8660801b00440068f3305563b9c017801780020aac7738e8b000a164c1e1840d002e02fc78b40178842024200ac17700290046007801f002240040018005033e007402e8016803b003c00180050285004600082ad0992001435280c7201d) (ReplayFast.packedGroup 4 0x54000801900260f0c00d808d2071005600b800f005201d40068291003201a400a4017800200140098058800b001400c800d001203e40108052802b002405089c6801f0034004800f0032014a008c35f0011003e0008025017a37ec39085111bde004c017400d809a004c004800500c6002c017800500c6006400980690561002e00982a28013007c00580010012010c0098027009a067c00680630c4a2ae2004c04f0086009c006803f005200247d980671f3607040388fe3050201d477a801f009a096c1f986a121e20274028808d2059002e3b9802c800b0094000c027001200142928001002601040d78169002200a400f852500820acc0368049021a00ea000c01f000a0154025861f00220144000801700c201cc02b88808003007c025801100a2001402a850f0c3e1494001804100b6011c0b484ad1102008c03680b1001600cc03f82ad00ca000400780a5208900460018042800b00ac01a8015006e13ec29a8fbb007201cc18d84dd014e001400980550012011c02f80108073007c01c8075007a01aa015c00900de005400f84fb0a6a01740154005800a0112028c0030b6e0134028402b80ea00aa002c15b000901d6121800480cf08ec002406182aa0012014c029000900f6033803d0a06156403c403d80ce018401e4071847e)) (q (ReplayFast.packedGroup 1 0xd8c050801c80030024002804d003216e4000800b000a003402680090a72004401282610061002e002804d00150016006804d0052157c0078051000a) (ReplayFast.packedGroup 0 0xc00f8007000a00a403a800d05220134004800106be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27586 : (runProg 6 (evenMask 217) (s27586,get4 s27586 0) p27586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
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
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h78 h80 h84 h93 h100 h104 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s27586 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4364,(R (R (R Z7749 u28 28) u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),(R Z5268 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1908,(R (R Z5568 u93 93) u117 117),Z1908,Z1908⟩,⟨(R u121 Z2962 121),(R (R Z6152 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4655,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5347,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z5638,Z2185,Z2185⟩,⟨Z3384,Z6524,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z472 78),(R Z4820 u93 93),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1358,(R Z5417 u127 127),Z1358,Z1358⟩,⟨(R u126 Z2391 126),(R Z5728 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3719,(R (R Z6875 u40 40) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4894 u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5492,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2658,(R Z5833 u117 117),Z2658,Z2658⟩,⟨(R Z4014 u107 107),(R (R (R Z7357 u28 28) u40 40) u104 104),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4408 u93 93) u117 117),Z7778,(R u65 Z30 65)⟩,⟨(R u84 Z945 84),(R Z5291 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1969,(R Z5584 u93 93),Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z6240,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4724,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5363,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,(R Z5661 u100 100),Z2243,Z2243⟩,⟨Z3488,(R (R Z6610 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z500,(R Z4838 u100 100),Z500,Z500⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5759 u107 107),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3782,(R (R Z7017 u40 40) u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z749 71),Z5205,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R (R Z5512 u93 93) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5861 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4203,(R (R Z7547 u40 40) u104 104),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4478 u100 100) u107 107),(R (R Z7826 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5314,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2019 71),Z5601,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),Z6380,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4785 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1209 84),(R Z5383 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2259,(R (R (R Z5679 u100 100) u107 107) u127 127),Z2259,Z2259⟩,⟨Z3547,Z6714,Z3547,Z3547⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4859 u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u84 Z1438 84),(R Z5449 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2524 57),(R Z5787 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3831,(R (R Z7163 u40 40) u104 104),Z3831,Z3831⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5226 u93 93) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1758,Z1758⟩,⟨Z2848,Z5980,Z2848,Z2848⟩,⟨Z4253,(R Z7633 u28 28),Z4253,Z4253⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R (R Z5331 u93 93) u107 107),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z5620 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,Z6448,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),(R Z4801 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5399 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,(R (R Z5701 u100 100) u127 127),Z2313,Z2313⟩,⟨Z3651,(R (R Z6834 u40 40) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z596,(R (R Z4875 u107 107) u127 127),Z596,Z596⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5470,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2625,(R (R Z5806 u107 107) u127 127),Z2625,Z2625⟩,⟨Z3880,(R Z7251 u28 28),Z3880,Z3880⟩⟩,⟨⟨Z864,(R Z5243 u117 117),Z864,Z864⟩,⟨(R Z1814 u100 100),(R (R Z5550 u93 93) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2940 57),Z6068,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4295,(R (R Z7700 u40 40) u104 104),Z4295,Z4295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4379 u93 93),(R Z7755 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5273 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1922 u117 117),(R Z5572 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6180,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z269 u14 14),Z4668,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1143 7),(R Z5351 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2191,(R Z5643 u117 117),Z2191,Z2191⟩,⟨Z3390,(R (R (R Z6550 u28 28) u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z479 78),(R Z4824 u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1372,(R Z5421 u93 93),Z1372,Z1372⟩,⟨Z2402,Z5741,Z2402,Z2402⟩,⟨Z3739,(R (R Z6912 u40 40) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z720 7),Z5193,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1638 80),Z5496,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5838,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4030,(R Z7491 u28 28),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4419 u93 93) u127 127),(R (R Z7790 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z5298,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1974 u104 104),(R Z5588 u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3059 121),(R Z6256 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4771,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z5368,Z1182,Z1182⟩,⟨Z2247,(R Z5665 u100 100),Z2247,Z2247⟩,⟨Z3498,(R (R Z6634 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z517,(R Z4843 u100 100),Z517,Z517⟩,⟨Z1424,Z5437,Z1424,Z1424⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5771,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3801,(R (R Z7048 u40 40) u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5209,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1706,(R Z5516 u93 93),Z1706,Z1706⟩,⟨(R u126 Z2815 126),Z5866,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4215,(R Z7591 u28 28),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4518 u107 107),(R (R Z7843 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1032,(R Z5318 u107 107),Z1032,Z1032⟩,⟨(R Z2024 u104 104),(R Z5607 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3207 126),Z6400,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4789,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),(R Z5387 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2280,(R Z5685 u100 100),Z2280,Z2280⟩,⟨Z3572,Z6750,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z573 80),Z4863,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u30 Z1448 30),(R (R Z5453 u100 100) u127 127),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R u121 Z2548 121),(R Z5791 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3840,(R Z7205 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u1 Z825 1),(R Z5230 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u100 100),(R Z5532 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2874 u117 117),Z6004,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4260 u93 93),(R Z7649 u28 28),(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨Z156,(R Z4610 u107 107),Z156,Z156⟩,⟨Z1088,(R Z5335 u93 93),Z1088,Z1088⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5624 u107 107) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,Z6464,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),Z4807,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1293 30),(R Z5404 u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5705 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3671,(R Z6844 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R Z621 u14 14),Z4881,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1557,(R Z5475 u107 107),Z1557,Z1557⟩,⟨Z2632,(R (R Z5815 u107 107) u127 127),Z2632,Z2632⟩,⟨Z3884,(R Z7256 u28 28),Z3884,Z3884⟩⟩,⟨⟨Z883,(R Z5247 u100 100),Z883,Z883⟩,⟨Z1820,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1820,Z1820⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6084 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4306,Z7708,Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4391 u93 93),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z915,(R Z5277 u107 107),Z915,Z915⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5576 u93 93) u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3019 57),Z6200,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4691 u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1149 7),(R Z5355 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2200,(R (R Z5649 u117 117) u127 127),Z2200,Z2200⟩,⟨Z3422,(R Z6560 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z484 78),Z4828,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1384,(R Z5425 u93 93),Z1384,Z1384⟩,⟨Z2411,(R Z5748 u117 117),Z2411,Z2411⟩,⟨Z3760,Z6978,Z3760,Z3760⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5197,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1659,(R Z5504 u117 117),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5846 u127 127),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z4042,(R Z7522 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4445,(R (R Z7798 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5304,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1990 7),(R Z5592 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6276 u40 40) u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4777,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1198,Z5375,Z1198,Z1198⟩,⟨Z2251,(R Z5670 u100 100),Z2251,Z2251⟩,⟨Z3505,(R (R Z6656 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4848 u100 100) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1429 84),Z5441,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u80 Z2487 80),Z5777,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3808,(R Z7128 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z5214,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1724,(R (R Z5520 u93 93) u127 127),Z1724,Z1724⟩,⟨Z2825,(R (R Z5871 u117 117) u127 127),Z2825,Z2825⟩,⟨Z4227,Z7597,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4540 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,Z5322,Z1049,Z1049⟩,⟨(R u57 Z2095 57),Z5612,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6416,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z387,Z4793,Z387,Z387⟩,⟨Z1232,Z5391,Z1232,Z1232⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5691 u100 100),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3609,Z6757,Z3609,Z3609⟩⟩,⟨⟨Z582,(R Z4867 u127 127),Z582,Z582⟩,⟨Z1458,Z5459,Z1458,Z1458⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5796 u107 107),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3860,Z7223,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5234 u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,(R Z5537 u93 93),Z1768,Z1768⟩,⟨Z2878,Z6016,Z2878,Z2878⟩,⟨Z4271,Z7659,Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4630,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1121,(R (R Z5339 u93 93) u127 127),Z1121,Z1121⟩,⟨Z2164,(R Z5628 u117 117),Z2164,Z2164⟩,⟨Z3352,Z6484,Z3352,Z3352⟩⟩,⟨⟨Z443,(R Z4812 u127 127),Z443,Z443⟩,⟨Z1328,Z5409,Z1328,Z1328⟩,⟨Z2346,Z5712,Z2346,Z2346⟩,⟨Z3677,Z6849,Z3677,Z3677⟩⟩,⟨⟨(R u78 Z632 78),Z4886,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1578,(R Z5479 u107 107),Z1578,Z1578⟩,⟨(R Z2637 u52 52),(R Z5819 u117 117),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3951,(R (R Z7267 u40 40) u104 104),Z3951,Z3951⟩⟩,⟨⟨(R Z887 u20 20),(R Z5251 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5560 u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2954 121),Z6120,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4316 u93 93),(R (R Z7724 u40 40) u104 104),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4400 u93 93),Z7769,(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R (R Z5284 u107 107) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5580 u93 93) u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R (R Z6214 u40 40) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z293 78),Z4703,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1165 71),(R (R Z5359 u100 100) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,(R Z5655 u100 100),Z2212,Z2212⟩,⟨Z3434,Z6580,Z3434,Z3434⟩⟩,⟨⟨Z493,(R Z4834 u117 117),Z493,Z493⟩,⟨Z1389,(R Z5429 u93 93),Z1389,Z1389⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5755 u107 107),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3775,(R Z6997 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z742 71),Z5201,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5508 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z5854,Z2735,Z2735⟩,⟨Z4192,Z7531,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4455 u117 117),Z7814,(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1996 7),(R Z5596 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3107,Z6356,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z332 71),Z4781,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),Z5379,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2255,(R (R Z5674 u100 100) u107 107),Z2255,Z2255⟩,⟨Z3522,(R (R Z6676 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z548,Z4852,Z548,Z548⟩,⟨(R u84 Z1434 84),(R (R Z5445 u100 100) u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2509 57),(R Z5782 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3827,(R (R Z7147 u40 40) u104 104),Z3827,Z3827⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z5222 u93 93),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1743,(R (R Z5524 u93 93) u100 100),Z1743,Z1743⟩,⟨Z2834,Z5962,Z2834,Z2834⟩,⟨(R Z4240 u117 117),Z7608,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4562,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5327 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2102 57),(R Z5616 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,(R (R Z6430 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),Z4797,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),Z5395,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5696 u100 100),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3632,(R (R Z6801 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z588,(R Z4871 u107 107),Z588,Z588⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5466,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u116 Z2598 116),(R (R Z5801 u107 107) u127 127),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3864,Z7244,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z853 65),(R Z5238 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z5545 u93 93),Z1788,Z1788⟩,⟨(R u116 Z2905 116),Z6048,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z4283,(R (R (R Z7692 u28 28) u40 40) u104 104),Z4283,Z4283⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4646 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5343 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2175,(R Z5634 u117 117),Z2175,Z2175⟩,⟨Z3373,Z6508,Z3373,Z3373⟩⟩,⟨⟨Z456,(R Z4816 u93 93),Z456,Z456⟩,⟨(R Z1340 u94 94),(R Z5413 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z5721 u107 107) u117 117),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3712,Z6859,Z3712,Z3712⟩⟩,⟨⟨(R u78 Z683 78),(R Z4890 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5483,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2646 116),(R Z5828 u117 117),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z3996 u93 93),(R (R Z7284 u40 40) u104 104),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨(R u84 Z894 84),(R Z5255 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1893,(R Z5564 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2958 121),Z6138,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4331,(R Z7738 u28 28),Z4331,Z4331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4371 u93 93),(R Z7750 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),Z5270,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1919,(R Z5569 u93 93),Z1919,Z1919⟩,⟨(R u121 Z2963 121),Z6160,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4662,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5348 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,(R Z5639 u117 117),Z2186,Z2186⟩,⟨Z3385,(R Z6536 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z473 78),(R Z4821 u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1363 u28 28),(R Z5418 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5734 u117 117),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3735,(R (R Z6877 u40 40) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z705,Z4896,Z705,Z705⟩,⟨Z1606,(R Z5493 u127 127),Z1606,Z1606⟩,⟨Z2659,(R (R Z5834 u117 117) u127 127),Z2659,Z2659⟩,⟨(R Z4015 u107 107),(R Z7358 u28 28),(R Z4015 u107 107),(R Z4015 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4411 u93 93),Z7779,(R u65 Z31 65)⟩,⟨(R u84 Z948 84),(R Z5294 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1971 u104 104),(R (R Z5585 u93 93) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3034 57),Z6244,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4732 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5364 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,(R (R Z5662 u100 100) u127 127),Z2244,Z2244⟩,⟨Z3489,(R (R Z6612 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z503,(R Z4839 u100 100),Z503,Z503⟩,⟨Z1421,(R Z5434 u107 107),Z1421,Z1421⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5760 u107 107) u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3784,Z7018,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z751 71),Z5206,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z5513 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),(R Z5862 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4206 u100 100),(R (R Z7557 u40 40) u104 104),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4486 u100 100),Z7827,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5315 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2021 71),Z5603,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3198 126),(R (R Z6382 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4786,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,(R Z5384 u107 107),Z1212,Z1212⟩,⟨Z2260,(R Z5680 u100 100),Z2260,Z2260⟩,⟨Z3550,(R (R Z6726 u40 40) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z570 u28 28),Z4860,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1439,(R (R Z5450 u100 100) u117 117),Z1439,Z1439⟩,⟨(R u121 Z2541 121),(R Z5788 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3833,(R (R Z7164 u40 40) u104 104),Z3833,Z3833⟩⟩,⟨⟨(R u1 Z817 1),(R Z5227 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u100 100),(R (R Z5529 u93 93) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2851,Z5984,Z2851,Z2851⟩,⟨Z4255,Z7639,Z4255,Z4255⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5332 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2128 121),(R (R Z5621 u107 107) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z6452,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),Z4803,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5400,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5702 u100 100) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3656,(R Z6839 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z599,Z4876,Z599,Z599⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5471,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2626,(R (R Z5807 u107 107) u117 117),Z2626,Z2626⟩,⟨Z3881,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3881,Z3881⟩⟩,⟨⟨Z871,Z5244,Z871,Z871⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5552 u93 93) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2945 57),Z6076,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4299 u117 117),Z7701,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4383 u93 93),(R Z7756 u28 28),(R u1 Z18 1)⟩,⟨Z907,Z5274,Z907,Z907⟩,⟨(R Z1923 u117 117),(R (R Z5573 u93 93) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6184,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z270,(R Z4672 u127 127),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5352 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z5646 u127 127),Z2194,Z2194⟩,⟨Z3412,(R (R (R Z6552 u28 28) u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z481,(R (R Z4825 u93 93) u127 127),Z481,Z481⟩,⟨Z1373,(R (R Z5422 u93 93) u107 107),Z1373,Z1373⟩,⟨Z2403,(R Z5743 u117 117),Z2403,Z2403⟩,⟨Z3756,(R Z6949 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z722 7),(R Z5194 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1640 80),(R Z5498 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5840,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4031,(R Z7502 u28 28),Z4031,Z4031⟩⟩⟩,⟨⟨⟨Z35,(R Z4422 u100 100),Z7791,Z35⟩,⟨(R u84 Z999 84),(R Z5299 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1975,(R (R Z5589 u100 100) u107 107),Z1975,Z1975⟩,⟨Z3071,Z6260,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),Z4774,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,Z5370,Z1184,Z1184⟩,⟨Z2248,(R Z5667 u100 100),Z2248,Z2248⟩,⟨Z3500,(R (R Z6636 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z519,(R (R Z4845 u100 100) u117 117),Z519,Z519⟩,⟨(R u84 Z1425 84),Z5438,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),Z5772,(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3803,(R (R Z7090 u40 40) u104 104),Z3803,Z3803⟩⟩,⟨⟨(R u80 Z790 80),(R Z5210 u100 100),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1712,(R (R Z5517 u93 93) u117 117),Z1712,Z1712⟩,⟨(R u126 Z2816 126),(R Z5867 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4218 u107 107),(R (R (R Z7592 u28 28) u40 40) u104 104),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4526,(R (R Z7845 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1044,Z5319,Z1044,Z1044⟩,⟨Z2083,(R Z5608 u107 107),Z2083,Z2083⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6404,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4790 u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1223,(R Z5388 u107 107),Z1223,Z1223⟩,⟨Z2281,(R (R Z5686 u100 100) u127 127),Z2281,Z2281⟩,⟨Z3575,Z6751,Z3575,Z3575⟩⟩,⟨⟨Z575,(R Z4864 u117 117),Z575,Z575⟩,⟨(R u30 Z1449 30),(R Z5455 u107 107),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2556 u117 117),(R (R Z5792 u107 107) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3854,(R (R Z7210 u40 40) u104 104),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5231 u93 93) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1764 u100 100),(R (R Z5533 u93 93) u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6008,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4263,Z7654,Z4263,Z4263⟩⟩⟩,⟨⟨⟨Z159,(R Z4614 u107 107),Z159,Z159⟩,⟨Z1103,(R (R Z5336 u93 93) u117 117),Z1103,Z1103⟩,⟨(R Z2160 u58 58),Z5625,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3339,Z6468,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),Z4808,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1305 30),Z5405,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2342,(R (R Z5706 u100 100) u127 127),Z2342,Z2342⟩,⟨Z3672,(R Z6845 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R Z623 u14 14),(R Z4882 u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1560,(R Z5476 u107 107),Z1560,Z1560⟩,⟨Z2633,(R (R Z5816 u107 107) u127 127),Z2633,Z2633⟩,⟨Z3885,Z7258,Z3885,Z3885⟩⟩,⟨⟨Z884,(R Z5248 u100 100),Z884,Z884⟩,⟨Z1822,(R (R Z5556 u93 93) u107 107),Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z6092,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4307,(R (R Z7713 u40 40) u104 104),Z4307,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4392 u93 93),(R Z7763 u28 28),(R u65 Z22 65)⟩,⟨Z917,(R Z5279 u107 107),Z917,Z917⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5577 u93 93) u117 117),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u57 Z3020 57),Z6202,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4693 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1158 71),(R Z5356 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2202,Z5650,Z2202,Z2202⟩,⟨Z3425,(R Z6568 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z485 78),(R Z4829 u107 107),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1385,(R Z5426 u93 93),Z1385,Z1385⟩,⟨Z2413,(R (R Z5749 u117 117) u127 127),Z2413,Z2413⟩,⟨Z3761,Z6988,Z3761,Z3761⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5198,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1663 1),(R (R Z5505 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5851 u127 127),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨(R Z4046 u127 127),(R (R (R Z7526 u28 28) u40 40) u104 104),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4447,(R (R Z7808 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5306 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1992 7),(R Z5593 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6284,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4778,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1202,Z5376,Z1202,Z1202⟩,⟨Z2252,(R (R Z5671 u100 100) u127 127),Z2252,Z2252⟩,⟨Z3517,Z6664,Z3517,Z3517⟩⟩,⟨⟨(R Z544 u107 107),Z4849,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1430,(R Z5442 u127 127),Z1430,Z1430⟩,⟨(R u80 Z2493 80),(R Z5779 u117 117),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3821,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3821,Z3821⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z5216,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1726,(R (R Z5521 u93 93) u100 100),Z1726,Z1726⟩,⟨Z2826,(R Z5872 u127 127),Z2826,Z2826⟩,⟨Z4231,Z7601,Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z87,Z4548,Z87,Z87⟩,⟨(R Z1072 u117 117),(R Z5323 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2097 57),(R Z5613 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6420,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4794,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5392,Z1235,Z1235⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z5692 u100 100) u127 127),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3610,(R (R Z6759 u40 40) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u80 Z583 80),(R Z4868 u107 107),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1461,(R Z5460 u117 117),Z1461,Z1461⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5797 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3861,Z7232,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z847 65),(R Z5235 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,(R (R Z5538 u93 93) u117 117),Z1771,Z1771⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6020,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z4275,(R (R Z7668 u40 40) u104 104),Z4275,Z4275⟩⟩⟩,⟨⟨⟨Z194,Z4631,Z194,Z194⟩,⟨(R Z1123 u94 94),(R Z5340 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2166,Z5629,Z2166,Z2166⟩,⟨Z3353,Z6492,Z3353,Z3353⟩⟩,⟨⟨Z444,(R Z4813 u93 93),Z444,Z444⟩,⟨(R Z1336 u94 94),Z5410,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2377 126),(R Z5713 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3707,(R (R Z6851 u40 40) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R Z651 u93 93),Z4887,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1584,(R (R Z5480 u107 107) u127 127),Z1584,Z1584⟩,⟨(R u116 Z2640 116),Z5820,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨(R Z3959 u117 117),(R (R Z7273 u40 40) u104 104),(R Z3959 u117 117),(R Z3959 u117 117)⟩⟩,⟨⟨(R Z890 u20 20),(R Z5252 u100 100),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5561 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z2955 121),Z6124,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4322 u100 100),(R Z7735 u28 28),(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4403 u93 93),(R (R Z7771 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),Z5287,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,(R (R Z5581 u93 93) u117 117),Z1957,Z1957⟩,⟨(R u57 Z3030 57),(R (R Z6216 u40 40) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z296,(R Z4707 u127 127),Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5360 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,(R Z5658 u100 100),Z2213,Z2213⟩,⟨Z3437,(R (R Z6584 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z496,Z4835,Z496,Z496⟩,⟨Z1390,(R (R Z5430 u93 93) u127 127),Z1390,Z1390⟩,⟨(R Z2449 u107 107),(R Z5756 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3776,(R (R Z7004 u40 40) u104 104),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z745 71),Z5202,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R (R Z5509 u93 93) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5856 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4196,Z7535,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4471 u100 100),(R (R Z7818 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5311 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1997 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3117 116),Z6360,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4782,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1206,Z5380,Z1206,Z1206⟩,⟨Z2256,(R (R (R Z5676 u100 100) u107 107) u117 117),Z2256,Z2256⟩,⟨Z3524,(R (R Z6680 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z550,Z4853,Z550,Z550⟩,⟨(R u84 Z1435 84),(R Z5446 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2512 57),(R Z5783 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3828,(R (R Z7153 u40 40) u104 104),Z3828,Z3828⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z5223 u93 93) u100 100),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1746,(R (R Z5525 u93 93) u100 100),Z1746,Z1746⟩,⟨Z2836,Z5964,Z2836,Z2836⟩,⟨Z4246,(R (R Z7613 u40 40) u104 104),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4571,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z5328 u93 93) u100 100),Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R Z5617 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3320,(R (R Z6432 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z401 1),(R Z4798 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1265 121),(R Z5396 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2294 u100 100),(R (R Z5697 u100 100) u127 127),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3644,(R (R Z6813 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4872 u107 107) u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5467,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u116 Z2602 116),(R Z5802 u107 107),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3866,(R Z7248 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z854 65),Z5240,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z5546 u93 93),Z1791,Z1791⟩,⟨(R u116 Z2911 116),Z6052,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4284,(R Z7693 u28 28),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4648 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),Z5344,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z5635,Z2177,Z2177⟩,⟨Z3375,Z6512,Z3375,Z3375⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4817 u93 93) u107 107),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1341,(R (R Z5414 u117 117) u127 127),Z1341,Z1341⟩,⟨(R u126 Z2386 126),(R Z5722 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3713,(R (R Z6864 u40 40) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4891,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5487 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2647 116),Z5829,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3998,(R Z7333 u28 28),Z3998,Z3998⟩⟩,⟨⟨Z895,(R Z5256 u100 100),Z895,Z895⟩,⟨Z1897,(R (R Z5565 u93 93) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2959 121),Z6144,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4342,(R Z7740 u28 28),Z4342,Z4342⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4374 u93 93) u100 100),(R Z7751 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),Z5271,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1920 u117 117),(R Z5570 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2964 121),Z6168,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z247,Z4666,Z247,Z247⟩,⟨(R u7 Z1139 7),Z5349,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z5640,Z2187,Z2187⟩,⟨Z3386,(R Z6544 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z476,(R (R Z4822 u93 93) u117 117),Z476,Z476⟩,⟨(R Z1364 u28 28),(R (R Z5419 u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5736,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3737,Z6878,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z716 7),(R Z4897 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u30 Z1608 30),Z5494,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2665,(R Z5836 u127 127),Z2665,Z2665⟩,⟨Z4022,(R Z7359 u28 28),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4415 u93 93),Z7783,(R u65 Z32 65)⟩,⟨(R u84 Z952 84),Z5296,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1972 u104 104),(R (R Z5586 u93 93) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z3046 121),Z6248,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4768,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5365,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,(R (R Z5663 u100 100) u107 107),Z2245,Z2245⟩,⟨Z3491,Z6616,Z3491,Z3491⟩⟩,⟨⟨Z514,(R (R Z4840 u100 100) u107 107),Z514,Z514⟩,⟨(R u84 Z1422 84),Z5435,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2454,Z5768,Z2454,Z2454⟩,⟨Z3787,(R (R Z7027 u40 40) u104 104),Z3787,Z3787⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z5207 u127 127),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u65 Z1703 65),(R Z5514 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),(R Z5863 u117 117),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4207 u100 100),(R (R Z7558 u40 40) u104 104),(R Z4207 u100 100),(R Z4207 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4495 u100 100),Z7831,(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),Z5316,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2022 71),(R Z5604 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),(R (R Z6384 u40 40) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4787 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),(R Z5385 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2261,(R Z5681 u100 100),Z2261,Z2261⟩,⟨Z3564,(R Z6738 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4861,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u84 Z1440 84),(R Z5451 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2542 121),(R Z5789 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3835,(R Z7178 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z819 1),(R Z5228 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1760 u100 100),(R (R Z5530 u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5992 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4256,(R (R (R Z7647 u28 28) u40 40) u104 104),Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5333 u93 93),Z1082,Z1082⟩,⟨Z2136,(R Z5622 u107 107),Z2136,Z2136⟩,⟨Z3333,(R Z6456 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),(R Z4804 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),Z5401,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5703 u100 100) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3658,(R Z6841 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z615,Z4877,Z615,Z615⟩,⟨Z1553,(R Z5472 u127 127),Z1553,Z1553⟩,⟨Z2629,(R Z5808 u107 107),Z2629,Z2629⟩,⟨Z3882,(R Z7253 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z873,Z5245,Z873,Z873⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5553 u93 93) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2946 57),Z6080,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4300 u117 117),Z7704,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4387 u93 93) u107 107),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z908,Z5275,Z908,Z908⟩,⟨Z1924,(R Z5574 u93 93),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6188,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z271 u14 14),Z4675,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1146 7),(R Z5353 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R Z5647 u117 117),Z2196,Z2196⟩,⟨Z3413,(R Z6554 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z482,(R Z4826 u100 100),Z482,Z482⟩,⟨Z1378,(R Z5423 u93 93),Z1378,Z1378⟩,⟨Z2404,(R Z5746 u127 127),Z2404,Z2404⟩,⟨Z3758,Z6955,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z723 7),Z5195,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1649 80),(R Z5502 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5843 u117 117),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z4034 u117 117),Z7508,(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4425,Z7793,(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5301,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1976 u104 104),(R Z5590 u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6268,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4775 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1196,(R Z5372 u127 127),Z1196,Z1196⟩,⟨Z2249,(R (R Z5668 u100 100) u117 117),Z2249,Z2249⟩,⟨Z3501,Z6644,Z3501,Z3501⟩⟩,⟨⟨Z540,(R Z4846 u100 100),Z540,Z540⟩,⟨Z1427,(R Z5439 u117 117),Z1427,Z1427⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z5773 u127 127),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3805,(R (R Z7102 u40 40) u104 104),Z3805,Z3805⟩⟩,⟨⟨(R u80 Z791 80),Z5212,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1715,(R Z5518 u93 93),Z1715,Z1715⟩,⟨(R u126 Z2818 126),(R Z5868 u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4219 u107 107),(R Z7593 u28 28),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z5320,Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z5610,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,Z6408,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z366 71),Z4791,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,(R (R Z5389 u107 107) u127 127),Z1224,Z1224⟩,⟨Z2284,(R Z5687 u100 100),Z2284,Z2284⟩,⟨Z3579,Z6753,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z577 80),Z4865,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u30 Z1450 30),Z5456,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2560,(R Z5793 u107 107),Z2560,Z2560⟩,⟨Z3858,Z7211,Z3858,Z3858⟩⟩,⟨⟨(R u1 Z828 1),(R Z5232 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z5534 u93 93),Z1765,Z1765⟩,⟨(R Z2876 u127 127),(R (R Z6010 u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4266 u100 100),(R (R Z7655 u40 40) u104 104),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4619 u107 107) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,(R Z5337 u93 93),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),Z5626,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3341,Z6472,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),Z4810,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5407 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2344,(R (R Z5707 u100 100) u127 127),Z2344,Z2344⟩,⟨Z3674,(R Z6847 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z625,Z4883,Z625,Z625⟩,⟨Z1566,(R (R Z5477 u107 107) u117 117),Z1566,Z1566⟩,⟨(R Z2634 u52 52),Z5817,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3895,Z7261,Z3895,Z3895⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5249 u100 100) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1827,(R (R Z5557 u93 93) u107 107),Z1827,Z1827⟩,⟨(R u121 Z2952 121),Z6100,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4308,Z7714,Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4396 u93 93),(R Z7765 u28 28),(R u65 Z23 65)⟩,⟨Z932,(R (R Z5281 u107 107) u117 117),Z932,Z932⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5578 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6208,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4695 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1161 71),(R Z5357 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z5652 u127 127),Z2207,Z2207⟩,⟨Z3427,Z6572,Z3427,Z3427⟩⟩,⟨⟨Z486,Z4832,Z486,Z486⟩,⟨Z1386,(R (R Z5427 u93 93) u117 117),Z1386,Z1386⟩,⟨Z2415,(R Z5752 u127 127),Z2415,Z2415⟩,⟨Z3762,(R Z6995 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5199 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1672 1),Z5506,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5852 u127 127),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R Z4048 u127 127),(R Z7527 u28 28),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4451,(R (R Z7809 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5307 u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1993 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3105 116),Z6292,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4779,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),Z5377,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2253,(R (R Z5672 u100 100) u107 107),Z2253,Z2253⟩,⟨Z3519,Z6672,Z3519,Z3519⟩⟩,⟨⟨(R Z545 u107 107),(R Z4850 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1431 84),(R Z5443 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5780,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3823,(R Z7133 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z5218 u117 117),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1729,(R (R Z5522 u93 93) u100 100),Z1729,Z1729⟩,⟨Z2827,Z5958,Z2827,Z2827⟩,⟨Z4235,Z7604,Z4235,Z4235⟩⟩⟩,⟨⟨⟨Z88,(R Z4554 u107 107),Z88,Z88⟩,⟨(R (R Z1073 u93 93) u117 117),Z5324,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2099 57),Z5614,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,Z6424,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4795 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z5393 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2291 u107 107),(R (R Z5694 u100 100) u117 117),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3613,Z6760,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z584 80),(R Z4869 u107 107),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1464,Z5461,Z1464,Z1464⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5799 u107 107),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3862,Z7235,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z849 65),Z5236,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R (R Z5542 u93 93) u107 107),Z1773,Z1773⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6028,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4277 u107 107),(R Z7689 u28 28),(R Z4277 u107 107),(R Z4277 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4633 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),Z5341,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2171,(R Z5631 u127 127),Z2171,Z2171⟩,⟨Z3357,(R Z6496 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z454,(R (R Z4814 u93 93) u100 100),Z454,Z454⟩,⟨(R Z1337 u94 94),(R Z5411 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2380 126),Z5715,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3708,Z6852,Z3708,Z3708⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4888 u127 127),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1585,Z5481,Z1585,Z1585⟩,⟨(R u116 Z2644 116),Z5821,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3967,Z7274,Z3967,Z3967⟩⟩,⟨⟨(R u84 Z891 84),(R Z5253 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R (R Z5562 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z6128,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4324 u100 100),(R (R (R Z7736 u28 28) u40 40) u104 104),(R Z4324 u100 100),(R Z4324 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4405 u93 93) u117 117),Z7772,(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R Z5288 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1960,(R (R Z5582 u93 93) u117 117),Z1960,Z1960⟩,⟨(R u57 Z3031 57),Z6224,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4709 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5361 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2214,(R (R Z5659 u100 100) u117 117),Z2214,Z2214⟩,⟨Z3439,Z6592,Z3439,Z3439⟩⟩,⟨⟨Z497,Z4836,Z497,Z497⟩,⟨Z1391,(R Z5431 u100 100),Z1391,Z1391⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5757 u107 107) u117 117),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3778,(R (R Z7011 u40 40) u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z746 71),Z5203,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5510 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5857 u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4199 u93 93),Z7538,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4472 u100 100),(R (R Z7823 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5312 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2016 71),Z5598,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),Z6368,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z334,(R Z4783 u127 127),Z334,Z334⟩,⟨(R Z1207 u20 20),(R Z5381 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2257,(R (R Z5677 u100 100) u107 107),Z2257,Z2257⟩,⟨Z3545,(R (R Z6688 u40 40) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z555,(R Z4855 u117 117),Z555,Z555⟩,⟨Z1436,(R Z5447 u100 100),Z1436,Z1436⟩,⟨(R u57 Z2515 57),(R Z5784 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3829,Z7154,Z3829,Z3829⟩⟩,⟨⟨(R u80 Z809 80),(R Z5224 u93 93),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1755,(R (R Z5526 u93 93) u100 100),Z1755,Z1755⟩,⟨Z2838,Z5968,Z2838,Z2838⟩,⟨Z4247,(R (R Z7623 u40 40) u104 104),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4582,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5329 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z5618 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z6436,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z402 1),(R Z4799 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),Z5397,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R (R Z5698 u100 100) u117 117),Z2295,Z2295⟩,⟨Z3645,(R (R Z6824 u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z590 80),(R Z4873 u107 107),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5468,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2611,(R (R Z5803 u107 107) u117 117),Z2611,Z2611⟩,⟨Z3868,(R Z7249 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z856 65),Z5241,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1803,(R (R Z5547 u93 93) u117 117),Z1803,Z1803⟩,⟨(R (R Z2928 u104 104) u128 128),Z6056,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨Z4291,(R Z7694 u28 28),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4650,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5345,Z1129,Z1129⟩,⟨Z2180,Z5636,Z2180,Z2180⟩,⟨Z3378,(R (R Z6514 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z465 u14 14),(R Z4818 u93 93),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1352,Z5415,Z1352,Z1352⟩,⟨(R u126 Z2388 126),(R (R Z5724 u107 107) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3715,(R (R Z6869 u40 40) u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4892,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5488,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2649 116),(R Z5831 u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4002 u100 100),(R Z7353 u28 28),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨Z899,(R (R Z5257 u100 100) u127 127),Z899,Z899⟩,⟨Z1898,(R Z5566 u93 93),Z1898,Z1898⟩,⟨(R u121 Z2960 121),Z6148,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4347,(R (R (R Z7743 u28 28) u40 40) u104 104),Z4347,Z4347⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4375 u93 93) u100 100),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),Z5272,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1921 u117 117),(R (R Z5571 u93 93) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6172,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z268 u14 14),Z4667,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1141 7),Z5350,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,(R Z5642 u127 127),Z2188,Z2188⟩,⟨Z3388,(R Z6548 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z478 78),(R Z4823 u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1365 u28 28),(R Z5420 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z5738,Z2401,Z2401⟩,⟨Z3738,(R (R Z6896 u40 40) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z719 7),(R Z4899 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z5495 u117 117),Z1637,Z1637⟩,⟨(R u116 Z2694 116),(R Z5837 u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z4026,Z7489,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4416 u93 93),(R (R Z7787 u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z969,(R Z5297 u127 127),Z969,Z969⟩,⟨(R Z1973 u104 104),(R Z5587 u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z3048 121),Z6252,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4770 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,Z5366,Z1177,Z1177⟩,⟨Z2246,(R Z5664 u100 100),Z2246,Z2246⟩,⟨Z3495,Z6632,Z3495,Z3495⟩⟩,⟨⟨Z515,(R Z4842 u100 100),Z515,Z515⟩,⟨Z1423,Z5436,Z1423,Z1423⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5770 u117 117),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3789,(R Z7043 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5208 u93 93),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u65 Z1704 65),(R Z5515 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),(R Z5864 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4211,Z7572,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4506 u100 100),(R (R Z7834 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1023,Z5317,Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5605,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),Z6392,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4788,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1219 84),(R (R Z5386 u107 107) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2262,(R (R Z5683 u100 100) u117 117),Z2262,Z2262⟩,⟨Z3570,(R (R Z6743 u40 40) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4862,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1443,(R Z5452 u100 100),Z1443,Z1443⟩,⟨(R u121 Z2547 121),(R Z5790 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3837,Z7203,Z3837,Z3837⟩⟩,⟨⟨(R u1 Z823 1),(R Z5229 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),(R (R (R Z5531 u93 93) u100 100) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2873 u117 117) u127 127),Z5996,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4259 u93 93),(R Z7648 u28 28),(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨Z141,(R Z4603 u107 107),Z141,Z141⟩,⟨(R u30 Z1087 30),(R Z5334 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5623 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3335,Z6460,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),Z4806,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R Z5402 u127 127),Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z5704 u100 100) u117 117) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3663,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z620 u14 14),Z4878,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1554,(R Z5474 u107 107),Z1554,Z1554⟩,⟨Z2631,(R (R Z5810 u107 107) u127 127),Z2631,Z2631⟩,⟨Z3883,(R Z7254 u28 28),Z3883,Z3883⟩⟩,⟨⟨Z882,(R Z5246 u127 127),Z882,Z882⟩,⟨(R Z1817 u107 107),(R (R Z5554 u93 93) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2947 57),(R (R Z6082 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4303,(R (R Z7707 u40 40) u104 104),Z4303,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4390 u93 93),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z910,(R Z5276 u127 127),Z910,Z910⟩,⟨Z1931,(R Z5575 u93 93),Z1931,Z1931⟩,⟨Z3018,Z6192,Z3018,Z3018⟩⟩,⟨⟨(R Z272 u14 14),Z4686,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1148 7),(R (R Z5354 u100 100) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R Z5648 u117 117),Z2198,Z2198⟩,⟨Z3418,(R Z6556 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z483 78),Z4827,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1379,(R Z5424 u93 93),Z1379,Z1379⟩,⟨Z2407,(R Z5747 u117 117),Z2407,Z2407⟩,⟨Z3759,(R Z6972 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z725 7),(R Z5196 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5503 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2703 116),Z5844,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z4038,Z7518,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4429,Z7795,(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R Z5303 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,(R Z5591 u100 100),Z1977,Z1977⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6272,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4776,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,(R Z5373 u107 107),Z1197,Z1197⟩,⟨Z2250,(R Z5669 u100 100),Z2250,Z2250⟩,⟨Z3503,Z6652,Z3503,Z3503⟩⟩,⟨⟨(R Z541 u107 107),(R Z4847 u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1428 84),Z5440,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R Z5775 u117 117),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3806,(R (R Z7123 u40 40) u104 104),Z3806,Z3806⟩⟩,⟨⟨(R u80 Z794 80),(R Z5213 u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1723,(R Z5519 u93 93),Z1723,Z1723⟩,⟨(R Z2821 u117 117),(R Z5869 u117 117),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4220 u107 107),(R Z7594 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4535,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,Z5321,Z1047,Z1047⟩,⟨(R u57 Z2089 57),Z5611,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6412 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4792,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1226 84),Z5390,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2287,(R (R Z5689 u100 100) u117 117),Z2287,Z2287⟩,⟨Z3591,(R Z6754 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u80 Z579 80),Z4866,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u30 Z1455 30),Z5458,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5794 u107 107),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3859,(R (R Z7222 u40 40) u104 104),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z843 65),(R Z5233 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,(R Z5535 u93 93),Z1767,Z1767⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6012 u40 40) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4267 u100 100),Z7656,(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4624,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5338 u93 93),Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),Z5627,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3351,(R (R Z6476 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z440,Z4811,Z440,Z440⟩,⟨Z1317,(R Z5408 u117 117),Z1317,Z1317⟩,⟨Z2345,Z5710,Z2345,Z2345⟩,⟨Z3675,Z6848,Z3675,Z3675⟩⟩,⟨⟨(R u78 Z629 78),Z4884,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1574,(R Z5478 u107 107),Z1574,Z1574⟩,⟨(R Z2635 u52 52),Z5818,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R Z3939 u107 107),Z7262,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R Z886 u20 20),(R Z5250 u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1833,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1833,Z1833⟩,⟨(R u121 Z2953 121),Z6104,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4311 u127 127),(R (R Z7723 u40 40) u104 104),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4399 u93 93),(R Z7767 u28 28),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z5282 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5579 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z6212,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z291 78),Z4699,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1163 71),(R Z5358 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,(R (R Z5654 u100 100) u107 107),Z2210,Z2210⟩,⟨Z3428,Z6576,Z3428,Z3428⟩⟩,⟨⟨Z490,Z4833,Z490,Z490⟩,⟨Z1388,(R Z5428 u93 93),Z1388,Z1388⟩,⟨Z2417,(R Z5754 u107 107),Z2417,Z2417⟩,⟨Z3763,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5200,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5507 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5853 u117 117),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z4191,(R Z7528 u28 28),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4453 u117 117),Z7812,(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5308 u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1995 7),(R Z5595 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3106 116),Z6352,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4780 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1204 u20 20),(R Z5378 u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2254,(R (R Z5673 u100 100) u107 107),Z2254,Z2254⟩,⟨Z3521,(R (R Z6674 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z546,Z4851,Z546,Z546⟩,⟨Z1433,(R Z5444 u100 100),Z1433,Z1433⟩,⟨Z2507,Z5781,Z2507,Z2507⟩,⟨Z3826,(R (R Z7140 u40 40) u104 104),Z3826,Z3826⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z5221 u127 127),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1734,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1734,Z1734⟩,⟨Z2830,Z5960,Z2830,Z2830⟩,⟨(R Z4239 u117 117),(R (R Z7607 u40 40) u104 104),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4555 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5326 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2100 57),Z5615,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z6428,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z395 1),Z4796,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),Z5394,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5695 u100 100),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3620,(R (R Z6774 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u80 Z585 80),(R Z4870 u107 107),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1473 u61 61),(R Z5464 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u116 Z2589 116),(R Z5800 u107 107),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3863,(R (R Z7243 u40 40) u104 104),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z851 65),Z5237,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5544 u93 93),Z1787,Z1787⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6036,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4279 u107 107),(R Z7690 u28 28),(R Z4279 u107 107),(R Z4279 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),Z5342,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2173,Z5632,Z2173,Z2173⟩,⟨Z3372,Z6500,Z3372,Z3372⟩⟩,⟨⟨Z455,(R Z4815 u93 93),Z455,Z455⟩,⟨(R Z1339 u94 94),(R Z5412 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2382 126),(R Z5717 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3710,(R (R Z6858 u40 40) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4889,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R Z1600 u93 93),Z5482,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2645 116),(R Z5824 u117 117),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3982,(R (R Z7283 u40 40) u104 104),Z3982,Z3982⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5254 u100 100) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,(R Z5563 u93 93),Z1879,Z1879⟩,⟨(R u121 Z2957 121),Z6136,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4329,(R Z7737 u28 28),Z4329,Z4329⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4407 u93 93) u117 117),(R (R Z7777 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z943,Z5289,Z943,Z943⟩,⟨Z1968,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1968,Z1968⟩,⟨(R u57 Z3032 57),Z6232,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4716 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5362 u100 100) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z5660 u100 100),Z2242,Z2242⟩,⟨Z3443,Z6600,Z3443,Z3443⟩⟩,⟨⟨Z499,(R Z4837 u127 127),Z499,Z499⟩,⟨Z1392,Z5432,Z1392,Z1392⟩,⟨(R Z2451 u127 127),(R Z5758 u107 107),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3780,Z7012,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z748 71),(R Z5204 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5511 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5859 u117 117) u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4200 u93 93),(R (R Z7541 u40 40) u104 104),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4474 u100 100),(R (R Z7824 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5313 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2018 71),(R Z5599 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6376,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4784,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1208 u20 20),(R Z5382 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2258,(R (R Z5678 u100 100) u107 107),Z2258,Z2258⟩,⟨Z3546,Z6708,Z3546,Z3546⟩⟩,⟨⟨Z561,Z4857,Z561,Z561⟩,⟨(R u84 Z1437 84),(R Z5448 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2518 57),(R (R Z5785 u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3830,(R (R Z7158 u40 40) u104 104),Z3830,Z3830⟩⟩,⟨⟨Z811,(R Z5225 u93 93),Z811,Z811⟩,⟨Z1756,(R (R Z5527 u93 93) u100 100),Z1756,Z1756⟩,⟨Z2839,Z5976,Z2839,Z2839⟩,⟨Z4248,(R (R Z7624 u40 40) u104 104),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4584,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5330 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2119 121),(R Z5619 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z6440,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),Z4800,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5398,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,(R Z5699 u100 100),Z2310,Z2310⟩,⟨Z3649,(R Z6829 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u80 Z591 80),(R Z4874 u107 107),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5469 u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2613,(R Z5804 u107 107),Z2613,Z2613⟩,⟨Z3875,(R Z7250 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z859,Z5242,Z859,Z859⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5548 u93 93),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2939 57),Z6060,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4292,Z7697,Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4654,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5346,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R Z5637 u127 127),Z2183,Z2183⟩,⟨Z3382,(R (R Z6516 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z470,(R Z4819 u93 93),Z470,Z470⟩,⟨Z1355,(R Z5416 u127 127),Z1355,Z1355⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5725,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3716,(R (R Z6874 u40 40) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4893 u127 127),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R Z1604 u127 127),(R Z5490 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2655,(R Z5832 u117 117),Z2655,Z2655⟩,⟨Z4010,(R Z7356 u28 28),Z4010,Z4010⟩⟩,⟨⟨(R u84 Z901 84),(R Z5267 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1902,(R Z5567 u93 93),Z1902,Z1902⟩,⟨(R u121 Z2961 121),(R (R Z6150 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4351,(R Z7744 u28 28),Z4351,Z4351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27586 ok27586)
