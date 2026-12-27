import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s41964 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 6778298373) (lf 1053925882802274328) (lf 6778298373) (lf 6778298373)) (node (lf 13490495621) (lf 1144024264971223112) (lf 13490495621) (lf 13490495621)) (node (lf 2040037) (lf 828750302701420570) (lf 2040037) (lf 2040037))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1026915279751708712) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 9150639026026098540640) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248936145) (lf 1071944679627096096) (lf 17248936145) (lf 17248936145))) (node (node (lf 1220629) (lf 900814492534374444) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 8633895976193365557292) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961290) (lf 7305631306099873546252) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902398014) (lf 7674638261661448142890) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214846491) (lf 1144024265844047944) (lf 2214846491) (lf 2214846491)) (node (lf 12953575607) (lf 1035927976699068470) (lf 12953575607) (lf 12953575607)) (node (lf 123709890896033) (lf 7305631310497920057364) (lf 123709890896033) (lf 123709890896033)) (lf 3473693))) (node (node (node (lf 1204359) (lf 3227993) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253730) (lf 8633895965198249279512) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15503843527) (lf 8634112164368642523208) (lf 15503843527) (lf 15503843527)) (node (lf 131407411962027) (lf 747682206444732442) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 105558217064488) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 855760903269236748) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 7453277329477995986980) (lf 811091) (lf 811091))) (node (node (lf 100615985504407) (lf 100064618446902) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 981879282807177260) (lf 105015642841239) (lf 105015642841239)) (node (lf 761947) (lf 7453232280287582666764) (lf 761947) (lf 761947)) (node (lf 17249018049) (lf 855780692129726512) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 1008926172627337306) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 8634103147273783115830) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 101165002588180) (lf 15369789635) (lf 15369789635)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 8633977029991542095896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027399367) (lf 1144037459110920268) (lf 14027399367) (lf 14027399367)) (node (lf 15906726117) (lf 882790195266093082) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695919) (lf 1008889888743620632) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 123151745384488) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 828743704692031500) (lf 15101206729) (lf 15101206729)) (node (lf 2040055) (lf 936838888352776228) (lf 2040055) (lf 2040055))) (node (node (lf 5972893717) (lf 900825483422728203) (lf 5972893717) (lf 5972893717)) (node (lf 1116998273120780440) (lf 9150593961442522431532) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321435) (lf 7305793435686459179020) (lf 15101321435) (lf 15101321435)) (node (lf 3383707) (lf 107764488273988) (lf 3383707) (lf 3383707))) (node (node (lf 106113677861009) (lf 1117015862219309152) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197630113) (lf 981890277923455040) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789605) (lf 6125057705276382412822) (lf 15369789605) (lf 15369789605)) (lf 3375413))) (node (node (node (lf 4899282961) (lf 3457387) (lf 4899282961) (lf 4899282961)) (node (lf 26941055082509) (lf 9150593950447406153752) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173196812426) (lf 8634103167064992415834) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 828759099197227040) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027071633) (lf 9060319272) (lf 14027071633) (lf 14027071633)) (node (lf 12953460881) (lf 1144037459110920232) (lf 12953460881) (lf 12953460881)) (node (lf 16510599366) (lf 8781325796003048243212) (lf 16510599366) (lf 16510599366)) (node (lf 1007707) (lf 999900283486847014) (lf 1007707) (lf 1007707))) (node (node (lf 14698143899) (lf 109960491532360) (lf 14698143899) (lf 14698143899)) (node (lf 104465551409306) (lf 8412580088802280210486) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843297) (lf 675621313871790100) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 7453376426261984362564) (lf 3326223) (lf 3326223))) (node (node (lf 12013838499) (lf 1144040757645852683) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 9150593972437638709312) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 7231916392896497319958) (lf 16040911047) (lf 16040911047)) (lf 3375425)))) (node (node (node (node (lf 155659) (lf 3244363) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 7379472332187444281368) (lf 94569074278532) (lf 94569074278532)) (node (lf 56629748359235) (lf 8634058121173113978952) (lf 56629748359235) (lf 56629748359235)) (node (lf 136354878750920) (lf 720660608680460314) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 1144008871808172072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 9371981942711529554020) (lf 6376005711) (lf 6376005711)) (node (lf 1941681) (lf 7305658340891777351716) (lf 1941681) (lf 1941681))) (node (node (lf 10268876947) (lf 981879282806915083) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503578662) (lf 8043645201829859950636) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 6125057699778824273932) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203773386943) (lf 882798991359115306) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080595991) (lf 123151745384459) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 8265123229802647207990) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564941984) (lf 7674584206371291693076) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244321))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 864774696439644184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 9371999941716876279880) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690218) (lf 7305676349792728727578) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187975) (lf 100064618266635) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 1053947873035026472) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1071933685383413772) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 891813892295540772) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 1008906378532012043) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 1053936877918847020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 7453250294686092181516) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 891809489148756016) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 1053962166686400523) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 9150620988537844842550) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 909808494495481876) (lf 15504007331) (lf 15504007331)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 1008889885857775640) (lf 11745468587) (lf 11745468587)) (node (lf 50033081294923) (lf 1144039658134208588) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676909) (lf 8781559990880253329434) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 1116976279532273688) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 136347495530536) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107586627) (lf 7453151215494289850380) (lf 6107586627) (lf 6107586627)) (node (lf 17114783927) (lf 7231916401692590342182) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094462613) (lf 1008911878707740736) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819341491) (lf 9150611975841031946284) (lf 12819341491) (lf 12819341491)) (node (lf 17114603743) (lf 7674755338759085572108) (lf 17114603743) (lf 17114603743)) (node (lf 3260681) (lf 1071965575314260038) (lf 3260681) (lf 3260681))) (node (node (lf 864779649745617040) (lf 1035953265466703883) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9445602264933595480224) (lf 1053947873035124800) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1062975421309026468) (lf 7453223278585886048278) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3506485))) (node (node (node (lf 1188989886728896516) (lf 3244399) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11068262641749675245580) (lf 9371972893730832941080) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59928551710789) (lf 9150621008329054142554) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718415) (lf 882806692772347936) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 123151745089547) (lf 1543675923) (lf 1543675923)) (node (lf 417827) (lf 1117019159478976552) (lf 417827) (lf 417827)) (node (lf 135254830006422) (lf 6493947545257412608012) (lf 135254830006422) (lf 135254830006422)) (node (lf 208915397443676) (lf 7453367402570055188518) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 2214813709) (lf 1008916274136809483) (lf 2214813709) (lf 2214813709)) (node (lf 1564735) (lf 9371810780636921724982) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 6272586620770541846548) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277079) (lf 8781541999571487998020) (lf 3277079) (lf 3277079))) (node (node (lf 15235080355) (lf 1144050653854679160) (lf 15235080355) (lf 15235080355)) (node (lf 1017924579749298371) (lf 9150611986836148224064) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 15503777959) (lf 891813891356016662) (lf 15503777959) (lf 15503777959)) (lf 3522881)))) (node (node (node (node (lf 548883) (lf 3490125) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 8633850929201975492632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1468229558448218178) (lf 8486511190180933402696) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 61030076604459) (lf 828752501724708890) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 94567463469188) (lf 3416479) (lf 94567463469188) (lf 94567463469188)) (node (lf 8707709974640019669132) (lf 981884780365135912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 9150639029324633423974) (lf 7449731147) (lf 7449731147)) (node (lf 1712305) (lf 8781397866791225835556) (lf 1712305) (lf 1712305))) (node (node (lf 30238650343447) (lf 1035922479140667403) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 900814488574951468) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060556427466) (lf 7010501415318493364236) (lf 122060556427466) (lf 122060556427466)) (node (lf 1153061708313116862) (lf 855785096081817648) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6375596055) (lf 126452897726540) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 9150566945342316298294) (lf 12819292335) (lf 12819292335)) (node (lf 1859683) (lf 6494019607249497178132) (lf 1859683) (lf 1859683)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3539291) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 8633941001194523066392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 1035947767908483148) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 8781415875692177211418) (lf 1941613) (lf 1941613))) (node (node (lf 1302667) (lf 83572212170776) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 981894675969933352) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 101166076616740) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1071957877390688292) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1035927978913873974) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8412697176895033917484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034767) (lf 7453277316283856453644) (lf 53332690034767) (lf 53332690034767)) (node (lf 3252619) (lf 8781587024572645507120) (lf 3252619) (lf 3252619))) (node (node (lf 6509830169) (lf 1144034161448697946) (lf 6509830169) (lf 6509830169)) (node (lf 106115691389089) (lf 9372062982216054931510) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 1071938082557329428) (lf 1876069) (lf 1876069)) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 8265123213309972791320) (lf 15772000427) (lf 15772000427)) (node (lf 99739700883462732043010058) (lf 1144042956669141068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291503) (lf 828752502127362080) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 663569) (lf 1143997876691730443) (lf 663569) (lf 663569)) (node (lf 11215908654132681342992) (lf 1035947767908483112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1802388) (lf 8781316788803793485836) (lf 1802388) (lf 1802388)) (node (lf 2039929) (lf 792724799788285990) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635278484) (lf 1035933476472012864) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819259563) (lf 9371981911925203976236) (lf 12819259563) (lf 12819259563)) (node (lf 14967070927) (lf 6051207677487115059220) (lf 14967070927) (lf 14967070927)) (node (lf 3195149) (lf 114361558040656) (lf 3195149) (lf 3195149))) (node (node (lf 8265006124671624741008) (lf 1117018061242564708) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4765294659) (lf 8412697187890150195264) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 7453232285785140805654) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424567))) (node (node (node (lf 106507) (lf 3342703) (lf 106507) (lf 106507)) (node (lf 11068532859376786243596) (lf 9371999915328597213208) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388872717) (lf 9372063002007264231514) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 101165807894560) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570256915) (lf 126453166161960) (lf 5570256915) (lf 5570256915)) (node (lf 12282388627) (lf 1144050653250650152) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 7453178237092054122508) (lf 66526426767385) (lf 66526426767385)) (node (lf 1941725) (lf 7674737338654227218470) (lf 1941725) (lf 1941725))) (node (node (lf 6241394701) (lf 1035937874518523976) (lf 6241394701) (lf 6241394701)) (node (lf 69823350956079) (lf 8412616117599299239990) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517712) (lf 7305604288900155785236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162395) (lf 1071964470836396100) (lf 3162395) (lf 3162395))) (node (node (lf 1351717) (lf 819738698689347608) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 9371999937318829768768) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 7674728322658879438870) (lf 131407143297191) (lf 131407143297191)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 1138821) (lf 1138821)) (node (lf 56628003282983) (lf 8043600154838469885976) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893181639) (lf 8486529204579442917448) (lf 13893181639) (lf 13893181639)) (node (lf 109412288167125515646877738) (lf 6494001596149522546714) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 253963) (lf 3539325) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 1053942375476805672) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 693631316683603980) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 765702102512386084) (lf 974931) (lf 974931))) (node (node (lf 1252030385236410391) (lf 1116987274916986924) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 135802505339063) (lf 8486403088396713525292) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489179290) (lf 738667310608580620) (lf 122060489179290) (lf 122060489179290)) (node (lf 17249067233) (lf 101166881636400) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819112095) (lf 136348502523980) (lf 12819112095) (lf 12819112095)) (node (lf 17114325151) (lf 8634085132875273601078) (lf 17114325151) (lf 17114325151)) (node (lf 7181492323) (lf 7305703368091958116372) (lf 7181492323) (lf 7181492323)) (lf 3260711))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 8043681219631762702360) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1026943867054456908) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 792718202718519322) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433735) (lf 900803493189845003) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1053952271081603112) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 6051198665889813790732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800679) (lf 882795692824231972) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 1116992771199516683) (lf 2214797335) (lf 2214797335)) (node (lf 136901614297241) (lf 9371927868729675431980) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913153249393756454942) (lf 891813890684928012) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 104465953390654) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919787536) (lf 1035951066443415563) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557171361) (lf 8486403099391829803072) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603336999258325028) (lf 7674539171474529533974) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211569))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 9371927857734559154200) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 8634085152666482901082) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503584176538181550126) (lf 828753601639006240) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715085) (lf 100059182333963) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 1026943867054456872) (lf 12953460911) (lf 12953460911)) (node (lf 16577716423) (lf 7231799293808627335180) (lf 16577716423) (lf 16577716423)) (node (lf 25233924184) (lf 891813892429758502) (lf 25233924184) (lf 25233924184))) (node (node (lf 1269787) (lf 1116998268757737483) (lf 1269787) (lf 1269787)) (node (lf 104466222563498) (lf 7379562420672666271798) (lf 104466222563498) (lf 104466222563498)) (node (lf 140202699612319) (lf 828744804740546580) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211535) (lf 7305793463174249873470) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 1117019160485757030) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 9371927879724791709760) (lf 5570617411) (lf 5570617411)) (node (lf 16040911075) (lf 6494019608349008805910) (lf 16040911075) (lf 16040911075)) (lf 3244351))) (node (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 900814488306286632) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 9371972933313251541088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960177) (lf 8781532972581023940640) (lf 16040960177) (lf 16040960177))) (node (node (lf 10403111059) (lf 136348770959400) (lf 10403111059) (lf 10403111059)) (node (lf 20669939732) (lf 8043600165833586163756) (lf 20669939732) (lf 20669939732)) (node (lf 51133398278219) (lf 6051252709085342334988) (lf 51133398278219) (lf 51133398278219)) (node (lf 2089087) (lf 8191264187117543702566) (lf 2089087) (lf 2089087))) (node (node (lf 1279072873855795212) (lf 1117002667811340360) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 11732417495893667069982) (lf 9371846809433940754486) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025212113) (lf 6051252713483388846100) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326235) (lf 1071965570348023878) (lf 3326235) (lf 3326235))) (node (node (lf 55528357437477) (lf 981868287690604568) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495683) (lf 1026930672914759752) (lf 13490495683) (lf 13490495683)) (node (lf 16711999717) (lf 891795195497594902) (lf 16711999717) (lf 16711999717)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1116976278524985368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369543813) (lf 8265123239698251857992) (lf 15369543813) (lf 15369543813)) (node (lf 1876169) (lf 7231844337501482516506) (lf 1876169) (lf 1876169))) (node (node (lf 5167489029) (lf 3473785) (lf 5167489029) (lf 5167489029)) (node (lf 103915728511117) (lf 1035922479140667432) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 9371999954911015813216) (lf 1695823) (lf 1695823)) (node (lf 17248936113) (lf 6494001601647080685604) (lf 17248936113) (lf 17248936113))) (node (node (lf 172051) (lf 900814488306286603) (lf 172051) (lf 172051)) (node (lf 30239992635415) (lf 9150404810258172526636) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 7674566187574735667212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304358887615) (lf 792726998811541546) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214846487) (lf 119852807847947) (lf 2214846487) (lf 2214846487)) (node (lf 12953575599) (lf 1053942375476985910) (lf 12953575599) (lf 12953575599)) (node (lf 141302345375905) (lf 7674566191972782178324) (lf 141302345375905) (lf 141302345375905)) (lf 3490077))) (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109426215) (lf 9150404799263056248856) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8486430125394151096454) (lf 9150620998433449492552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 8781397861293667696666) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 981890277923356712) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 891789700288266252) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 7674638258362913259556) (lf 811059) (lf 811059))) (node (node (lf 10671562903) (lf 100060658843659) (lf 10671562903) (lf 10671562903)) (node (lf 100617327796375) (lf 1008900880974053420) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 7674593209172499939340) (lf 6510321741) (lf 6510321741)) (node (lf 2105569) (lf 7305793455477668479024) (lf 2105569) (lf 2105569))) (node (node (lf 12819095703) (lf 1026940568519524363) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 9150611981338590085174) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 7674728321559367811092) (lf 15369789603) (lf 15369789603)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 9150485864056349065240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399365) (lf 1035953265466703948) (lf 14027399365) (lf 14027399365)) (node (lf 15906726061) (lf 891797394520850458) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600842271574581133446) (lf 1026904286984699928) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941189365801) (lf 125351037075496) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027399313) (lf 7010429357724455305228) (lf 14027399313) (lf 14027399313)) (node (lf 16712130743) (lf 1071946878650351652) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972959257) (lf 105562176585792) (lf 5972959257) (lf 5972959257)) (node (lf 136351858475160) (lf 9371954890327439704108) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025195727) (lf 7674728317161321299980) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178761) (lf 936857586492899398) (lf 3178761) (lf 3178761))) (node (node (lf 123705863905425) (lf 1144037459715145824) (lf 123705863905425) (lf 123705863905425)) (node (lf 7121298999747529801888) (lf 1008911876090331200) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 125909316706469) (lf 6493992586751244533782) (lf 125909316706469) (lf 125909316706469)) (lf 3391797))) (node (node (node (lf 4899282969) (lf 3506539) (lf 4899282969) (lf 4899282969)) (node (lf 59926672416805) (lf 9371954879332323426328) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634058124478159274122) (lf 9150612001129799385178) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 7305703374689027883040) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027202705) (lf 5100601355) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 1035953265466703912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14899789974) (lf 6051225687487578062860) (lf 14899789974) (lf 14899789974)) (node (lf 1007725) (lf 1071957877524906022) (lf 1007725) (lf 1007725))) (node (node (lf 14698111123) (lf 981894678989979720) (lf 14698111123) (lf 14698111123)) (node (lf 1581245) (lf 8486367065097252634678) (lf 1581245) (lf 1581245)) (node (lf 53332690051161) (lf 8781325800401094754324) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162391) (lf 7674737355146901635140) (lf 3162391) (lf 3162391))) (node (node (lf 15235063971) (lf 1117021358502264843) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 9371954901322555981888) (lf 13624729795) (lf 13624729795)) (node (lf 16040911015) (lf 7305703369191469744150) (lf 16040911015) (lf 16040911015)) (lf 3408193)))) (node (node (node (node (lf 286731) (lf 3342667) (lf 286731) (lf 286731)) (node (lf 125355869642914) (lf 774702703892070424) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630151028807) (lf 9150566955237920948296) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 6125057707475405668378) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 864791188308672552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 9150639028225121796196) (lf 7449747535) (lf 7449747535)) (node (lf 15906513073) (lf 7453232293481722200100) (lf 15906513073) (lf 15906513073))) (node (node (lf 10268876933) (lf 1008900880973791243) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503578646) (lf 8412580083304722071596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 6272631652368769122316) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061708850118878) (lf 891806190613872682) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 4228112411) (lf 123154631229516) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117047) (lf 8412697182392592056374) (lf 140200686117047) (lf 140200686117047)) (node (lf 9445746397716005126304) (lf 828753600833699860) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277089))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 8043645190834743672856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 9372062992111659581512) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469458493610) (lf 7453250302382673575962) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302673) (lf 126452897726475) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 1116998268757737512) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 675621316220600340) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 909828290805055524) (lf 2023603) (lf 2023603))) (node (node (lf 12282159251) (lf 1026920779659116598) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1116987273641558060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810651) (lf 7674611223571009454092) (lf 1810651) (lf 1810651)) (node (lf 3187075) (lf 8781541988576371720240) (lf 3187075) (lf 3187075))) (node (node (lf 4362346527) (lf 1117012562409111563) (lf 4362346527) (lf 4362346527)) (node (lf 175926222913568) (lf 9371981917422762115126) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 8191264177221939052564) (lf 15772442819) (lf 15772442819)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 1026904284635693080) (lf 129204361732267) (lf 129204361732267)) (node (lf 50032947060803) (lf 1117019159478976588) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 8781587012478017601562) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1116976278524854283) (lf 5435957261) (lf 5435957261)) (node (lf 35737416572945) (lf 139646433067048) (lf 35737416572945) (lf 35737416572945)) (node (lf 1522266157645053970) (lf 7674512144379207122956) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 2023655) (lf 7305703377987562766374) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349911) (lf 1008911876090232843) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819341483) (lf 9371972904725949218860) (lf 12819341483) (lf 12819341483)) (node (lf 15101321375) (lf 909804096448970764) (lf 15101321375) (lf 15101321375)) (node (lf 3293449) (lf 936859785516154954) (lf 3293449) (lf 3293449))) (node (node (lf 1008894837821472912) (lf 1053967664244621323) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9445602264933327044768) (lf 1116998268757835840) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 738672808166719510) (lf 1892455) (lf 1892455)) (lf 3522869))) (node (node (node (lf 1188989886728962052) (lf 3260783) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 11068532859376786292772) (lf 9150620972045170425880) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 9371981937213971415130) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 891813892027105312) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 125351036780555) (lf 1812111379) (lf 1812111379)) (node (lf 417811) (lf 1144040757645852712) (lf 417811) (lf 417811)) (node (lf 66526963769417) (lf 828747003226963980) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105581) (lf 7674728331454972461094) (lf 2105581) (lf 2105581))) (node (node (lf 1812111373) (lf 1008916277022687304) (lf 1812111373) (lf 1812111373)) (node (lf 35738356211759) (lf 900819986133090358) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332689952801) (lf 6493947549655459119124) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 7674755369545411149892) (lf 3293463) (lf 3293463))) (node (node (lf 12013887651) (lf 1144050653250650123) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 9371972915721065496640) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 101165136805910) (lf 131407143526599) (lf 131407143526599)) (lf 3547567)))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 9150359763266782461976) (lf 125355869642884) (lf 125355869642884)) (node (lf 1468229558850879559) (lf 8634085142770878251080) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 109412288176133265261609034) (lf 7453223280784909303834) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 139275) (lf 3441021) (lf 139275) (lf 139275)) (node (lf 8707709976289488437388) (lf 1008906378532012072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 9371999958209550696550) (lf 6375989319) (lf 6375989319)) (node (lf 1153052362329948336) (lf 828755800930730020) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10256632915856673923090) (lf 1053936877918584843) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 101717107957911) (lf 8043681230626878980140) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060556427418) (lf 7305649320498383061004) (lf 122060556427418) (lf 122060556427418)) (node (lf 1148553160883421374) (lf 891813893100847152) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375858207) (lf 126450682920971) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 9371927874227233570870) (lf 12819292319) (lf 12819292319)) (node (lf 6913040483) (lf 7674611227969055965204) (lf 6913040483) (lf 6913040483)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 9150449835259330035736) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852101) (lf 1053962166686400588) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742821) (lf 7231916395095520575514) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433739) (lf 774702701744422923) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 1008916274136809512) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395921) (lf 5534689831825006821388) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523817079) (lf 7305793448880598712356) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768341) (lf 1053942377423388726) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 8486484153190006341676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 7674638245168773726220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260675) (lf 882809992917844030) (lf 3260675) (lf 3260675))) (node (node (lf 6509830161) (lf 1026943869403299936) (lf 6509830161) (lf 6509830161)) (node (lf 141300197744825) (lf 900825483691229248) (lf 141300197744825) (lf 141300197744825)) (node (lf 59930162274341) (lf 6272586621870053474326) (lf 59930162274341) (lf 59930162274341)) (lf 3506477))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 8412697165899917639704) (lf 15772016811) (lf 15772016811)) (node (lf 99740291179273090748661770) (lf 1144050653250650188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538450182190) (lf 7231862355198526914592) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3288604689) (lf 94567060045864) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681310224) (lf 1053962166686400552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1605780) (lf 6124994649384040972300) (lf 1605780) (lf 1605780)) (node (lf 206716307161176) (lf 8781442903887011250214) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101165338640532) (lf 1035933474257109003) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819259547) (lf 9150638997438796218412) (lf 12819259547) (lf 12819259547)) (node (lf 17114587355) (lf 6124994653782087483412) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 1071971072872398928) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453030032) (lf 1144039658738401380) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5033730115) (lf 8486484164185122619456) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 7674593214670058078230) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473719))) (node (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 9372062965723380514840) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140365) (lf 8486529217773582450784) (lf 51132727140365) (lf 51132727140365)) (node (lf 140203773452463) (lf 7305793446681575456800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 128652189450280) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 7084369473998944649260) (lf 1466531) (lf 1466531)) (node (lf 1549291054346862616) (lf 7674539165976971395084) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 1941693) (lf 891803991590617126) (lf 1941693) (lf 1941693))) (node (node (lf 1279039888104259596) (lf 1035937872303685643) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 69823350956063) (lf 8486403093894271664182) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517664) (lf 7674539170375017906196) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195163) (lf 909835982286176326) (lf 3195163) (lf 3195163))) (node (node (lf 2751766563) (lf 864774695634141208) (lf 2751766563) (lf 2751766563)) (node (lf 11953832472922519257092) (lf 9372062987713613070400) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 882787996242837526) (lf 135805189808295) (lf 135805189808295)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 8264961083723387158552) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503794375) (lf 8634103157169387765832) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176132714901618730) (lf 828753601236353050) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 385035) (lf 3359103) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 1116992771199516712) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 738667312957390860) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 828759099465662500) (lf 974899) (lf 974899))) (node (node (lf 1252030385236402194) (lf 1144008871808172043) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 101717107859607) (lf 8633977040986658373676) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 8191093036038052151308) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 999900284157935664) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966595743) (lf 136347495530507) (lf 14966595743) (lf 14966595743)) (node (lf 140200551833775) (lf 9150593966940080570422) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913024067) (lf 7674638249566820237332) (lf 6913024067) (lf 6913024067)) (lf 3309863))) (node (node (node (lf 303109) (lf 3342687) (lf 303109) (lf 303109)) (node (lf 1333091880732508196) (lf 8265042148516679974936) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12101460473106039095364) (lf 1035951066443415628) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315693613) (lf 8781442897289941483546) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 900803497686532120) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1117002666804314152) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 6124985642184786214924) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 8781532974780047196196) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233367) (lf 1116992772475125814) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184537) (lf 8412724198492798189612) (lf 136902151184537) (lf 136902151184537)) (node (lf 12913288357932669026334) (lf 909828289194442764) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3449251) (lf 891820490707484740) (lf 3449251) (lf 3449251))) (node (node (lf 106113677910169) (lf 1053965465221333003) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 8633977051981774651456) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134568224772871192612) (lf 693636811892932630) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244337))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 8412724187497681911832) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982089117834) (lf 9150593986731289870426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110621361574202983892762670) (lf 7674593220167616217120) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879456909) (lf 105557411561483) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1035951066443415592) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966907031) (lf 7453160222693544607756) (lf 14966907031) (lf 14966907031)) (node (lf 140754200477880) (lf 909828290939273254) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6107160603) (lf 1116998270033264704) (lf 6107160603) (lf 6107160603)) (node (lf 104466222563482) (lf 864791189114060854) (lf 104466222563482) (lf 104466222563482)) (node (lf 17114587343) (lf 7231799298206673846292) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 7674728344649111994430) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 1117019159478976523) (lf 2886000675) (lf 2886000675)) (node (lf 97322144410151951708749891) (lf 8412724209487914467392) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007367) (lf 7674611229068567592982) (lf 15504007367) (lf 15504007367)) (lf 3277119))) (node (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 130303739125925) (lf 94563100622888) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 8634112177562782056544) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2105583) (lf 7674737335355692335136) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 139646432772107) (lf 12013723795) (lf 12013723795)) (node (lf 169328146415636) (lf 8264961094718503436332) (lf 169328146415636) (lf 169328146415636)) (node (lf 51133398212635) (lf 6125039685380314759180) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826438225983) (lf 936839987864404006) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279072873453092876) (lf 1117002668079775816) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 11732696719620923834398) (lf 981884780365316150) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025212065) (lf 6125039689778361270292) (lf 123710025212065) (lf 123710025212065)) (lf 3375389)) (node (node (lf 2751766533) (lf 1008889885857480728) (lf 2751766533) (lf 2751766533)) (node (lf 125907571876035) (lf 1035937872303718472) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023753) (lf 7674755344256643710998) (lf 15504023753) (lf 15504023753)) (lf 3227975))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1143997876691861528) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 8412697192288196706376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16711983305) (lf 7305631313796454940698) (lf 16711983305) (lf 16711983305))) (node (node (lf 5167751181) (lf 3506553) (lf 5167751181) (lf 5167751181)) (node (lf 130304007577741) (lf 1053936877918584872) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 9372063005305799114848) (lf 5436465227) (lf 5436465227)) (node (lf 16040730801) (lf 828753601907441700) (lf 16040730801) (lf 16040730801))) (node (node (lf 204821) (lf 94563100622859) (lf 204821) (lf 204821)) (node (lf 34638307581975) (lf 9371765739143089799212) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357895706) (lf 720652912099065868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388959) (lf 7305793452179133595690) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228128799) (lf 119856096297036) (lf 4228128799) (lf 4228128799)) (node (lf 12953575583) (lf 1116992771199696950) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 720657310145576980) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522845))) (node (node (node (lf 1597575) (lf 3342681) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109418018) (lf 9371765728147973521432) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1646665) (lf 9371981927318366765128) (lf 1646665) (lf 1646665)) (node (lf 129207851638955) (lf 6494019610548032061466) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9961593105864873607178) (lf 3539327) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 4228243495) (lf 1008911876090232872) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 909804098797781004) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 792723700276658212) (lf 679987) (lf 679987))) (node (node (lf 12282175639) (lf 981884780365135883) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 1026915279751970860) (lf 105015642742935) (lf 105015642742935)) (node (lf 794717) (lf 747674509863337996) (lf 794717) (lf 794717)) (node (lf 2105537) (lf 7674728336952530599984) (lf 2105537) (lf 2105537))) (node (node (lf 14966579351) (lf 1026940571136852058) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 9371972910223507357750) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 7674737328758622568468) (lf 15772475619) (lf 15772475619)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783114616842) (lf 9371846792941266337816) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 114362699792580) (lf 1053967664244621388) (lf 114362699792580) (lf 114362699792580)) (node (lf 1941733) (lf 7674755346455666966554) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 1026904284635267083) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 126450682921000) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206673) (lf 7231790286609372577804) (lf 15101206673) (lf 15101206673)) (node (lf 17114783975) (lf 828755801064947750) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573015638421454868) (lf 105558217064459) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1116998273120780440) (lf 8486529189186280128556) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 140202833862875) (lf 7453376395475658784780) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211529) (lf 108863999901766) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454617) (lf 1144037459110920203) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545776) (lf 1026926274868248640) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 828752501456273430) (lf 15906676933) (lf 15906676933)) (lf 3424565))) (node (node (node (lf 1188972293469110276) (lf 3162479) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 59926672416781) (lf 8634103130781108699160) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 9371972930014716657754) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 792721501253402656) (lf 17114718439) (lf 17114718439))) (node (node (lf 936845490254913676) (lf 119852807553035) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1466419) (lf 1117018059967332392) (lf 1466419) (lf 1466419)) (node (lf 16510599318) (lf 6125012663782550487052) (lf 16510599318) (lf 16510599318)) (node (lf 1007709) (lf 855775194571587622) (lf 1007709) (lf 1007709))) (node (node (lf 981871590588432522) (lf 981894679258415176) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1548461) (lf 8633941017687197483062) (lf 1548461) (lf 1548461)) (node (lf 53332690051105) (lf 6051225691885624573972) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211543) (lf 891820484265033796) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 1117021359777448042) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 8486529200181396406336) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 7674638250666331865110) (lf 16577781959) (lf 16577781959)) (lf 3440961)))) (node (node (node (node (lf 548875) (lf 3391821) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 8043555118842196099096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1468216364308684866) (lf 9371927884122838220872) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 61030211084363) (lf 6272631660065350516762) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 79174300680324) (lf 3375485) (lf 79174300680324) (lf 79174300680324)) (node (lf 8707655931444491223180) (lf 900819985864507432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 9371999957110039068772) (lf 5302214727) (lf 5302214727)) (node (lf 2105553) (lf 7674593222366639472676) (lf 2105553) (lf 2105553))) (node (node (lf 83572884127876) (lf 1026915279751708683) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437512780695877238806) (lf 8633941012189639344172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 6493992581253686394892) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708850118846) (lf 7674755355251759988778) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6375596059) (lf 125351037075467) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117039) (lf 8486484158687564480566) (lf 140200686117039) (lf 140200686117039)) (node (lf 1153045214564843680) (lf 7305658332095684329492) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 8265006119719660945432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 1008926169741606988) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062978719843958954) (lf 7674611231267590848538) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433745) (lf 83571943735320) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 1144019866924613672) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 792716006044074006) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 936849888569327652) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 1026920777309929483) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 1144008871808434220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 765688908372852748) (lf 1843421) (lf 1843421)) (node (lf 3195139) (lf 7674755358550294872112) (lf 3195139) (lf 3195139))) (node (node (lf 6509830175) (lf 1117012563684425818) (lf 6509830175) (lf 6509830175)) (node (lf 106115691421881) (lf 9150639002936354357302) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442787) (lf 8781559987581718446100) (lf 15772442787) (lf 15772442787)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 1053925882802569240) (lf 11611234467) (lf 11611234467)) (node (lf 58829979623499) (lf 1144040757645852748) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 6125057710773940551712) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 270353) (lf 1116976279800709144) (lf 270353) (lf 270353)) (node (lf 91880723694654925561987088) (lf 1008926169741606952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832672917) (lf 666609716570521612) (lf 14832672917) (lf 14832672917)) (node (lf 16577781943) (lf 7453277330577507614758) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349909) (lf 1026926277217255488) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819341467) (lf 8634112148975479734316) (lf 12819341467) (lf 12819341467)) (node (lf 140202833862863) (lf 936825694213242892) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326217) (lf 111063023157322) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880453079192) (lf 1117018060974129252) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602263833815416992) (lf 1144019866924712000) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808365607) (lf 6494001593950499291158) (lf 61029808365607) (lf 61029808365607)) (lf 3359031))) (node (node (node (lf 1188989886728962064) (lf 3285391) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11068532859376786292748) (lf 9371981900930087698456) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928551710733) (lf 9150639022727563657306) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773485287) (lf 909828290536620064) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5570207763) (lf 126452897726504) (lf 5570207763) (lf 5570207763)) (node (lf 1499315) (lf 1117021358502264872) (lf 1499315) (lf 1499315)) (node (lf 53332287234073) (lf 7231817308207136849932) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105565) (lf 882796792335859750) (lf 2105565) (lf 2105565))) (node (node (lf 2214764557) (lf 1026930672914726923) (lf 2214764557) (lf 2214764557)) (node (lf 35738356211743) (lf 8043681236124437119030) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332555800609) (lf 828747003763834900) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326231) (lf 936856480538820676) (lf 3326231) (lf 3326231))) (node (node (lf 15235113123) (lf 1144050654123114616) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715075) (lf 9150620994035402981440) (lf 55530236715075) (lf 55530236715075)) (node (lf 127008828350631) (lf 7305793441184017317910) (lf 127008828350631) (lf 127008828350631)) (lf 3391811)))) (node (node (node (node (lf 9518817198302440800260) (lf 3211601) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1368103) (lf 7379517368183718068248) (lf 1368103) (lf 1368103)) (node (lf 1468229558850871362) (lf 9150593976835685220424) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 109412288176133265261609002) (lf 738675007189975066) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1026920777309929512) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9372063008604333998182) (lf 7449731143) (lf 7449731143)) (node (lf 1007735) (lf 7305676355290286866468) (lf 1007735) (lf 1007735))) (node (node (lf 1252017190694215698) (lf 1053936880133685292) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 105015777091751) (lf 8265042159511796252716) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253801626) (lf 7453223273088327909388) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249067257) (lf 909828291610361904) (lf 17249067257) (lf 17249067257))) (node (node (lf 10805829787) (lf 128649974611979) (lf 10805829787) (lf 10805829787)) (node (lf 17114325175) (lf 8412724203990356328502) (lf 17114325175) (lf 17114325175)) (node (lf 7181475939) (lf 765693306419363860) (lf 7181475939) (lf 7181475939)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3244383) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 9371810764144247308312) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1117012562409111628) (lf 5436416069) (lf 5436416069)) (node (lf 7315742797) (lf 7453277323980437848090) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695883) (lf 864774695634010123) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 1026930672914726952) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 5682263784414951669772) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147495) (lf 7453367401470543560740) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 1053942377691824182) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719513) (lf 8634058105779951190060) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825498701855) (lf 792710506137124876) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293443) (lf 909831590682116158) (lf 3293443) (lf 3293443))) (node (node (lf 6510092321) (lf 1026943867054456843) (lf 6510092321) (lf 6510092321)) (node (lf 106115691323553) (lf 8043681241621995257920) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603340847750594628) (lf 6493947550754970746902) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3522861))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 15771984035) (lf 8634058094784834912280) (lf 15771984035) (lf 15771984035)) (node (lf 99740291233317385788735498) (lf 8412724223781565628506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 738678305724858400) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436088337) (lf 94560953106443) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 1117012562409111592) (lf 106114751783085) (lf 106114751783085)) (node (lf 14765555860) (lf 6272568601973985820684) (lf 14765555860) (lf 14765555860)) (node (lf 25233924214) (lf 855785095410728998) (lf 25233924214) (lf 25233924214))) (node (node (lf 101165808427158) (lf 1053947873035026443) (lf 101165808427158) (lf 101165808427158)) (node (lf 12819194011) (lf 9371999926323713490988) (lf 12819194011) (lf 12819194011)) (node (lf 14967070879) (lf 6272568606372032331796) (lf 14967070879) (lf 14967070879)) (node (lf 3326221) (lf 122058139484248) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 1144039658134208523) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 8634058116775067467840) (lf 5570601027) (lf 5570601027)) (node (lf 13208400238163494748198) (lf 747680007421476886) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3522871))) (node (node (node (lf 352267) (lf 3359091) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 819749693805658152) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928820162573) (lf 8634103170363527299168) (lf 59928820162573) (lf 59928820162573)) (node (lf 9372022478413690945710) (lf 7674728328156437577760) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403094675) (lf 136348502523944) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 7379517379178834346028) (lf 1466515) (lf 1466515)) (node (lf 1549304248486395928) (lf 693631314334793740) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1810621) (lf 7674755353052736733222) (lf 1810621) (lf 1810621))) (node (node (lf 10478164982626674442252) (lf 1053952273028038728) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 69823216672815) (lf 8633977046484216512566) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600452128) (lf 693635712381304852) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244315) (lf 936857580050448454) (lf 3244315) (lf 3244315))) (node (node (lf 6778298403) (lf 900803493189976088) (lf 6778298403) (lf 6778298403)) (node (lf 97926681079912863791333380) (lf 981894675969966152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 8781532967083465801750) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 8412535036313332006936) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893165251) (lf 9150611991234194735176) (lf 13893165251) (lf 13893165251)) (node (lf 131407546245347) (lf 7453232287984164061210) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647179) (lf 3383707) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 1144014369366392872) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 765688910721662988) (lf 14966989007) (lf 14966989007)) (node (lf 1007715) (lf 7231916400593078714404) (lf 1007715) (lf 1007715))) (node (node (lf 87421443301523) (lf 864791188308672523) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 9150485875051465343020) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 8781388846397831544844) (lf 6510321755) (lf 6510321755)) (node (lf 2105593) (lf 1071957878195994672) (lf 2105593) (lf 2105593))) (node (node (lf 10671579287) (lf 136348770959436) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833759) (lf 9371954895824997842998) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504023779) (lf 792714904183635988) (lf 15504023779) (lf 15504023779)) (lf 3326247))) (node (node (node (lf 565253) (lf 3408225) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 8412616101106624823320) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1053965465221333068) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 882806692369694746) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433759) (lf 83571944030232) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 1144024264971190312) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 6272559594774731063308) (lf 14027448521) (lf 14027448521)) (node (lf 7986798647) (lf 7674737337554715590692) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893719) (lf 1144014369366392843) (lf 5972893719) (lf 5972893719)) (node (lf 105565532897432) (lf 8486511174787770613804) (lf 105565532897432) (lf 105565532897432)) (node (lf 12913288357932668928030) (lf 936849886958714892) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3514795) (lf 909834889216999492) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954585) (lf 1117015861950873696) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 9150485886046581620800) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603340847750348836) (lf 8781343815899115896854) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3260721))) (node (node (node (lf 2751602693) (lf 3391851) (lf 2751602693) (lf 2751602693)) (node (lf 26941055131661) (lf 8486511163792654336024) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053955576127045770) (lf 9371954915616207143002) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943847) (lf 747685504979615776) (lf 16040943847) (lf 16040943847))) (node (node (lf 14026940557) (lf 109960223064104) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 1053965465221333032) (lf 12953460909) (lf 12953460909)) (node (lf 16577716375) (lf 7674521151578461880332) (lf 16577716375) (lf 16577716375)) (node (lf 1040507) (lf 936849888703545382) (lf 1040507) (lf 1040507))) (node (node (lf 10404368998033136959498) (lf 1144019866924613643) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104466222497946) (lf 8043645207327418089526) (lf 104466222497946) (lf 104466222497946)) (node (lf 17114587295) (lf 7453160227091591118868) (lf 17114587295) (lf 17114587295)) (node (lf 3260687) (lf 882809986475393086) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 1117019160754192486) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 8486511185782886891584) (lf 13356277955) (lf 13356277955)) (node (lf 15504007335) (lf 765694405930991638) (lf 15504007335) (lf 15504007335)) (lf 3309887))) (node (node (node (lf 1400971) (lf 3408249) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 981879282806915112) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 9150621011627589025888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958097) (lf 891800693055733792) (lf 1958097) (lf 1958097))) (node (node (lf 12013756563) (lf 819749693805658123) (lf 12013756563) (lf 12013756563)) (node (lf 20669825044) (lf 8412535047308448284716) (lf 20669825044) (lf 20669825044)) (node (lf 52232909840411) (lf 828750301761896460) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 1071947978161979430) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279072873855746060) (lf 1144024265575612488) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 96114251527134608588390430) (lf 1008906378532192310) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025113761) (lf 828750302298767380) (lf 123710025113761) (lf 123710025113761)) (lf 3391773)) (node (node (lf 6778331173) (lf 1026904284635398168) (lf 6778331173) (lf 6778331173)) (node (lf 15369543875) (lf 1053952271081635912) (lf 15369543875) (lf 15369543875)) (node (lf 2040039) (lf 6051252716781923729434) (lf 2040039) (lf 2040039)) (lf 3260743))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 7084324427007554584600) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 8486484168583169130568) (lf 1630279) (lf 1630279)) (node (lf 2040009) (lf 7674566195271317061658) (lf 2040009) (lf 2040009))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1116987273641295912) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 9150621013826612281444) (lf 5436465223) (lf 5436465223)) (node (lf 1941713) (lf 7231871364596804927524) (lf 1941713) (lf 1941713))) (node (node (lf 172037) (lf 94567328743468) (lf 172037) (lf 172037)) (node (lf 65425170161703) (lf 864785691555921964) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584816600607743361050) (lf 8781370831999322030092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310388927) (lf 7453367404769078444074) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375612447) (lf 123154362794060) (lf 6375612447) (lf 6375612447)) (node (lf 17114341567) (lf 1144014369366573110) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 8781370836397368541204) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178785))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 7379562404179991855128) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120453701) (lf 9150639012831959007304) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458690250) (lf 7231889373497756303386) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187979) (lf 9060024331) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 1026926274868150312) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 999876091345354764) (lf 14966972615) (lf 14966972615)) (node (lf 13651140118577370775602) (lf 882806693040783396) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 100615985488019) (lf 1008906381149601846) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 1035922479140929580) (lf 135802505322647) (lf 135802505322647)) (node (lf 761933) (lf 6494019602851450667020) (lf 761933) (lf 761933)) (node (lf 17248821441) (lf 882802289893998640) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966841503) (lf 1035947767908483083) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 8634112154473037873206) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 7674755343157132083220) (lf 15504007363) (lf 15504007363)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 981868287690899480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1663051) (lf 1117018059967332428) (lf 1663051) (lf 1663051)) (node (lf 1941677) (lf 909811793030365210) (lf 1941677) (lf 1941677))) (node (node (lf 139277) (lf 1035911486239457304) (lf 139277) (lf 139277)) (node (lf 35737416605737) (lf 128649974612008) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322158224) (lf 7305577262904345001996) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2089207) (lf 828759099599880230) (lf 2089207) (lf 2089207))) (node (node (lf 88520954929301) (lf 981890277923356683) (lf 88520954929301) (lf 88520954929301)) (node (lf 136352328261784) (lf 8634103141776224976940) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321423) (lf 891789697939456012) (lf 15101321423) (lf 15101321423)) (node (lf 3227913) (lf 999907981276201030) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454609) (lf 1035953267681312868) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595545760) (lf 1035933474257207360) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369543845) (lf 7231862349700968775702) (lf 15369543845) (lf 15369543845)) (lf 3473717))) (node (node (node (lf 1188989885655154692) (lf 3211631) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 59926403915789) (lf 9150611964845915668504) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921869) (lf 8634112174264247173210) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 855785095008075808) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 123154362794024) (lf 1204243) (lf 1204243)) (node (lf 450611) (lf 1144039658134208552) (lf 450611) (lf 450611)) (node (lf 16510402710) (lf 6272586616372495335436) (lf 16510402710) (lf 16510402710)) (node (lf 893021) (lf 7305793449980110340134) (lf 893021) (lf 893021))) (node (node (lf 2214813717) (lf 1008916276754251848) (lf 2214813717) (lf 2214813717)) (node (lf 12953559213) (lf 9150449851752004452406) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 6125012668180596998164) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227927) (lf 8191246189211708604484) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 1144042956669141003) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 8634103152771341254720) (lf 15235375299) (lf 15235375299)) (node (lf 16577781927) (lf 792716003695263766) (lf 16577781927) (lf 16577781927)) (lf 3506497)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 8412490000317058220056) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736546106405347394) (lf 8412724213885960978504) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 59930565173323) (lf 6493992588950267789338) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 94567664820362) (lf 3391869) (lf 94567664820362) (lf 94567664820362)) (node (lf 8707709976289488486540) (lf 100060658843688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 9372063007504822370404) (lf 6375989323) (lf 6375989323)) (node (lf 2105521) (lf 747687704002871332) (lf 2105521) (lf 2105521))) (node (node (lf 1237015) (lf 1026915282369413164) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 9150449846254446313516) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 828752500785184780) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708849987774) (lf 8191264189316566958122) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4228112407) (lf 125353654517836) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117023) (lf 8634058111277509328950) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214430625952) (lf 7674593213570546450452) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 8412580072309605793816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436416071) (lf 1026940568519524428) (lf 5436416071) (lf 5436416071)) (node (lf 1071985919098699946) (lf 765696604954247194) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 83565568262155) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 109956263641128) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 101165808181280) (lf 53331750412361) (lf 53331750412361)) (node (lf 16510632114) (lf 101166076330020) (lf 16510632114) (lf 16510632114))) (node (node (lf 6715326495144419672198) (lf 1026920779927552054) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 8265123224305089069100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 8781415867995595816972) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 936845485422542896) (lf 3227907) (lf 3227907))) (node (node (lf 4362346521) (lf 1144034160575987723) (lf 4362346521) (lf 4362346521)) (node (lf 106115691389105) (lf 9371999931821271629878) (lf 106115691389105) (lf 106115691389105)) (node (lf 8634112179769926238370) (lf 8781587009179482718228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 1116976278525280280) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979607107) (lf 1117021358502264908) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438291535) (lf 6493992592248802672672) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 401425) (lf 1143997877296545816) (lf 401425) (lf 401425)) (node (lf 11215841098488869093392) (lf 1026940568519524392) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1802436) (lf 8191020978444014092300) (lf 1802436) (lf 1802436)) (node (lf 2023607) (lf 7674638259462424887334) (lf 2023607) (lf 2023607))) (node (node (lf 87971199107220) (lf 1026926274868150283) (lf 87971199107220) (lf 87971199107220)) (node (lf 12684976283) (lf 9150620983040286703660) (lf 12684976283) (lf 12684976283)) (node (lf 140202833862815) (lf 5682272796012252938260) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178765) (lf 1071967774337515594) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079184) (lf 1117018059967332363) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1597507) (lf 8265123235300205346880) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 828753600967917590) (lf 61029808136231) (lf 61029808136231)) (lf 3408183))) (node (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 9150638986443679940632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162629) (lf 9371999951612480929882) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485263) (lf 936849888300892192) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1812127763) (lf 126450682626059) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1144042956669141032) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 7305604284502109274124) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105533) (lf 8781532975879558823974) (lf 2105533) (lf 2105533))) (node (node (lf 6241394709) (lf 1026930675532202056) (lf 6241394709) (lf 6241394709)) (node (lf 69823350956087) (lf 8265042165009354391606) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287299617) (lf 7231817312605183361044) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490073) (lf 999906875724726340) (lf 3490073) (lf 3490073))) (node (node (lf 8338730055520019054755) (lf 774702701744554008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 9150639008433912496192) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941383) (lf 7453367393773962166294) (lf 135805726941383) (lf 135805726941383)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 819738700165857304) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512067) (lf 9371954905720602493000) (lf 13490512067) (lf 13490512067)) (node (lf 109412288176133265261412394) (lf 6272640667264605274138) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 647185) (lf 3506557) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1035927976698888232) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 9372063010803357253738) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 7453250307880231714852) (lf 974947) (lf 974947))) (node (node (lf 1252030384833749010) (lf 1116987273641295883) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 105015777091735) (lf 8412616112101741101100) (lf 105015777091735) (lf 105015777091735)) (node (lf 120960977551514) (lf 7674584201973245181964) (lf 120960977551514) (lf 120960977551514)) (node (lf 2105599) (lf 936849889374634032) (lf 2105599) (lf 2105599))) (node (node (lf 10805829783) (lf 128652189450316) (lf 10805829783) (lf 10805829783)) (node (lf 17114325167) (lf 8486511180285328752694) (lf 17114325167) (lf 17114325167)) (node (lf 6778806339) (lf 8781415872393642328084) (lf 6778806339) (lf 6778806339)) (lf 3227943))) (node (node (node (lf 106501) (lf 3277151) (lf 106501) (lf 106501)) (node (lf 3288670247) (lf 900803493458673688) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1144034160575987788) (lf 5973286981) (lf 5973286981)) (node (lf 7315742765) (lf 7674638252865355120666) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302663) (lf 900803497418096664) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1035937872303685672) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 5903624713299868942348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 7674728330355460833316) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346069) (lf 1116992772206690358) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184567) (lf 9150566939844758159404) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451359) (lf 882806691430170636) (lf 69825364451359) (lf 69825364451359)) (node (lf 3318163) (lf 936853188446388286) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293657) (lf 1035951068658057312) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557171377) (lf 8412616123096857378880) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603340847750594596) (lf 7453178242589612261398) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3178801))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 9150566928849641881624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 8486511200076538052698) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584176538449985582) (lf 6494001599448057430048) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5436219409) (lf 94567328481320) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 1144034160575987752) (lf 11879702701) (lf 11879702701)) (node (lf 14765555860) (lf 6493929530858903093260) (lf 14765555860) (lf 14765555860)) (node (lf 206716307161176) (lf 882806693175001126) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101165808427156) (lf 1116998269764829248) (lf 101165808427156) (lf 101165808427156)) (node (lf 12013887643) (lf 9372062976718496792620) (lf 12013887643) (lf 12013887643)) (node (lf 140202699612367) (lf 6493929535256949604372) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162383) (lf 130854232637528) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 1053968763756265483) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 9150566950839874437184) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012120989734) (lf 8781397859094644441110) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3162431))) (node (node (node (lf 614411) (lf 3391859) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 864785690750451752) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 9150612004428334268512) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958125) (lf 882793493800976416) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 136347495235595) (lf 12013707411) (lf 12013707411)) (node (lf 20669939748) (lf 819749695282135084) (lf 20669939748) (lf 20669939748)) (node (lf 1794139) (lf 8781343810401557757964) (lf 1794139) (lf 1794139)) (node (lf 140753327849660) (lf 909818390100131878) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 1279072873855795220) (lf 1053952273296474184) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 69823216672799) (lf 9150485880549023481910) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944727638820388896) (lf 8781343814799604269076) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277083) (lf 999907975236354118) (lf 3277083) (lf 3277083))) (node (node (lf 3020234789) (lf 83567984312344) (lf 3020234789) (lf 3020234789)) (node (lf 11953940559313576148996) (lf 1008916274136842312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892581) (lf 7674737329858134196246) (lf 1892581) (lf 1892581)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 1597573) (lf 1597573)) (node (lf 10846928735012546469922) (lf 8486322012608304431128) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 15503777987) (lf 9371972920119112007752) (lf 15503777987) (lf 15503777987)) (node (lf 131407411962059) (lf 7674593216869081333786) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 900825483422728232) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 101164466003980) (lf 16040730831) (lf 16040730831)) (node (lf 1007667) (lf 7305703376888051138596) (lf 1007667) (lf 1007667))) (node (node (lf 10268893331) (lf 900819990092513334) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 9371846803936382615596) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869901) (lf 828753600296828940) (lf 6241869901) (lf 6241869901)) (node (lf 17249018081) (lf 7305766433879904206896) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 1008926169741606923) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 8486529194683838267446) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15772459235) (lf 8781442893991406600212) (lf 15772459235) (lf 15772459235)) (lf 3457321))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 58826892337187) (lf 8486403077401597247512) (lf 58826892337187) (lf 58826892337187)) (node (lf 13490512069) (lf 1117015860944044108) (lf 13490512069) (lf 13490512069)) (node (lf 1941739) (lf 7674728324857902694426) (lf 1941739) (lf 1941739))) (node (node (lf 1695903) (lf 1008889888475185176) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 119852807847976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206735) (lf 6493920523659648335884) (lf 15101206735) (lf 15101206735)) (node (lf 17114800375) (lf 891802892078989348) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797333) (lf 900825487650652224) (lf 2214797333) (lf 2214797333)) (node (lf 136352328261814) (lf 8634085127377715462188) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357382577569822) (lf 101164465717260) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3547567) (lf 936856486981271620) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454623) (lf 1117015860944044043) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695665) (lf 9371846814931498893376) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789637) (lf 828750302432985110) (lf 15369789637) (lf 15369789637)) (lf 3309873))) (node (node (node (lf 4899151889) (lf 3441003) (lf 4899151889) (lf 4899151889)) (node (lf 24741897609229) (lf 8634085116382599184408) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398212746) (lf 8486529214475047567450) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17114718443) (lf 7453250305681208459296) (lf 17114718443) (lf 17114718443))) (node (node (lf 11879587985) (lf 109960491499560) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 1117015860944044072) (lf 11879686289) (lf 11879686289)) (node (lf 16577519767) (lf 675616915825278988) (lf 16577519767) (lf 16577519767)) (node (lf 1007723) (lf 101166210547750) (lf 1007723) (lf 1007723))) (node (node (lf 10671579283) (lf 109960223096904) (lf 10671579283) (lf 10671579283)) (node (lf 103366039781530) (lf 8265006136212335362102) (lf 103366039781530) (lf 103366039781530)) (node (lf 9371954918371161129118) (lf 7674521155976508391444) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293455) (lf 891817185730150462) (lf 3293455) (lf 3293455))) (node (node (lf 11476967587) (lf 1144040758250029158) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 8634085138372831739968) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 8781415873493153955862) (lf 16577847527) (lf 16577847527)) (lf 3350935))) (node (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 1008900880973791272) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 9371981940512506298464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958065) (lf 936836689329520672) (lf 1958065) (lf 1958065))) (node (node (lf 801725406134829203) (lf 864785690750451723) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1499191) (lf 8486322023603420708908) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 7231844329804901122060) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529086) (lf 7453277332776530870314) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 1144024264971190283) (lf 1302559) (lf 1302559)) (node (lf 11732696719070564040734) (lf 1026920777310109750) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 141302345490593) (lf 7231844334202947633172) (lf 141302345490593) (lf 141302345490593)) (lf 3440925)) (node (node (lf 6778363941) (lf 1035911484024356888) (lf 6778363941) (lf 6778363941)) (node (lf 15369576645) (lf 1117002666804346952) (lf 15369576645) (lf 15369576645)) (node (lf 1892553) (lf 6125039693076896153626) (lf 1892553) (lf 1892553)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p41964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fec88cc067222f001c206446380fe118a3fbc7f71112445640984baa227016415680c2a22310d425b50a7a14e06e2886c18b00e64432887c3050f354436077910b860a4202884c037010d441e0a581c88ebf02943af9105907221bc32c5103a14a1e92880c48507ae43fe217840ea1f343e405250fd9112204c25c50fb885e104a87cc75b21ef429403447618ec2029287ac6fb0a7d43ce09c8114a1e317dc10750ef8c2211527d5c56b1f5543b68528816a1d71d5c05250e98bee082a873c259059d084e109822090ef224443b86a6a1cb08d401d8064a1c70b741e450e1a14a1eea86fc139019a08dc14c879aa1bb0e8c169508d8ad612ea82dc6fb0cb11e6e84688390f36087c007800520b542363a5876b211942168428222a1b704e408c47db90da1f6a3c3c0a50f0e06e286cc25905c5435e3b38774a0cb005405290650e591e9e41c87a68fe721e43f950d583be0a3a869c0f3215520063ef8800a0f741ec05250d183be08223acc75901493eae05284bb1f561d5a867d0c1075543360ee9072a19742943a9504980b24122120c07504811e7e821879f11051f0e44887c2a1930b1c1d5479f90e61e7c11d50c785ba0822862c81b0fbe1d52861c19b039d430643f87e48e6f1cdc40d50bf90fa410a85ec2ad045142ee36a90b98dd221f4448888ea16f21cc3cf504d814a413403350b5a1160be2824c2ad209120a6448882890ff220443f50b38ebe0292858c4c10b1d226e44e889b207942be24f80c2a15b12ac2af50ab80ae068c18b812e8f47029483287a28f4322243d050a983b6173c112479790f21e5a853c789214b21e43a350a1846e4282851c2f7211740ec36a47518ea2422c16750a1807201923e1c7c305ed427e44587509f2f413c16747418d4e1ba47cb88748e031d04380509d8e8240f284dc88b0f4542168428796a0f71d5c444874e8f2b032413082ce8e73200439bc0a50e721d82395c7950f361cac39b87430ffe41ea84cc75b01491cc605287570eb61cac39887430ff641ee83d8068a12f0f44052840f0eb6425643c87faa1271e6c41c87fea123076c110508f87ae1052846c0650006044a845c88b0f71422603f84990185421e84380a4a107420c052476790f21d9a843c767210b21e43ad50838eba3f3c0895081814a1d6c83fc7310ece046a83ec0a50ebe0b443dfc7370f7d41ee003840e8ec722243b150798076033409c907780ca41d6052904da09a1d0a839c2b900b20c54114477790da1dda838c43d0809415e82b8794a0df0624089506d91121e523b9c88b0ee541ae44487f6a0d302943ad90678e621fec206506591161d623c3d04d0f0d418e05582e2a0c303bc82fc0a50eb61cc43b38114a0bb03cc09747698ed221b43cc505b8226019482cc76320af22243a14fbb80fe3eea82ac7370f35414e44f885d91222172109c79b014a1cdc3af420b84160074109505183b6087a827c0a50f6e41364448756a097016415c904983ba08a236bc6b30dae1bfa823c01f00620822822c6ff0e83226c3a0888d911a1ba27c3c6b31f0d410e35986d48fab1c5c332870c8e7f1cfc3ea504183ce07a435746d78dae226a808c525202140fe092832ea07b1acc810503b90fa40e644887c28e7721fc39d87e507491b5e3a0887b0dad40de16083a4a06b03840e750258dd215d4812888ea067040417c50318d861c8419b86daa05f1acc36b502d9f7e00ca815c1df009a0832814c6bb0e01409e0db83a68fc31f843e6c89d0f994096448883ca04706d41d350218dba1c0280fc6b70da91f163e283a70e761f9280ec89b113a1f0280dc2f91f831ba47e087c4a03314ac80bc4d1202b0404809c2e705f140460d88572a01f0b9c806c21b06111dbe35f870c8e7b1cf43b7500b80a20832413c89d104d402606f82e2a00f0d6c1ae82f304ad40167fe86aea0071dfc800c8810f893ffe17082d901853ff6016802f0b5d3fee0f682b704ad3fe615982569fef15c443f8881107d3fd635d836f06113fce0f081df06bd3fc61ad835f1fdf01f40ef82b504ad3fb61c3835a9fd7136c07f4fe98dda1bd429681cd039606641e24fe781ee04327d4c3e31f513f9603f84a107c6118a7f1c14701e604327f0c10d005a083a7efc2cf0f2a22243db4fdd86ca0d7a7edc0ab015e157c36384e68faf22243eb4fd98e363f5e1b386f69fab02bc05f81ca9f933f242734fd380b61b2c2114fd18ffa3f3e43687689f9b108c2f2c5db0bca1aba7e5c07d06bd3f260cd86c70abd3f1e05a80bb00653f162de8fc38dd2212c7e0c88111253efe0f081e30d5d3ef636584e300b612842114fbb8946118a7dcc4ab01853ede35484e49f6b14cc2ba4833911220ca0e9c0a9016e073a0e6c1d3015607327d9c38719093ec635f86da9f5f02f40e74fad896e1fdc7d5c88910253ea603f84a108b5160e2c185810ded3e9e27284e30d963e927cfc07f07be3e7a7d2c49b00b610f41ee84229f47066c2be8fa1893a157a7cfc49908b53e7637483a5111e22443f14f9b8a3e1b8422686351f33140437488271f2f22744464f958dc218d422686169f271b542db8f9190fa212644888489f1f1ba43d8887311293e36370851f089a141a7c5c5f11ef53e2628e85029f0f1b5437f8f8590f63e0e44e889a9f0313ac36c4f7f8d6e1b5a7bec69b05ed3dee0f282b30461) (q (ReplayFast.packedGroup 6 0x47fe00d808c8b1b154428845878b1a1bb42c351fd829204ba8c2c29f03b642848c28742a2c7033c11b829f03b6458a8fdc52b09a147e629485410a2147de0ab812ea3eb032c0218471010d441e06f91068cf319e437b51558b5a45528f9c5eb0bde1aba8f8c5af0d5d47be06f81c8a3db02f40e451eb8a9216128f4c3e50d5d479e400840ca3cb01d415087a2a3c71e4c00a43c187820eec37b51e18936108a8efc6690e15477615780df076a0b8a82bc1d721ca415c10f51db887e108a8ecc4891085475e7e082faa3ab015c0d180c2a3a70edc37b51d18d8e1c642a4870ea39f10e403391cd8e9a206c25d5107832e441a6aec16b1ab9472e0d2812ea20f0ef488351c98fc20e928e3c66f0e15469e31f91a6a38b18fc8e1c65f0c5544e602b9138a383164c2dd51bf854642628dec0c1098d46ee27b815ca37315f40e751b78e361c328dac39f05da0d7a8d9c385018546c615781a722653ee60d38fb8a35f169431651ad87a210328d5c661018546a62e584229f730af47dc51a78b3e18b28d2c63f0c59468e3a187630519468617b90390fc60e928b3c04d22cd467e7df820ea33b04548cdcfcf0e65466624d84c68d1b1a3434386f6a32f037404651958422464e0188404a22f210c3b087431002445a8c8c43900d9445e88b8068a2d73fcc1044dab8906369c244848b1b5636b40d3916aa31f0624077907ea31b04c40e4518b804608228c4c5272279461e0ed91858f42091a8b1c25d006e458a8c1cfbf04214606254917f87ba108a888c0cf087244428b2c0cf052e096c8b2517d87a2103a8bdc3b1067945e6363870aa2ef190c1455175834645ce079812e851b0624077811485130a343798288a2e3204c25b516f8e120af41cf516d9f8616ea8b5c2bd018545a621f8fcca2cf171c1ee8404a2cb076401d91638486440c03251618c860a3a8afc0e1039544f637487e9074d44d61f086ae850f0134143808aa25b0634421512b80ca41648375111891612e2381c2bd0e060e7a7d8c7151f61443638c86c70a921c2a884c0650e8643fe3b18114a1eb0c24879c7cd0f8143be07084c6a1d71e647e7811aa1bf03cc86ec1490219427609c906e86631b3c199432986521aac1985093a126103a82dc49720b541ee038907a8e031b743804fcd80b63f32846c48d225941e60c190789f7b3ef4272502981a244427f0c48921193f2e14d90dc9f1301dc8774f8780ee44aa44ec49721e92266152910c912f123c84748958dba4272449c6dd1f0d224603d8fca911f01447f0488b80b644d2444c18321e522060c190de90f3121c87f487380e24422438c05104111b5e36e86d690df1b74814461b8dbe186a30bc6df0c2d186636f86188c2b1b7c30a46138dbe184a282c6e10a0914063708500810f01c4043424380ea090a0aec07302b9114e03b845288a301dc228424780ea091a22ac07708a91bf636e86fc8a0f1b8428345038dc2140a436c6e11f111bfe36e86fe848b01d41224865829644f242bc88110ad1f4644087d090972204425481d912220721edc89107b52036448880c8f5b22443d6477d91221df2397c8790e5d208643c88208f2321e43c84843911243aa394c8890e51201644488648fd7222440247e98fd61fa23e5c7eb0f951ed63f587b48f0b1fac3c2484190862102417c843105d204642188108f07210c3c1486190e6218242cc87310b1203e439880e909b21cc42646a7913a1a9a42dc89d10b5214e44e88528fbf1f7c438483b8fbe20ea412c7df1049206e3ef881a8feb1f7c3fa4839907221ba3c9c8390f25132e43684ca906f21b441b482390da208a3c5c86d0f151cb6445872c8fe3222c3f8478f91161e3a374c8990dd121d644b86e8903b223c37447ed912a1ba239ac8930dd11a9e43a86a68997207426543db8fda0f6a00ac73500291cce39980148e5f1cbc00a472d8e5a0052394c729002941be077906ea17b016485e515d8d821b6a7fdc07d1ff53fe603e8ff89fcf01447f3445b80fe116a048c07901213e2e02c8f8a84530164114445d80fe1172230c07f08c108c602c8230845b0164116422b80b208aa117c059045d095e03e82568847016c211412f80ae04ba046c0790119022e03c808a811f01e4047416580f60592869c14921a53dee02c8f7aa2b71c6437b515980ae065c0a5812ea2af16841f4505d832e015c0a3905ca2ab16ac01947478e8e21e43dd82d2a2a71f1c3d8c8730f61454611b90dca143033c850514f8e4616128a6c3670515452e14d80d307460b328a4c5170abd451e32f91458e2e1c423eec8390fb90f2e37686f507890f0e1e586ef0785202e3ef880a8ee322243b8514380f60684899514183fa3e4a89fc607067d44f602c8197063604ba89dc0590bc608aa89cc19701851d7620d84e6814b02943ae886d106e14e23d1c7a3048d13fe15b867489f713fc27d8740a26f1d74052513581c6126c061513381c644c624e80c2a0f741ec043512f889a2ac23fdc07521011d6e052875b10f21fec87d50fda0d61d0a3abc0a521fa1d5a896c0770e724402895c3d721dd421684280a4a0a30a7c828512981c64492893c7f9100f222c403512580fa0aac061445f80fe117a88ec0df2239448e052875711121d0c03480050425448616f80c2a23f037c0e5511d877a072288dc0a50eae1d6c44488790e86) (ReplayFast.packedGroup 6 0x43347104e3ba142019c0328439086a08e41148e8f1dda367602a85c7041d349e6ce8d271a6a05ac71c4d2780724a0421c80670e8638ec693816b1c494a06699816b1c6d38ee71d9280a51301540194e3b900a1d8c3d080e9022a027c05081891c764a24123865b03b6172c1188e18a513182c3088fe51c6941360ec825f048136766ce8d571b3632fc6cf8d911ad610e4038803709160a8c0c4904ca50f1c6438552858b4e4a0e36686aea503335c6ab816b1b6949fe14b81d904b6090a93ec46704c21d440434973894225ca843c183210e046293dc61506d208f41ac4285850a49e606d808aa4eb40043f2524f87022786176835893b7071429692749393086c76a49b98b2616da4d3c7210ded156629686f688fb14b4267417582ea493c3c1807100e605e40d4847d0ab226e44c9c52d216115663c1807300e2493c0bd8101105e15644f08077243a47ec4d34175a4f205d44ed89c9132549e6927855913c21b7443a5277856a0e7a938c63f0ded25ce1f1842288fb11f4080855913c201cc03b807124e226e44b9851b0a56269c90e88310f0a05ea935c36524d549d62c78589079a46c41e352738c921bda938c52d12e725cc267526f9096217a4b9c9930a4e25ca936c6450ded49ae32386f692e70fac0388077132625cc23f880f0ab2278436e87ec92e705d44e489da88fb11f44b952698e3a1bda933c0dd011520b617387cb05ed11f60ba89db0ab22784039807700e247ec4d384d10a3614b44c989b909624874416880f08fa272631c860113914946407847ea47f14cc28e857282eb05d443e9250a45318cc9154175a45227240ba8639132505d691f89b90a5a05d4268523f8a4a48fa932c6a30b6948fe2ac89e10dba2072914c9930c8a149c928887d247e48a44dc924b8a5a492a91fc55913c21b741b2923f103948a6928887d105205d4406855913c201cc03b8071245248744d3852b09aa0fac1ff8973132612c423d52638d9e13a2930c6cf0659497e1ff84d2a4bb0ffc26b50b18e4642c292dc52f0df94966173925786de0c2a92ac7ed10c21862929c52d09a149462ac904313c11eae42d87aa82eb05d4927c527132505d6080807300e205d40bd524b8e461bda0bac175134e040403980770efe492c3bd524d8d9e0494196524b904e400428392398d4a0be20bac175020248e2924c2511fb948e62ac89e10dba21d43c19238922314bc28941758c6205d44dc85290e461bdc1b28910a48f167c3134911922218f44c9523f8c7a244291ac36906b548663c1887482eb48d4080807300ee01c40ba817b0efe1e043bd887f101e209c90c85690a0a48fa7dac3eb099d2116367812509c905d691a810100e601c40ba855913c201dc03887810f0a203c4228fb5247f269c29584cf13260fac23d5235820215644f086dd00e601c491f84eb0ade25cc4c981750f0a1ba431c9234a48b0b9417c523f8ab2278435986d310fa1df4080923980e601c40bd521d8a66141290cc559205e27822acc7170ab1185e30b82f893af168c2d080328c2f1a6c3694559a43a275c30b8559137248e44d385290a8a4864289923f0e21487630b8559137248e44d385290a8a451c32f85130e161aa41aa86288c2f185c4168861243948e62ac89b90a9248e2890c2d7224148e630b882d10c2264c8bc80750c96197c7ca89d6a433185c4168861243a486431b9238a48719ac06146178ab226e42a4852d0c2e1612455d0c1074d185e2ac89b90a921b1c38586690cd61c3c29688ab00de13140618993033e149c2898617134d4876318921ca4831ed4137523f869a1bda911c6c70e1d438e1ff84ce92a721843f646178ab226e4296807300ee141429786c709c216147d284ce8ab3185c373855912a6488c3c187e7036a438c917c369074d438e30b86c70e1a197c4eb86351325156691786f50c2e1b9c36388ab00e601dc0388075070e1c3c386852f095648fc3bd88270a0a269c28585090ab2264c7158cf10c7a0adc90990e3122148fe37a86e700e601c40bc81a90792264c31e82dd122148be30b922f0d8e48fc4e486f706ca244431b89d70b3e197c314834b0e1948fe30b922f0c7648e6488923386ca1bda477c2510c51185e29288ef13ae1b7c363807700ea1ba4446878510b6185c325870d070e48944a948efa45e48cc91c895311de1bda91ec6e90d2a1b4a477c07100ea48941b2878112221ec413781f711dd48e691c89a70d8e0e1c91dc5530e1d48e6919922f0dee1b84374878524460d8c4a9523784a20d62919d23312a6488c3c2852b134e1b8437452358c062722919c6c7070e48c632f870ca45f18c4914921d0c7e216c4eb86df111948b60ef8256a45701dc03a921aa453148c4c95227a1721b4a912c525244701cc0389221836a05e290fc49d098a030a90cc07700ea192c32f9218a43b01dc03a86450c7e27244eb921b8b2a186290cc61713ad485e3ff909520aa42640058220a42b01dc2488842a42701e406c80c29deb006c1044ee9887210dc77a8ee924230374907c04f01194836028820ea41704c403384391b7546e607091b8a413034406380cf1a6544c620790fd00d13f460cd80e12261225e44b8fd102351f762d2862686f30a6c1d190b30fba0de2903c03d0856103c902d0fd00cd3c8e9018f29086e3c8a901c42b08623c9a900c52902ca))) (q (ReplayFast.packedGroup 6 0x6641d884a700b632ac1a983491f521ca60cc916f039e46e42a48e451c5a392c1cf861105720abc70f91631c6d17364208874869306646b440f1818e01c40cc84a700b632ac1d8916f031203bc08a87651f9e1dcc0ae84f71f5246e407883491a4e0a5415791371e5a12447984349806e031c0778189022a3f3c3a4806700e20d22078c0c7006e03bc0c481151f9e1d24033807101e20d2621c816b1b5236546d882a31a4503c601b80c701de062408a8fcf0e92019411c823702d6363c8668d8880d70664355814b09ce1394253805b007e32ac17f83b106a645bc0a6813101e20d24039818901de04543b2876b0ee620e43949213052a057427b8ce11a4601ac41280cf20be12442e68dae904b016c0cc84a724260abc14a8cab22de367c6c88d9b0922184466a8fa280d704c402d8199094e484c14a8d23055e04547e787490eda20943b59055007233a485085cd00d63cbc6698f249a470344242905e80d704c42bf83dd00b606642539213055e0a5465585cd1d463c0411a806b212210948d44ce98072016c0cc84a724260abc15c8295026204543b688250ece45bc6918cd319d234bc7698491213203442e68ece9a5f04547e78749019e417c0328067092208e421291671d2133a67648ce91ddd334e21b8cd29a473b4477e8ce9819e124482f4ce18d56052c27382ff03320ec427284a700b600fc655834901e206240778131022a1d943b9815d09ee05341a987290332129c02d8fa924260abc15c829500f204c40778189022a3f3c3a48073072e15fc0468fa3006a33a4067905f1b5642846708ef699d33b347508f2d01a24392670c0cf21423ba40334cd78c22091a66ac6f90cad32b63088656995701f415a80c28e5304c40778189022a3f3c3a4819922de073c8dc8549073e0ae41578729197e34d4699803901a210e40334729822a3f3c3a49209251600e485080671a4a10e4691434981e20bfc1d886ab0296139401f84e7029a0bcc1a482b904510d261a882ff03320d4c8b781310e5235a465582af06911ca61a8819906a645bc02d84a70262484c157857f011a00d40278cad0e51334e0e7856109e532b602d84a724260a5409880cf195a073c2b08cd3046e01943a187490f42208c66a81db048209640474cd59c5e389c21b84f299a7385c7118e1d1c16184411c9164995b35a47d4472980b6129c90982951c4a38646b58e391c66383c03a81db01d210dc11a806b0e861e84394824707a6182c6c98e349957339c6748cb519ee3394947918486930bfc695428781d203bc65a40f185fe06641d886ab0296139401f84e700b6129c0a680f1050e0d2466b82af1a4d0d26355814b09ce016c27284a70762066490982af069203448dc8de48b9b06648dc457f809a02321a4c14b0d56139c02d819909ca129c90982af00720ad46ec82b91b9a0a5401f813105ca0da41a98db5011a03ac0268349046a370a1a4c07503b632b4032874320da1ca484883cf0b36172c35e842306161f3c21f887707aa3782143c1991aae32cc157921281e30bfc0cc83b10d56052c272916f007e139c253814d02620b941b48d2f052a0ae415a8cd31aa632cc6aa8d63046e033c0e7857f0af60d241a986f71a9e0a1c03280f10e890a1e01d82871aa103c603a81db195601943a1906d2122172c35e85cd06161f3c43b80f10e5a0f3c1ea8423087e356a669c2ff007e052c35584e503320ec48b780cf06a60d44355814b09ce139409883b1033234bc14a82b919a6023401a8cd51bbe073c6ee85610afa376c21c848b239a365a66ac08d0262335435584e5006a013467087a5214a073c2be8d97a142019c6e984391ba93386123927f03b6370266ac6ab09ce1394098860b1b2602340478035009e013412c8cd51b9237440ec910299ab01d43088dd71b7a37d485081db01d60f4c396874499a7338466a8cd32142076c3a187a1048e182c3088cdb1b273f946b4c541039d34be1d88d2b8332349e1cf8549039d00fe355814b09ca139c0a681310762066417f80ad018a038406c80df073e1be42a9870906a20d4c1798d271a5600fc6598cd519ba338414b929309161d0c40286570c1618447f28cda807f34bc01f816b1b7100fe01f816b1b6500fe01f829704ba35a412287a5214a38ea6b4c25d0c163f9401f8e3b0e8a427c439846702d636da697cd611aaa357c21c829704ba00dc03387430f4209040ed82291aa534ae17f8d2b251601c46978d931ae636bc14b825d031203bc08a905f0eca124484d92911b4d34be0388dad1ad2365c0c480ef053a34ba6d6c071052e09746d68d75087200dc03387430e961d343d087bf103638c41148d669b5b0624077811520be1d942458485213636b4948c2450c163f92945ccbd19a232d46658075052e06240778d2f8916417a695c2ff01d24a2c9488d2f1a56339c14e848b00e6062482f529181d24a440c481151f9e1d24949c039214238ec1148d22a5230a5c6798cf7007238ec2458743100a195c947c60b0c223f94678528b85fe4a2c0b58e4b1c5a4a3c14e825d03b6440e850910304814a3e1148e1ea51700fc0748e3b0e861d2c3a687a10ec61efc40d8115013e06249408e3104524a2a718c237251a38c412e81db04814a3688882cf08ce09747d48e2aa517388c88884671f523872940ce2f04ba41341678e15046e) (q (ReplayFast.packedGroup 6 0x37e4779930925ce233c35886cf11524082077c05b004a005c0a68f651cfa101402b805b1bf2060c02c8ef30b8e3afc11a90e50e861d8c4448119001203bc18290791c863d7c14f83551e154c3e36586088e731ce420a530d81760094980530b8042005c086506183124182983c0b9016e4c1a1d6c3ad067d4c2636392e6a60f0eb41cf48a9860a0a944549086a60b1f0c43e530383fe18ec2de45c5804a005c2e28404a60318fc22e52ff8026001489852fd807a019c1fa87f10e894bee28e8700a5f310bc21a8f3aa5ef1d0c835840ca5eb49cc10752f380b610bc7bb52f180b6015c2178df9027239f2977d0e50e86087442151a185ce4682903c3d1240d3a2674482391d954bb671982f6a5d7438416752e980b2015c6ea81391cb94b9e02d805709cd4b963f883f2a5c7016c02b86c109cd4b869708139027e3562970cd7d026a36fa875d0eb04494b7e05b80a903954b7642085250ae14b6e1b7886f074a4b663f488a4a5af400441f52d584e60b8a969c38725a30d8c1e452cf85da0cca6f4c05b00ae37a409c8e6aa59b08dc11a8e9aa597084c964c01308293c4e02d82371e254b1e00b8023041d4b16286845aa5871d243fe842f22314b0682c8118a57f0a64109472b8e56088295ec2ed25770d941ad52b987a210a420652b783ae4ad61538220a56712dc87bd0f7102d4ac67e38422a55f12a421152ad8b4a18ba955c5e91b2d4aa638b91dea54f02bc05687090ce94a961ef845aa5471b2438652a1a08208a294fc4fd02b94a760c890b2a5370f9c3575299803a043294bc50f1f514a5614f8224a527063c08d528fa51e1e72948c2430f524a3e3ef86549c5738ac32a528d880601442e4528b836e4a0645586d8a4fb1abc927c4a50c3e0f9c22e4ecd8a9244348e8871924a636ec766858520ba0c8427084cf1f4a17ac357520b8fda2184309520986c6493a8edc025002e42c420251c380b208ac01480c2a35f21f442485b4a35319dc3b7518586c61bda8b4c66522cf1b1438551658d9e1aba881c63922053f5e3938fd6a2c716542da4de58d920e2c6f251278a2225cc274510387e216d285cc1991955213e408884ea14318f404287ed101e12027c8c6cf09c1140628e85330a013cc631d81f9058e09c2796c36f074d3c0602780909dfb01fc03e91ae9def040417d4eef8e6a400417b4ee98a5e15d2769c4eb1be314949134cdd8d7a16643a047d58d8a1f5266ccdf119ba119466c4df188ce11ac6f84ecf805208a2766c5490d8e13926e1c63f1b85265e31e89969d93207443e86d89adb35f46b68169198138762948e1c9d231adc85d4e4b90fa1b5248ac07f00fa2452724c2f91c8f1f2c44386d2922b18e431a890f234e2452722d00105f138ee2938521130938de03c801900fa00a410782909c6b16dc719c84d0f8d37761b3807900fa0b746ee4e3185ce041417c475d8d961d72717c085089a3452715c8392165388e6bc81691971387e29481ca9c3b01fc03d85450a29265e03f807d0c6e18ec4cb4e19889a184a70bc6c109a645a42734e0f80fe01ec29585169c17113430c4df5806e01926f2c71b0e1d17662ec86ae9bc314bc4374ddf8e3a45726eec647051d376e3f6884d0b69376637a86ed0796052c1e44dd790c218526e9c59d0d5d37464a98614932f265c8d3898e9b9b01fc03d8dc98aa614626e1c07f00fa470a6e0c6b7061636f6369873f110d36ee2a485889b7300dc03390cb10e533ce0b6816719e536de1b382dd079936d637a83cc9b67197c3494db18d821c8639086da9a0b05ac6824daf8c7242ea6d6c2b303ca08aa6d5c2ad1b2d36a609284cf09ca139c2538d929b3f40e440e826705f907ae0f581ed0d5d366e03a82972165365e0ee822a9b2b12341eb8415224e11526c9c3dd23b5364606f83bd05c535ae24883d70b9e10526b4c5cf0825358e03b848f1085358609e81189abf159c29e4d5d8d721bfa6adc0df1aaf06640614d5581be354e0cd80c29aa33d0421a8f509137226c43d4d4f9f221b52394c0570e5134ce2ca85ba9a5f32ac061807b06bd34ae23384651989334e66983449a4f0fc42268f6a9a4742e47bf4cd38d8206646694ce9a40a1032670cccd027a32ca66ac45b0c5d334e0e8871f104b0cf436d472980b6138a1a4c4a90e1503c607080d9199500fe1d882ff007e0cf2035c04124f900fe355814b09ce0bfc0cc83b109ca45bc01f814d00d60d247d48131006e031c0788729104a35742338cd300ce10e40b58d6099a71d3440d80c702d6073c6b08d630ac210e424584b6904b0bfc01f806b01e21ca4355814b09ca06641d8814b029a46e40b58d5e8e531aac0a584e703320ec427284a700b632ac1a983491f5204c4394814b03320ec435584e506a636ec8b78dbd09ce0d247d48db7018e00dc90584670e9a335440d82af222236d2078c06b018e00dc0cc86ab0296139c27284a700b600fc65582ff07620d4c0a6813101e220946698467090a335414a82b9055e33843a1874b0e9a1e843df881b039e158425b8439250238e2670c06500ce10e471c82371c4133561d886ab029634ac2724cd381e2031c01b8199076245bc253805b19560d4c1a48fa91c92391c21c80670e961d343df881b1a4e38ac15180c705720abc70e8e35046e4a32412c2ff02620534355814b09ca139c01f806b01e2) (ReplayFast.packedGroup 6 0x1a4a228c3d308ca11427b7c39f06c60d7a7b3c5e1255d3a260f28ff89bab3a2411b8dd49ec3128c287855e9ebf03e48554f598c8e0b8a70fce1f02c93d5600f810c9e8f03cc18991fc9e77068c1cf4f2b83ba08c2794c25105153c7e3549041055a08aa789d0d702b93c2621984710086121c1e892b925ca1fe2782c6390b693b9635a8593235e1b5223dc52308f51d0617387409d9718e47c94ec38b9e4ad23c8c7530f22080a740c1d7262539ce3a889268b9b17342bb4e658a1e0592720c1831c8137a610485c89a4301c403b8d2099eb05b40b38cf4817302e40808de91cc702ec05b805b00ae138c8fd93090abd397608084d29c83034c82f4e3982021342710c7170ded37e60c180e981d204526fbc191022937b692984c69bd302e46f3c10124a5375611a8e9e9b97005c8c5472d80ea076c3964d8d85fe0462692c3051101337e36584e8924f098404343bf877e474a476c83b0a71234e3e582fc917f1aac27448ad886210dc79d40b9817214bc39448a9819e08dc14c88039086417c3a1800300c90eb62178f5081df10e47a140b9917e249c39180b9085e10ac218880301de1a441d64803899a3dbc2bc8f6c81df02e4218842f117e249c39180ef075b4c9c7a840ef917e249c05c83ad086210ac391805900ae200c2c480ef1cee3d046f98eed2406033409c8183110208dc14c910f05fe3d749838709069a0d2c7b88e411e1212542e780730817076c10940ef917e249c05c8431075a016402b802301de379c6ea9323046e372c1b2932119be098446940ef917e249c05c84311006016401180ef1da2399499180cd02723a9487287430f420d9402c8ed1264234d40b48e39069e3c0c14f904c81df22fc49380b90862200c07780590046033c2058e5d25d24c8c0c18e8f007608e403287490f1606e41d18ee506ca0d349908e2102d23492401c57d26163d52205c0b9046e0a6420545c58c7607fc17e843b9c6616f2205c431084a009400b84050cfa17dc2e388ed114e102c2e78e8120f23b0a1d6c7230d1a10c4215842f084a17147b640b9917e249c391805b00ae008c05c8d8d075a10dc21c8f631e8637dc2669323027a163c75e814d11510eb602d8f451eea10d49948f6486070a7c84840b980ae016c1d68df9124e22fc7a3857d1cfa04e406680591de603bc1818f65007a02e403282370d223c8a05cc05700b637e42be8e7d030604e406680591de602ec05c80b7004a1d0c3a4878b03720e843488f29053222041d182ff1ebe0e7c8b785451ef2485422d8f728607015c02d83ad1bf2249c45f8f470afa39f402c8ef3095a0fac21d880320721a441818f28875b249c45f8f470afa015c1d681551bd23c4c4564de3846a415a1d6c437124e22fc7a3857d0af21c8c1d68de31bda476c2fb8601068e0cfc6d4c6cf1b5137b6067867d0afa15e405d805b00b2015c0128e731bda3b9c7b4813911020c1411b8299264a1a3417f8f591a824c1c01b85450696019422d8f050e863d8430891869bc71a1c8c243ad8cfa1a4402d805900ae008c7918ecb1bc6398c795868d2646476c09e80cd03060a9c74f8601046a415c88782ff075a3c7a7a3c72300b63ddc7a384371ece133498585889137226c8215329899a4c9e985858e8b8b171437b530b829a4c2a3c7c203059e1e3c3dc53258152005c04653218152005c045531384664afa979c13b030606e2967d08b20253bc6176835a9c0b39bc6d2c42f1cd5368e11a8eac9b331b3c96749c38d360be2493c0ef25c626f498492e713861b3c821892710fa363e81c90129b1b016c02c8ef31b1310e477848bfa4a603bc45f8d8900b636346d2843924a64bca6c6d2531b1935c66b88d8102d2331a6c6c0ef1b12016c02c8d8d0d22363c6cc4d8981de109492993131b11363e11b88e69b1310ac2178d891b4522fe45f806311cd36266c78e051b11363e02c8d8f046a239a98fc6cb09cd4c6e36986a710f503be2b080eea5bb1ff484a8fcf2132002408a52c78b2a18cc2db48f58d52139a470c68f0dee0edc1a340ef81de238421892dd11e90c0e440830305f12766152910e91eb2384218842b258e03bc971805900464c7c4ec931b264223d4991c5c724194c867b6867d1ee14c7e02c80230bee483447ac8f5263b4c7411a82391df61a44768531d9d1e3b0411b86911d494c6e2188425017602a402c85cf098e3bea470d2e3017602dc02d805711c213ac271930925ce157c4f486cf0a4a14ac36e893720261f043e58f830dd221bc318836f262e255a470c0ef25c6016c02c8f751de61a44794823711c14c6636592e6a62f1c948c25315a0720bf2963c0ef084a02ec054805b258e131c6d252c781de109421584312626368c98a9317258e362298bc0591b1e08d497188e0a62b01646c792e30b8e362411a88e191ea238436c85231fed4c4e05d80a9098d4c4665b818319654b7636c92dd11094bc62158f3e9e27016c02c8ed90d223c4a077c05b085e03bc21c8f449c0b171c9634d01a5e238140b58d00a5e305b40b38ceea5bf1d8c08940ef887203bc09892df25e103be21c80ef26224bce05d805b00ae4bcc0a791fb1f914c4625888bc9e171acc37e48a9846a22b2077c435087210bc25784b5084a4b8c07788c90db221ec4428f83108222a4721c5250ae5233e18282a5210d22a602d805900ae)))) (q (q (ReplayFast.packedGroup 6 0xd7a993c35906ba1aac99353dd8d661ae464353db9fba0d640cf8164a7b307f49ea53d7a60a410a9eac6df0b2a18cc9e9cfc30b6d4c161739304a4171b7c2ca863324154f46039807102ea36b42e78ce4a79f16749e6c6cb0d5d4c8699084e2a79706d40d78a5aa7934df43694d1180fe00cc0868d10a78f13ac2778a3ca78b02fc1cf53c180fe4f0426753c38d8e1aba9e0c3df006603d426853bf90be212c8b153bd81ea04329ddc71724454ee638a933ca76f02e44bc493f817224fa9abc36f26ad25d605c8974a76b040499f53b3817e04ba9d8c2e705f54e8e01293a2a75f1c7c37b53ad847a4cda90dc63324354eae99b8c8ea7534cdc63150cfa19e1b4a9d3c6a505ed4e9635d836f0dfd4e8e05d8462a7370e549cd53a18d9613829cfc6cb0be9392e36f85990d6a21dc725539d8d8213829cdc6c90e25397e4469255104e397a9a9d35311414e6608f8032a72f0dc483d5395865a4e4e0ce80f902c94e460f883eb0b914e3e98286d8a71b1f14809538b8dba42fa9c4c6b3270f4cac42f5385903a1cd443e90011387270c36a5383836a05f29c0d00105f93c6e3e082f69e2f3c5c730856b1e354dfe2cc9254a6fb4c5443e537b8d8e4aa29bcc03326ef0bd435753758c9a1b5a9b9c12b01fd4dc60fe8aeca6d34da4640536f836a4db6809927507554dae1a8870ea6d314cc636536781ae1d5a9b2c1b50756430436a53638c662f6a9b0c01f041d4d7e391858aa6bb1664326861aa6b7077c2e453598f960be29abc8ab1efd4d5610385c8a6a721fc8215351832a030a9a7c2dd1ee54d3639a900120254d2e02a8292a17f207485f52558dbe49529a4c6c10d5d4d1e34785c705254d160d88a2ea687400c17e5341841e0a4a99fc1b502ed1e7e10d879ea67b1afc387533b832a073a99cc1df041d4cde36f86330b2a4952997c6dd0d66489a993c19d09d14c4e0da85cca567034495952ff8a4e4282945c4ef251547de0d291f6a3cb062c8f2509181a24242961c0d125854ad606b82d29abf12246af48978322225a94fc2a106fd4236068908ca4cf1ab497f4e1f832a387a794c6431e51249e0208926a3531c748d45247831a4a7a6b4c4951ad1356e1578d5a9b771c646dd521d8a3a4872920c2a104813f8606a8fe09f97034c7e54f8989223e227c3c48d1f0d22760c9889ca1530a8c854522b83ce4ad282bc05520ad114624284509ec306847b051b983423992731d2531cc536de3928db69a6718cc699472186761c82766c6c71d9945be1b7886ea2d3069c8b74ffb833646e2439c0c710e53fb61b18fec9e3f1c6c9894f0f8c82491a786c5dd1e3d3c1e38f915c922b18f448a4eff8e2e45a2750c33b1b6138a602591969c1b18847fd476f8e2a1dba68dc08d009e389a045c63f1c52022c03880770c8e191468d820b1a29346e32286471c19345e22e8d1187be1352045c08b1c5201c403a86470c8a082c7068d0a8117191c37986f11a1a1a340454d0d803a007c12b80c108b9022e04586471d1219147148093013a026c03882570422030415b82ab08ba0f8c7068d171a2634746848d0d085e173c11b872a8117022c3238e891c521bac03980710062077c22e84a509423a8468b8d131a3a346c6718d09085e0d542e787111a2205d437d85ff12fd3a863228e0c9c5b173c3954e2981163a8471680dd01b202b432386451c51397e35085069c53024c000807700ea3c04048801d009a095c7878e971e0e3c3472f8e29086a43dc7f04ea19c5a02bc22e801f0c8e0242716c647011d38367068e2983fa07dc4864e2780961352698c6f10dd61612690c0ad015e095c018845c81174c9c378863100ee01c403a808b266e19144e581ff04de1ebc3d99001102211fc1f5932e811718c403880750dbe022c6908d3103e21ba4920922a9a631a2403a80771d2e19143238eff04723832690c08b0c8e3a2471380ad04ae00740ef86890c8a01dc03880911a4234c468a4e278c8e3a240458645011e1a24105807100ee345469086451a6334c41198e0c9c4b12ac15b80c29c1b23ac0ff88d4850b08d411b8ea08117191432386df0de618c4049800d00020274039807700e201d4251845d08be00c400f83df07ce0f8c28782110116339c7068e271c52499c1428e2d1c4a109c11c80690e8641ac207859924a9022e03980711d12095c05682b5056e022c1ad8cf719de339435585cf0bea05d2915d3270de218c403b80710c8e1914486922b10c620447da847ea66f191c48953358dba1b844d753338d560d62998c1ff04dd4cbe26a932d82020bf2995c87f0da94ca60ee8228a64f1914993426d9f1e09b2993c98d0c8e18c40388075120a18fc0ff899504de1eac915532585da0caa991c1fd11a94c867c8905ca6270e2c951530b83f218ec4dc5309855a08ba983c02d0036083a88dd11b0002003467451b78d8e46da97fc35b06c20d947fd52e9803600bc20252b5862208b294ac6f109a148560ee822ca407003420651fda0b2019a669c3b119a5476e1e88410a3a70374047514b84b6452a395d2ff0e5546be25581a70e12157a8c5c1db2529461e363855309c138262a985129a0b1c643874cf599ea341470450e581c6037c2c34ff186be09cc7f850d78d9e136c1975091887215bc25d505784e641362e381df04193fe635791351eef16a40194f738e4a) (q (ReplayFast.packedGroup 6 0x16a405794a11f8d15b636f888d10b64eac99b935d24aa321c2c892828acb191c9f988950aca252436f852b0aca502c556851302c2111c1b2864724661c5ca05856d27c61b7c39a920b266e4004325864d047a501ca0283590d561ab4179947d202e2d8a556d3fb16c1274e9da87348adb1b7c5f58b690e6a0b9c8008aad05ed1596323852b24661c5c9f989d31a2e1494359852716fa0b9c5e6816f2169158e1b785650ada158c1d392d910dd15961b78f7f26ae21ec2b28f8310dd2f7629294a893a7191c29592330e2e4fcc1b2851302c2056436f844713a62f7431993370e6a08f4800940523f60d64080924497bb1b7c5ee9403172a4fee39a82e7276b400417c8e39820247ea5eec6df036a2f345bf863510ea1e0c9da91fa979b14ac71c938c93a74f8c323852b24661c5c9f983650a26058436f844728ee1cd4800887f13a6482c99b93f90c9608f4a03940506b21aac35682f3283251f463f49d3a02e2e9244ac64727e6274c44a89498a4a149c5e14895888e0d94323852b24661c5c4e98bcd05da4fcc9f7807f27f622544a4920b266e193411e94a317b92256295864713a648cc38b8bcd0a564fbc9fd940b05da0d9428981590dbe111c43a93370f0608f41ac8369112a4cbc2b491fb020205da9fdd40b05da14ac1b286df00fe111c4a6888d10b650a45f286cd27ca1abc22e85910b5202bc92a80331a3608f4a4f4bcd979a2fac2938aad27a9274e323852b24661c5c9f9851302b24fbc4e986b327f61b9c29294a90b2a45042938ac0a953149c61c53fb8a560d949f786df27f6500c39a9001099e47ec1ef810100a6117417e8fc7015e07c412694a79a360a429ffc6cd1ff14fee295851302b24fbc176852b06ca01fc0da93fb0d9a4f94357845d0b5202ec05780331a36527414982c107561f8c3be93fd9c724cfa9fdc2ed06ca4fec9fe9164a7f70bb412693fb22c9274e4e98d178a4a149c62049d3a8ee0bb41b286df088e1cd440e90010fc6274c99b823d06b20da41d282c105160a3c0f88d1b05fa02bc0808d1693a751dc36f881d0fc621d43c186e905da0d9403f844713a631e49ff933f244206d411e810101020eaca3384d505821b349a58ff8a94b06d479654a38d9a4f94357845d0b5202bc01994a19a36527e148949d8a5648d602a805109a940f6299882b1142487481e81592469526e3228de8a9330dbc7ce549785da1b0c3575495a00250da9add35b04ad524631b9490a69f191422f8461093212949a78de8a92702fc0b254918a66414aa47c647269d5236160873b8e761b529c4d3892851522e35a90baa70f1acc3199387285152261768360a3430dbc8d04d4f8c66353c8b154878d9651f2a42c6352715414ea14905328e9520e31d881ca90307fc0fe8a76a8e71c5c1b183870e224f7c252866b28e6118aa3fcfc322c551f611485f4a6b7168c9ad4f7d8f963df2a3dc49908bd51e642587e4a8ef18d43198c4893c30da44f054758c9a1ae437e531b85ce4c6aa39c03104ad51c60da938ca8df05ac23f546d810a05f2a35c02d04ad51a63779420a8cf4cdc624937f191146d60b291b506b9519642f884b1371518e43e81052629518698686470de61bac03f871127be12943358d210185517e11e9208a8bb07f45444d0d8d9a01fc9048d0d03d64f94019485390a621eaa2dce09069a1c3aa2cc5930d6a3e4aa2bc84d13711a9e17386bd0d4d51561b490369c6721f481c82f70d463e4a2e6ce3305f906de0db85cca8a7037c8f682e2a60b4c147bf5451a4ea0bf2a27c3eb22c5513635f870aa89738d4a1b544985ce511ea2387c705ed511e2ca884d0b6d51160ff86bd1f2550ae6f4942a909f11fc42785baa85750ac22e5443809a0242a20c6df217d50fe0ff93d4a87b18d4a17543b838a1622a1cc1ff286f0b9c17b543583fe1b74469c8d30dd150ce5ab9429169d50c636f8b2b18a6312c31b942f8fda2184a14542d86c6269aa11c633284537a6018801f1bd150ae06080af284150a62cc864d0c25509e042847e905b20b437451d7965231445c181ff0dba0b9c8eb542586c60bb41c0835a968f2d1c31d863916512d1e5a3863d1889508e31b86351649508617193f0a83f3e3c137541d810a21d4408847e9bd30f9c1ef8de8a83702e448f5405a80e50141cf5419a7fe1ba29fac2e727e9505e0da913ca82b18cc85f53ff8f961fa41b281b507520eac17282c127fe0bdaa09c36f2279504671982faa81f07f45554aad83fa2ab2a06c2c10515502e31a93338c662f12993cf91264e13841cf9332a8131a6c36a5407815a030416b845d051e007c04654058e4a0b749f8828b051e11740268031011a02b406e934f21e219d29c6c36f27190ea63c287e9036a0d947ee835902b20da491083a901020b0414754038c6a18cc61c54018c6a18cc62353ff83e20a2a9fec3e727f6117400e81e3015e023414853fb87ce16ba9fcc6b50da94fde35a92cea7eb07c417b4d87836a489c369887d110a1df4420922108ea15da6bbcd771b0e05a466853f38e4614a491953f18932129434953ef82c6144a9f6c1fd137136be36e86b31b5d3fb63558feca7d7020414953e98c723b929f3c3950d921c3a9bfc63526fd4f961769284a7c70f8c250845ca36b05948da53dfa6661c3a993d3df264d4f86176839306b14f7e0cf81a3117e) (ReplayFast.packedGroup 6 0x344422393a3236a08f4a07933728024ea49d58c4718ee502c299943ca81f159422f84a5093249449bfd48f017e118401780c106ca46d432383df07ce1724139940f0d2549462b28d1108c200bc22f80bf02ca4e8ca4d94010062030412b83e7094a3f94223925106c648249bf94450dbe1fb4430943f286551865c88bd706de31c2a27c1ff105951166318c8f18ee2d24a488c86a8831b342d486aea863318c28e8c76a85307fc0fe8a86a74714942908c5aa6ff491435585f528fa3a2415c835ca48b0d7c1ad82b504ad34462b293a3248a117c2308499094a00c4017801f291e3444a39937e9a2314b49af81c51a214fce355903ca70f50a428e8523186d4dfe9a7845f09321294a4784610062030412b83e7005e02fc1b18fe502ca50941af86ab28fa4dfc24c84a5291e508c36f8447286250fc9f993d5270e07f454154318e6a21fc82186d50d6a32229bfd42317ba16549bf54299882147c62e53e5896215c29d6c1ff14f94e2631b8b30a48b159422392450c66165422f8461018202fc9c4802f02ca4f941b2940b25521aac9d68fdca81746d411e9254a7cb1594986537f8a4214945978b89288a315a922c5651fca111c22f8461017e129401783e707be0594986864706ca4e2492293e50e2e3bfc954914527e21aac358836905823f747f8823d0b921cec5e2937f17c949162969244a7cb02fc060802f06ca46d411e93890c8e0f7c1f384a5088e50a426786ed27e20b049f286b328624d945e88bc5281614cc92a943d8d423e6aa18d40328814f96018946727ca521aa14c6470b9209cc9f8940f8dda133a9c4c51b0a42149c292924518594c36230802f08be02fc0b283df0062030412b925125521aac1af86f5099d4946230803108be030412b802f017e02bc8da86f328d134c63568358979b0bb48b24aff8e4651ec2c249e18a4e2da22b2c9e10a56159498b86470c621b7c2238aff179a16546988735266e08f49048b0305ce2a1c0fe8d0c9a6315944f08bcd15fe50fa686d00110960bec44a85ba979b2bfc29593170c8a191c31886df088e2d246238085099e1fb41f5925095ff14ac98b864516c634c49a349e18aca27849c4852b262e191498686470c62144c0ac93ef0dbe111c35987ed0dd2203c3c2941915fe34345e68595287e450453a4bcd95fa2f345bf4aff8dbe4c5c31894190fda2184a1486e90f0a203c3228647281e4cdc11e9209287e2bfaa0cc7352002405aa07cc43179a2d129c4c52b0a26058498b8aad0c8a4c34323863102b24fbc36f84472712503c6868595287e2c1435b91411511503e98b86470c624fcaa03c10102f54fce36f873510fe50fc9fc8b50a71331245b48b4aa68f14ac26791fb25070f7c77bc05308092786295851302c24c5c5568645261a191c318872527de27842958ef69a6313046984ef7899e0f7c77b845c93c3149429389e118812ab61c3946093c32f742928527164607fc22389e1187634345be82e705ee1f1c426928293c35194a1445658a56144c0ac8565271200949f98aad0c8a48cc38b85f7088e503c4f08bcb0c6a501a4f0c64524661c5c2fb83650dbe111c9a387810ef61e144308f830dd218d46298c4b0c9a4d749d28d5d047a27845c2540f8dbe30fc63e943d19092ab632286df088e50ac38b85f7286218d443a888d0f06216c5569433280e50360429220a80f2fb436f942f17e54e5e2928be0a71315949cb852b0a2600943228447280e4e24a1554078c8a14ac2239233271317dc38b8d170dce149c29293891875391691387350d363912a02c52b099d4e5e2b286df272e270a9e0c2052781270e39a900110fe47ec08089c2a783093414853978a56144c32286350c6e4e5c4a18b0706ca133c20183df27821174102824d015e529a9cbc6370c6a14ac28980250c8a0564a02942b16461c5c596939721c62c42a02c6350c8a14ac9f7844706ca48cc2fb8717189a50146208c3b0daa193431a887d10f621747c1935d274a357411e89e116f950162fb8717189a14ac2898159268e1dfc800887f0da613ac26791fb08060ffc080810d202621145b54c4d8d661ad462653478c8a488499f808102024d1c26a53f3804a2d8a9abc527188d15969ab856527e54ff635b92cea7f707dc56c53f38a56144c0128bdd0a4e149459181ff23f64a0c9dac1010b994e3e7c9869b271d4e5e2758535836a1acc369887d110a221c3be88410fd24cfc91085730aee408c08384890a6a032c9cb53578aca111c36f852b0a260564a11802526ae4ed439a884b099e0faca408d32a76b2f145858b6990ea02143c1881116d14d5ea1186df0e6a21d4425878310224d5c941d4230a564a0a9abc52b0a260564223935718722f3459d53578a56144c0ac93fca507513c2674025a48a11740188025003e4f02922c7231def12642c24bcd810a2da623f817b112b0fac08084d48adb38d417e45658c8e14ac919871727e6144c0ac93ef0dbe111c2b2940116c615b45f98be90b2a495439a920b047a4004425864d281e2fb4699889507d62d9c26a82e71ded2d8e2938525187d15b6a00852b06ca111c2b68b630dbe321463b8b9b266e20b41b7823d03e250347ce4b63a8021b7c43a878327f915b636f9401111a216c374844705da15b411e889507522ab6642942918f9225617683650a561b349f286af08ba))) (q (ReplayFast.packedGroup 6 0xe92772c3eb1dc954162a48efea3d71c648f55503a9aa09c2a80c3970cd61c32a15c39728560d62a7fc725079150460ff94111a6513a6a6184e8a9fb147c61e540b8dbe147ca0545658aca16da7bbc6cb0d5e169e2d38f76a32b01548ca54fb8c7653ea976c3eb25da34caa7dc1ff0e6a5376425900105fa0bdc08086a329ba1352a7cc631262d53de02a9182a9eb0da489e54f382620d12a78d425174553be31d863316a553b62998a56a9d71c5c38754e98e2e1c32a73c55b0e15539638b92a2a77f4efca6c54e38dc2348a98dc6b7263551760ff945ca75b07f49d6549583fe5252a70c1ff058e09aaa6fc69910d953761f585baa9b745bc80ed01d286d53662ca8614a64f07fc993826ea89307f4a2454d78d721c02a3fc6df28fd4c0e0ff930304de53563da8850a9a71b8436f8b34a4eb1b8436f8c609baf1fb42ca8dd6a04f409c93a82f8a9a3086c2e9533d8e2a1dbc255933c9ddf07fc77754cf9c6a0bdaa66d43703ee2ad2a1ec1f7158511e62b38478a8471afca1e4b47a8462d1aa65c33d22b9532627284e7094e157aa63c0bf098d531632583690edd530e251845ea9831b8436f8c32a97f07dc56b54bd9d1252ee18a8358a4ef0d7c93b835aa973207444f86fca7670e1c9d954b78dba1b7c64b54b589461172a59c88310b2174aa58c1df288952be19a924ca95b14bc38754ab8d8e503a7fbcff70da552a60928330a94f4824744938187024e02986c6df261948f691e87cb05ee1a7c34d9226a947528c31a86371645528e61e863d167d528617386b706113e9e82e8fa6a93f0b1c1d248b7817222daa48d43306b1521e35986b70d6a2eaaa3bc35b06ba01f4a19547380f601f41ae543385e60bd401953b386ba0d6c03e86ab286513a67f2845f276613a27f6cfed281d519e1b4870ea8cb1b8436f8c6ca89f1b8436f8bd4a89b1b8436f8b8ea47b221c91e54458556095aa1ec715104950ce38d8387200e0d74a15c2b70e1938361ac8e0d0d5d503e38d83870e1d502e44688271f1938863228e20a7830f7c22e523985e6168c3574b5596aa18d431b8b2c96ab2d5431e8c50836f13b40db4503a472140a93dc5990c9a49ec6ae53a9a75218d431b8b2aa7532d4c31e8c4ea7031b3c99250338d4a40ca9bfc64524d14dee0fb82f6a6e3168c2ce92b0a06740cc26a532d83e2428a3e1cfbf04111bfe17386ff0f86227a993d3810f5d4c3636e86e118dd475e176839506b54286176839506b13fe60fb94369f8f2074765c7e3075539160da89c302f937a601982f31ff136be13082fc9b0f0f7c2304d0d8e2a5132641c15928492da635986b7175d2bfe72286950d3e39222d9ce332085159634d92ec804b009457f80251fca15946c385b31a1a2ab49ce846107ce322c6368c4f0c721b8439a9001179a2eb49b894368b67361c012845f16d21594641937b0aca009455685b318de31846d78c328b6715940128aad08c20f9c37085b318a2323431c90bb0d621adc35782ed175d16ce012845f094a12642b28447155a523c1b28de90b662f2431c8be68b6714cc821889b10fa21fc1b78849207220a481e850105ca0bb435082f717422e0c2d98f049bd31acc37090ba9907316463a8c3d0dc218e428f90bb0d621acc9548c829b0f2da4012846108be361c1ef864707ce172405f871725524fc435582731bd1361e22f84a509324dfa68dd37d0db134369ce8c8096d30094230803108be00bc05f8fe516d20d8c0b2924517e31aac2704b69804a4c32556c5230a3a30ca23fc3690e750096295847f004a144a4bace3114c914d60d8817688ff4ea42b285350a56144c0b09317155a191c3188159088e25d423f8c4f192e2d4c5b186dd16d1278699691fa88ff14ac2898161262e2ab432286470c624f8c0ac84470a4a27848fd84cf02020fac5f8847f0dba21d43c1881102ee15bc23c4bf1988a3e448eb49e18a564c5c32286470c62111c4f0932f08ff2d54646808503fe2fc408084d507d611fc427880f0d3a1fb25f8c17b05f71dfc3c290010dd21a7c17d49e1a65e314229ac5650a5614d438b93e717e249ac77f852b0a2605645a389e11916313c5f78c8116a62d8c6488bad03fe50342c982e71a1a1dfa4f0ceff1a362d1c295851302b2278268dcc3d18ea2cfc63d81ff0b261ad47654bf18c8a48cca1545358a6a0d949f1852b27de47ec267805307be11740608fc7049a4c9a29ac4470aca14ac289815927de14d45a3897513c347ec080852513864cfc0bd8bc9010a2c324e1c77f0f0a4004374869f05f125d66418c3d167e1b744f045358a5601fc322940507be0ffc201845d12ea00cc0578d1b0a6a0d949e04535a80a0ffc4ba83df00fe100c01985a305e61abc35883eb0a6a313c64b8c8116a6309c5b18d868a6b502c5f8853509d630a45fe8b1b0dba148c4e14bf197922c345dd8bf10a4a361e25886dd214114d6369887d0efa149429a8d87281a1b745aa45358a4a14d4628540b990630f459f86dd0a4e270e31e89c2a67f149499f536d836a0b1c9b653ab8c76513a29ac6b3036a4cbc369887d110e1df43f492210756099429a45658aca4ea69f1939ca4a307fc0fe8a7e9a2304140d7938c8acb15946888aff8a5a2bfa688c56508be4dec6884de9805e19146f481651fb934462b2845f094a1264928948f06ca118401780bf0182) (q (ReplayFast.packedGroup 6 0x8ac18e9040abeb00b408655f380561012a8dd51b021957c67df920ca1bb03cc02990dcabdf128c28792a4abdb128c95255eb83ca44eaaf4c4f702c9579e1f08404abcb4384166478785361e1aaf1c5dd0d5d578611c8064abbf1d24aeec82309e5576e01b8066a78312649e055d98e4e575e296858eabab0214509421180aa00cc1fe8210aba701d40398ce6aba3170c108504f853a413c95a47558fea1d527d0c1a51f41573e0f282b304512f8e90b840f14c700340098212946b298c5f181b11469298e0da81af14c557367868dab0b9157061ef94b48ae3125c24585709b1f19046c7514d8c8e45328cdd19b2b81572e29485450a25572615d822e9c6714ac70445659c661a5c2b24e339c661b52ae3c0cf25d601a2ae2c4850971084602a8210a29f14b4260914eab87144c28b83e729695706184830d031e0452adfc6c70e16154cadec4a308b556ee35584e4ab734fc43308626871306ec1c483c2ab6f116428855b58c96523aad9c527271526ce2ca884d10c226cc2db54ff86ce0b74a7f55b180aa34d2ad7c647262d56b602b947701f200caaa4c6bb2a9156ae31894010c4e56a664595a78c72313aad2cfd109361382ad1d0410459235e03e80790512235aad0c5e91b25567e24992b8ab3b01f415980c2a95b12341eb840ca83303e48dc53f7832e052c0e553538322046a8a0c3d108520fca731c0dd0932023400f845a9b1f167c31449df8cbe18a24e6c52b0a25271e3238fd8937b0da4a564999819e01a24c8c74900cd261e2d288ee92e3363c44f40bb8d8202ec0e98021002e1b3c4c38057067e05524b1c8411b41257e22386269203188c22e48c3a7d2230a05dc9010d821b3c49b82e711ce1b1c4f486dd017602dc9db87291cc626642af81010a4650141ff89cd0c72406a480c6c70d961b3c47380bb016e02e448089df126225c436e87291322157c29194050a560ffc4e386392831240636380b9137a25f447380bb0152131c4af852327ee24041b391410c621c94a4786f70c9614ac9a9853312c5450636786c7137a02e4473897d123e148c36e9419017602dc2959140a7ef18f49c549bd8d8e1b3c05d80b70e52398c2af8101280a0fac1ff93f712424fa44954987821a398a4b3c52b0a21239e4738987137a02e43038966a283157c39449b78c66212442e89b91367567ca6c49878172259c30189b3130e18e4ace89b70b261ad48a0559f83e208f4145559d817217fc4b3523786ca48daacdc8ef04a234c2477c64311dd4b0e24392c2a56b0a7495a529f83164a7a6fcc1331bf13c0e31f8f02aa031c5ca80550d8c665432a6cc63329b1458e31991629e530d9479449278192249aabfc5292afd424e361871f06721b6a66ec6df19b913ee37084faa0b70aa482d49db8e4e276a1bcc18506f141862e790931d853b2e21a803d00cd1e663cc874900ca00141104ce982724b0c2178fcf111200440018ce89b5f01cc83042db85b6367e37182651b3e3b2a16dc81d0e6a1f8c8008daf07550b5616d82d5018524ce29689331b7550ae28f87349d9b14b476646738d8a19cc3864d0581c242ba49ac70d056e50ac1ae80fd02c924ce2a486c70a5a1c6449a89330e16341495482bd0332030c0708584915722ac36a4e49820a3922921c669248556662a692a8ab2f0ac46aa4e43871e0e340614da1836a390a09acda1026a37aaacac53310dd564e904838104e60f22ac8c12b11e9563e095958d89ce5534272431986321aba8c7d18f0ee925ae5dc864d1775230646084eb09de22ea460c8c109e225aaac5c6cf09cd56262978588ab0f19143479232ab0b047c07f503f85da40faac1d52f0d2556060cc9276aaff1504289557d8d6a422aab3c3fd09a93c0e32e86289d3318f431b8bc89a6b01fcab34d2d834e0d6a12fcd2d1e0634d412f8ea49a5b3a6412d82611a593a6668c825d1d3155ee05380b305c555e619594a9068d55dea969164aaeb526c22e556f818255baab9c2ab056218a2a63c0ab298d418e05e9062aae319fc787556f815e0b8aab6d425068555ae0ce80f9025d55a605680c1098e1a4a77ac02d1de9559e1ef8032aacb0f7c9f8845aaac711842d083df0b91558616e8292a733053c02b9398aabf54bc7b9555d8c22090aaadc4a909c555661638ad4aaaf18f456047c58f8a0bdaaaacf19046e3b7aaa9c125207e4984aa8c2b90455553e15e8674aa9b129c21152598d764962aa5d4b50a2d5526a1b90f324b1551e9f8845e91bb02e496688dcaa8b18f4565554389621202aa0c5cf15d154fe55d8adf09622b22a9ec6cd2a5a1abaa9dc63d04e154861ee92b0a59b54849668e84aa7307dc11d5537834e138aa9ad487244d54b6177952caa6702fc2115531867e055aa97c0ad015e19d2a90c2392a4154b61788032aa5712742635529857608aaa93c523096215daa92c6cf05e21abaa91ca910a662a4a090c121029d40fe367903e9e733ce478c83a31ce154869668ec6aa3f2f5c2998be0aa3b1f44450551b81ee1aba80ed01d2749546610d8ff4aa2f076c8f2551595be086c63e5353a6a63c2a8d9c383236515b60ff856caa27139c8e584e0aa23165488145b383fe16caa87ca570a3e293a755c0ad01560e7a749ce931d6218447554d2f897e1314697550d8b2a184aa85c2af073d54261ca87d4a3a30e548e8550786de) (ReplayFast.packedGroup 6 0x5b661d78cc0adaf122c66856d586aa32f2b69c3bd19815b4637d8d5ead9f034403456cd81ae12eab65c42d19995b2615b84a50c4619d422e845f0e2e00c4286926b04ad21a6b5c8cbb03ba035c43490951072125465685cb1b5a365c65e82b91b36330c0c78cb3045a5b1e18d8cc0995b10bc3d4c49508250b46308829700ea49fc12d87a921361f7c3dc8759195a0dcc16856c5a65232e2948c2a325215b0eae796c1862a3302205c07508155afe65e96bd86aa32d2b5dc5cf092a42543cb840f00263b0ab5cc0d7054e08dcb5bc42f1c595ad62878fe4ad67182c32a56258532084c8598f9703aa076c41c8259197a19541a583550c160d4492252058326062c667850f19694466659910f89b6333a854cf5f198141866598ce1221d3cee2438f3b10d2425420783d120c2331279dc4a300fe01640bf829d01ae121c32a86590c161be4854840f212a205c25d8561296a3d840178cb5031606040c48cc3196e32cc15c832501863cec0e0812ea1530f3ca5a5061a3f657b2669c3b119811eee11c8cb88e5b10c466643b18e5a32dc8ac814b01f232d40c6818b199e330c1d88cd31d5615240e6472d8302061c0c28cb5199e330cab5813109b6333466384310e5a425485291188e5b13743dd872d2c4a32ea396c4db06aa32f4663956b199a10c4098872d19a245a41d083af197e08dc169472d80ba35a4003920480bb12542e781db00ea0a9c02b9061081e08dc11a87f90ffe42544008cbf197241543a690a905fe017484c96b30262052c9038067196e331401a8181030e061465a8ccf198601ec07c84dd1f7e0d4c89a803280bb033402e8cb70e5a039c8ac56b3aad632d40c09107a20e32da435c2a90916108c26d85cb199e333437d81930cb2357c41b886aad63173c1e884950829177e12d82408bb3177c2ec56af887e3d9a7b6c42b085e3db2b56ca0f2d5718f452556a58c7618e45964d6d8c72282a429d3f910a65a92675cceb1ad95aa626c9040ad4f39c409e8dbead4b164c2ea568386ca5a0ab51c489239d5a8626f86aead3f04b4b4ec6cf09c95a3e38b96149b4f5a3c6d3846b19955a3e2388465199143de06890f72d1d5a6e2aa8fa8ad33121c2b7842d09755a5e0c18118ad2b125c4214db9818e36e2b49c3d308ca5a3c3089691902a201c229568f88ca5712b46c1fd1575473e06891ce823b047407f568b9b5a36ac1485689868e4982656c2a319595a1e82f92dd2d0b004420656839fba067c1ac567d8b0243ba552caa52cf95a0635686211edd59fe35783510c592a960d881af154959f64fd81b513e559eea408aa6acf318f4137540b8c722c4270cc5092bd935d631a940a99eb166470c4aff8a5e21124d0ccf51ae9262e0828afe930b26844c5851d1309268628f8523134136166c2916eacef01e403e9160a82f073c0aa52ad86c62242711c07f00fa4ab26fec1f10511120604284809af31494a0b4d659c46359267cccf91bfa05ac6bc5675835e04146bc5673836a3f1ab38c2ed112135c603e807b05da3f7267dc16b19f534066808d70a6271494989566f80fa01ec1ca9488acdb172c20a566b80fa01ecb33566980fa01ec1b2835caccf0d8c1ae537d83fa4df482156658c8e49a2b31c109023e054ab30c6df0c6a149c40e54498c6651229acd1631a9e214434d9358acbf0d9413b82af06be067c061565d8dce5862b2dc3652cb60934a48565b8066058ca3b54fd8b3e00bc12882f511de469c7ee84a502c6116a556caad29fa3162b2cc07d00fe469a9aac64908064d52b2bc25106ca3ca4b2ac2912ca7036c046565186ae1abab27c55322f15936175810305f1592e6d68f0d0c515926292881cac8f432c43956458c721592b21cdad06b159061d89168a7f71adc8459436a4a349449fd8b3aac7f1a8c17b563dabbe019ab1dd06b103d43f687e94acac4318ecb1047efa0d61fba7d6cfad295903a60c780e8ac73164c6ed563781a23b2aa3fc63328fd58d635b88aaac67156c954562f898a58bab18c1ff14cd58be0e1858ea283011c8a0562d8842138a827c0d7209d58ae3668332a9a31af4a685629833606547f6562786ae3832b12c2b92541588e1c383c4ac4307fc2b2431f8d5e17d4820831eac3f09347ee561d88623af28c9c01d23250c7e15c831f0451586e0258090abfb57f426856178bee296c4fd85fd14c2585cb0cc1fd0ac9585e2fb8a5b0c722922793c4351e4d565e2559596ac2b1b1c2ae870e9a5b0684696561385d20be2b08c0cf052e44daaf2d5e1047257922d9c6b30c7616cab07c6cf024a139ab06c52b0ded582e68691b10edd3c2e2998f0aac1314a40b256078de21bd414750dd89a2437426756058d66353ab01d2530a5a57f602984ce9e07190c128835d06b21ab407e91b90c5938062d28f0299d757f47008cea9fbf09840648fdeac0303d428955ff8cba1f72afec16d19d533960b6816719c9088e15282229c5b125471654df818e01a296cc5331f06209ca6f86fc9b0b4b647964cff8b0a03842c44ced99da05ac0b38cfe99db33b40b68e029acf359c65d4d75999a35d40b48d849af735bc0b48d7e9acf359c0b48d7a99d733f40b38cea9c0305ac700497783fa07dc57e47918c2225da020c04104c21e444934ecf9d9e030aaf0c03b2bc157ee01d80669bd7050c09c8deaabf308dc3cc55f7845e))))) (q (q (q (ReplayFast.packedGroup 6 0x32cc65a8287198601cc15283052e56420a44cd6e1197d049e44c801119760a9410e8219198641e482c81269133172c1918cc7017e226482dcd9319892266b9589d91996004465d817f007a3b2c82d874304361d8c4218073001232d4089819d19650c8e44c83229ac3109c8d6432393b2332c1918cb3032e32dc0d28ccf0ad633342c3972b085a048c51d489993b2332c1918cb3033a32d4039817f002232ec0cb8cb701aa068c66182a5034a333c2128faa8fef1fdc2094323999a27646658487002232ec1918cb7032a066465a8cc301a22262191c9d919960354b4c813b002232ecb4b83231ac127664ec8cc30332068c0cf8cb719660a1c8fe96959f9e22228fec9d91986069c6679079034632cc0cf8287033232dc06691fd2e22331cb4a8cb500e605fcb989136ad2b125c2478cd12d2a3322b98c01119760a64b76571193b2330c0cf8cb500e6069c66781a3196641e40088cbb02fe124c45496eca3fb10942218cc5007a47f46fb49d993b25bb2b4ac3e31ecd27664ec8cb3032e32dc066819d196a01cc0d28ccf002232ec11b801119760a940bf867d1f963344b4a87b693b35cac4ec56e58cfa33424ecc01119762764b61c2372dd927660088cbb02fe276484ec0cf2dd9416682c806ca0f306640d18cb7027232ca82dd72b002232ec0bf907700e632d40ce819f20c2330a6b0c30519850c8e0bf81a3033e5b0c65941e7853a0b4a093c1990346067c65b909d19650046b95812703ce065c65b80cd034a333c0d18cc3002205fc05e80650e9642943df83230452573c0ee8cbd1972452cb738cbf092e1224668868519950c8eb6381e6824f079c05e80b7016200ec01e8cb9198a077411582290d9a0c8c093928883cf004465981e719a23584b95907920b54426b608cc2a0df17a41154d61996600440bf80bd2e56416c0668ccd1ac23f3c3a4806d00ca10c401d8cc7255632e20f3d71103ce32cc09c9108a0b732dc0cc8cc30336333c0ca8cb5017a079c11582292e22172c17f8cd120de1dac41c905a83cf32dc0cc819503ce07941b056c3850e0452008d72b0021421e09d8ccc8ebf1254668401182fe02f40088d97045636b41178cb92e6232f417f82392dca334403a82a3197e32cc66083150d22421c6658cb72dfa03440ca8287210500460bf85cb0bc617a46688cc7092a004465981a3033a06940cb8cc3196a333c65b82a90df601cc066875e8023178c66885e9198e125400880bd0452077465c8cc12d8617f419f56c3998208e465f83bd075e421c65b4011998e33442e5817f05fe04643b6880108261054030800d0022420c15482a32d86330ab88c0bd227554de0d19536a21305fc0ee8cb900765cc4b888cc30332068c0cf8cb719660a1c0669108ae2307940f383692e2232dc0ca8360ae23079465e81dd2e6232e401d80cd00ca1d2c3df914b2e215cc665c82392e215cbe41b87fcae5733346708143032e32dab8fd6eb197d41e617f95cf197a0a8c03a80bd0452077465c822f20f21254b8f5087819a330c0bf80bd210e0bfc99495cf045e32e465e85e90bc608e46638cd1197e1254b7390a52bf610bcb755087819a330c05e972b197208e465f867f19a20aa4b978cc70bd208ac6d68cbd2d5201d46678497210d5cbe0bf82a9092a4b7484380752e5b003465e84150b9636b2b95c0cd017a07749558d97198e172c2f18cd1092a481c6ce8cc4a13b427465a5729abc232e2b93d5cf00ea32f2b92c685197d5c8e17f8228ae43034487c571f8bd2331a979c2a319a20a5c65f85e325e55b0eb618cbcae3b0a6c1548cbf19a2038c24f9112a1f7172c87d571bab9e32f2b4cd69910361db2b8cc2ad1b5608bcb728cb8ae2f037c89c5715890a0f4c2295713a3d2108ab88c67f197d21ae668848b01ae172c14a80c1083621ac659818f2e1e32ec1598cbd1b3620e432a8611199247ec7d4570f831e0c14875909921021e5c0078224a1d7002400590eaae1b0ae4b5c8cba90d7107c435570b8ee60572b84ccd1092a12446638cc91c024f8ab83c28904b608e453c5705adf206e2b81ccb3064a330ab80c29704b60b3ab7dc0e31996121c244910f198d4bce06f8cb701c6332c06280ad2df632ec97996fd04555bfe82c90daa5e703140718ccb01be32dcb7d8cbb015a5bfc66392f304555bfe06f8cb701c6332c0628ce8a5e703140718ccb01be32dcb7d8cbb006204e40c180af08461094b548ccd2bf6333c2b787430e9242943b188330f165b9c08c853d25e6330c17f86f907423aaab7ec4870912331cb548cceadf701d409c8183053e08d46f1907913b20bfc244848b1982330c6678cd1075e45a2b7cc13102725bde0978cb2adeb32dc666814f0ade136c6678489030e14f22efc2970bbd3eae2448faaade7110466556f19982433465c56ef801e0882b76c691197d5bae3488ccaadd3061414d8842adcf01d41509098a2530a6414f8cbf225232f2b72c23519820c6c65d5289a26a4a22b71c18f19820c6c65956e18cfe3342af5c295052e0a6414e8cbd197657ac66856ddad9632fc06b8239007601a43a1906b2dba32ecb5c96e2adbb5b2c65f80d7047200ec034874b0f7e1d0c83596dd0b965b84b71ccd1094a52b466456e1997e08e406b829d1b5a0b3cb6fc25b19795b768808cc9094a32b466856db81e25b2c11c803b2d9d) (q (ReplayFast.packedGroup 6 0x1de63968be28e0b063489b8777248d14fe013802100220c1c06180c50602330c07c8cb500e603ec1a5802f0df21c1c38486af199e0634b9a8cc9091e13f489b88370a7d196e013802100220c1c06180c50602330c2f98cbb01f232d403980fb069600bc32d8cc71f9a109421f8441198a332c666803d046e330465f8317075e356c7558cb703021d6c87d8743199e210c38496d68cb7009c0108011060e030c0628301198617cc65d80f9196a01cc1a580e7005e1c1466885cf046e125465f8d5b01c632dc6658181198244dc859908d062e0ebc3bb883919923aac0ae86f909ee196c30584628e0b17cc65d867f0fed188618b8cc089f71c1c1938f6e8763128c6644307860e034484e8cca860f120c1808cc306960c1c660831707610c1e24185f3197603e465a8073069644dc859877710720c1c66884fb0942128c66385cf2d66009227dc0f9196a01cc1a584830be632ec89b8777060e334484c909501ce33249238ccf094e12746638ccb0b9e4402183c0e7060d0c0607c8cb501ce22743de877706020c1e25584a51016333a180c89d01f617643de8777113a44a407c8cb5031617cc65d80fb01ce00bc89d95e306023324a8b91bb1f750c06017889d2bc644a407c8cb500e60d2c0c585f3197603ec89d90b30f4e1ef43ed877706d2039c01686210ef219d465e86f90e0a076c94f92410d5e47940ae83070602164431b84fa8c43182c26e86af0c424542af1c89d225203e465a85f3197600bc07d913b0f7a1ddc0738ccf101632d422e95178c16188c8a8d517197944ee89d8ccf0926123c6638cc92e6e5a8289dc4db198e44ec2468cc8a277493c26e86ae8f7b227489480f9196a062c03980fb069600bc89b913b199e1ef424384db198d1ef601780fb113a03e465a818b00e60d2c2f98cbb225244dc01380210022120c061913b199e1ef466580f1226632dc8a88cbea27712242498cc723e65bcc95751298042009c00880c501a2030c24f8cca913b03e465a85f319760084013801119a244a406280d10186332c24d849d0932331c6678cc909fa35acb97889ca253334407c8cb5031617cc65d807306963fc489b9099106e42548948cc70e5a35a2894c0f9196a136c667889d09ee13f47d48cc8a2131de41b04ff181f603e424b8495199e3fac6634779a576095a2f9d6c70ef117b62f685f30d5d23b636595e28ef300b4114434b86960a5401687790451202e9238cc88ef30d2c3bc8cd1055244223bcc34b052a00b489d4455a5763a241b0434b852a0084013802d002232ec14c829f197e32f41a584552242095a22accbb053e32f41528cc306aa00bc0138021003650cc1538cd1005a188422a8ccf26f2137407f445599760a7c65e82a719a2188c66482a519860d5465a8299197e009c1a580211ab632dc8948ccb0146027c073856b09fa491c4768778869732ec1538cd1094a33242548cc707ae12ac6678021053e32f414c8cbf054a330c051809b01ce00bc00d802728660d541a58cb509fa491c3ba8779101611543058ff11972075c01d872ea2530a9c6688011093e44a2b9bc4a52e6b187c22e5733813e064c1d8831719855cc621285670912206cb6656a389425a8c82d572ba1da5b32854c191031a064c6598cb519865a8c09890a8ad4700f4b48c5672d4543ee2b3848901a2210c40990fb1f5213dc0524419ad52333c0f48ccd19a2079465e82a300ea122c06884192b42331482084df196633840c890751d951cde24584ad1992369c87d861107a65a4220cccd1197a0a8c03a80d109421064664862f0c2214de2b3848b0872304c88691f91852302425d85370e6d5ca60c38faaae33184465e47d9891612542488ccb198e332403f888a86fb1be465b818305fe03140538cbf0576004409c80e519820c54661971d07460df43ec85e3214a365cb945711831e429406896e7197a1d0c0048843054a32ec2f18dacad87063c09c96992dfe5a6e068817f00cd5a660c780d10002001c001803b022632e43b687671b5620042e58879198e17c4668969789160aa484c555d997a01d43a188431982441e661818f196606148834999846e266296ec8171fc147f629c8fa8a1f703442568cc91b4e121425b453989ee14e2857c2b1215d103e20796c319751fde11b8cbe881f00f41e884950852172c20788010e9a42543488cbf019e08e414e806719723384866831b1986573c1d896e719791d6e066814300cd0c9621784950eb6064c0c88cc319660c942e587f6864b10bc24a83250fef034466685670fed0c962e78cbb064a4c223adc42f01a212541518075226e210c3b08fcf0e86200487d875b0b9e32ec6d5930919720bfc01d80692e3232ccb4293528eb701d4151849501a21d6a87dc0d10ec2200487d5097884e425a8d6c2a32ab941e66d68cbaa0b30d9414949d9a5ba1032191c5e91975067682a918a802300444ec8ccb02ff10e466641279d963312008c9d9199600442448ccf0646331c242969b199100464ec8ccb02fe416465b80111986068c0cf81a719660a1c6679087022a1db440d8fe08023276466580d1024e067482c8cb7002232ec0bf82a520f232cc0d28fab199d41e60088cbb13b2332c06882a52e1d06764ec8ccb01a2004465d8073013632d40ce819f19665c3c661505993b2332c0688011197605fc0cb81950332) (ReplayFast.packedGroup 6 0x14bc0168cdf0459049e1808cb3024e0c1432d8cc2824f049c65f8117198e264466885cf0ed20c0465981910696039c2f590eb2101196e32d8cb7024e32fc08b8cc7132233442e787690a5e17bc65a830119660d2c073801105fe33041d78355073e32f46868075019a0644a79905e8cb7045c663899119a2173c1808cb30bde32d41a5865b00ea024c65e970f06aa330a3b4c3011966039c15582af197a330c182876926a5196e0938cbf0cb6045c663899119a2173c0938cbf060232cc0c8834b01ce0044b87905f1986330409883af23dd26460938cbf060232cc0c8834b01ce004415891290e0a417c840899102620c1465b8cc3076a47ba382c5ef196a00bc3824991824e32fc1589129060232cc0c8834b01ce04e482f4897a10e417a093c0cf060232cc0c88117198e17bc65a834b005e08dc2f985cf19a2049c382c07500ee32f466484a50c46058c2314127860232cc1a5819101ce049a2f9d21714c610522f7c02700420c040ac802f003650cc07f45eb822e331c1808cb301ce00840138011018a03440618ccb093a1264667889719910c8eb608228822f1c142e58117060232cc1a5802f0042009c4c88cbb060a330c19180950322060c0c48111199e32dc65a84a701fa0d546ad8cbd197e076c11b822120da1d0c2f9806c86470c046598117132232ec660830519860c8c38285cb05fe0d2c017801b0042009c0088be30bd632fc1d7839f0d8a50cc2ed86ae8bd71c1476185eb0bde4dda761c34b019e0c8c38285cb046e102c65e83011966045c1828cc319a2589403996bc97c70abc15a8cbf197a033c11b840a932317a4382432386022644670832293231c142f485e11976334411b848b2e3d0c8e04b80a10e0a172c1808cb30696039c08a8fcf0f320c8a41bccc3195632f23bcc301196600840138011106d1c16017870508461de4b794837a362038c6619113060a32ea3bcc02f0e0a108c2128301196612b40688837199e33843bc80a1031232d421f8cc51d961d3440d84b9252e369a44ec03d21ee4a5c6644779805e0c0467080d11966039c08a87791f9e122c3a48cd11d965abc662483781a20c04659819109121de60178705084610941808cb30696039c3bc811520be3f3c00089908ef30c046704705860232cc1a580e70906129c250849b199e3324665819100ee0344093cce120bd045e1808cb30696039c08b8483094e128424d8ccf1992332c0c8807701a2420208bc705197e033c01781270846172c180834b19c2045c7e795f906451c163828ccb005e049c2118021004e00443bc80e3215e4494b844705805e049c21185cb06020d2c0688ccd106e045c6708439197e1dac7e7870520aa1d2465d8067000a089241bcccd06020d2c08b876b1f9e338482a84390e92202c3de8cba824f0c0408b8fcf0e92049c65d8705197e11046658ce11017033c76595a119891c1601680110ef20ab43824127822e3f3c3a4876b20aa10941a587bd024e32fc04b8778824f0c04220843f19c2049c66547b98f7201a23dec23713321ee6002821e822f0c0465980e719c2045a3bcc30119660d2c073802f0ef20ab415782ab1976330c65e818f00ea41fc84c80d11996110421185cb25261da63b4918a8ef30c04659834b01ce00bc01080270022030c06280df196e04e40c1811321063f3c03980010e9232d403380fd0be51c163ec8cd10be208aa27dc4a70942333c27e8cc8860f0d2c073802d21020bfc116430186020c1c66882b701f20af427d465b81a25baa183c301060e32fc07c82af055613ee07d8360860f0c1c65d8cc101f600b418d88ed04590c1e11b80cf09f6333c24b830701f232d4039834b2132425485990550cb6331c2e792c91d85196e18380f9196a01cc1a58301018203ec017853f0be710947e6453fa24643e42e5803d20b513ee7f880cf060e03e465a80730696426426d8cc70e5a5aea183c301018202b407c8cb5069600840138095031a06040c58ccf196e330c7dc8d5b0572334465f8cbb046e136c663872d1c590c0607c8cb50e0a331c180818d221d0c06013802100220c1c061853f196e03c427d8cd12e2e32fc245865b018a0c0466185f3197603e465a80730ef2589229fc4fb19a23fc429f47798e0a331c18380f9196a01cc07d834b005e172c2118feb084a364c2208ccd199e331487d8cca8a7f03e465a818100e60d2c013802100220c1c06180c50ec2206c3828cc701f600bc29f85cb08463fac2128441199e3f84665453f8be632ec07c8cb500e60d2c013802100220c1c06180c5226e1ddc3828cc70a7e332432d80fb01ce00bc2058cbd02ba13dc23186252d411c1627d8cd10cb6009c0108011060e030c06285f3197603e465a80730696173c24a8705196e060490b92ca8e0b031407885d9ad9638b229fc4fb19a21244013802100220c1c06180c501f232d403980fb0696039c29f8cc71fd61c14667453f89f633442f98cbb0b9e1de227dc0110602330c07c80fb0a7e176427d86af02565a0227dc53f060e004407c80fb0602330c2ec84fb1992196c01380210186031465a834b01ce0c9c1cf83a11ffe32fc16987b90ee6491c26e8cce89f7187c31184fb0d5d176629f83070602330c07d85d92a9d1de632d80270042004418380c3018a17cc65d80f9196a0d2c2468779030232dc07896cb0e55))) (q (ReplayFast.packedGroup 6 0xec87e80688f2708d40eb803b2d9e080c3c9874a912f016c061802b084520e62e58011055a470c34488392ade0d94b454839a61236b49044801826204ba09dd041045500362438183027610b4400800d2d0d200609d842d030627623dcc487084e45f230eccc719760a6406884832d72334425284ab1992333c03b83d72d9641a404a8011032232cca5687ff100241543a6806d0f7204c430e480b85820774b6e8cb88ff706440c997028fef1fdc2548419883241ba3fbc7790022470a08cc011094e04641568779238504662538cbf09b65aa46598ce110161d0c3b1822d04560bfc15c8119031e330a3dec43719991de698480df196e038c665876b99821da617f831b062a32ccb618cc2860f02b46cb8cb90e961efc3a187a1012a1da4661876b19660c6c4328307030a32da3b5c7430f421da466180ad1b2e32e43a587bf0ec6063c6c68307818a02b418382311ef65bf465e80f1229632da3b4c0ad1b2e32e418a82311ef607542ef8cbc8ecb00ec062875b00d232dc11c80df197d1c1604a813119c242ac660465b846e0a640678095002242943cb806d0f7a04c4670861d85fe04ba143ccc5007a10e411b90f719921d343a18763087208dc04a84a112e6364c6629731199e136c6598ce10c3a04548dc82868c3b062444e8cb48be732cc0c79060882b1254666829d019e10c420a8cbd00ea17bc65d82371c5917be6668431219a4854661831b196633840c79686882b0a7406784151b5a08dc65d45eb886210dc6638fa5198917662cf85c8882b10c4716907887670aec2f191c286fb0f74b574323ada632da183cf7b1e5632f465c8075054200ec83b4301855a0c8a0cec7a10c96004415c8301197a18440ce8cc70bd24aac65c927f197e08ac01484191116332a180c4911b5a41ac2e585e9211e331a0cec49107ae41acb36861105721e8411581d5048d046e0c38d62822f32dc08b811b2e49045e0938011022e0ac48994127812a00a400c802b00fe33242468cc70bc21104958411b8272025c05080950022016402d8cbb198e22046928237091a02e417f8cc3199201b48b48749074246e43c58287196a5c142b08126822f32dc65f811709060044061811b19760674180837d243e0bfc65b81170142120c008855f060e13dc1438cb51e26436a1a5c31119810c0666183a3022e04e404b80a3265232e42f195e51ef65b7a0ceccb7023632ec08b8709033a0c04183cf611992123466385f12d5208aa180c287024e32d20cec011243d046e08b80111102349466082ff198645a41d9811b050e32d490f8127814246bc27b8f131111046e2418011018602541a991b919921234663921f235e136428591f30d5e461430e92a6822f0aec15e8cbb1a4a330a04ac02f022e331c2f78cb5012a120c249848d0bd6333a04ac5ef196a0c04659834b01ce00840138011024e333c04a811b19a21c1425580c3033a332c0789143196e32fc09c8e40833b0c1c0ce8cb6860f176404a811b19a21c140938ccf082a0c1c65d8117198e0c04659834b0042009cacb96cb197e445c2f987ff100241543a687bd022201b22f9c117198e5b2c08d8cd1024e333c25585ef196a00bca5685eb9992143c22d45d9823633441838cbb024e333c0108027033a32dcacb87f6833b025408d8cd10e0a049c6678415060232cc1a580e70306225a08dc127199e025420a85ef196a045c66383011966008408d8cbf2286332c0ce8ce9196d06760ce8095024e333c01085ef196a046c65f914319960c046598307197610541a58117198e173cb878cc3004e35541da96cb094655bc6b4823519921ffc65c883904e65c6432a419d812a049c66780210bde32d408d8cbf2286332c08b8cc7060e32ec20a834b0bb1046e08b8cc7060e32ec2e78127199e025420a830119660d2c0108027046e17cc0c18cb71fa25ae46654095860e32ec08b8cc7060232cc1a585eb012a196c66885cf2e1e330c15782b5197e32f411b970d0606332c3ce88011ad65ac46648f9f1989025606083071976049c6678117198e0c0465980e7012a03440678ccb197e1de415882ab0236334465e876b0b9e067232dc30719760c04659834b01ce0af415b8cc3197a063c18287fa8bd70c1c65d8127199e17bc65a830119660d2c073850f199201dc2f5865b19a20af4661818f2215196e2f585ef196a049c667850f199213dc1838cbb022e331c1808cb30696173cb878d951986184415a8cbc8bd703040938ccf060232cc073809501a2033c6658cbf0ef20ac4155811b19a232f43b288070bd50c1e18385ef196a03f447645eb8bde32d408b8cc709ee143c7c38cc8860f17ac1568cbf019e0c0465982b91986063c1598cbd00ea0c1a2f5c02f00360084013802d045208ac2ee953c882b00840138011018a0344061849d1995049e01681271976105415c9723024e32ec20a82b9060232cc0c885ef196a0d2c07385eb210201d4b6a45eb805a17aa20ac127197600b432d8415019e32fc15685eb8bd6172c115441599861da408b8cc701ce0c04659865b26a61db44008767024e32ec0c885ef196a03f41a5802d21025b9c0068cbd082a0acc2e5926104611da608b8cc701ce0c04659865b26a61db44008767024e32ec0c8834b0ed24204b73972c8ed3033c65f82ad2bee172c2f5465b824e32ec17f8301022e) (q (ReplayFast.packedGroup 6 0xa2411c82aa844f06741598cbd00ea0ae466182bb19a20a5402e80cf092a089c1588cc927820f7c7cf860b1b1e10149028055216632e43d3927e856306741598cbd0576334411384950572330c02e80cf05620b4465c4323847232e4158c1dd1b39089e662842b044e06741598cbd00ba0b0415892152e0e32e2158ccc5085600f4113819d0576334424a82b3197a01d415c8cc3052a017415882391972105466042b1819e09d6b7190f8844f067415d8cd1092a0acc02e80cf0b96177411382b119920b8c662803d07a210ac13a913085c738049e042b199a232f416084470c2218bc13a8ab9085633146ce8cb905120aae12d8a8484eb08e465c8cc11b3a33142078ccc833b016402e80cf002209d46659089199201dc1558cc7033a12341eb82390cfa32e46608cd11b2e4334994831b053a172c6618cb3031e1ce2155c27519960164008849b018600ac2f4844123c1067613a8ccb00b20044223819d199e1274ace80c3197a19f466886110cfa1a1c31588f2833b1cb4246807704ea332c02e80cf0cfa334414e819d0e6243e42e5803b1b2e32e20cec09500221fec0c98191198632cc0ce812f0e8604c4036427f8556330213ac05d04ea331c13f85cb0bc6179c2ee8cd1053a0a7c10682391972330499482af86221aba106c0cf06f600d4003803d007621e46628cb90ffe171c0ee87bf21ce083214fc74320d632b213fc275198e0174008822b1016470a13ac4190bd2004425491c280bb32fc02e96ed199609d465d82ad0bd21fda13ad6ed199632fc02e805b00220c9413a848b090a334466482b100fe030a13accbf2dc232fc1918275197a0a7cb768ccb01a20b8c03a90990f2e462c3b0883b064a017402d801104fe332403f80c3055e330c1828cb309b63334b688cce84ff32fc1918275197a0a7cb768ccb01a209fc171c32504ea32f40ed8cc1197e017402d83230022028488382af075e030c33f82e300fe334412c8cc90c224a42192c275197a0a7c66096ed1996034465f805d0646120c25384a10952333c6648cd104fe0aaeb998191196509fe30880751c5509d613a8cc1046a32e4b768ccb01a232fc02e805b002244941559057094e128425483bd075e33146678cc919a232dc661843500ee0a9c0c28faa84eb5bb466580d1197e017402d83230022330413f912504ea120c25384a1095232e46678cc919a2075c03b92b7054e41541a5821284ff3304b768ccb01a232fc02e805b0646004465e8075053e0c0c3cb9055064a09fc0618483094e42cc667834bae664a74659427f997a01fc478827f19910c9665e807501a20ac41578cd11986441cb4b427f8bb617843178cd10c2223ca13ad6ed199632fc02e805b0022449482b84a1198a332401e843521ed01763488275198e0c8c0088ccb01a210bc243805d1992440484a881704fe32f403e9113197619fc25c8cd11a560a9c3b49057046a32e213fccc70646332c02e8cc922021ffc82a848701a20c941a58cbb053e462c13f908d05fe334c659434b864a08f413a801100b20ab49048ece864b08f402e8cc9198e332c217827500220c9465d8f0d055a470c1d991130c5e17fc3c88cd0864b0c8c88087f92136076c14f908d0cfe33046689107235a0abc86c427f890e034466083af1986441c18296e70f2e462a02ec275002201fc8898cbb1996331c33f8cd1054e1da411a8cb900ba0b746e58ffe80bb19fc6688ccb054e1da411a8cb90d121a3c1558cbd064a333c02e86f704fe082c8238d8f296901761538769046a32e41558cbd064a333c6608487085e03441918e19198a0f44903805d19c10aae15592d484eb331c19182750de21bd41df867f0d22334466583b119763c34b4587370bce0d2c35743b184b2120c1538769046a32e41398cbd064a076c1d8476981a25ada39bd5cf20920a4229bc76b196d0efe191867f19a21a44665842f01a255bc2418095002214dc65d83bf197233041de83af196e330c3b481852b9e5be465e95fb214a5b9a29bc42f09060a9c66083bd075e32dc6618185211a33242518ccf1fc21bec8828818877f43a46d54275998e09d4ab78689077d09d634482590646120c33f869119a2332c34786f704ea09fc65e8cb903b20c941d8d291199e18441d843bf877e33021bdc42f2d9d0c8eb7583230cfe334441c8cbb0b9e331c2e5837b12e63324248805b0022034429b82ab224a0b8c2538273199e32e411a803b0e6e33324ecd6f9196d1cde21c8567239a5b3a29bc0d1064619fc66888391976173c66385cb06f625cc6648077054e32f43088453198a0f746c9954d0182333c7ac862b0a6e3332229c491086a5a4a1bdc425107232ec191867f19a20a9c008805b088210fc6658cc513b244941bd8cbd199e01d44c8437b8022016c8928cbd007a332c0688ccd09160dec03f80c309b60abc670955d00cd0dee665848b01a200446648da70e6e0f4c30885610ade114c65b880903a242940988eca864720e465d85cb002219fc34882d919a2332c15385cf198e016c1bd8425087e3334662803d13b244940618cbd064601fc39b83b50ade32da4ecc4a70942333c664807713210dee06880110fb20e8444b8973094e332466780772db2330c37d8193226e1f6c1bd4323884a11046658ccd01a2122caae875b0645264621f8cc5199a109485490fa91db) (ReplayFast.packedGroup 6 0x67465d8237019e00441238cc3195632f414385cb060641b43a18ccd0e0a4642143c00519960834663805d033a32ec11b80cf053e3334670843900da364c143429f800a332c093820d198e067465d805d09b6333466784390ace196c40b96cc848f076c10682b1198d076e0028ccb024e0834663805b00ba067465d8299046e033c04a801103b632f403e8247198a00f421a821321f21d0c3a58077001641b441987bf1992087c25082ff1956030c66182b7060a33446608cb3256a04bc8ac836f2de9091e0ed8cbd00fa00146658127041a331c02d805d033a32ec14c80cf00220f74123909900ee33242508cab0186330c15b886b041a331c03b8cc90942364a123c1db197a01f40028ccb041a331c02d805d0022091c14f84231956030c66182b710d50a7e3cb805d019e049c0ce8cbb0532083466384a1199201dc3ac8773046e129c6678d630f6e0b4c1d080c103b632f400882bf19860a7c37c839f05fe0d5410f8cb5001e13ec0ae429f80ba067465d8299019e049c1068cc70942332403b87611076001466584a7053e333a15fc05d033a32ec14c80cf024e083466384a1199201dc3b0883b094e333c0028ccb0952334437d829f9abe33320edc0051996049c1068cc700ba067465d8299046e033c03a81db0816366c84c85cb0f4e42941098cc507ba091c4b992af1992335c668424780ba067465d84250cb5084e01e84352d9d001633e820d198e126c02d805d033a32ec11b80cf0022001415f8cab197a084c2e58fa5198a00f41238809214a1e5c032811120a1091e14f820d198e126c10985cb08460f3c1238cc919a2004402d8005057e32ac65e80951f1213dc8cc82d1199e06340b28cb485a3136c2be93108427091c6648cd1041a331c24d801100b6001415f8cab197a18440ce8cbb024e017414c8237251e0c0a002c247199201dc1068cc70936049c02d805d033a32ec14c8237019e0044109840b000a20da109c05d033a32ec14c80cf048e332403b8127041a331c24d82370a7e172c2f58ccc800b049c02e819d19760a6411b80cf012a00441099085000a0bfc1829077100232ca15fccc30563063c0c99118853f08341684247841a331c14f820d198e172c20d819d00220834663805b211201741608cd1048e0afc66183e300fe126c0938cbb0532033c04a8fd32e1e32cc26d81eb0e2600cc01a824719860834663812700ba033c0ce8cbb05325c3c65984db199e1bec0c983e3093608dc7e682ab11f641da155c095002204c409783131981091e1068cc70936016c02e819d197608dc0088cab197a11044b985cb05c60c0c662906d007a1d0c3de8998824f083466382471996049c1558cd10922332414fc44112e5091e14f8ccf00ba067465d8299019e08dc12385f319860834663805b091612146688cc900fe3ee2155c011041a331c02d8127090601740ce8cbb0532033c11b82470be6330c6559708824f0a7c667805d033a32ec14c80cf046e091c2f98cc3041a331c02d81271f710a7e02e819d19760a640678237048e17cc661820d198e016c0088489092e123c6658cd119920af48444247841a331c26d8ccf0912125cb728cca82230bfc04a801102620444b7b42278b9e5b92106c72d041a332c02e819d19760a6411b80cf1c5a5b92106c40700ba067465d8299046e033c00896b90c3a10bc2438cd1041a32f403e82b70186015c6598227114e445a113c18f053e330a106c19d1976017411b8299090e033c217872b0b965ae466884070c3a076c1068cc3057a089c14f8cb323aa01ec65a818d199e1c24aa7865b0c161e94123429f812a00440c48191196a333c33d8677069a1bdc13ac50b02c9089e0ce8cbb00ea121c217805d053208dc0679116841b067465d81db00ea121c217805d053208dc0679117090e10bc02e819d19760a6411b820d043e1e7483687431332001c8f3420d831e32cc02e819d19760a6406782ff19a5067602e80cf033a0a5415d82b30572334465e8cc300ea089c665848b041a331c21782ab1972077443482750b96196432a86fb0c22333c6648d9d1e76425c662427580ba033c0ce8295057633441598cbd044e332c1068cc7085e0aac65c848b00ea17bc660420d841a089c665819d056632f415d8cd10182017406795a10bd233144b98453199108360ce82bb19a201741138ccb056632f403a82b919860a5405980cf084a0aac65c82b1041a0c94663420d884a122c067820d0b96485413a81dd00b2025401a803d006633141fd820e841b0a7c10642b180ba067414a82b3197a089c6658075064a331c19182b0864b17a44c88119199d0ac611384070889089e0ce82b3197a0aec668805d019e089c21282ab19720ac466084410886331c6668cc5081e1052158c295057633441598cbd0572330c15884250182033c04a832506961d0c3db806d1f96330465b886519c10d2e03a80cf00221e843f5880510865ba432b8193031632dc37c8ccf196a15f42af82471ec213dc0098f8919910c9615d8cd1092a0b462208cc68563033c2128075012a182c3088cc92782331401e80690e861d2c3df8fcb198232dc4328cb3031e210c24a93e3198d0aae01d823900d21d2c3df9700844f06741598cbd0576334402e8227198e17a48f0897307ca33243178611055648548b2922b19810aae65e82c11972)))) (q (q (ReplayFast.packedGroup 6 0x77400280ad04564aac2f1875f198d002600480951976002c036d6c100ba32cc00280c5015a08bc8258cb9047232fc07180df0bd2332c65b8ce9198d002e04a8cbb00120174659800b026204e46608cb7062a45ea005c11100da1d0c3d0805d1966062465a8009012a32ec005819d197e0d5465e96f1022707642ef41118012025465d800b00ba32cc00280c520ee000c01d908319720bfc0ed4095812a32e40eb8005018a0024089817f0e8641b410f81110f42083465f85df197a088402e8cb300160d5497781891969044604a8cb903ae044c0bf874320da087c0048005018a0444005884282ff025465c81d70076044c004805d1966001406280af00ca01a409c8425198232dc07880df04260dec65f8cc5198e05fc1ee8d930b963f3495f803f21d5025602e8ce102260014062820d197e02541d0874702260014062806500da00041114095841a32fc089800900ba32cc002800b044606240c88183196a333c65b80f100da1d0c8368095198e5ae4668916905fe4144b6a4095800a01746598183196e03c40c88ccf031232d408980a9014e02540bf8227113a3312113c05507ba00cc112c4d91f7d05fe002805d1966060c65b817f01e101b6002805d1966060c65b80f1018a05fc0364223841a32fc02e88a91965083608980090016067602e8cb3000a037c65b8183018a200a089c00900ba32cc00280c5046e32fc07180df199632dc09c81830016210c3a1969b0006417a005c07500e65afa004c05d1966001406280af1986063c0058cbf01c6037c6658cb70272044c65d83051bc6002465c4113801632fc0898cc3001f412465c803b000a017465980df196e04e40718ccb031e0314ae78cbd2dce4294b4d400b8226002c11c8237041a32e40ee8cba80170014062805d1966330c0c7800b21321e5c3b3819d19760c1410c800f25250676089819d007632e40edc1dd000a02b4114419d822601746598cc3031e0014062800b10861d0c0938cc5015a025400890772df232dc994819d1971049e01e81da8017044c661805d1966001405680a9012a01d403b8001001632f466481271972077cad88cc5041a076c3a1906d04324ca465d4219860a087a106c005015a08dc1148cba83b7001406280950022084c03280f113b1049e089805d1966330c11c812719760c1446c4127ae4e044e6618127022632ea0cec005015e076a089c11300ea32f46d68cc10bba1b34157411385fe0174659818f000a0314056884321321d0c84a820d0226067465f8cc5042608e465c92ab1b2e331c2e587b8841b00140628ccb01e2038c65b8379197d067602e8cb3031e001406288430e8602bc05480a7012a12b40898cbf01ca3304188831d033a32e40edd6db2b42331a0cec1dd2511044e00280df0a6d002600488432132420c3a187970006003c7658067044a331421785cb1b26331a004c00501c6332c02e8cb3018a01d40048cbd0226415c7e78cc50e923b2a093c05d042a366202ec00500ba037c65b812702863332093c20d1976076c10c819d000a017406f8cb7018a330418b8cc3030a0a944218075024e32f210cc0052df60172093c20d1976049c11a8cb9000a017406f8cb701c6332c06280ad0022415c6628ecb0cfe1d34668881b0fb242446664127841a32ec0ed812505fe067483687d7000a017406f8cb701c6332c0628127115e41448528cbd0c42330c0c28223054a5a5c1bf85cb1086334437c952f090a188c66442178ad614f2106d6c703b70174002820d19761de436581da841b001402e80df196e083466384db199e061c0718ccb091233342b7843921ca06740628219044e106c5598b6f12d2085a113cadb172e05d410bc21710850866002805d01be32dc0718ccb041a331c666856f09b64394667819d018a172cb518cc90236086410e8a92841b0674835800500ba038c665842f1ad25b820edc005015a4a820cec81f000a017406f8cb701c6332c6668439028615bc2794127800a017406f8cb701c6332c0628ccd0872050c036405d997e017465d8237024e331c26f84db199a333c0ce87431026076c66584890872159cb6641db800a031405480a7012a038465b814300da578403285eb197200d420f902c833b333465f805d19760a6411b8005018a076c21c8ccb01e2067465b85eb0f16050c2e5879883b7049c66384db199e333465f805d19760014062865b0f12205c0ce8ccb0912159c25d419d9066049c66384db199e333465f805d19760a6400280c501c232dc0a181870ad2046c0dc8cc919820e841d18cc3062e3aac37c853d0a76125c22084f719a225cc3368fe4824f32fc02e8cbb053208dc093874320d641b4396819d044e08840098410833b049c3a1906b0e5a32fc02e8cbb0532001411b906d012a332c0728487081a004c10f82ff22b23302093ccbf00ba32ec11b8005018a02540088127025e04c4396806c824f32fc02e8cbb046e001406280a9014e02543678ccd08621d94034806d197200f41558fbf2512331202ec09500220174b63812e80bb0014056812500ba331c26f92a080bb04940988cbf000a0314056805d0e865784b62405d824a04c465f8005018a02b48358cc10e5a4ca465c82392bc20c1c2e58413092a178c668400580ba033c1068cc7024e076c00284a704fe333a002c00519960834663805b00ba) (q (ReplayFast.packedGroup 6 0x40b2405c10d00a65012404c04f07be101213ac1a101ea09d2401c2b70c4648b23c4c78908623db23c4c789086e10e47b147898f123d92400d2f91e851ffe15c822e8ff70f7483847f9836206d451847f78fda2074426887d0daa1a5c34d85b520361f861f58e5c8fb3154c295918727c614423ebc71322b91ef636085531c124ee47af91268f77199478f45578aae4aa22f8c64705ba17c4ab047b9836a36123dbc10b0802134a3d0d30b28f243223cec6c923ae0bb41ca93948f37106c9d04799893e003a3b3c76708f91e5e2c986391f86440a3c8c52d28751e2621a8f74833b0d9c392819c8ef3078c2e0920c8ee708cc7ef476b810a149c7c782708ed318f4b2447299c1e494c2a0957f23f2580c07a872907be4f047de858720ba4c8417693ff12e51d9e2c28fa70b111d9627380f32a251d1e8c3964f06fa5012398ca790e622bd417389030e8e1f1c3e090b710b21f3430085fd162e2c640fe859304361af411d94d10baa0c34184829b019e192c24a818f06d241f43b79519163d1d7e12a81ee8e8f1cc480a8af48e631cc45e647398d860ce438e86da8e6316440808a790c022c5c0fe82fd0f8e2134a0585b6865b122c9b3413b865a0cbc15c813a8273396409c8dce8e5b0ae411847218d7e1c82395c53320211c4e26884cf00a6101401783e107ba138427381a5029204bc7a391648e0b1f84184468787020bb49264683870e0f1e1e3940e8cf3154c42245d98c82176233bc1fd0ca5196e38d83632c4512e624384b88ca71fb4374884d0f96194a32cc63b03fe212481c8653ac7e16da317c4ef265d18861f581012821187645290208c2313ac81745f3867245722f8c20b041e191c86a45efa2aa46922f5c52327c9179e2438ce88bbf1a0c33c453f842616bc7fe92988a7b390cb4792428a77178cae445378d6a428a1e3c71b078e0f14acb870c89f733646f74463815a47b2229c0d9011d10663939184882b197c78f4413892615a4206963b09e51046362870e812f1fe43a2840d012e019a207cfa907f61112205c14921a6585409743fb8932116a1f3c44123310efe39a869d0b690ef61b2825129fa4f6a1d9c4ff2a9e0d621d8c6390c6a32321bcc3670697191cb06432581ea0c8e0ca8164863b036418ac04b01190c4e3919270862328d40e68e70860f197c181c6c729d10c0631e863916610b8e61a863d166d0b461688239046a395a168ce4f046e3932167d5030b6d0afe0d387d4857b190c12882b186ca0a42157c3e708c10aae31c863318650a7e3198dd6850f0e1c99e427fa84a48241c080f91b5a0cca123c65d130d08a633191aa84431a747c9421f843e2b3410f86b518ae08a4110821f0c7230b2114c21f0d6a315cb0c82218bee315210fc221043e4432111c1af23110886359869b0d2e31741118c6515ae07f417b87c7109a08842dc4227883e139a111c6b30d6a17dc635421f843e1acc35a8c6b0cba31bc2fb86b318ca1acc56b86330d3607f4a23422187d611f210fc6650d6a315c35a86b723a22e32109c02f1ea9083603f84a31aa5079e1b183c6826b04d409e81411ab1079666a846283b754a4314419d85ba0f120bfc63f1e1e579c31341278e325664b1780c2823337acb53411785ce3922089c63d2839044631e80850a4e507a078c26922a60bda05dc6490b91028e7e08ff8812b190c128862c80bb1ab4354832a806b02ec97340118912064c421400f857a355a005c0f502c9002606a91d8800b003c17f8011197601746598009000a002c8248cb925e65c6a005c00b001200d4002400f80160024002800f006b32fc072829d2dc9003e0088cbb001201746598005012a330c0078cbd25e632e40ee8300801f025466180111976003c02e8cb3001632dc09c8005018a07941aa8cb5225600d401d8cb904e6082204ac00501c6332c0088cbb001e0174659800b196e04e400480a3013e0314154969919a201943a1971125bd01b60a7833c80230044004400f8012003c65d801185320a9c44c400f801632dc00480a3000a029c008806d19860a6cb8e8cbf19961dac007406d8012028c036400b8012001406f95eb197d002602e8005018a002408c800b012a03c4244848b022e333c6688cbb0be63304b208cc2801705fc65f8237001632ea04ac00902fe00140728095199232dc0888cc700ba32cc0898cbb024e1d0c3b1906d098625cc2e596ef1111025602e8cb30922123c04a4127996e044c65d805d196604e40bf800501ca32fc08c80090222331c0628065024e000c6628fa50b965a54afc41138232001405696c500ba32cc09c817f197e001406295e10e861e840ce8113197906763a587bf0e8620140bf8cbf023200240888cc7000a03147bd8f8b0b9633440f382cf1f960e8412c8cc31d563a2437c860b0ca5002e0bf8cbf0012002c3dd417f8012001405680110fb25b8208cc0090222331c050805d1966001406282ff023232ec0bf848b090a334466483e3033a037c65b81392d5e3314b7f8eca833b002417f81191976028402e8cb3000a031465f823719c21e6a0bfc05d1966001466580f101c632dc4408cbe82330bfc050805d19660014062800b1972045c66580f101c632dc65f81392582578208bc111198e12242458ccf19a217c408c411180ba32cc0028487092a124c66580f1012b334408b8cce8017) (ReplayFast.packedGroup 6 0x5c3708cd518161c644be8bb50dbe30244b2869f0d2a197c31f8cb90bfa2ac41b483950732301c5b680c304363e4c18482c12391335600b87190dc225f45da86df1812259434a865f0c7e32e41b48399018652347c949e98b5656f24bec6c70dc2239c36f8c09123f0e1c65c48e78aa652aa208c71b070e1044388836327be3fb429496c90a2122de336916683a3154c9dc40b98a8a1c642c4405b8c861bda02cc6e11f31005e971801680af0f441f9402385ce3352010c1f12609005e01093b7004602e4010897d123e005c47384ef006b1adc08b40178a5a016c393897d004604c40108343002e016434483c103a1008e01a802100b6008c02b88b7066a1adca0d48b780b6015c9298335020202e4967891e804722dc010c0210069005e00b802313d20822695c367127f191c92540218a5a005c49f8021021a13424f4c05b06ce005c01192f492f3041485a49578a4e42ea4a6c52d22b5015e02d8057038a055249fc05b126f07144c949318a520c4a054c52b09a9016e054805b25c60d1a495c3691cbd2486243840c919313dc22d48c78c92160a461c635217502de2968723246502a64a680b9016e02a49718978917b1b84a1541d387d6501209ad1a3196502de89f805a815334ac02dc13525c640b402d88c9006a14b423e931921c622f41f588c3118d016e02d80b70152015ca0b405b80b6583c0e9813520220404296805b00ae438c26784e726320fac35890b505ce24ac49093e91261074e02b81552022074c97181a9020224fc766895713d24e3449b503f819a033c867502d80ae046405b80a9231904d609a897d80ae016cac5494d80b6583a0e8c05703a104d602b813503a3055408c88b6826b02e448f893f016e02a402b81a9129a22dc0e881350202404c81c87e3074e3b341b7897c929b02e448f805702a6040497193fd276d23764a68ea880b3016446e49c986de27224abc059207d25467548e85129b173c7584943a7f2164ca5945858a5a161249fc035127e181c4ab805b0982111430185ff07d625344a893e9128540ae12a835e8e07190c128924906ba1ab417681a70dee1c0c477468386c60e1ca398682a0431ad435b8a96a023015c0a950078c9640727f8d23926f1390e879830c9b070e74b47453d8a7a390c1814d6588ce21ca67cccf91ac9340e681816b02d2360a681c00502ce340a7f5c07b26a133e667c816d02ce338a7efc48b209d39e6631853318ed33c6038807719e1341e73c84711a0d046e2b5811a9bf70d941ac4cdb890a119c25b90c5010d135e29684d699b3332426943f7808e0fda27dccd909f6336c2388dfa9f97122c25d4fc38e3a39727ddc58f033616123ccc7190f313eae04a84a511dd3e9e026820e9f2713143494f8f8c8616b412786289f130d9412891609f0f05941b04901894a2402712c07d1c493e16039912c8237121406a811b22e13e062c981fd0b713dd62d585ad19913dbeade85ab25360d443144f6d86c60d627b2cf7f1f0a4e927b1c02512cd35266a48fb69ebf1b744164f598a4e2fe27aac6dd0f2d0c66a9683189e771c34acb870e9e5701d414b909885f70bec0be4f1384a2363a786d33f0a4a4862167c63b058e07e41674f039e06311c31e8b489e0718ec31c8b2a9d9f53bc5a4863719153b2e2c991029d87197c38544799f36113423c4e5f8d7214cc81047058e0a0e9a72ec6070c021f5a72bc14b03991f5e36087d69c9f1b1c1ee834908453936267960f1c562112716c43f2c1d37f60408dfc9c570f74aa64e09868e35f26fac4d12c1e33241ee84ce9bdf19b43ee4deb833258526f1d52d006616b48b24dd7803257ca674c0cb19d1372e0408cbe9b570da41834da7907e21fc7c04d9b87d617626ccc59929a1054619f81509b2b129422d4d8d8f96221c80f497192e245ba6b5c54b2d3d35a62fb87fa9ac716fc3574d618532035cb1b823725d5357e1d390c12085356631c86769aaf580c0864d538d323e6a6a4d54d11e9337e2a38cde9a571b4419f4d25818e37d2674c467090a41ea281c52102ee1dfc3bd9001104e140a670ccff0392162266fc5db1b251e6638791eb0f3236ea66bc1a92b11185e1d387e30fca40e443f861699ab040485a48538d6a214a553c1b5154d334e356813a99a31b443044ccf8c663142666d36317bd1dce97484d4854b0a941508ec4843339846df8e671cb2394467e829903ae1dcc10c4289a41e0a223fcc7f917be06bc52f446f9cd211bc7374ccb85ce546223bc65f2c9d11a6234846f08ee35221a4c55b06913326084810b0065331ea3990068f3303843cc427f85e209fa205c0f3081508661528218801b03540064cc586ca3c0a661c0752c21330631f95b8997f14949104cbd88ca5c523c8c7270f210de639283789977121c6b04cb98e2e48c265bc279205532d60f195d09967031caed4cad85ba45325f1c03729bd277e31f89de87130cd41c4489d8c8e227256dc6c72c65298e31f95fe93b301c4ae949998dba504a49ac397126926463708e5e930f18cca2348258e3a2092427c639109d01ae064806a92d30d9cac948f38c764c0a478c63b2661229e31d9326913b0d9cab048998c664efa444c363276522062d0937085df0bbca20486b86c651da434c20b041e077cb03486581b2483a41dc43d233120e64b38164906f0364046481980a2))) (q (q (ReplayFast.packedGroup 6 0x56c60e8bbd0e2e0a847668c150a4a06d437487ed0f9621341a68b1d210e50e45bb86c9072a4f9c9518cb90a5e192c6139025241634cc2328bfe869b2ef476682a1182a1c5c292864706ca58346058bff0d8e32746bc8c2706d211341a6830282b7056c5db90cd02b643645db415b82b60b241b2898102b60b241b282fb962e18f45fc42c98c621c5cb0682c9130208fc4bf42c98e2e18c4b068bf90c7a18d458b8c1b047f1b1c64e415b9d9a056c11f82c92c320bec2928ab285f7586415082fb1af20da43ea8ab685f70a8458a93ab194d0b2615086b52112096e29290ba847f1c5c150864724d60d94b06851b0dd220743f4887d27f232a481183690faa301c5fd8303060e192c4f48c2082b73b3438b82a112da303c67a8b170a4a06d46bc888d0dd23f1c1b4829b10b61e143e582c90faa0c1c18186c72c9a306460d864b0e1e16646e886130a5e154c12e823f04b640946028cbf05f61214227815b020e419267ac7170542191c93583652c1a146c6028bf91af222341b4885b0faa0c1c1818c191836192c67a50d9ac322a7a866c6391765327638b8c9ca18b1b1c91d43c78d920cd41e350c1820a4e12423c84710b653623ccc7990e1542e660e93c7181d42ceb00880aa15f14842938bf4a1533834951509d8a4a2dba84cc5270a4a2fda7d7c0ad1f5d3d2e05780bf03913cfe2ad80c29e7b1c6c1da8f3a9a773cfc69d846708ca34da69dcf3d08e234ea79fcd3d1e9611ac79f509787d640cc98d508f89a2133c080873107d61712846c1ff14f14226b108b14a10f07fc58e5085870e420e3ea86088a7b2b6c29e508182ca0bd470644118a8a104283fc0db011d38961508d78802f005c7124feb802e3faa341c0170d051e6600b879899b3005c66c4f75802e3dd27f8c0171fe137d600b8df49bc7005c6f14819802e206279dc0171e75332600b8cc890d7005c43543c7802e0f1a2f7c0170bdd083600b820c8b4f005c2d34f77802e3dda093c017024d08a600b82288a7b005c29e507d802e422283cc017251141c600b95b0801f005c007506f802e597a836c0172cb541a600b953c93af005c4eb5061802e4de282dc0172c15084600b8210a0af005ca4842d5802e0b52682c0171a09415600b95a4a0a3005c921504f802e565a69ac0171a69412e00b9576a093005c8d94d2f802e34ba816c0172a59404600b9432a01b005ca3b4de9802e37a27ffc01721713f4600b91249aab005c6aa4cab802e32aa6adc0171ab5276e00b89da9f73005c8904fb5802e484a7ccc017243d3c6e00b8fd09e0b005c7dc4ee9802e3ffa061c017018500ce00b8032995332a46534c9d8cbe094464e4e1d8c960da41814ca985423a42653cb6f2a123042651c85529a1328642e8854993b15343854c29835e0eaa60bc5ab27852efe8978ab893d3113490549818c76502a289c65f0e2e451c38586a90a260d544ef497f8c7218cc5fe461f8a8a187c8a389df06aa572a4b3c5531bc9219e0fe859305ce1a9c78d47ab93722ada3d1c8f10f56486a381c63b0c662c6a372c65f221919c636394668a9b47144f489de869b192c905431986ce0f32150c0170dba1b8436f854d130225fc6068c290c7e0d342cf8c010a56389c18c816302c219c422b84590a1e50cc01986af03aa09547e98d8f045203143728dfb163e02440428ca7193a328465181930542124c3d146e5802e1b7c36e854d18520d343708c0d0632058c4c0852b0b3e18fc713867108b200cc12a8d8f0cc650cc0b093171dd119c631f91a71e1e0d3c33d960c8633005c36e854d069a1b7c614863f0dc230344c0852b262e167c7138c01139a145c3728459163e50cc38183611b1e45a418c80910ce11c0e00b86dd0dc2153460686df185226041a6852b0a2e115c22c859f0c7e389ca1986af1fa64c5c4e686e5163e300412a86231f3200cc04880e7010a32646548ca119461254154865703165c2c43346e586ca1c0a1a6c6dd0a9a1b846069347002e40341a6854d0dba1b846068163180214ac60f86df185226044b38cc5163e0214372834f0bde07fca4e8e1d19351b9636e854d0dc2303480686df18520d344b38cc5163e0564600852b0c7e4c5c5df8c1f0dca1a749258c17281a1dfc4258fb51e090d362a686dd0dc2303429586df185218fc98b8bbf06d20d341aa924b24d2380460b8c2b036a4a2cb1a8a451c9a2de2806c6dd0a9a1b84606852b268e145a7f6c6ad05da45a43144f99939a069c29585170c7e4c5c12983510c4a3ba68b2839e9a63094469880949c4f100c94684d49c3b3c04713409181223c0402685d888ef1c5c23b483f802e56dc019461f8a52151435485110c3e20fa4becbb50d5d15364be91fb0a99335635f8ab18a562ac2604c1b514752ed600b915492fb153400b852b0aa64fbc4b386c71c1e133c8c3805307be25f2558c0170a8a38743cc883e92fb37a44b9483f8a8a4a1a2a6c6e10dbe302431f871719aa1534601897d176a1b9455887e5107e3e641608693095a3fb41b483a31dd2451a7f6cab10fca1b842a68c0312fa408c5da4ab18dc2335434f869510fe1f4436a8c0b0ede17f41b483951562301c8068b6c9f331b8436f8c0912fa2ed46d583a499ab1b8436f865f18111536363854c8ce3021464f454d8e321b8436f8c090ce233542a691c68ce30e5c338870c99ab) (ReplayFast.packedGroup 6 0x18dcb244bdba7964d145ed42f5818241520afc02702bd047617a811ca203167488044558726115238cc6c70e313e4e3918f929f97035c7e542218d2a088210bc489042d179e06685e69ad735ac8a847999c1e1e6286cc72721b134c61b28d3086931b1c1a44c1f82b6307a678c07319e1490e1aa96269ba31b7c6e843a98a4a0ea2089c52702250cb614e832ca0df01e48375055816a415249ac0bd12690a7e36f829e84431b8c110524181a65ba2004c1870011085e0c38216a477190cb2b5231a8e656b2836c63b29c1415e292940c93b34f444ec45b5acd241b22cbd47320ad0fb61f685970b6948860ca8fb4999b1fe431993cb268a33328c6c5252319487eb308105142d425e36c887d2072212436f8595212e458a90cc72324d5485e2938a4ca4273a445ca520589d613c4b0b51f38a4a149c61e51ef88361b2c3b284d2a3131b7c4999188a3db14b48d451eb8a4e31228f3c6eb0dde0a2a7b2c64d1ec947961409278a287149c8a151d9820202a28eac5270a422afa8e6c52b21c547262928b94a38f149c56151c58a4e2dfa895c6dd2255470e2938a4aa3770a64ae351b3a80631d2882c1b5133114660b085189bff0d9c32391051959057e1b2802f0036415c806824902be030a094c2f50252057c07f4d678d8e030c8ea855d09c933ee8d6816499cb359c6728cfb1bfd46c638b961520a20c0a8d6c3992d1d46ae5968523168546a6365841b0eca13428d1c5250a4e2df28c8c5270a4a2b028c6c1af1435462e8c58afd0c662c028c5c6370c762e8260bc363182d462636e86df175d45f631b8ac6a2f7149c5e251718a821d9a8b3c51f0a46315a8adc11f22014566908829297fb03641474b1b8c963c2a588cbfd162218d458d4bfd8c6e18f45fe5155a4a6084c8415153911a3e0c8b7836f0ad244f26decdbd294145462a58766a29b03742bf514b999213428a3c5270a422dea08ec15f0239450e2908c2ea27f1adc369887d022e5984525513b86de2af2899c7c10f9a3fd2898d30515390e76882828a824f0e6c38b86c90a5a0e74093512f81b60c52156cdad055919ae4eb916487370e6c33594e4a24f0ff4893512d8aa6144272ed1f927c63972895c6df15dd0ab611582ad051544a6aa28a88a24f16742019068a24b332492951238a42149c6185121a22e043288cc4c5097e47520edcdad03b5445e367958ea22706bc0da8a5ca21f06d4a93510ba216149c61d510b8dce3b4a883d4b5004940d6a639034a20b15fc14751038806412a880c5a11a91153e05780bf039d0e76364839d0a9e1c3a87dc635089a50ba87bc64b29c943ce7fe9524937b36844de90228f3347ec3cc9404a1d708f408850e585da4392874c25106d237ea873c5290ded4396b2194a8a1b736b46cb828aa163071485850d9838a575a866cb4b010a31222f8c0ab015e157a261c3670be112f625e84c301853c86154829d1e41423e1c88393018525fe847897f18353e9e1458fa7051d42e625f80c2a11f25fc31a8bf8a107580c841508982560432843cb4710393fde359851d0a663fda841c40508f942060d380c2a02b37942558f1e9f8f0bb41c0939528493e46095958a8e33152438c4e5d8a823e423b5c63d0ed5079e1c081e68f330fe466447198e321e62646c6dd0dbe323270bc0f3065d383620d960e99eb0d94acd4cd78a4e2daa66ac5271621329e22c8094993b0b9c9964c17a092415a4f4d03913674054929498ba27a335c38047bd835253fa3b3c52d0ece494a3b9c54109c91cc631c95b28e4312b4a4742c98c6626ca143c53325f5056e0ad82c90d7e1c841c386830faa0a1c29587bc850f1afc1c38cb90ede540414383630e421c5cb0a91a90cfe0f247da87312102331a398c2930be2223c02a84d28593056c35f871705920e54176876f0faa153472e86f51c19115617681a503421154199454d85da191c1b28dfb257658346d68411a7260cca164c15b05921c5c295926b19aa47ec0808731211e2edc55a8b7126da303a164c15b0e2e3b3472e86f5059232742a6841113d2262a2a6c773193a056c38b8e5d0dea0b2428d86f115b63b347d886bf0542197c6e18cb91a1a15347b7835503d60d44b3f8c170b223dd466c8e1707d63c0472b8ddb04162c5c55a81f719f132760ad87171cba1bd4164851b0de23b3435f8c9d0822329c54f8b5928922eea653c2a1131635e43f683690ede192c33f89b30cee2ae2208c15b0bfa1c5c72e86f50592146c76682a1176e2ad45b88c0f183630640da85990e6a215c20849e98a4a0a8437487cb0cee2a34a1c8a7893172acc5b7944918251dcea11815a889f0cf46ef4411a9a2531489e43c7870e0d8c36484111e3d056e1e3815b070e30744f4830716ee309c173968d130d0f1e0ad8363070e33d41e386c91e3e5094208d62724110f1e0ad836305920e1c3ea8cf508220f1c84c82a10e6a21fc9fc898b194d0f1e0ad8cf5082242641b182c9070e59ac1508b170e6a400422783c70bbf53345b8441186c614b420883131112177c0b2800b0ee5177e1c383630e2e153cb1487110bbe0f2267ac15b070e56bc28d836313d21f5416482a11d22329a654d5011f69329e150948b16e5308628d8e9093d30e2c841498b85424eac58c496d85ce14da227cc0f0a4a28f485c898a82b7056c60e834d059218ec1b28b1c869b)) (q (ReplayFast.packedGroup 6 0x1b7c27590bb0c6a2f143018bb28997252436f86b712e9012630780491efe221c3f48885108221f481c86df0d6e035c9139013294604040da84d11e5a1bb45aa86c71379035e28d901680931b44024833f0042183c30186b706ca1b7c51a85f701ae489c32483651efe21f481c93fb202607c4080956309a63d343068f570cfe0a4c432815681af146c71084ca8093183c323825913660d947bf88870fd22214420887d0d6e27a40248c2f17ba30e44c693fb20464d940da8da103e20db41b5836f058215dc297853118920a2c14980d71dfe3e5c3638adb1ef60b448d68ca893d340e480c49b38dbe18d4748851b212e2f72307c9490c1e37c436f8d228c1f25244d986490dbe1adc01086d10da621f44418859244e18d4982833f13d207c451a95630bee3d345e3860d0c1e534251ac64906ca47ec3ec960d280a383c084810b07fa00cc2da824d14633aac347839c944b148c85d49b38d6e26ca4c2ce0f1309288636a8a1facc221f250cd1e3040525361b28891129a332250bc5271d2128461b2894c940f1b7c82a49b38da621f44a486df103a598499949758c6642ea4a6c2f3049a0d7cb41800a8683552c4e6402180420d044a68a2109e213bc5ba8b990a5a11f48f68b8321c60fac5d393e91741253635b834112ea1b5443e9039004226cc35b86d510fa212443f8a5f09d629044a6860314c925365268639149a485c45e83bf03a629521a0c341129a1b7c0108a07142e18d429390bb27161ad45128a1f1d9a481450a83ff23dd281e1a0894d0042287450386b50d66287c5128ecd240a286c50a852523de0faca3f4a078c661b7c6a790bb07d6148450c494d804213bc2788341129a281c2968ecd21c62de466b948516d5281e36f8b6f23462df41ff863523de42ec35a8b96929b008427784f10682253423e8ecd07d6281c5b8960516f1281e23e83eb1d9a47b4a4386d51a9e21f4b308b7e929b1b7c5ca8b6f129a18cc28d947f21760fac35a91ef172d25e69c5947f1749255e08083eb26b125365ca8b6f0c6646a42678ee5172d0d061a086b70dbe253450889570daa21f45038e910a3625e487184cf0fb21ca468b85632cc22922503c6370c6a282a4abc94d06821adc36f8a070c6e255c5144a11929a0d0435b86df168e3a4436a887d2386353c1f5940512f359842908a46929b0d0435b86df004213c4277894d12f214b423e90e316221ca485790ba92f31adc36a887d0dbe528c4bc966117ed25e661090e2929b1adc36a887d207226cc4bc802086830f544ba86b70daa21f40e686d106821b7c508894d0de21bd428d8e910c6a29249fd81b526ca27dc0f88e1c9423598451443d58d6e0f5436a49758d6e25d24bcc4ef0dbe253428d94031d2125d61738978929b1adc36a887d2072405a010c021129a288454c8dbd16c9253601086b70da621f481c8035140225347fc8a10929b0d9401080351462280435b86d310f61f3443e9039146a1d5c1b7897514e219244a686b70da621f481c86d1068a008401a8a3114021d5c4ba8649286e07c444387e90ff207349474aa1849a165a545d0390eaf07f4a1b427182e207dc138402180421d5c36c887d2cc2285a3abca8b00421d5c5508af31b7b1b6444387e910fa40e46148b5f820a08e417e4af38dbe29d431b8ec9221636f2545c75700422a2c579810503ee346a550caa10db221f4443884920721fa45af8977258e2bf4864813f05f92d7e54a962114e92a865458aa116c11d5e666875716be0734368834500421b7c7b28ec90c6a16c481f86d9110e1fa443e921f185208e468d503f8db2221c3f4887d20721df455283ab020a05f468d961300813d968c68e708eaf1d5c666c7230a5a49aa3abc02116be1b6444387e9110a21047b286e70c6618d46668a95125a2e542b99281075615dc0c9829b09121d5a7b2c6df1d9247245508dbda2c62a4a5afc02115162a845b08649016e1b7c5af91630c6a2d6a550c5950c6607f49c74a358d6e50dc39d8233294127a6b308aa0804344fc01086b70da60f564f4887c8483191405b40218d6e1b4c43e802104820f5435b86d3110e1fa443e9039286e17dc51a823907550f5681c8e312cc227da120c6b70da621f481c92691ff20902010c02107a91e3e908869287ab17dc32285b107aa36f43c74e1da07e39426dec1cd0d6e1b4c44387e910fa40e43688345286e28d41b2928e946b1adc369888310b2444c2cc8f650436534451a8e1d1b794a3e1d5903f858208cc14595cf1cb11e3e0e686b70da6221c3f4887d20721b441a28aa506ca394412c86b720260eac1d3804505820a6c14595cf1cb2075c81f878e87ab1adc369887d20721b7c71883d50c6a28a2945c63514f54a2698495c90d254a1e984822f2b9255a28ddc23723751d5e03180d10ead49e620f8608a27f012489f51638a4a3b22024c6b70da621f442492c722c6217431990390dbe489ca1c8048a4d3404c4f9c10513e5486e23e83eb22c64712885c51b08fa438c394914696532cfca938b289be318dc31a8b0689f3461c4b9912c89971b7c35b90991a2e3d9488543d59be228b2151c71724d509068098105140d012602492290b2a1b7c80981f526360f5407680150e661e9c26584f92a1a486c15182409e7f157479f526188c63ed2923c6370c6a2bda8a8c5231d212866a028a18a0ab) (ReplayFast.packedGroup 6 0x28ca6dec42b1cd5369e2908525185930266048a26945b28ac2998a2c9b4355ac8ba835a8cdf1b1c33794e68b1b115c2c64d89a90e1b526c0d1e909cd258603f80791a7625826bfc47d226a420a6bac47d07ba420a609cc1309c935be2158ebc96534f8c700897293d32ca44f44d4faa56138a5cfcb9f1a99291e523843708723c92274c4e9005e11826a3c87d11061eb485b823b1a3625e4691c0852a75346e58c821b15e9335e2a585471dd11fde3fb8aec99530f747e9497992f22daa62bcd01085633b40028c5702d235ba63dc973255e3c3a62bcd7f08563602610c5a52799304e05f917297ef133c37885c897bf2f7c50184eb13f52f7e27884ed15bd222ea63888a978f19142d185c897772abc55d95b315792e9e67c823519c92e7e21c842f1a8d0eb607783ac96d3573c29d8d8e96cb14b47eb48ad9dbe04f46e74773915a1dca59fd72121f2031c69e4b29887210dc77543ad875a3d12579ced9085e3b7254bc6290c5601fc5da42d985b20ebc12b8f6c94e329c411a82371d4929c676882391d1d297e760842f1d7d295698e8235149b10d475c4a498b06457a523cf271e5d28d606380cd19f927a677684351df526f63ed8e6e9367171c400498f886236224bcc21b17f50b4e779842f1df50196067823705a643840324975941228ec3b48a3692af3bb42158ef2926702b405e81ca925f09cca5841b9819a06e2461c43708623c8c11c8eb29003200497c92f081df10c407747f79592113456a47738ee63d023edc4351cd11dce2158f44865f554419747298d9e04943b9471993ae412a353d1671862147461d45a78a4e148459042718dce432416382708b37148462b444b8a422b321edd2850b4e41a206bc6c929d5008601080d707b6149c5c143db88960f6c318802101ae2e0c31e80b7160111e6a02810107d6499485a444b81ae00845b28b991706112c0da84790c062dd223cc4eb1b4e549a225c0d700422e0c5cc8ba10c7214949c58baf0fb251343fb43db81ae00844998b69231242ea1eac3eb0225035e01083d501ae14b436f925308fa438c0808729228e4e1431880b7248d0f561ea851b01ae00841ed892f0e322e94821887d1092486a1edc0d724a6255c23e42bb85761c321eac02101ae1b7c1ea8ccd23150f566f39384859714845c440d78042468c01080d70dbe0b2c92390bb1d921a649c2810123f6497c26983eb07aa2dac2758b7c87ab1b7c1ed8afb1712113408942cb8042035c16583d508962df4275925f16d5112e8fd86df0c6a21d485d938510221a6492f84d307d60f6c5c4844d28de35d21edc6df0c6a21d440884eb08f22db21eac6df02024e1431a8b7d09d6180c5b5437f8202497a165c25900421b7c76486d90c6a21f4442888716b62df4491877d10821fa40da8da120460eac2bb852f09122a3c0c9829b059644dc00887db0e9e0f54083907b197e05644e68b7b247e0dfa1eac6d910fa1df468d892702f9035e01091a300421b7c0248ec907aa035c36f8979069b1f849c240d78dbe1cd443f86d50d6a1b4406b834c87ab1b7c02487ed109a13ac909951116f9035e36f85ff173e19dc54b40498c6618d45bf402185ce1adc85a810124a601248f980490042035c35b86d510fe0b9c85a810110fa203481c943707aa221442083db0896098c9b294a288972cfc0da925f162213ac59443db8d6e012436a887d2072008417390b502023a441ed8ff90dc22b4c17386b71c7242d21edd1fb29a50f565868bdf0a4a2f2474c88bd010a2f5429580a924ba0facaa18bba81af00845a380d6877f1b5443e887f10920efa05cc529017100861ea88c30d6e1b5443e90390092404c080836509a600843538c3c8043230c010804927f61adc36a887d2072404c080925f09a60fac51a8365008a0b9c43d87cd0262593435389bb182631642fb8add18f607cc10d919b0b361024264844b07b51a9e35b86a70daa21f432493fb03e240e4809810100421b449b282c105262194a9848c380921a9c010836501ae132c46180490d6e1b5443e9039188a1d5c56348c38d6e1b5443e90392026040426886ed09a60d949fd81f1110e1fa43188885108218e463a81b520464d94796836905820ec48d8829305161b1c4328089049a26f40a7923109d60fe44bf40d78d6e1b5443e90392026040435b86d510fa40e4424887f23f6134c06b83eb1d220efc93a46a787aa01245ef86d10d4e2f2435b80210daa0b9c85a88850202210492f8bbb09d6549c0d495308d4f01245e48be70c72149c35b82e7216a42ec08091fb289d0a4603e80790521183e0f893fa8a63166432694d08997191c71b404987aa1b7c02484cb0d6e1b5443e90390a6213aca5180d71d2114c635b86d510fa40e406b90871d22180c58844cb8d6e1b5443d87cd10fa40e436f80210262035c74886330c6a132c61c898905ce4fec809964d146a01146168ac10bee07cc61d85990d4e086c264919a89971b7c26586b70daa21f481c804901ae3a4431a863106ca008436884eb0a62180c9fd901326ca06d419f8aaf03e204041608e1d09a6219414945318dbe1adc36a887d2072035c74886350c6618c444387e906ca25fc4c79365036a4fec80990230f6e0b0479681f102020da41458c4909a61f5436383f9049a16bc83044cb9292012436f86b7099614c44618bc28a63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a2c3388905164e2bdc35a821b05ce4b3ca1b80352c9a041ca50830d03e60da40c784090c963c842b88f73095a15dc0d9905e8813086c43d87cd110621642eb8409233519c636c8885108217dc31a84b10bd614bc9478b4d16021b6443d87cd0d6e4b3c08091fb166a086c7fb94a10ce22d52947cb6926394a2ea51912996d229c2845c1f70c7a18dc7fc8b8301223a941328d189e33422c7fc4b2395a613ac15090991d222bd2569cafb1646149c35b92cf1d22040437091fb165d19ce0fb8ff9234648f2032c06b243e17dc810919100ca4e2c85d86e10d3e1b7c85a8101053247ec5698ad7251e19ca14cc5d901522b4a032c5f720421b5443e806b0e4a191490f86e3248e496c8be84eb0b3e17645b48ef300ca0a6494783c38a56461214cc6d510fa45f443d8f831ee619cc32591290dfa1b5c297836909c6376426890dd26420f0a032c3a10da20d0c7578f191dbe00ec131829900ca00d453a517da2fa4a2c542517d8dc61da48be525baaae29fa923cab314f21da455752319d923a4454984eb1519487e322852d262e01aa717c1f71c5d3eee75782391e313d463938f730b1e3eec0e382289e9b19241494d3f9d222e5c2758b729a4b53046d3881c9997167cb2c86c71fe1327e0828a0a9777591c6924ae193e61762035c0210bb201ac4f9d23b009e0af24bac2a121323b22035c5f700d5166e17992ae8ac706f40e1822881df07dc9fd406b80d60084320859f0bb2180c7798b690da20cfcb2c83fd080627cc2b191fb1a7e521c10c8ae10daa21f46658033199203cc0e692cd02321a4407782a112e9158e4f980210bb201ac5b486d1067e180c2b18c9f0b364b34570c6d123222eec9c584eb15c127ce01085d908060ff403586410b3e180c7798b690da20cfcb2c86e30b3627cc8fd8d3f290e1b5443e8ccb0066332407981cd023225d40778691243d332e01085d908060ff4b2c90111996008269fc0210bb219042cf86031de6461a4f9c59b004217645b486d1067e158c64f94870daa21f443d90391f064b342ec8c9f2cb2167c32083fd080640443018ef32252332c01989f30c963c3c949845b2b7a3ef43778ebd246127ce37e852f2a46138c9d29013023e27ca665c59f255d327e32f87172525166e01085d908060ff403586410b3e180c7798b690da20cfcb2c90110d5e1ac436a887b1f06086439186030bb24a3c2b1929301de1614966864b0cbe496c55e45638d1e19fc949406b804259642ec83fd0806404436880212cb2167c32085d907fa01ac10c852b067e4abc8a581cd1ce24a4455242198e4645c2035c6d100424b04a4386d310f61f342ec840307fa3c0419f96591a7e404403582191a2e468c4a491910ac6332c2cd4219aa6a4cbc3708c9f186e021459c406b8da200849608d3f0bb2100c1fe833f0b3e596495780332cc600842ec928f1e022da4368833f0c820734035845b1d7a55bc3308693259a1bbc5529231043101ae0e686e70dc600842ec8f0116d21b4419f8f0f0c9619fc9669247154a1b5c7288e6f1cc233f4736829b00d534fe2ec928f1e022da419f87232526198433f92a51e323abc69f8edf1ea23d3414c823300d54b0601085d907fa197c38b95bf1e1d4afe34a932aa56f149ca1352b588224aea957cb690ebd4aa639190e6a54f36b4a5d529f964218dc6195299811e54bc8c452939e1e190494786932ade4a92948ceaf046a08e476f8f190cfe592a947c67d1f3e3c3a940d445075e0d62934c6390c762bda932c6390c7629ea92ec6b30dba410c85d887d1502520c31c8a7aa48f2a748948e9095032a0431e8ac2a47f19f43c4425f80f229c412f522793ae1aba2edc5db11e9097e12f88d6a43f07349668aa517be39c24b1c6d91d9222144b194a2a437556459b40e58cfe039290bc45323a6163a909ca57089a293a902c21b131d1c469c984e4893f127c24e8710a3e72b240428a86906f20dc0a740e58cfa03948285181a3022fba8f8cc4718c611346454847908e4b1a8f6d68302c947965e58bef089a2f5a8f1d2bb04ea1c3a50dc21b143547267df91f0a36301348f251a9a80256a2339c63f0cbe3dca1c6c71b071a19ca8c6c647015a0b5c15a839c9947149c2908c34936f16544db8ca2871f0c1c32f838d071e12f4a47518b98ee06d45f45189a0fe474c34949df845a573c0f489dea30306d464051678a4a32021afc25106bd35ee2928b4099db149463b472d85824faa15dc527189500166768d7b000908c6118872d0575457e8c991350b5d44fe314862b0b56116a89bd23b00960af21bdc03b06f51e5e2938796a21708a43144fd7ad4a3f5a870c03308b217ba857c69727a51dc63b8815ca12f06bc0bb50878c721ba2841c6390c762c8a82ad52f1f2540fe5f78f0d19014066a0095a6a02f31dc5d18c8f17d2318c29987b89faf312431e8b4a9eff1b743708c709ecb0c046174f458c7218ec583435f86be3bec0054f41977a30ac4cc8b769e5f02f412b8efa9e4f309c5ff844d1815068eab5927703460d6a136c527010a09b2792c359073e3bee1ac819f06bd3bce4b991810c4d3b9673b84351cfd3b4633a86929b7b36f47344ebd81824f1271bc6a907d1388636e94b893030a845fd811116310bee4c082fa932f59541454907932e24544834e1d8c765aaa5f0c1b1035e2f826f8ca61036a) (q (ReplayFast.packedGroup 6 0xda436b889b07124e2c4a486870ff21934889494992d628b4082814500c62a92483c3650c061914201899700fa166a471c0230ba607ec821887d0c060cc447189490b36501448349499c1e26144a44907920e25243738d249293241c36e938b12c6528c299929e920f1b74293938b12c6528c31a863d0a662cd2471d04310fa25249c58e99161a59845834883868e334a406cbcd00450cc62968e4d06611e3623a817c8d4f1a3cb064687874e357c3f2887f0daa1ad46268635192519ce01291f88ce31b2465c43c7a41250946d683c68ba7180c044459b87fa445c23dc40307fa1c62204c8452c1e0494aa6910107fa2fda1dbd4a309d62c42044c5f701120b7404487250c8a07ec0118409076e1b3c23d4571866a1a1a204c36307024824a12960d1d120f1e9c98328811317dc0444389955a4e1c9ba86a6811307ec01183890c920d9c145829301121c6c1c58f1f1bca40541e482b703363ed2044c64916ca19241b3829301121aa405d92112abe483a1c4c02303f60e242048645078d1026011833107131024011859b00460e242e98e4d0a5615c22e9c52d1c99166e1c583cb1c9915c63678125299111ee19a82ed0702509495384110a56099a204c023066a07ec3228409078d099e26895fd04cd0f1e3928363070250941e483c7032a29244998fd51da1102601183350663494cb01826784264482132c86529fd0226904824d0c9209fc1b1967107020bb415693250666489c04493f729fd080e092910083f7008cb2c85d90b3e07ce1fe910280d71c9487781c104521a4a032c381284a4e4c19840618b3e166a022cb6b0c6a2dd2011c60300c201ac1b3921f0da201142fb889d1bba32b439282dd2b9e4b341a1806503f60f241b4802303e6080c2758b6b16e62dd450f93f884072df44bc8a21173107ce0f9927080471adc17386d510f61f34185810f0046053a0fdc865063a134a0f9c59f0bb2093c9aa83fd10ca13349cc4065808a01ac0308cad05ba573c538404580c201ac03285f70e4a0b741bc90210daa21f40f984eb008a2a3c54884b12cc23fdc54c8c3b153907ce557966103f50116030806b06f2487c8c8804503e6538c55f41f3808a01ac0308065243e07cc4ba40458bee408436a82e710fa40e4030806b06f2227403282590b62404ca1b8101008a080c5628abf2c9a0994a47921109a5099647186d510f63e0c44188590c963c2c565865f158e166472585d30ba20f640eb8a18840701ac03082dd00ca18d40f981fb9e522ae20f9c5f720421b5443e90392c9a38c4a1b9013008a0b9c442884110f61f3412c85b12a4e06a40d694ff06d252846e081d7040643fc3c64065a43e2a4c56086b70daa21f4b308ae115b901860f9921f00c20194160806b0bee0b840fd84eb1646241c58885d907fa100c33f8d8f1e1e08f4223826503ee2bd458c86b7259e4fe429e810110fe134458f91fb0dea2c4c808903c84cb351c9fc898083f701942fb93090c8a07cc030921f12f21b5443e90391646528c2cf85d91de61a440fd8afb0c7a2df20fdcff9162a481459e41f3a43e018403586450bee1c9481091910daa21f40f984eb0542491a0f9d25b04ce2072030d21f04ca11ec0308afb15ea2bdc36c84b110fa59849478b0080c311ec132921f00d601844ba86450e4a2b4c66586b70da622144208523096217ac2978b551d21018635b86d310f61f34173847b04ca019490f806b0c6217dc984867300c22c4468d859f0bb23bcc186867f021e3c3c98b8e1909c501862fb86b70da621f481c943703e607ec37382e710f61f3444288410ce22414593821b1c625934a50830d00c21024154818f0ae2417a338c06b0e4a19c2339c5f70c622c5459e94a30436167c2ec8ef30d220b4a23dc265078607dc032921f0ce618c431e863716d62e0c2fb859f0bb23bcc3488a5e87871adc7238ff884cb019490f91910bee4084369887d110a40e4406884104ca29e453d8a7514fe12c480985772cc205b454285d907d619fc23d84471e1d09962fb90210da621f4406921f232209945498a8f151a18f425896610902366c54c42998cbe363a132c06b243e01942fb90210da621f413290392026040440687250c8a464491889750dc21b7c14c83eb04ce2c6c1e18abe963712c424042678dc20f0c5664265a07250dc2fb864520fe1b8c92d917d04ce491c2cf85d91de61a445cf4065a43e01942fb826516362c8e5918e830d2a1ad435b91a31a7d3a0e36a887d20723fe49bd91a30d3e42ea61dc6450bb2197c78784772ac92c6e035921f0c8a1c941328b1b15a625d461d8ccba2c60d8c370960d164130ee1328b1b15a6148c36c8885108212c42f5852f00ca099458d8ec916ab4a3c7b194d295a7487c5694b1b84ca019490f867292f31ad435b8b968ce71b6481d86728baf0e1c183426580d61c942fb864500ca487c2eb826512f22c545888af51632167c2ec86b7259e4fe41fe8403020221ec8fd8f8316265594665862716362c7a4bcc06b0e4a17dc322921f09d613c4a518afb12162cf42cf85d90d6e0b9c96793f90202041c081887d23f640e4ab294370c4e07cc325840884cb18f40fb8b5509d62c444bc8b6901223a0c1328d0896ab2df461d957d1ff1175e03285d722522c422ebc06b0db221f481c908b110a210443d87cd0dce1c942fb8645243e) (ReplayFast.packedGroup 6 0xd3c92140d581aa5ca23fcc6e71b3d1e7616e8dfe8b3b16748ad479186a23fb2237c46f107d1e3606d906e8daf14ac85991fa8cd3094466293de81df03bc36b849f995a227438d8387049253fcb148fb50cd2127ca4746d781de1b5c398cf1f0d920d8c90492432849174e2e98d8d24d11b5e07785f58da20ec61c3966b06c61c6c3638adb0a7a46b43418ee906860d360e083c8856b19b488640ef81de17d415a80230dae345c5738acb22562bbc1d8834d28fd1b5e011868b2c320ec4667468b9a2e31246468c790762458c74890bb09d613bc5d286b5183e1a2c53440ef9a5603ba345ce0d19111836128923b13e644dc00d801f015215dc35691ed249115de04a8fab08b50ad615a80ef0da232b444e85770d160d0c124860c8d1736dc0ce8fd501b23ffa306c381284a53fc7ea92208aef03bc16e904310fa40e435986dd1e521a1cad7851b0aee42ec31986390d162b1a2bbc0ef056a0b746568f290d0e56bc28d83790492410c442884110f63e0c35986dd2176191c16e87252a8e32b4ae78023236615dc5618c45185e2dfc78585332b2a192c30683690d260a14a7f8fa31df115de6ee82dd0e4a191c31a8ba118c23c2c29995950c9620341b48693183615dca7f468b8eae2e0a343c3350702067215ac0ef195a227415a86d104921a1c1a18381284a53fc0ca81c724024862343cdb7033a06fc7da8369097e56d444942b5913a377465682dd0c8e1c9c0e294ff06d20ad4449864b0d2638a488c814e83cf0cd40f345f581de0b747944577837612f21e1c64316c903be01183c301de3f5cb1096191511088611090af217512ceb108b2c81df0f0c0778023096616cc345857705da0e049be94af193d15de31c9618896714b42d9873114f60d8c46096188787008c1e18b4b01de2b9c0fb8fd723d612cc2bb8c79247a13ac2778c1f1c1a29a22bbc02301de0f0c8f590cd16962b9c0fb8fd708a6326c6878335218229a2259c023078647ac5a58ae71fae322435a86d5217621f434f903926f5114e8e984532bb10f0e077802309660f0c821887d20721acc36e85f5120e42ec2bb91c68beb1b345a3854d0b4a4dec17286ae87872c948218885108256cc31885ff164a2c5c1e185eb8a5a10622bbc1f71bce0bf2259c0ef004612cc821887d20721acc36e85772176471c8a181f713c115de318854d0c7a1c940fb82fd020a0d8c1c08a4b2c1a0cd41e344b389662c942f58b3b0a46410c442884110fa1df436e89070bea283c0d8810509de1e342bb45f5921e0cd436781252c1e1edc09d8417205917ae4878b252b6614b43188b47118213044c983bb1ea112ce5929043110a210458b833107872cec27585eb2a4e14bc42281b1141d03be34383c3004603bc259854d11c616cc36e8a7f14f6454453a44b380460f0c34380ef09663f5c0fe9621044246ac32944b380460f0c343879101df03bc25988e281df03bc821887d207217d44418b248beb410c43e90390d661b742fa863d144a4944a1b8b948beb2cec2918afd1676410c43f86dd1d220d8c5a388c10b4a298c32e8e010a56111c7d495cf16624fcc2fa46878dae008c343879d11c51a1e34388e28daf1b5c3fc80232c4207f41108fd7160a285c59647f98dae008c077cba501de2d2a1e1c0230ff20f0c34588e395125884573468ba3224972259cad91586148c92e43c38ff2008c47184b31fae521c4a481fd28b231fc5d58b5114da13bc1e144b391c61fe4a4380230f2212cc34548c192be2d1a345d4f90d1512ce821887d207212cc34588c11c622bf2471d4870046238c7eb894903fa5164b108b5092932e9478c8b4a8967146c29584b291c7410c43e87f90046238ca7c96191291257e39292709293008ca7c86dd120f2f7440e48e3a08621f481c86dd0262521c28d852b0966174c40e44b3a08621f481c938b1eca12cc460c63d11073fe45bf44b3a0862214420887b0f9a3e0c43e903916762bf45a2890d164a397c2998f0b04360b9cb2682a906ee193c186905f036612cc2ba480d89d617aa3fcc0230ff220345738aeb153a51744b6480d901a1b441a1852d0e4e0d8c20c8689078a1ffc966480d8a5a008c36890b10c111fe636b80230d0e1e762a6904310fa40e4345865913de38c453a46d78dae1e46821887d2072174cb0c46d78a5a008c343868b0c621062345d04310fa40e49c591c51c62470a343c52d21b21e44297889b06d20714393836308321a2c1e441e983d218a22e9c75724d115369328a808a2b0d8c7749049078911be03d807f0a291026b568e1d1ad90ede40089608713383c8939404804717dc0114311825604ea133c0cb19b50176325895e8047008c02e81fb0ba61b44301840904ce1bd41a3879c83f714ac2a9912d179a493c9cd405d8ba60c441c48c4d0daa221c3f4805d0c0619140fd80230d9e102413388c10dda1bd428d852b0b364c342e484d3217616841db91170a9a275c1b4804b05260b041d28bc309de28a21c4c6d10ba60c4402e86030c8a07ec011840904ce230437a851b0a56166c98685c909a60d1c2d08101222e275c0259385039a0edc31a82930ff21a4423743118c060cc4011405d8c06174c01186d10662102402e8347062101760118603081220342d1864503f6174c4718365120e0ab482188850e7a0cc436786d111060d1c087940500ba))) (q (ReplayFast.packedGroup 6 0x18c4b10802116fa2d6c57b83bf0a6e4fe4172888704a20ea2110c22108131adc64e8014844308642e9801503e22df48d193d5170608847008a630cba082c65b948f0986007ca4e83fa844307c45c086b527aa2e0c11090a327f249a4172887b06f23e0c5bd823f246e24ac5c34219843200540f893fb004218fc00a81f10aca02dc93443bf848e2e0210cc2190ba600540f885650c664fec5c14219802a07c42b2801503e24fec1e1926883f70e3c10540158242008c00a81fb188a1b7c2048c49077e086461c8bdd096618c45a3836508f107ee0908023002a102462483bf043230e45ee81fb185e1b8423684b3a17625248b186b5020a13ac6218a4b1c1a25e2204c3bf01de008c00a8121178a086461c8bdd0d664e2c9b2863105da12cc59282c715850efe0908023002a03bc5e2821918722dfc1df8c490d6e00840da8bdd27f64d943068b2504c618ba1dfd4710f72040429991fb185d086600a8023077e450c3948023002a0efc10c9142877f04840118015077e3b3462443bf802a0484011904310fa40e49c586311bce0bf4a1e80b716490af638b82bc858b0bcc3af4121802a008c09082c508122f744a48101077e47ec93a43bf8b4e04841628409004600545ee938b0d160efc0778021129204142a1902306d2040436790bb1d921a6427587d909a6134460f86ed0e1e14bc7168a651f36294a2a1cc7514b61b7c4228679217614bc6a98c54881303bc01080150046494c72e810112c10b162d380ef0242008400a80230c6218d45a38365058a31d4204868b08f31c5cb06854323ad102617684b2858b14b423c41218b4e005401187dd17ba1024162894927160efc080812103f604143c68c5514b61b84b0784d121763ea437886b51bde31ca090c1010d9e04145348125108a47eca64819b02410b1630685a7002a008c5ee82c50c5e00540118bdd036a2e544a48e9102021b848fd8c548c5f0efc3a842c5858a2cec57e910516950b161628ba51d222524370810123f63192162c0850dba1acc99786e90f0a0b140da8d791da618bc441905702fa0da45b88a1d02b204043db84d309a20fe437a900c858b1b7437487cb2c9a22347c1873f0fd226d45ca8d111332541c92c916f274a0b144b644098b4e1f74011863d10a61024236c60d0df22602204c5a7004600543ee863d10a62f74306863d16763f5c0da90431abe21f444283690efa40e4414884105da3084204933f05f205f40ac86a508da11d41ad85010aea1bd44888f6488130bb408081050812134492694a90dea4a9a429c015004622543068b3b15fa06d44294895804622543068fd6912b1b8c821887d110e1fa4306801500462ceca52890e90a736acb1a47dda4a6040401180150fba214c4a491430e531ca42a086d690a7494c080801500464ff48e289488fbb008c2d3863d0fba1b3c318960308fa492c1b2891505da2f346bf897d229e337cac847dd8c62494c080801500461f7480987c11f063b34391924b0ece0d94297916f16951f7605b8afc8f1b36ac81147519b560e9a0cfc931033e48ec356801f0aed169e0778023002a45ec2d3802117ce18d43a888450a5e18d436f95b317d619e45e88d5321751d464b18a2e8b4f1834011801501de45ec585863d2b6625245f5810109a247ec37886ed17a21f74370948b17c90dae2949218857b18fc6d94015857a0054b0c919106d50efe3f187e5257e207200ac01505da0af42e980ef004618c431983bf168e30f45e483650966314415191d70a56150e1ca87d5235a43cc0b244b3836a0d9435990431abe4d9443e836905821df495d829302b2372a1dfc63b0dce005417680ef0ba60af4011860d13023d148418543036a357c1b48c212c1e52a45938407042a214a15ec52d0ba6005401182bd096611e4b1087510d922ac41df92190b4d1d4629683bf0a42397461b44b3857a174c30684b2877f0efc44a894889673b3425942bd8a5a174c01182bd08f25884666938b2cba29ea23cd219168d0af635982bd0c1a11e215ec5d3002a03bc373863b05da18347a282bd0352264c6108330857b410c44387e910fa40e43be8d5f07560dc415e92528a87410c44387e910fa40e43be8a0b193e06bc9be82fd02fa357c1d582010192021c1b88750857b04049be82fd02fa08040648e72833f0af491d9249246e3ca43c6801b033e0594b04854308ae14424c0c6711fad25e60ad8c0092eb48dca2a8f288f2b07e41374777810a3cc2399c3950d920bb4267873309a61bb48f14733872a1b2417684cf0dda1bd48544671872a19c22e9c52707df18e41b5436d8b4a41a21b5c3bf0fc2252200ac01501de0084b0c860d0ba5005600a80ef004258843068a7a802b149c31c836b0aca07d410083bf12920fac1f7810106da3a4437080150152135c566436dac4203bc010860d14e90dae077802101de58843068a76802b1adc36a88870fd221f481c877d2c9a4d949129023002a1ccc1b6836b0f7e1ddc0ae8795197d25b624b8e40877f0efc34b86951bb525ae17686ae8fbb1b1433688b70fba3dbc3864963820a2522487cb9516fe1da457e4479a08621f4424890f08f247ea4b0d14312934e1434a869f2169243e821938b10fa19642d349078b6240623afc5ad0ebd0d06295834091c700bc88b48c18dba262a441c6dd22a520fe36f90fa901b) (q (ReplayFast.packedGroup 6 0x16125c1c039239d2e0628795bc94c7127484049438d6a250a525c01d2be9263e03a91be885f263c21784311cfd263e73d84391cf90b4e4c782d28c4b07047f54065a4120194176862522c901961b1863f0e4a58341b1920904aa0bb45318a4b00c92df6176859f22c92dd60d885330a052d6ea148af496ab53b45394af595ca07dc5a44a5f8dd23df485d4a198d760c24a8e886e93930b9c1b79026918f0b9c10d8e431ff121ae50c819c8f3f0da43f745ef8c7e0d8c12882dd195a3e247d393070ba601340f18ff30bde3eac96245b5820a5144614445794be0f2e21c961c84773a7c2188ea480d7180c300806b00462ffc150844707960fac11d811316390f2e32285d90b921684883423b87be27cc88341dd840e16d2035c5c103e2180c1508b270c0217dc322879f15762ffc035823b15ea526c88381dd090614a498b8a77177908ee17682a110d62c7453b811128be2ef2035c6010c061e7c59385f718462aec61581f100fe19145bb921505ce086ca1b80050f8e1f0485b88590f9a08ec29895190582309c5de84570e4a4c5c1b183c90a5214341e5956d037601aa3cfc5c10b8e07c43018b270bee19143cf887d2072272457a949b220e0bf40ee8101118d2bd639185c70bee1914102836514b6439c5aa92bd0009272659385f70c061e7c43e8603164e426481c85c10b8e07c415085f70c8a207417b82fd05ca04044358b1103ba231e054848290d74aec91b8f6100491e7e36a90430d6a3092241c005293656f422d86030bee25cc32284832726498a241cb751de1001659386010c0617dc4b9807f0c8a2d6c43581f10b8e17044e488c7208e510c1fd846108b6030405780bf09061294885823d21a201445ba835b05ca00143cf880115ea4f5c58f479f894a25cc400879f05823dcc9f8872316f91e7e5c08aaf16d62fec3cf8c00800b19142d88343067e04c47b98d9118ae00146728a691a0203441e8920725fa173c2388cf71aee059c68348c78c022e0c19f8a19118d2e0e4e4886b033a00845c1857f16c92e7e33f82731b1d2e0e4e4819d00422c9c05680ab015e116c0178b2586ca09448da49c990d6171c59385f70c0625cc30089c9015e116c22f949b05be2864592867d19e92c96300819d04b2180c4008b7718562ef4688836f164928661a1833f038253fa4e4c86b0b82171c0f88b2716b6180430185f712e601fc322857f1392411c1fd846108b6030405f84a5221608f4868805116ea0d6c1728a19067e3dcc1608d91154a2e0a50ccf7f14312e0e58e8bff170302140784a199002286458e49c990d6180c2e38b270bee25cc30088c7067e2e044008b7718562aec5de89c918452e062bf86911f1251ea463c6030c8a1c949a7879d05ba0d9ca7f862327e23dcc46390ee90d71914ab185d913e621aa54ec343157647cc54e486b8c8a558c2ec92a507be2d6c201886a96fb153c6754b75815e03043778363284121ae05780c1201a21aca344b5b8c0617dc4b9864527262d54ab185d92bda138a5aac5c116aa2d6c0178165015615fc5b291b900492d961b286451e26094433f828e96b715dc2304b55a08e3bd4a49845a969b081c1028032968b412c0974b3da0220d82317c5290a1e18bc9af4b3b953e1ee455e4b318d5e3efc07e9070964f0c1c5934b2d9d5a3b747a18f53046a5502593d3bb0aa6530a592cf331e6e3c446b08ed4964703642bf4b1b984630ac3268c26962b17dc3018972961b03cc89a881896175204b3d81f716152c1e0fe908c960b31a45c8821b15a92c0692486ad01292bee28f883e95ef0ff42018ff095df07e454d4aeb83fe4702569c4dd1f7d2b2e8c98d9c8193032479544b9890a11948144427884e12e2249c76320d6124cb428df6958f00f40339637019a396a562cc4916fe0dbc5e24ac3ab024aea560cf2f02ca4912558c0ad23792ab63ff95c90edd2a96534842f1a012a7669c842f1a792a66342905a951f084c086902d1c2d2a261789004950b3fa453f4a81ac62284a53fc6ed1b6929ee311867494ef2c74536c2c70ed529a66818e071a0633cc6b94a65aaa254a43b74a5b8c9236b411595cd015a0e72525cdad2aa20d62188c6cf205a0c440194a498c92168c10285c8945f084c2694a2d97fa0e72514c2ef1b5128967df878c9443002c9294a1f85e24dca50ec645078128660888bfe8c2b328430a4a1789624092505c2ef1c992786a4e87c29327015401941dd83ba076a4c5c3eb22d926162d58ca706bd26061b291d692db400c0be49638a4a2b7a1e3c381078e1b347e349618c7e14b4260899307823d42495c63b286924562f986ef2ce10bbe1778df4922307fc0fe89ee921f2d040d88a12879b1bac37983cc912b04ac6f14853880a134a3f7c2ed246d1f762d58d488f233acc2178eb68f1b07ac4cb475f8a4e369a3a8d47f1f8a58e40ff8b4c8e53038c85c40578fde015a345c07d00f20a3a33cc0bd017e19d232ec381264918be06f8fea8ba700c49b045b9841603ba2d3c3eb0b7112ce32582c10965150e1288f248a031c5c45b87d50f22308202ecf0b00ba1402165c5250595112e292844a8a6f14842928b2e89673e3c7d342198b62086223cc1b51abd11b60ce85ff1b6e37740cc89331faa12f433a948e877f00bc0b242218dba1b8456b42198ba6088410c801503e24fec00a81f10aca) (ReplayFast.packedGroup 6 0x3caa04fc04f1db6036c0d58edd013e09f413c904c84fb4b341bd8e84813f0f5c0d58edd09122b4c97b400983563b742448ad3018a12ec06c8e5903563b742448ad3102e204c84a809f2406002204fc0db1d8e06ac76e80af05360a7414b8ed51dc63b14311845d1a420f3c94d827d10f21c1c2e583b280d33b8403484fd1db60f8c04f8d1f01b629aa04fcee1013e01a2535ca6b1d8d027e27e8edb17d63b1c06f809e97d70f8c535c29d052e3b8c4808ec4813f13f476d809f03563b742448a6b0e8620cc8fe4a6b9cb200dc569899889fb06ac76e848915a629ac40b8815214a201c27e8ec701b6037c68f8e59006e26663ad8ede89fb06ac76e829b053a0a5c76a8ee31d8a2d3c22884fd133129ae56981ab1dba031425b84671a3e036cb668ec680d306ac76e8ee1091201a468f80d9014a39640d58edd15a603145358ba982863b7a535c81710264294004800100cd029656981ab1dba031425d406983563b74770848915a6031403880691b9e0644052406980e206ac76e8ee109122b4c06280af015a029c5358e592e2e3b1c01b8aff1db60f8c5f58f850022386c76a8ba92e5601a25d4c0371d8e2b4c0d58edd018a029c9668bed19661d143a6909f10362ea42b44bed81f204c4ab586cf1dbe20640a08d8a97d72b4c0d58edd018a204c25b8ba99f9611c47718b4f86fa3b5a57fc0371d8e01c40d58edd09122b4c062846704ce12dc12e88131d8a3e140088e1b06aa3b52535cee1030e01c40d58edd09122b4c06280a59086029440984f7096e119c5354ae99b161efe3df8eda95a706ac76e84391dbd29ae7d48eda93330d5470d4993886e10c476b885b86fa3b62401c4db1db11efe0b48e1b01ea39923a5cdb9124e096412e8e85059b200c76241ab835619f477141ab9dbe06ac76b80e31d8e0a7406e8d1f006e01c40708e59018a10dc3ad8743059a3b8424b818710850b3606e8d1f01c239640d58ed7006e10dc3ad82cd02d2386a166c745213e1d0c0d58ed701c63b1c14e80dd1a3e00dc03880e11cb20314166924110863b540c18dcf0ad211aca0c8eda8ad3021c12e83551d890b3624a84911db24a5c76d41ab81c63b1c14e80dd1a3e00dc03880e11cb203142b48ed9092a3b7c218875b0e861d2c835924110861efc76a81870302060c7708e1b1b9e216c742826103564b34166485b81f20384053885b23ee1b3c1908ad320f1216e07c80a709ba10341e788188e2305b46c54569887a02bc1ee8fd31f4a038c763829d01ba347c01b807101c2396476f81430ad2136c6e7871109223b6c5c08e1b02ce17dc77b8d8a8e23060c1ee80c5014e41dc72092cd01ce08944c9456981c2396476f80e31d8e0a7406e8d1f00e203147708569092e061c052816909ee1c4470d472d9cb204e409f91731b151c3e40990908bd751e4985437187020f1215dc207244d07b6377855328b503fe7a584631fd644e407f41b785da4af44c0924906d252dc6bc40b9836a1fa43c283ab0e5a4e0a041c1592579016602c8c950dba07b405c825917da312c15d830318fa06d432381b7190e18e43748d7913321e141b4837106e62ea495e82ed0fde05641d48c91197e08f40419337053e33a437d9024836f0c0c15d8c4b00b2325405c870f03e20814103885b036e180c61141b798fa325436e81ed17da12c40db85eb14d5216e62580b903da2fb44ee863517fa3244325825129fa40748708ba905da0ef22f5c1ed17da31f40da8c950dba02e41b28d7913320da42f5470f83da2fb41818c7d036a0aec6258059192a1b7405c860d0c0632446118635096206dc4cc902514d62bfc5d44303999a02e202ccecd03da31f45748c690a421b8405c8bed0e2e312c11f8c910c6a11344468d7910b60da436383030e1e192c29786130d420162574c0b90a560a8a37fd0010fce0bf413183aa81732ba45a781ed17da0b1c0fb86ff219206a40da8c7d1852325405c8c690dc22faa614c1ed17da2d3c16381f70dba2fae3b58c4a8dff2d3c0fb81ed17da0b1c3f187ad1a46312a2f5d0e5175107b64ee85eb05ba191c5f586ff291e07b463e8f93097e41220f6cc2917d617ac0f68ba9070e325435d8369050e0de46344c298bd61bfc6258bfd8c7218d46438f1319211bfe5f581ed17520e1c64a86bb0dba0da432586ff0cc232445fe8c7d0a4a411431a8c4a97fb34ac2f546ff8bd62fac32581ed17520e1c64a86bb06d20b741b3954f04a245dc0f886fe97d717ac0f6819d068617aca7f819d0c8e0b7439281bb0382052c5f5869313ba08a482885eb0f3a13fc00b955a97d717aca7f819d038a2ba40a581c103da2ea433e8cf519225124643860307ce353a4b6c249051d057e0af80c302ca0924b3345eb8bd6312a32ec525020a38c40d8896c8bd717ac36e86df192a175c64845eb969e18f42f58c7d0a4a3f045a781ed0cba2ea22f5c313192217ac6438b4f03da2ea41738621a4a6188423e431386c614b418945eb8c8a17aa5f3c63d0e6919767fc8ae883db1b3c13f920900ca0bb4a12838106c61c945748dad0cba0ccc19a8be717d653fc1e4928103da2f325f5c33514d650940ac81a9020a0bf43e4878302ee146c86e4be78e4a07c40fb81fd169e321ca7f889d24e6036470f4be58dba526244ac8952d392f2689d8a8c978718040ad4bab959207dc59545858e46)))) (q (q (ReplayFast.packedGroup 6 0x78440c83cf041e08242d885c704b23b5c23891f50eaa0fd2009c0ab015a02bc7da8d1f00e200dc06f8ec703563b740008ee109122b4c06292cd1d0a2f8c59f82610e8a0a7414b909f1dc63b146b28087042e3b6a008c0df1d8e02ac05680af1f6a347c56981ab1dba014402992cd1d0a3b5c5f18261219647d2004c001139a06ac76e80011dc2122400180ab06a63b541ab82ed03263b140048d1f01b603647638e59198615ac1d1878b037204c4396400980060d4c76a83571d8a0004770819303563b7424480c500123b1c06f8e59013e5b9a004c00306ae3b1403a83531daa0a940008ee103260b0412e81ab1dba0004770848900061ab43558ad3018a00dcb908ce920f64b3476d847116623b5a003c0030d5a1aac12e80088003000c0d58edd000e3b5c00096370e861d3483587630fd6206c65d8ed909b63b7c6e78011051a3b5470d80e901fa362c0098e59064a13dc28784511db5004e2b784b923723b6a000c131000e3b5c00181ab1dba004c76c8487014203ec8e58edf06423c2476a80011a3d02860038ed703563b740098ed9015e02ac05681391f6a347c23881d48027136c456400783563b74003848b090e216c7714009aca23b12003cedf000e000c0048143115a050472c832120ba362a004c00715a606ac76e80091cb215bc0098dcf09b63b6401dd5dd2585004e0d58edd00123964008876d10364242008c011000500260018ad3015e02ac0568fb51a3e32cc3a1906b0ec600246e78011851a0d4c70d400980061ab456981ab1dba02bc19080fb09b6472c76c81c1124252b47559169079e3b6c1a8918703c9001e0018ad303563b7405780ad014e3b540008d1f000e39646aa8ec7053600240c5818f1c36373c26d8ed9002232cc3a1906b124252b41e78b811db5004609882ed2ad5002601b807100062b4c06290f9259a07846ce40079daa06140008d1f00e2000c56980c5006e3b7c3ad874310860a940b483571c35000656981ab1dba031406d80d91d8e39641d181851dbe001c00080a0800f15bc0a190a70eb5000e0d58edd0012000c2458487090a3b8c76c8edb09b249f2001c0111a3e3b7c06c8e59028606ac76e856f239e004c76b80111a3e036472c800903563b7405380390076362c74280031dc6001c76c85e71b9e1374586400780262d3a001c003000e000476f80111a3e036472c814303563b742b780db1d8e0024569829d1f96390440b8dcf212a136c2068ed88143490438740139dbe004468f80d91cb2050c0d58edd0ade036c763800915a6004c56387490e9a1e2c40d8fcb1dc6029405081b907420e8c76a870921ae3aaa008cedf001206ac76e80111dae03244568f09100503260088ed7048a029c0578009015a032472c8d551d8e3b7c56981ab1dba32cc6dc87430e9a0964130825d0fd6206c7428ec5222248b4771860b0c4632f476d4011848a029c0578009015a032472c8d551d8e2b4c08d80111b71046e12280a7015e002405680c91cb2355476f81ab1dba22b40a08d8b01e6137426d91351032046c76c4245814e02bc00480ad019239646aa8ec700e214bc56981ab1dba0314233847308ea11c476d8ed707be57045c0860b1c360914771848b053a09f46598743100a210c32b86550316535a13ecedf014e04c445681411b16014c13e80f31769091600481ab1dba119c76d84711dae0f7cae0860b2bda029c05780ad019239646aa8ec715a6085c9278ec5052e097412287a5214a32cc09888ad23f609f605580a700a603cc5a240c9806e3b7c0048ad303563b742b7875b0e9a206c0b48e1b04fa3b5c161846701910b0e56981ab1dba0314055816d096e362c24287be84fb3b7c01b8ad30eb61d3440d81ab1dba15bc00480ab097205b457442678016386a0eac1ab1dba03142138817212a32ea08dcec71d0a09f48658926819357bc76d40698b8e4b32009ced915a6031401e80670e8606ac76e906b197500260d58edd1dc200242b38ede80230964130825d1d0a3b1402a904c801306ac76e8ee109122b4c0348ed90012347c08d8e5901be3b1c01b80111db6119c57f826705864aca008c03701be3b1c00881ab1dba122456980c5002612dc9598815259a427c439825904ba0b32009c0df1d8e01c40d58edd09122b4c06280af0156029c2388217249e3b5c76283df052e117430580130f4a426c3d390a50eb24a74659827d031a373c09880551c3603e45a2401384ba0a5c121927f03aa004c742907120ce03240c681911c3603e46e7421788e224041ef8ed68237061c0d58edd09122b4c06280af013e205c41a84b708ce11c476d8ed70a724a9204fc03715a642944cc40119dc6004476380df1cb22b4c0d58edd013e3f8440b8813023620cc328821682372b4c84a87a8813f396403881ab1dba2b4c06a401180e206ac76e848915a6031405582c1053a3f2c40b88151026429484f884300223e1413e81911daa386c57f8dcf006e32cc76d80f90ad204c4238812f1dae0c9c7df9070801301a476c8ee115a606ac76e80db01b23b1c72c80091db601dc04f8ee3053a035204fcedb07ae036472c80db1d8e06ac76e8ee115a6192c08d809f1dad046e244803d097211949598817102a046c11c87f3100e0a5c1fa88471979027e76d83d701b239640c380db1d8e06ac76e848915a6031404f8ec520ce) (q (ReplayFast.packedGroup 6 0x33e0648ed50552061476f80111db601dc003c437019a41d400340c99dbe3b840d480111db6000c6c58001034e032424e8cab1d8a033c76b804707a6055c21b80cd000e1d1485287f107e611ac68f80791e0a3b8c4c781810306386c6e780f9211e472a067c0031b16032404fd211013d032676f80031b16004c76e856f1705027e0b68d1e809b031468f4011809a3b840088d1f1dbe111c07480ff019e3b74763811b23623b6421880132422005476b80c92b3d01360088d1f0002023c0018d8b026a3b5c023809f1c3603ac03980111a3e3b7c009800104b204e400f804d296a3a14305843702ce3964106829504963b140ec82430f4a4294397963700ce0f4476e811b1db104e60088d1f0002023209ac01101ce347a04fc0111a3e000404f8ee123fe46e204fc447013e3b7407fc0d101d1027e0088d1f088e000424c809f1dc203fc286808d23a603a400f80cf019a11747638e590c860f041418583267503fe0088e631a3d027e2878e628023000c6c580110006362c04f80131dbe03fc76c843119661d2441187450fe21d0c8358447026a3b840018d8b0a1e04e47cf8ed707a24ae48ed84f507ee12544a14139888e04d4770850f1dbe03fc76c84310946031c76e94191f9204e46e740ff888e04d4770819b00020834251807f00060f8c09f8e1b0a1e5ad40b29419003603f41298153182e03fa09fc00302d6362a09cc0130ac204e4770850f237200bcade4139890e124c88a4135818e03a208dc0cd1cb200042208fa907c61284263967d0e464c049548365242d03a676f8edb0006362c01c801301d25a4476e40e98006362c01c80130002126407484c7084a019c3a1906b0886000476f8ed72b3e0f9c76c40e981d2158476f80031b1600e40098ed7086e58f208ad0fd00cd03a62218003000212fc6f640e78002483a06fcdf91b9d032e27b8f9e818b000c38840a58006362c0cd81a11cb2059c70d4009ac6e43b425c4007807a1d6a001c00708fa000c76c8edf0862002476e92111a3e004c659874910463b7c0038561002613ca004c0031db23b7c2168487000e158400080a507be3b6c9078d1f01960022052ced91dbe10b425680070ac2004c279881f20d652b476d80370a8256f201bd3210b0d000e0018edd1f4a014c6b44003818a347c01b80a51dbe001c2b080130006119c76d8fa9239e12242a08ee08007004c76f843919661d3440d8745213e031c0038561096e122424584851dc23b8c76d91b900fe1d2c70d8ec702d2000c72c40a5814a347c062c001062902960798dcf01ea386c1ee8013014a109409a40a581e6373c07a8e1b031203dc0738edf002604547e78749196610e476e849b1f9901a6771829d1d8d015e7d484e080770b9c8999012801b18243488068800f040400980c51dba3b7c02b803b1b9e10e40688007147605540d484f3103e208c3b18749051a32ccafd934302e5001e0038ed9001a0f7426680c51dba034476f80570076373c21c8013000215bc2b38e591dc2129c0cd954d1fa6029470d828d1f9e1d2465995fb1a3e3a1403c82252296072a052c05300f603d46f4400d818a3b7476f803b1b9e10e40098ed7280a58dc3a18763014a15bc00640a58026577cb1b403b9dbe031476e84391dbe031476e80071db2015c00984db1dc2159c51d84f3028e208496e8e58800f3b7c0628edd0002001c01d856f0ace3964770819b028e072a003c007018a3b746e780132586179c7e7800d9cb20a341928e1a800f3b7c0628edd085a121c20380130002383c0038dcf09c615542a880c3052a003472c80d1223636bc0c78e1b1daa0e0c99d4007a80a3b7c0628edd007615bc0038e5880773b7c0628edd085a004c01d4057818a029476c84251dbe3b740098001062a347c02b8ed707f24b0c0508fcf10463b6c279856f0ace3964770819b1702072c70d8147051a373a02bccbb008611c402b40a5884a3b740098001087e3b5ca02803d2c6e3ea418a87451db634ec3f880a481ab58dc23283d325ca1d12062c001018a3b5c06a8edb07a6037c8cc952b1dc23b640098edf0852104c9908e5881bf031406a8edb084a3b5c1e980131c52347c021846b07e61fd43a68cb281ab3b7c0008499098e0314a028fa91c52347c76c84251dae004c33e8ee3196612543a1906b2571031622180c4819358ec27a40c5800220ec76c8edf00a6004ca638ab120fa3b6c8cb80a11a3d02961e983f2814310c41eb848d25ee32ca009c00102622ea472c88ad032e072c4568edf0282362c09880f31aad00262338fac800f014c7f1400389161224771904f1dc1000605380ab00061aac0038e590012347c0008131027e1cb46c5804b151d00060048d1f01b63b1c0008ee1000e39640d58edd15a602840098ec4814301d414b80d48027002468f80db1d8e000477080071cb2061c0d58edd0ad6122400186ad0d560314b2883511c363b5403983a30f0d00260098d8b000e396400480ab02d2099a009c007002305b472c4007815e02ac0568fb501be347c76380111b16004c003809f82d6386a009c0130ea602ac05680af1f6a347c00481ab1dba47d46b28ed7254a3b6a009c0111b1602ac05680af1f6a347c56990a51966050476f4011815602b40578fb51a3e00dc00480011dc2000c3558ad303563b7405380f7064a386c0c680110026) (ReplayFast.packedGroup 6 0x51e6fe8cbe8283019410c401787fe11f2007c1bf1855000632280012552005c0078723028e47e41b284bf2ae904fe35c811b8c9a04fa05bca391482113451b40018e46005c0008088811f484c53740898a5a1622026c2ed2569000604486450bee000466b9317002e003c32287230dea15e41e4804d0d250006391811b02ae000404480b7001e530c2fb86010982191433e86910046062c0478141179a0cfa0a0cf491e9e3ac47ab819908622efc5d5408f801e530c04480b70bee180432284c10316000433e84c50d22023c00b85bf02820d1c101833e82831dcc7a48f4f1d62066451a88ec816f15242a3854b001e19147dc80b70bee415205bc5470a963ee41b286450e46030c1ce9233056e15e434940898c8a02dc00794c30c02152430180891c760064986802900f617dc104802313ba27b44ce814113c90226053807d0f3a01e400c8029041202244d6899d13ca23e471789188003000400c80290c96003c32287230c0215240d586930bee15e40c292330412008a0d5c5f70c02152400c8029001e061401190c7004235c4abd418593ba27b432689e480031c8c000811b802e575a000c6910c96191439186930af24c5c391864b0c8a1a4c2bc80171b76192c32287230c0217dc007811b00420c0c19f86930af23e4c3018b1b0a963e64919818d00020ae47bd822d003a00b401881651679000604780010b9e06120c6c18b208e47820c2c7731a7200348f9411b8c96191439186010c061a4c25f85f71f26061405e86cf11c6059408d82b90566522208dc2ed0235061632586451f261c8c34984bf0309005e0ab8601002d062e8f08fa5038904fe2cc86350c2a174200bc1ab037204fc0de81c30bee003c0c5818d009a005c2a081c6838b0f942e4418b8e46062c3228693027e06f40e185471fa215042bd81c524da0d948ee957b038f288423e840307fa2cf20dfcb1b1c4106e62a481ab831616120c9c5a10b91062e09f857d0e4621143b341418c9a166435c863515f641146e8836928c208f4a44413f828204fc1209452828304fc1dd8140827f062c0c98723077206ac09f926c835719142c141938316191439181930d26160498b41999e3a08e475841938bee062c32d81c7037e003c391818d0326030428a4193801e17dc0c5865b031a06fc3228d05027e4c5a0c6c0b3016a19d20c5c7230c8a062c34980230afa12fc7c985f708c607247f58199032e45142318347031a4b341948af11556280c6888a9a831b08bc6d69488831717dc0c5818d098a04fc05585490e4633820c6c5f703161c8c6f581c88317003c32290550cf207220c2c54b018506062938be682875754527400f801e55c42cf8645001e55ccb2c81430a5255fc0b0858d0e5218ba0a1c00f16fa1c8c0a185470ecd050e2cf864508b64a94a4d8b9f0b91003e2cf87231982050c007818108b6007ca4d808d16c906062cf96590c8a24c4abf8161069e442a007c00f0e46050c2cf8cc1098a051c952847c828f14a42a0858a801f1c8c2fb8603028625cc5be86450c021b9400784c5038e03640e192891d560cfc7c48147136601aa007c7230bee180c4b9859f19825964322800f11de363c349949b04a63c6c89c8fbc801f198c311800f1fd6083489c88bf06c105ae1c292d082873c3cb2c814304521c8c6b541438c8a167c04a85f716fa18b47bd8f0f0c061804b2c84c502821bd41b1833f0286158c0a381578b8e11f20a3c0910b3e008c2e48ef3259a2a720a1c7230b1d0506322924a827f15ec2c2413983e2005209ad27b1915046e8479578822b17f4ad140ff92ee29d40ff8a9481f3517457381f716950046488801081d749440da8b0a81d3036cac140e795de2e8a06fcbef17d24e5ca3f40d597e606d464240cf8686027a066d011278503262cf8095040a081ca7e8459006503163258846814b012c9de40a1872a0bb47c3409f8436000a04bd56f20c63f42034c5c309a9019e8f484e0807353fc0ce8343038214f2009c43708723a747d28ea28023283c0fb89fc801308bc36292a0800f0d947a64003800e396400180091dae025c000843d1dba00440348eda8007004c00084250006362c01c809700123b5c21e8edd01a2019c3a6881b0022571476d4009800210940018d8b0072025c0088edb002603542208edc8003028404f8edd00223b6c04b837d1dc6124476f843900023b842b380088003029404b80071cb2000c000819b09b6054c0e540a58006494a04fc0970936001c72c8003013d028600184d2813f494c87740979db2004476d80031b16004c04b8edd15e600e40688114812f004476d8ed907ae000c6c58013000200e476f80a10862347ca56809724221ff43f88ed71046450427a857f024100260038e5900223b6c0018d8b002600e4068800900ce3b5c3a6881b096e01a623388651a3d013625587092a9d001e00080c51a3e01a4003804d1dba15ac0088edb00260022034d20f1dad001e03480111db6027c76b804d091e061c03b80071dbd01a6348867d00d1027e001809f1b1501360088edb0006362c7708edf009a12342488ed91dc6029401c875b0e861d8c26d80de814b264c76f404d809a3b8c76f8993009a3b8c0648ed5030a3b7c77080111db601dc0018d8b000200e406680e7054a029400b404d819e0132073d0750eb5033e06780e71dad))) (q (ReplayFast.packedGroup 6 0x430089fb140601745ef808113ee008c92f90e3239a148c08080510dea27e47f382a9140a14cc501810d0426226c07a836920190aa650193c30b3e280431a894880bb280c15489f100ba4c12154ca030552281436c887d0d920e544fb966119722802154ca030046280c817887d03e240e44fd88b10a4a4cbca1b89f113ee18f4b3089ef01922802152c9f70c0227f42fe89ff0c0e020438e86391d961f5c425852b117a27e214ac5cd05290a769ce837d1a1906feb2c81be852f065493042958c762baa146c065294d09f62d287dc8497149c12542678c7a4ada10ac21514a9098e1ff859a84bf01f412f424b8c7a1202122c52504c2098c7224241820a149429a4081848208e404086010a9a18344bf4081848a2a3411c8081153e099c559827d0be627d408282ed0a4a0a847868159049509f638e823884f71bb4505424581022a7c1338ab3036a091455e82390d822cec796852f0fca13943e8810f24b1099e1228081153e08e413389f521262f24546871f157a14b46f3938d202606a43e085891f063782125c081153e04140d782a1227a270c1b4824b02f9099e2968239010204c454f81af0e3e091455e8f071ad633842978d85151a0cc417690dd0bca4c7a125c2db257629e2040c2391d420204559823920622a344fa8e310f8e213400085fd033e2adc2c9824b1a562c1c2db424b800209f40cf4081847240c454689f5020a091455e82410a4a19740408601113a067c4958a78848b2f0c11c4241849607c411c8267048a2a3419c833713ea2a7c08281af05fa1f2481c87830fc60bb41b283a706d24af41ac815904f64cfc1209096848b08e430081f1286e1f1c426819f048a09f631c8aae84cf082c30082388497377c11c4245847217f43d542438c02067a120cab30a364eba11cc2a115762abc11c8ab90c6a005429381f114bd08e655d813915762abc46f82a127f62a34b22819f004608e452f863d14f2032617680c9077908e655d8aaf2c8a067c291800115650836000819e80bb07c4011404596f2067c0008b6f0c8a18045bb909d208621f443d903910523e0c01181f10b82171c17b94050d4a2db402e82a1008a42fa0cfcc1f041a2edc1208b7106de1aec0cf82fb1eb208e460e871d04860914607424385f614b44604241841a2edc0cf8b170472307455a82c70e3a17cc51e81f70b6908360cf820d16e240c42dc8c1c841b0d8c106924b0c7e306c5fc819f162e307c17f8239183a114c2fe808518322ad4105864d043607dc68e95c91a1108e660f819f05f60a847ac90be841b067c58b82fb17f20a8460785230dd21f2c2ef8c1f054240c485f8c1c833f25bc60f8647033e2edc1068c1d285a146c2f78c1b06f2301411c8bf8841b307c106904310fa090460d420d848e33420cfc19f041a30740ad83a100422dc460f801503e207e4356900711dd07e61b281f9231a48da106cc1f033e2dc41b783650c8e0a84b32851b0496090c7ce82c10419092e4bf8c1b17f20d94b32851b0e3a307c0cf8b710c8e091460790e7180a08e641f8238848b307c1b78e248487067c5b88ab5183e0dbc32382e712fe091c60c95190fa208343f29036841b09441b28f291f4e07c48038f8e833f08340cf8bb6841b01948188242833f0bb41b28c1f048a306435c820d2cca067c28d824b183619342cc826706d20d6411e8dd084cf307c150904484970d9410696650a36067c60f824518321ae417686470542094491b83691f3a12cc822420d85da307412190e90419067e1228c1905da0d94323871d0496303c873897f033e094492493e104a74c1c0b2424b86ca5994176864712fe094491b924906d2092c1d488a48497307c6ae8e5f0c963014286862a848b091c2fe8243983a306c60f86b30daa21f4120d66117f108e62fe8c18845318c417686b30daa221c3f4836907220e4c44983a50c960b043918d2f0d25083660f88930c9608345db8229199a303a114c479183d083639282dd070250949048687291e4b4412480e11fd612fc7ea4209aa2a2e6a077c0ef0c0217dc5cd8adf00b21af4173821b04120da418487d310b208342e38fb315c214c4640420d81de08242fb860100b22e6c35e8adf04360b9c1b483090f9e217481c9013286e47640f88c5b195a02ec2ec8c3f047a16440f28c80841318042fb80ef1736016456f821b04120d0ca7f886b029a134c08bc5c7241e2272077c5f70452045c39282dd1bba1924301820d291e08e407784c707ce08142e385c127e20fa466c42398da20b741b3864901ba21ac077828f06d207c49fd8239112619341288b9884730e1c5ce420d8cfa180c10682dd01de07c42e393fb15262dbc4f48237148d08a65cb82258c1e008a08bc6d105ba0d0c0ce85f70c061ffc1048225172e304452e86b7022d08961128a1b13f5089635a8603044a2a4c559811789e2045a112c21b16de13c4aaa421784360822106d2151ef632b2104c19d0ffe000a0fcc3650a85079631a8e0a83b32e6c32385f715be0cfc02c821b2512000a0eac36505ae25b20e5c6ad0d561bb457b84ce838f1bbc37686eb0096561c14941c580ca0e040ce94a683871a0c92f93811b42139469694c8837f032457041bd947a07e450441b987e218e40fe843b0ead06ae1a3832e8333187c2a2867281cf039c58141858e364b4a0abc52d0fad) (q (ReplayFast.packedGroup 6 0xfac06f42af8d9e0ccc195812d223a1142156c36503860a4c02784d282571b3c0958a1f06aa0cca13fc13b04c61822101c6cf22be45920e1c64704060bb48b2813b07ee09fc0e185e50b5d070e0e182ed22ca080c2d48d4884ff070cac5420385da070c3678d808387070c029c05307a1071e3c884351add070e23e812d06ca0a4409d826307ee5014005908900960a4c95e8981284a447c1b48317261a00548d4875f07ea44f42218bbc8277098c17686cf06ca19248b285a10276180c10181c30522071c095831b21561c6413f804b000e013429588e084ff0bb48b286030406070c32483650522071c095847b027642ac18d86cf015201320e3c2ed22ca180c88041c385da459409d85a1279e098c1a381c31bba2d320e1c6cf04fd04ee17691650b464f3c13183f70d9e0d940e3925f07fe11f48e6813b2aa60abc095810d0b82296c02581c30819071e17691650b42168c9e7864904c60fdc36783650276554c09581c70a5a14ac15783b7062211ec5a682ad08b6012c16c840c88b70d941769165279e1b3c09d812b038e14b41db847b09a50ede3248019014e02d41488881098e170c1db41c78d9e0bb49e7813b025645943248365038e1354034829108f5071e1b292730d9e0bb49e7813b025645942d19553021a01440e3426388ba192422d82ed06ca45949e785c30522098a22ec36508ba59921e8c3d10219117622d82ed07ee1b3c1b286f10dda14ac8ae85f322ca44d422e84638b5e472400e878c88bb1b3c2f285dd0bb63e44855804c88b70bb41fb86cf099e134ca0286f10dda45742f9916514961de4517845d0a7e177422d85da88bb1b3c1b293cf0c0a0ab46a4845ba1a60132228d4ff068d110e4de8dbd1562222a21ec6f1041e0a421fbc2ed07ed10ee3148d950c5910a67dc8292884f1a148ac441387f2134a1fbc3f723f6104c9c9924888270fdc26991650b3e1b3c1b2827d07de1004265897c87ef1b3c8b285ad0b560fda193cee508720c9a206c015039a0d1c1fa80031cd239447368cfd046a11ac56443f78c860d94448924904a2332407a80a510320ac2178caab036a2b7a0d5c12b05e200b436781ab2d110f461e883ef82561b3c1f743f597c237c21f9c01b005a43c21e8d2e907a2006c09586cf2202546a1f7c43f09cd0f460168027005e33220e8d66f03a207ce2df81f283a319c41e88395164e455c06b85532cde0e6c0e886451b061704a928165169a4d6ca4441d1873617dc11585d90c8a172435686c9072a53940e883332726499a115c22b1b2e2f1a1f4d35b000e081c17688e30cd50f462fb8adb0c061b2421182ed23d10b8605580ad014e0b8425e82bc83c307840ef91ed1fe5004692881b100210f3eafe93bd09a10ee6ae7930905150cee2fe86011b620cec81886c10c0e0ee426980fb07ae4ba48c983ce87730f443b240fbaa26139c07d83b887bf1af446343cf879e54821dcc02f00360ee426943d789a6139c71584e487a73dec91587ff1ed90f4610984232a9a304a1e7c01b003e54cc09743bb89ca03ec6b192e887731abc2df8852873b10dc21c8eb6872700b400d8ffd20c10d861b0809e8723255c21b84311dcd0dee1bd8f7908563dc21bdc43708623da21b8c51b099d0d863ff930907890d666ad8f3a869f46cca01863918790b6639282dd06e10a3617682d905190d265538ad8866f2aa40da8adc86634b344008080865f0d24b894327864e3b92194cacb09a50c9e21b8e7484670b9ca6d836f25b608cc50c43258f9658fa190c5bd10a21f2c17b86a30d3e45b2181c6350dbe147c4a98f94854b311c6318c8b15f6323a14fc2e721ea404a14bcf4b052d074636781d112ce55e212dc87f2002502417b42438b261d5c0fe8e34845317aca4f41718a5a3f0a05bc243053e289c1148a43054a05c40cf8001147602dc5208303148a1acc60493651abe0b1c12d4303853e08a41a38a43054a289c0b8819f016e290432f82990bee53946d68a3f06d2000c35a82370e750a7e12180b700ca2902121c2a5045205c40cf80b7148228541a185f716d2027c51f4229848605c61148a090c7605c451381ff016e290431f82a10ca6146c98b422982e2289c05b8a4104520504521422982e2289c1b385b1016e290431f88bb0bde269a0b8c3030452290c150829f141217f431d8a3f0b260a943d0865302e20b3a14fc3030452290c38e80b7148218fc1508247246628fc28d8593146e18e49e94229860616c40ad8a450d660e8405b8a410b664fec5048565142a0d943f7836904523024455425b8f3e28220decf3f277102de05b825b0642056c522864d064902de05b8a3b037a096c38e926b0a360c840ad8a45064e289c323819f0c660a8414f881d0dd208f444f93a5142a0bb41d440b7837a096c38e926b0a360d941908647033e182c95480b724150c9e19081bd05ba0d9c323819f04b60a948188a15136e0c962fe8a3e837b0c840cf82a504b606f48189449142906f61528321037a28241528a27058e0a843b58a368643180412d430383fa0a9212dca4305420c0c522815b0bee000451f8a3b0d6a096c31a8a368607410c43e9661146d0bfe31c85230ced0b3608c92cd054b0a9402e42c38a363f0a02eca0305861b9c02e89fd02721592161c2a5140601744fe83ef13ed0ae626886ed22b90aa631d865280bb) (ReplayFast.packedGroup 6 0x19f4127418586ca007cafe8cd90de24d2a06cc6c706ca1c6ca5583870aa615742ad9473126a0b5479f81c10309023607a807903860994b29808d01b2061403c80f503861f64132808d015e117c36380df03c60764017859d20c1076632480790386099404680d901ba02ac05696531d9a037c0338365006605944eb83fd22ae4f0c2e492ab039609e41ae833f0d2607648b480031e2e08dc04082f11379078e07a80790386099406f81eb03c5099603c801f009e33620f5c02f25d233620f1c07901ea070c06f803324f203d403c81c31d9a023406e803303c61bb437880d901be056c36383650f1210bc1f59135099a462c1948997047a0d44386864b113246020f1c0df02b61b1c267871307ba0eb20e1c6c701be0074016803124720bcc429894d1eee14ac27c40f580ce0d0c07a41378b2e0efc1ae40f581ea1b1c34140f59d9a1b1c0338365068a073409b956b0c8e1c5c0e1960d01ea13a497081e283870d9432387172c1a33ea0a8c3650c8e2b6c21441379c663b3403386c701be0fd40e6834509d2078c7368f2700c61fda06fc5ff026e0de40a8813703d60f0c0e1840107f2037c033836504a215dc2cb86ad0d520e147ee956b2991054609b81eb0c86070c20083651fb205441c741eb826e0b74132813703d6070c20083ff01be019c4e383430986219453f4265826e07ac06f806706ca24fc1a1846c83474354149413786ca24fc09b4037a3f215049e093e3006d04de0f580df00ce0d140e1840107f20ffc1b284cb026e07345ed8bdd195e068c01091a914ce2e8c082934c8347068c0fcc477047d068e80881f8826f07ac132827f2746070c1ff83650996037c033834508020fe40e683f51ce20a242668d7d07ea07349d1864706ca404409b86c7047e118c9e14137868a068c6df8137149e28cc5118a6114e618e4441428981be019c1a28caf04ca070c1b2864708020fe426886f7021a1c5c07b80f524ee02fc9528e6d06be40348f2890729e909fe0e183650c8e037c03384010a5647ecb0687170dae04341e7855501ee49da132c067043107ae0e180df00ce0cec36094cb0dda134421f87648387180c26981c301be223a0f1c345039a008404783f51cd9070e26786ed01be019c0f194cb00ce037c8f784cf0de2134c0e1912f05623dec23e81e3280a084c207912f0819078e16e81c386ca133c37884d30dda019c06f91ef05160a4c7bd8315063a02ac8b982cd03860cec1a182cc8387532c1a240df86ca037c26784d3280a1bc40e181e303d61a2c1328a1119b109963788365082e455c2e982931c5211120f5c2dd03d507be47c809f127507ae3db965301be133c378806706ca1cdc0f781eb083650140e181e30042181c127c33f00b234ec564809f170907be22081eb8d22037c22241e3a8f63ea422241c381be501426987b70252180c1079136825300c409441518052596421e40df81be054403d807f1601054630383f901be078c2958129099a070c3db80670066047c0a883f90f6e037c0f1852b025200cc08f852d0386153c95282510c860d948d2913f145a413c7db41298c8616b409441e381be0fe41ff836500b6132c8a5867b1f1d070e06f836512be078c06f83f907fe1edc1b2852b099a070c014843c8387070c43283b51f11070e32183650386265c127939883c753fc06f864307f21edc1b2886503c613441e081092cee458414981df0065078e06f83f907fe1edc29589f30387190c10781e30253093c21d40df81be07ac0948265113904a606f83f90f6e0d9455080df07f20d940949473224904a61fc83ff06ca04a4265914a825307ac1fc83ff00ce0d9437884cd0522070c08f875d072604a4360854f02a104a608f836505221edc0948837085107ae06f83f907fe1edc1b293390b2d037e06f87d907f20ffc3db81eb08361b1c1b2839909960e4c0b281e083d7037c3ec86c707f20ffc3db836509ce047c9c984cb03c300cc808961e81bf0fe421f80df03c20ffc1b284cb02121334a9b83f90f6e019c1b28cc9202209347bb899703d643747f181ef0d120f320f7ceab2a160a220f5c8f50ffe07ba0f0c7b706ca13443788291132e0d541a8824d2b0a00ca06fc43f2a6e0fe41ff87b700ce0d940f5827f24a613448fd855f01be02d4b3181e084ff0ffc3db827f1422083a13fc4cd00ce0d943cc81df0c8e0de4518926a83d710fc1fc84e309c21aac0f58f63129907ae08f83f90f6e0d948fd889103c3078401940df8abe17c475e920f075e21a2023cdbd1cd235f473080472375019e03380df00aa014426940df82761b3c8cf806780ce583c0f5843f01bd07ae033812505da1b3c1b284d3099e042c3788291132e36040f58cc881bf019c422960f094e049409d82ed06ca464c9748dd707ba37d466480332a9a1bc42f6804f29520a4c6ad814e80cf037c13f8067099e57f41e8406781be09fc09d82ed07ee1b3c296852b099a45943998a11055e16bc1f28d81055a019a157c75d08361e6c156cfa1088909fe09d82ed07ee1b3c1b284d10826134c8b286f108020fbc1488f7708c5070e1b284d109a61bc420082910065037e32383650386037c158828b01b604ae90784d281bf0d94148827f05da45942ee92850276098c0e1925307ee04ac7bb82ad055e0da41c08355072a0d0498680150ebe46a41fa913d09a6))))) (q (q (q (ReplayFast.packedGroup 6 0x278c03289390d76565437e83690c9633d448b8ff911ed065e31a899a82a304bc06a833b135601c40a889eb00121974398893882a301cc03b921d10621e14120412f867626fa06ac33b01a9038e9ae85fd02e903564df852511ce27ac36e807300e20de448b80e30dd221d43c2881102f603548ec40e3922e18f44cd40d587d601dc133899a812b1b44007404b870624cc968400f999a019c04a80d520ba012c06f818509ce1ac435584e31ff614bc98f8ef700120d940e6814d075a067c84c812f130a086431c800e8097037c04a80d50202012c004806708fa40d40e6814d280a0dc40718219033e066c6a88d3b09d630e206ac067067e0352071cf7f202e06940a880e3032e2ddc9c68bbc82a32e6c0a88c3e834b2ec40a88c5281c7038c299951f28e22e42071c0e316ce2e140da8639142d038e0718bcb02a318e49a640e38d760dbc6c287010c72070a06ac0e302a2333406f80951dee0f8494184cd0012019c1b28197034a0354010864300b619ec31340d596c603548c581c31eaa01620d2cef707c206148c986cb075a2ac4935868128f9054607180950096037c033847d02a20424a028197033606948c581c31a76531c0b281bc83872f2c0da8c3e837b0fc469b81691c790696a02810b00ce008400a8129041d066e7d48772832f067c10c8c15036a2ef2071c0950096002406f806701c64a0c23e8197033e426409782190c723d020cbc0df250611f403f83650886191c6de81a305260f8c4b9805107e600ca071c04b19fa025406f80671cda038c7378467025e369473787db030b0f7477b40e39cda012c67e80950012037c0338365030a39ac6ba919901c63aac32382931cce01443fd8e6908d62b1410c8bff179610dc79c41859cda012c67e809501be019c1b284070d1a13347348dbd08d604be0cf821917fd025600480df00ce134c26891fb0a36025409784e3030a053a097c0df09a64ba48fd8067009602540cb816509a2146c0048365025e06140e184e0830b3af41f583dd08423ea42028055002a3dfc02c8d31235206f2097c067067e134c8fd80df25d2019c0259253012a065c09781652326375c004836503363ebcb8b818510a60f7427086ab1585066e06f84d325d247ec0b28cea832f02fc0a781232ad6065c1a28cea829f138c65484e4812b012c0338095034a066c0d08ceb029e0d1204ac0df24a600248fd84d325d2019c1b28165012a53240e1c6ab24ed02568fd800924a6157c2538067215a17c40e780df09a64ba40b2952b09a2386429786f12326375c0258365239602542028055030a005485e81c30d5a49da0e1c6272b564e7c5528059184e30ac7939052812b0f843138021154a2ddc5de8c2b0f723052025c00901be019c0ec8101063a0c5471480ab03d6012c8b9809508fa05444de819f0432070a04acef702320f741d680b6809707640f58e290202037c033804b1dee20241f083dd075a0a840cf80950432241c5bb8bff00af149c9a6404b80ce07640848009062a3aac05780ab0096040403c80df06ca11f4267940506e21bc400585f103f2138451280570066107c1f28231012a0082118cf7f084647a41f282e5012a46a480d41f98d560d6a0f5c00900ce0c5405580df068a05240f5847d280a4c3ca6441eb80ce0d140a483151c520c7408080df06ca3bdc40484cd07c20f7438986ab0d6224fc271852f263e02bc055800901be019c1b2914902b202541d980212b562d8c02c94b7103a003c81f889f085e51d406a41d980f2002406f925323f6134c09592e92326013c2f8803307ba072e9d08608838702dc5de8c2b182a27245bb41bdac720a920a8c3f504322f6a004c1f9001103d6004864300ce0d9419d871501ea19bcb0682510cd245a489f4009811a1c540f186f101ea15743a38fb106ca0cec76686c701be019c49a815128e61c340de864b0012134c080800b0816478c1ae84e705ca3e2c0e5814d0c022f0c16f867d148e27a41938237066e0d2416487c705f1002604687150d8e0544386864b06ca51cc3a380df126a06f40f186f101ea3ec419d8ecd00ce0fac266837d1fb603ec9c98e5703860d7493380091b3a08f457b842702b610bc0ec833711320d220ecc457046a0b4a0a8c08d0c0205440ec84d282a3023407a833b00ce45a438a86c70e8e0d9406f893503c61bc42ad855d1bae2b2c6b3815105be1e3a0f1c36501be49cc3eb41d980ce023438a86c70e8e3ec420584e70396042c50881d90c0248320ecc4cf0de20d94148899719b20d441f2934883970ceca1140f59f621b1c14e93b909ca434c269408d80ce1b1c046802101b20d0c341408d9d9a019c1b280f501b202344e0895b127651cc17381b506d21f1432381f10521023607a87d9011a0b7c0e186c706ca072c09181e32bfa1bb449a8f3f23be030a0e5c6c709ca15742ad8fb8811b03d40e187d9011a1b1c1b281850396078c272855d03b23cfa0f1c6c706ca048c08f803303b23cfc061841d09c107661cb8249026d072e32380f5011a070c0c281d90fb202bc22f81cb06ca4d020e5c1c3030a047c01986c706ca19244eb83fd22ae0a3c9e184db03964daa0ecc0f5011a070c0c286c701be139c0ec83dd2022418420293cf1a91076607a86c709ce070c3ec80af08be023406c8067099e336437696071b02107c1a882310e1a) (q (ReplayFast.packedGroup 6 0x38da060c87d0c8a1c948c2851b00b6008c0f88829207201cc03b9437124a4e9c283409b8136167c3228725230a01cc038807501220304a4d80c50876143467340c5818202443228725230a188cae785f7162a03141aa850d09050316039807119de276467b40c180b61b44048859f0c8a189c8d38cf10cc619841aa872506c619fc1e292d10c4a0d0a04dc09b00b619143928001013a03140118fef125e48b496880c1056e180c8778f72818b191403b807100ea34a42fb9298813b526c883409b8bea016a04ccb7d00b601bc3928001012e008c1c0920906c624bc91683c5066a012a04bc001284a2df41c0864524120b7412494ff0d0e06547ea86031f6a22742fb85c707d1024e02d81411225022e963926f2451022602d8089129600044a78219128a18e43918527002a07c403a938b12ba0e5433886c90e1a03144aa4089811623fc02d808910fa024c27580df1281024e36c805a8117016c00a81f1128a01cc03b807100ea096408894430dba1b8436f8c99194a25744a389550a1a11645c085128113016c00a81f1128a01c403a87ad207259844aa80892cf223fa044c05b002a07c44a2806f286e24740649645129d016e06a808b012622d4082808b01aa02644a580890116035446d805b11fe000404b85fd129e05d409794d52615026604580d511b6024c45a805b11fe022403980710a4a05ec3c087b1012e04bc4a7860500c6250204bc08b01aa016c47f80890c76065a049c08b01aa236c04580d501c6247402d88ff011201c403a8ff90f8e1ec40cd408b8116016c04480931166235403186071205024e02d808b11aa016c04580890e3a024c2f988fc8127016c0458093121648943bf900101121d5c300890c8127022c02d80890126027404c809b0002243404b88b3212623f42fe88d502ea1d5c10d86bd0b261f1c42688591f021754215911a812f022c02d8001121a01cc03881af020a05cc3bf900126460bf2045c07100ea025c04580f1035206d447480f50f021ec400088f111d503d646c80890e3e01cc038852d0b1214bc07a88e524a61484a0340f5a3f60664080897111f503c6045807300e203c40bc81730a4204048fd88e481e31dfc800808b012e236404494390c0223aa045c1f7058e025c038807504d21ebc3d990010f06489404582fd1bce24a204bc0890c02025c0ff80a583ee23aa04bc089037a17f402d820b01121b0c039807700e201d40ba80971a1634546718dad1a12203468e85cf1a26181c4b9409780b6082c07180d500e601dc03a80f501e2384c74b80a5052e36b4b3a8e8b115e025c14240f180b6474c07840f58c0e0222078c07100ea20244b981c71172067c08288a681c71ce4044408b85ce01c403a82c703ee03c202dc08901ea0224045805b034a271202dc08b02a2022406a807300ee016c4a5899f0a42038c3bf877b0fa2209c28285070a5e1a6435286c100ce1394494810f24ad038e045805b02a202240398071133e14840bd810100de01dc07185050a5e134c36084e101be0eec2728fa907ba4e4c0e48cf081c70224045805b02a2267c2909335105e21d430089b50c72262202dc0e306ca022438f852d00b5038e044871f02a24cd4039807700ea038c431882f03c600040ec852113224cdc31a898c834b1c7c0d241d982a201dc03a89a3266e149c4c140e381121c7c0a881d901c6078e039807713521484282852f00ce1d9a071c07700ea038a0ecc08900ee01d4417800101c605444d489cb0a4221d431c8994834b14b40f1408b8a4a03540a8808900de01cc03b8071011606944d7895d244a06d43bf877b0f06400441387e70a0a0d9429786c100ce4e74272893d2726197480994370756234408081f10582134c08f829307ba072602781e0834b14940a89335011201cc03b8075039248943c0877b10c2209c90e81d913524cdc9ae81a5134507660a8807300ee4cd40e492250ef6209c90e85250efe40043c28151266a1ba403789830c1a18e40f889a3286e032449241c98a4a054404480d500e601dc4a3921d105e21d44a28639032d070e8eb850b27cd06f63008088834b17e40ba415186ca022438e834a811303544ac807300ee02244df8525244a1dec3c28827037a26ac37081a5243a141448b89eb0a5e054438b86c71d86278a0dec0d512b202244df92250f0a14944cd81bd139e19140e189e30dbe18d437441c393361e0440787b100ee01c403a81bf0b3e245c31e826f2722099a0dec0d512b202244df922513361e0c292807700ea4cdc31c89e310ea1b7423b89ea811302244d5819913d61b7400089cf00ea06f448b81ff0222266a0dec08906d626aa044c72300e601c4290808910621e146f3817a8113148406a807300ee1414297852d011235ac3b38cff108a07220d2c07300ee487400489ea81b73cd473683a31e29025e06d8096833723c40cbc601129d054631b86e881ab0cec06a412f80e201d43ca40d5825e0d8c06a412f8116149c4cd40d581aa1c9c2ac40d581aa04bc19d89ab0a3a01cc03b8071032e27ac0a881790ef6209c0cd4151825e035419d89ab0a3a065c4f5807300ee06a40a8819b8a0a14bca5541518676065c4f5871b02a2232c4159001070e079c49c88f71ff253fc48b419781aa04bc19d89ab0a3a1b840398077243a14cc415882f104e4004451888d032e) (ReplayFast.packedGroup 6 0x19c59c408f81362b5c0478b930c023194052c1b9186d023e4d886c30672023a04dcad700c62962048c00118c9023e36d86ed1451022e12e82611d2902267fc8ae480ef00048d4406fa8e6057a00dc165003604da02eca4f00e6298402e8a6f00de28cc03b8a670b2a0224539808b14ae023c5aa85230c6a1b7c44692551f36209c11e8699243a0a1c0ac83692ccd022e0398a6100ba29bc03b8a67149e148c36f806f146614ac1bc94fb14250226045852b225a111c044408b80ba023c044c05d011a050c03b805d011a2a045098a6f14ce16540378a330e4a01cc5308a4f0a461e8c427823d07d60d8c444838727be134c13a84ce80ef0174044808d00de28cc044837914ae01745378a4f14e62bec03b408980e62984527852300ba29bc36f8a1317ce40040378a33011208f49048a231ff2280a044ca4f00ba29bc36f8089022101ce0458a1300ba01cc0478a4f14de1b7c1ea847c811701bc6958a3280e701742a08f6280bb022c5098a4f00ba299c0398a610a4601bc51985d700ca29cc51186dd292a2f9a02ec05d00ef17dc02c405d80e6298402e859f00de28cc048807714e6026c16e8f8881371b745278523142618f40518bcd14450246045809080ef172c31f806f1466197c20a80771445022e02e806f1466091c032805914460d0c10b407380de28cc03280010c7e01bc5198725144601cc02c915509824a24067805c80ef01741a1809f1b5a07a411640739446293c0008a670bfe01740dc80b680df01bc04583a1001d01be527807714de01bc52b844d0002298428e86e10c6a1ba43f483a107ea0734039834706d239b46c38fe528f60266400806a811701dc537806f14ae1b841d08a130c6e543c37487e9013200040454099942650fc533407780de543c5278a570dc201dc7008247047a284c31e86e90f6a17dc533906d140501de31f8a4f00de0e84466805900ee18e431e8a671426167c57080c90252076c02e8347013e288a03bc06f149e295c45e9001109601dc02e80c327da299a03bc07714e6293c509805d03ee01c203bc06f14ae543c3708671047e288c50980a3140501be03b8a7300de299c0cc8a61119a293c291809914de1b7c31a86e90f0a026c9e182e50d56406c0808af70151026e2958a4f03322984ae181590012415c509409980ee29cc0378a670c82167c466852b1c4e033429582132acd01be2958a4f0c7201dc539819914c2148c1d085b100de47ec1e781011016270c9c180f72492050a044c1f7140501de36e83a1149e01dc0008a610a460224509863d0dd21fa4045c3f52192280a044ca4f00ee000453085230dba06fc53786350dd21fa40008a61294a019c5114077874201dc0078a1280ef299c52786dd03fe18e40c0852b29b901d691b825106d20ea430e407394660fd41d340718dba29b2037ca6714de18cc5308a4f0a461b7c37487cb0b2a003c54082fd0fc245b202dc05b00e621f436a86b502ea17dc03b805b00e621f403786d50d2e410c038807513aa0b3c47d407580ee016c039887d00ea1b5435a81750db2022415a9621136a13bc27588c51c1a056a03bc05b00e621f403a86d50d6a05d436c9043011201dc48d82b5121613bc27588b31c1a240a03bc06700eb01cc43e805b203e01d4039887d014a24f203ac08900b601cc43e93f902ea1b142d28cb91c020d449e64073905240e43d6807300ee01c403a80c501aa02640f882fd05ee040435280a90116026c13780c11305022e0398077120a022c48440d5818a016c00a90390f5a07c465a9437179a248c04d88fc818b022481c806f00b6030c1d0809481872b840f882f705ca06fc1de40c18dce141a04dc07100ea59e2045c51f0a0d0226044809b0112016c09c808a8137016c03783a10042588403389128113016c037809b0112279c821887d0efa272c00092251375026e044805b0136217c43f90430daa275435a80c48137016c03783a10042022404d81750d9a01dc03a85f7131a18d430c859112d5026e02d806f00ee01d435a935d0daa275443e80010efa48944e240898112016c03783a1012707440104089812605d4044887d10ba016c03783a1004201dc03a89cb0b320e5487b861a8127016c03783a12a120082044c05b00de0e8401086d50d6a54240ba406f80b601bc04d808901c60302044c05b01aa030c03780890432022c821809313cd0356044805b0282026c037805b01aa410c4ea40d58bae0222061c09b00b6030c06a80e380b601bc821809b01122754049c7bb012503560f881fd03fe016c0379043011223ec24f88d4813701bc04d805a818b17dc0ba40a580b61acc05240c3843201bc060c92d0d6e029636a805a813717dc049d3f902e901be044887d00de026c3d6807100ea0de42958093121a0d8c4af8b47014a09ba049c85d0f5a01c403a92290125026e43e882910ba016c04d80c301820862061c07300ea268c4e5898d1f1a1a840f240c181321c9442e92290cb250944899307064625a204dc87d013207c481c806500b60864a1b892c812723c40494099802a016a037c05b0da2026404d80c1076206fc02d80230c8a1c94037857f229a17dc074406f8c8a1c948c281bf018601bc67840c38a120092037c64505ba0d8c14781d500b6008c39291850da201bc1aa850d06ae05840b181dd10d60aec0618117083a))) (q (ReplayFast.packedGroup 6 0x8c3008097220e093a06dcaab0fee036a04bc09701d2523c08b860101de0674a7f8343029a134a077c18704a2061c1bc803906d21c9432483670dee03a4a4781db0b8207c408b8a49095a17dc300823d0002180c07782dd1bba16c41a8934f0d5e1ac40ee80e11b6e0d0c66c84d322ae0404203811b0102078c09f952311362a6a0f1caf109d644c209fc2e727621f043e58f830f9a221caca830920862c1208dc11b0daa21f481c93b1008a13ac09f8b872cc22eba09fcff716f62e3409f8b8e823701640f18bad1762046c5c241e384360a7a0eed19922ae33641a18a8483b703a4a478117113a38a426941178b8e484444e40e983b6171c44e867d007217dc3928649022e27cc07441db83b600e40c385f7056e48fc25482510ce9076e32581870bee36b43008603007216c4040804503b606740018369043601644498c2483b718041a186490e4a0b7401c81870bee076c6ee81dd09fe54bc254824d022e455c66c41dd84a2061a0edc2b727e229ea0c3c0010c060de401c82dd0e4a0d9c3248cad051e17dc2bf914d0be203a48d383bd16522fc204bcddd012d00e66ee8601070e00e20afd3a522de125c1b782e70fd21f2c39f83a5074e50dc7fa80d3030e057a0ecd2d71c61066e0ff82a881f71c5c32286c701f614ac0f6960c81f706640d2800103a2008430093a92746519407d893b1232028c47c40fb8c8a066c07d81c987fa064a07dc6c703a217dc3018adb084603ec3b29239199103ee3018adb0bee108c0e886c709a60f5c20180fb023e48e4019419b8d8e3efc77a819b0422134a0e3c021049d06f65d38d01134210c404041a58332006a0cdc0510f85066614c859f060e0d449e14197832e066400086d50d6a410c0cd81bd034a32220dec63f03323bf429692532c060db41778212833706f40cb819900021b5435a869b208617fc6448c930c42066a0dec1990002019c23e91950029069636a86b5208658840cdc06716a1066636c86d50d2a410c0cb80670332008c0f8819b09d62d0c6208d1704b62f9a0cdc19703321b5435a90430336065c0cc802303e2019c36a8695208617ec1c48c01270e096c5f38b1e8337180c612419980ce1b6436a86b520860664275819b0bfe2d44b108c888337067cb108b1e833331e4b108b42832f074436a86b100ce05ec00a41959b5a0acc74485e30c8e0b74a7f948f1f26065485c417b9f7e53dc80584d282eb297c34a869f2145006e38d86c706c652ac444838711ce24d42ae816528d6006a02dc05b233905b602d832c82c7016c7ef416180b641920afc05b1d01054602d8e408287016c467414180b622a209cc05b20bd04be02d87608253016c39740f180b63e5a064d60307a1028690a83b88073025c01c406d8b62002410585fd275a01b4568800900da29f431d833b01e2418c16086bf0b62164c07189b9152221443da826b047a19c454480a080db03c437c833b001255ec026806d1532115a036c0f100120cecab786f9009a01b421287151c9e108c0188a65042a3a3a036c0f10676002437c804d084a1c5435f85b11f6217f433f86890d22082cabd956f0ede34341ac83cb084625cc26d80f507ca0c3c31380c9276a01b2078c0f10b260cec00493ad025218ec4dc88510f9604bca6782e705fa2d7454882cf02da1e82097c5fd00124eb407881290c7626e442887cb05ee0b9417e81010df2013421285b10ce2080c269412982521be40048a7d009a3ec419c8063141904a637c800914fa4eb42d8820b01e2164c02685fd155a2be454586bd043621542ea84311d1d03d638a86bf065d03c62fe833b00121be402685b117a62ccc0ff820b15a20b1c7528013802608ea071c63b03fe512a06ac2bf1dfd033e06781b1035e2f3a067ca2b036a2942064c2ab137203241f88c30819334cc4dc8c6681830cec4124091a2ba0cec19e404d811e0134060815b01220322066cdc305c214f2048c6070bfe175c33889df01210326047804d0182056c3038c6d18c62b5405293a327b1031662d967317ad03063018bc31815026e08288d28123016456a833f013e2e42026c6d10122013404d89650bee301c35a80c104724fe443d87cd012e2db4173821b06120da401c40c18da22c4c11c81f727f61cc45b6409b8122180c026c0c102b6026c10c86c907160e6c20a87bb018a0d9c16e804d0c8e436a062d6210a6e29f49ec8b348137269400a81fb002a07c43af8c2f18c249d404d40c18002056c052c4c10a921612048c091014a0a840ad8b1317ea0004011863d180607c42918a5e814b180c049c20b00290246368809101260d9485082ed072a1b242ff8dad2af1024e11f80208123056c11f8092811f0244638808f0c0e3032048c09116720294b108c64814b023c606837f014a023c60682fd0f96221c36a86b50bf631aa052c091297e2ce204dc63514bd024604780df1819023e0488ad7011e31c436c887d110e21243f4809b18ca02945c981fd0cb24b1c59c8c6f05da0504128924917b25a0c1298974814b026c63280a515ad026e0478c7101221b6443e903901364fd4047802318e1026e0478c710046023c638809103e2026c52c85f718d61ad408293c88137023c63880910db22e4c442884101362f640008c5d221e30da04dc335078d02460478c7109d63174929847d02020fac04882190b8a) (q (ReplayFast.packedGroup 6 0x1fc0589148808b20b454d402581de0334012852717f5009602280250e3e14b40668075054204dc0cf819b24662c62012c0cd01de04dc0cf80250c722fea012c137033e03a4012804505421c742f98081016e07f4292809a81d3033402285fd1821009602285fd019a2dcc0748bb9026e067c08d8c25182200940404117903a1ba444f815e804b0b9c1b781fd004903b62e58360819b04dc0cf80cd12f218e408b82a10fda21349f68080819b02040228601033e033408b82a101d235645d940cd81020114300819f022e0a84066805b04c60a8433b863916d503360228601022e067c150808105f619da02dc1fd0d72033410d82e706de016caa491a1007604ec382405b86de0b9c35c85931aba407444f88a1114a08040fa903910ee1f4442b87e90ba2404c0769259074e0f64099818300b504fe37487cb103a227c3e786b90b261d049d2901306de496489e8be5027703b4328864f0266054209bc6010089046e5e18044822f045c28d80450e3a49ac66a411781020114300819f261621443da87e90a3601d4022942d0a4e09c45d940ef8bfa011203ac6f30de2011403a80ef010218c4150867681df16c4375804502ae4262074c33b008901d69bf819e808b01d402280e901de083415085b10432065c43e897f103903be03a8117000203a684c8075008a046c07782a101d2065c43e8b11103903a603a8045054200841d080e90d6e2c4485d411b81de00140cf40ef808a01d41508219032e21fc077873500ce1c0a077c0ef00e90116022819f00ea086403a8045032e21fc150811b0e6a019c17d411b80ea045e0cf80efacba08e2022cb7d0b6201d40cc8225008903a6022804316b101d60778075284a05641c080e918160f1c9c98335016e041408b8c150362140c297853301ae30aa08bc0ef00ea482411e8065184e0204a12838105da25ec00091d1032a067cb1581fd1636211a03ac0e918160a8403a8001033e045c58e863b03fe148437488d30f96040417b86a31316135a08bcccd00eb03bc5de82ed01d2302c1508c150a3a06d408b800502b6067c615853300ea309c31981b71af21ba443a888d204a05641b987e9105e4b6490e83ab089a05b203ac647048e01d435c8058822f2c745de82a1010207dc53b8bfe81df046c5bb82e701de045c0cf897b010207f4ad785ef130e309a08dcb7701de0d9408b815b185603a46058bbd010208cc299893f182903be08b819f163a18ec5bb80e918160a845ff851f01dd045e5bb80e918160a840008c150a3a001458e8081014618f45ff40ef814608e2074c0e9163a0a840778001182a149408b8b7705ce2ffc31e89d2822f03a458e808103ee045c5de80e9163a0a8490490eb17fd045e0748b1d01de074404081f7185601c45ff40ef81d22c74150819f0a5653ec2938bfe81d300141bc800e81b70bcc81540d98b26166464540cd90ce1b8c121406b80d60266004801a80d70264362871b0cda388c79e88b7071a01aa04cc0990332033430440998d7e247a035cf1b0579010e0358097008501ae0d280438086011e1c391b70cbe006a021d4ab0aba239c363801501b21a0c36882532ad900f654d800115be00f4578800501f500f6a3887b9020214cc8fd8ad4804b06d43e24007a18a4f0c1a98dc8800b002400385c1179a180400380e9012e00842fb85c7040a0d9452d833f000600040068209296e00143248259007a0754021839f034e009428c403d84b20a045918e611cd200f402340438c020cfc30185f70002010c81a81c712e60262021c601004217dc02c833f000607bc000800d0412180c67e8e690086011c7308691088601ac0e34047a37608dc21a8437008e4c4c55540058bee001c2e3820506ca296c0748601012e081c3018001000a02b405580af05be117c09d833f00420e7c0018137001a09e40e390ef01b500162fb80070b8e08141b28a5b01d217043018601012e00042bf8005017e531c22f8bcd038d001632480070afe07542fb85c7040a0d9452d80e90c02025c1038001039e04ec19f8021073e000c09b8005001a09cc06dce61046e036a074c007012e06fc7898b6529fa08fc331857f01562c92027c1971b11003600682f0800f019c0034047959218d457640078c02025c19f8006801b0164104821b036a2d9a003c649000217dc30180071b5a14ec117930923ce55a2003c6030002008c30085f7008e013c0018209001a0024003400d8006016410d800d16ee2e142588da2800f008c00086010bee082404b864915362aac1788af11b0a14cc58283650d4e001a027c0470046180c30085f7012e0004027920f24222194b2980af259a364c04082f11c09011e2fb8601004601643018097000216c412c8a4917ee08b42d0833f000603a4023811701de25cc46e88010f262cb2077c6030bee29241168bf70b42180404b833f01d209640008023008e045c00182090c9203bc08d86930506583208dc6ed0e2e1a3c28892cd0a5e2a6c55587b915e103be30185f7149208b45fb85a10c02025c19f80e904b200040118047022e000c2ec8059160a03bc38b868f23ce4b3411e8aed15922bc43268302808f000c348903523c238a496682f1008d045e33f8f67066103be300809717ee03a435685d90c921a4c16b828304ee023479240e98c9229242ec90590d222fdc2d085f7045a) (ReplayFast.packedGroup 6 0x4fec5ca4043802a07c40218219009a4c145d2404d802a07c410c902f10fa40e4a1b8b9516fe12c41bc8ff7002d01261e182190086323400a81f127f62e848e2804914bd01062f795ae807718e436e916d064a421a01ac63b1ddd005e02d80171d9a023a00bc05b000200d40368c63002e424c02685fd18be1af4567821b05ce1c8c02f804106de00ec296870502de2302036c05b00be010400b803500e62b54849806d152217f4047822115a2475409f4073808200d4039808300b2090c0438b908107020c043c073006a26b4020801700b6049c7bf8ca30ced020e03981fd006a2e44020805b01063d7ca82808e810700d4651407380be010400b805b212601b42fe808f0dba01cc5c69123022d01ce036808f0dba016c00b90930082090c8a3867680bf010400b803500b603bc5eb909316ba00042fe8bd117a6090c5514041808203340208601006a0b8a020c05b0e46016c318852d2465005e00b803500b605c4039403580b600d410c819710fa00540f8903910924c5417b81010d46169c26b403580b6000402d852d00b600548a181f102ea4864066401780b600d40128041002a07c400b812f28c6065a026c6011715010601a80250c0e016c020800118c5010661a8ca3006a01340778bd7020a06bc6888b910dba421c31c8785044601040bb836901062cda01ac091006a018c56a4041994651b461a4035820a016c2b0821f09e2017c04381af2792185c86786d3006a39240f8887d110a0ba417581210efa40e439e8b5f028a01040c7809b02e5021e02d80ef00022f4202fc4f100b6041429680ef0432065c43e888510921df481c8659262a1cf4b26961303e20804090805f035e4864584405f828a017c05b812907da1b9c0be8177010e06243b8874e816f1d4c3ba887302e606240ae409ba31e0572048c05b0a5a1c7c09880b70136024205bd25300b5026e06484ce80b7031404786dd016e026c02d86010172294452985250336098c50640b980b603bc06780b70136030c30081050172315456682ed03fa0bf43e490390f061f8c1d390c906d22cbc95d875f02b2425a05cc0b701860314047810501a6036c01280630a4a1b740cd8a7d0c8e0d9407481f10172421c55f40e98ca618e455f40db8c0e02da069c601159e018c3038024818b02dc02d86010df201b40268a5300c62b3a04dc05b01de113c05b405b818602dc300805b18aa06d439c8b8b0136023ca3894a502021f943e886c10c0e17f492c810f07ad026e17386010d7e2b3c2fe8c5f0d7a086c38283690ede32e43258c611b322154b308c2e80b702dc38e85f3016e01b404786dd018a1f2c02d82c30dd1016e06290390fc61f043e68f83016e01b404786dd018618cc31d863916f60b9c1b7916f274a49647fa83a7074a125c0c882a701a6026c078805b0ca90316062863916f618e43ab8abe818b02dc06180c5059614943ab8acc818b01b404786dd0dd21cd43f4884b018a2e2409f8116818b01b404794a5152217f49f68b8c818703bc05b860117a201b404786dd179e2a8c17f8bc0816f03bc05b8bcf17ae031406d8bd1025e588406140db81de167c3018023004a07c42759305179a2d72062c0ef00422f540cb887d140e030e0338b08816f030c62d80b701de008462c819710fa598461640b78186316c10f86d50186316c05b859f004607c443e9039286e2f345c440c3818a03a40cc859f01b604ec0da8133074e1f8c81c80c305c504ce2cf819901de04ca09dcf7f01de35e4099cbcd28c103a606280db274603bca328c6d000a2cdc31b8132818b036c07780e928ca318c63686331af24e8c062829b0582486c07786331af20da4b24883d0dd21f2c3c28595036a09640a3823d1ba24cdc09d808f28c20dcc37d81b70aea05647868cbf020e33a209dc6f90faa013402c8797186903a606d8c6301d22cdc077800e81d3036c9d180ef0c7603a4099d559018903a60ff863b0c7e03bc34f8f7f05ee14043e3945700b1036e06d80b781de02dc09740db81b60664047859f0c06008c01281f109d61844982887d2072030c5e680e881b703bc0108133000a0744047930d01de00840cb887d01b62cd43b48c3281b716c40778021032e21f42928a0701b504ce0588525261a023c0778021032e21f440e8151027604ca0a8c0ef00ce00820a3c3651bf60d741728159028e0bda099cb350b663182077c0ef00ca04ca09dc6e70dba50549c4413381de1b3c1768381284a0d8c7e393930666019ca5e411b8bfe0162077c0ef023604be10c84091715046e077833b1722318c08d836718c626b456a812f274604cc63681378bde257a099c75720021b7c3198734825f0f0ca248c6c82370cec5c882e7135a2cdc0ff811b15aa04bc012896108fa4bb4636411b86762cdc5c893a30c762b5408d86f9009a04be0dc8c3482373dfc05140ef81de0cec00093a31722025c59b82e301f63dfc0518ad481df010c047801503e2025c9fd80e980021d7c5c48af916f603a42758603004903a631e932e81b74e2c31a8b21000a30ba066cf65060218ec59040b78da2005400786cf02f502c600a80090415026e3ef812e81032d84368833f152a02041b28afd01fe082c708904310fa221c81c87e905fa059c8644081804218fc3598b6101b6020457e82511f4e0d74160847e81030964049407580f6)))) (q (q (ReplayFast.packedGroup 6 0x2c555402180420134005802f1902379c034402f801600e400d94b7005e008465188751082013c64b86bb002e14cc710864b006a059c3908574806b002c01a404f801600bc651803905ce006ca5b8057009e406a026c00b009901a60058077006b00bc651803905ce006c01a40578202494c005804f003652dc0178021194604140818107192e00e400b825919024da402b86bb0dd2223443a8785104e21040bc8287243a15d41bb837519d1015e00582e70036325c35d8017296e32049b481ad036659243748287111a38843e787cb06ea209ca1b886d243a132424881610272075c186404f80160084026c097235100e60058021175a0e043de800b175a006c64b802f002e50940ac857100ba00e46408077020a328c4e18176807304145ba4035a96e406a017c3790043002c0108c810002002c011820b00822d4c0fb80211902313c042802f004a24dc2968453079e55b4687402f801606e41f88bad28be23ca011c00b15d900860058b530042482411e8aed0016006ca5b81f70222313a010c00b175a2bb4005856122ce006c5a994b72752028a00dc00b00422fbc00d800b0046008401c8bee8047002c57680410046002c0108bef070e1f54035805929fe090c3988bac8047002c8d440218016008c64081b500420e543ea8059005e2d4c0e880410f422bb2017c6c9072a035c22a87d50e2e0bb41b292bb000a0a8c0e18a8902c9008e8e8802180162eb47669167011a002c5a980fb00160b9c0208ecf006a07fca1c869d28ca1f1c42681d30b750056018802f08dd002e005801503e201340118199009e21f481c82f705ca167c30191650041013602b85f70099015e1768c210047008c03c800a80470bb40058005032e21f481c802303e20bf408091651dea1aa42d1806913c21bd4560400b8126015c03380df001501e6301802080af0864033805680e3273400b40578b62024a026c5ff009901060388057008101c60388be900ae323c36e801700f20174290808118ee022478180df00ce00945d181d9010d020603c805d020a005c2908057191e1b740458081269a020a040c07900ba01c45f48b49188e02045d18e310f8e1ec404782c115ea348a047c07900ba04145a4807117d20d8c6238085002e14840408ba31c621f243c1817d03521c9c4e883c902d60e0c3b38f992bad02061b181c500ca509417683810d9e52f42084079802e01e4290808100e22fa42b88ba305ce015c64786dd00ee379c80d408180ae020203cc057010201c41898be880e301e402b8071191d01e602b80790742323c6668e7923163614041c0671745015e02b8ecd2316311c63b852317d2023c64586df00121f645a491f101061f84089408f80ae3b3463b8be900120c1c23b8f0306d2005c3708d788107023c16d8e4480af015c20a83b080af322c842805711ce005a02bc5ff00b2182c8d480a50c1613dc8f884f71916015c64786c701b250c437087170fda207443087e30c26192c04c870d17d2462c91740579cf2414a020c05719da31dc03c8be9191e1b744e8808300ba0224781804123510226082934d13862e8c6418534810714ac623805719da01e45f48c8f0dba47ecafe81010212022464591a92cc21fb444f8861010502261b1895e81070d8c36e89d1269a406c5d182e500ca0f6c041405780f22fa41b18c8f0dba27440448e390122276c19a8ba300ae311a048cc8f00f22fa471c80890a521b749ab934d079e53c2041c13500b101e664780790dba31dc048836f17460e848c580671692311c3b487e30105024636e83a118ee35e40078f02811f1b9c3fc93830efe1e0c80087e705fa09141d5408b94ce041437386310a5a10645f481af24322d243fc817d0efe1e0c37f40898a5248647814083a1922b92040d431191e39e463b80170102009406f8b4901160224041408b8d764f747068ba28113037c78182871c420da406f8b490dba3c0c3f6880f188e1da444f818120021edc2ff808909a2134c37a83eb07f243941258597174608f48b78ff906ee058c136408981be2d244e88f75179a02245d14083991e1b746238c770ed2227c73c8c8b28ea046a040c08318ee311c2588f03191e50c473c86dd204a462c5a4857117463c0c0404083991e39e44e8806701062e8c44f86bb22de21bc37e8be906d2192c67a8c8b28ea0164a7f948f0d960bd402d408789da1caa041c36513a2311c0079661026e322a040c0a315c901c60388ae480f32b94294921900e32d2457a8071188d01ce75984311d7101be791802900fa01e4839825f00de235c218843701163502037c8c314e101b60ff829480bf234c9a680fe80b70d9c0e081bb209201ba010c04d0c8a009402d85f70042167c01190470b8e31ec02f928d21a2501421d405f8b8e411c05487890cfa0fec7874021809a000402d80210046171c8238725004a017c497922d00da2ac43c4405f809a1914010805b0bee008c02f8ef5208e01cc1b1939302ca068405f8efb084622fa039c021009a016c011864506c6171c2e0916b251a134a036c5f70c8a06347b3869280bf14ac98b405b800a013610c800a80931c8c3b3400b8162002a021d2352305002e204802500922e9457e86dd00162e54308887d0ed22dfa005d25300861c8c8b88d6b00160202024c095008716e410c8025009200540f8804309d6) (q (ReplayFast.packedGroup 6 0x10b401240638856009202dc4310049015621a8024809310dc012404780c6009201fc439004900f627b855e806f13dc23040178a2e005a015c52b002d009e032828c80431c7c0ab40158d7a403a009c00501390046365822680134d3404a4007814a146c0648e0f24a6580c23e8541006e005444a80488007000c0038009004203ec304400d811e18045e240078022002402380211d9a180c30380b904160164052800b01b20cfc2c98cb127a5000e00180210e2e1afc3038557000e461a001cecd004200240018601001a004c00b86e108962a0c0cd8ae28027000c35f8011008e209409887170db6181c01280090c02082c0108aad00fe0e5c1cc8ecd15b601140138e4f12e6225c07a84d3014e0d4cb0d8f4701ca004c07583270d220b42013c0031f861bc401086bf0c0e004402388250e2e1b6c02280090c02082c556807f09c2139c3848149272646240de400d8006181c01086bf00fe0e6438b800d0e12009c1be80f50db656ec7a384d2804f0034001807f0cbe19f43038025001218041058369002e1b840238ecd08ae2d1c045400d8006181c01280090c02082c01086bf00fe011c38b800d00520064013802b2af64ac436d8dd700dd003638b80030d7e1c2c2978607004a1804008807f06d2002402380211d9a003492880ff161603ac29283a70fce21042b9857509da12b421984b5095e1b6c01f842f00061afc0088047104a1c5c36d807f072e0024804814d007900fe1b483a70fca1f4435e8e4f01ea0b941a9803f06161c14701821d1b5d003638b80030d7e1c2c303802500121804105802100222ab403f83970732011c0068e4f12e6129c44b84db01ea20941a981310027004c1ce8a4d1d81004e010869101c2037402a80131c2a39540b48d18802710dc0098ebb1ca63ad46e384910306050202ace87086e3a3a006c0030c0e0024300820b001a115c012403da52a1a4a006c01100fe0e64001860100422ab4004820b0c0e0e5c01287170d7e1c2c00692e902ca298c07080dd1f86133467c400d86f601cc1c885cf086e3afa001c01100fe0e5c023800900423b3402c80790e12024402a864503320274301808926b608ac00d80ef004a000c01e800d1d26411caa68dbd1e36200202ac0210c12016c005809100fe01e43848ecd0152008402c8011072e0e6400b86e1008e002425e87ff01b20cfc10580551d4e3ab400184db001a3abc6e28e51027a40241548d611d35024603f80790e12008402c8047002200240488097087e1ffc02a409780fe01e401087090122182202dc011001200846e1805a8123008402c804700221c5c30180890b8e1ffc727803d12a101e638b91790cbe006c76680a9001203ec03c408d87e2009203fc71724460c1c363807f00120044a808cc70dea005c37080211d9a02341728fc301f6016400d80a9001602fc9ea87510e6a039c1f5900120663372046c7170e1a499c357407f801200840d083070d8e03ec03f4089808e0044300833e808f002402340118112074401086090e2e0bb4046867d011200240e880211d9a03d4008408d8e2e0e54951408ba4a235e458540898ce200240e880211d9a1c5c30380590036002c06c808925463c7c9ea8369018a030c11480ce811300240e8860701b2002c338801b0d92008438b864b108e08f41ca93e729121154862807e80f301e40054011804a1b24304833b0db60ce40e6820b085e004422b4007884625cc1f2800680ff059407e900480f303649ea405b80b2006c005806b013616640714045829a052c1eb403d800a008402c833f004600be01e802e804707dc04f804c80431f541c385f7004617f4010402380b617f406c80b90416008c3ea86651d9a32c43628045259a17742f4831e808b00e40448523072a011202dc5fd0faa0e5419f40238bfe199438b964f15b6016c2fb85fd00163b3405487d5002e1b8401282c106d203547dc8ee9017203647e283f10045016e0128ecd003200ac03f80a7016a370c2638dcd002e17f42fb80990036028c00584050962349a02ac20b01b20cfc4a8404189620092011cf9d011d0086002800f801e019c1b3893f06f2037c16e80970e4a191c01080230d2618242f091af2741008e1b38ddd05ba025c392864700460374070889d0346130c18c85d300aa33641a14023812e037ca959199039500860ce94ff06f2037c6ee82dd012e56bc1a186090382016c6ec8667291e54acb16401b8036001400d8021001d006e010808d00f20244011808b036a02c400d80b72c920102011c5270042023400d80b70002002c84387b50eee008a020c7e32192008a005c00b008101160058044801b002c006403d801600f202ec00b00b903be00581ee81cf002c07340e980160fd206dc00b15390166005805881b3002c5ad40d7801654fa069c00b121d033e0058962819b002ca1440c98016328a062c00b1af5030e0059396817f002c76740b980163c0a05bc00b296d02c600593a88153002c9d140a580162d8a051c00b1339026e005893a8133002c4e0409580162e12049c00b165502460058c4e811f002c5e5408d80162fba045c00b190102260058ade810f002c578408380162d02040c00b161d01e60058b5280ef002c5ab406b80162462034c00b1735015e0058c52809f002c5d8404d80162c0a01cc00b159100d60058a86805f) (ReplayFast.packedGroup 5 0x57a400192531f4a032c9ce849d004d004600f800d80321b0406086070c020084008836504b2000c08581310c0e040430086c1067600643238fc30bfa1c746ef84cb0142146c01584cd144a05240a695f10dc2336427284e7132e47a420e83e304ea0d4412882e5007a13fc05594c7062a1a4c160800d069e406a006c6e1001a00c401d8055007e03440128e771be63d740a18eec807700ec0248d4d263a2eea01dce3f1a8605a473a4031808213ec0468d431cea3d6c7b58eeb018e11240a1400da036003431a8469008213ec5d08eeb060a3d6a006c00d26de2dfa013c03d00564522008cfc30022040430080190a3600ac370854d00bd00460b880190676180408080030062009c00840319616494407c947112ed009e00186c10676418cab78fc31bbe00ac0a4803d09c90046300820b0d8200640088027022a000c30386c1259a052427284e7094e00c4267802b298e00f2018c6070c020612008c6010416181c008803f14e1004608586070d820064ad192a1208202cc6648011083e437c754806f1f75009e3038ec100923adc2668fc2803f0cec00c833d057100764d0803f14d1006601886010032007400f807b2849007e0f98030803b00c432280670d9e00c400e87c308fa00642e485a300964c5c00c401dac06007400c80670e4a009a00cc0310086007400c801f0806580c66c805d00a6014401d8063008e035a031c0e9039a100c32285f7068e39a4737818b00c639aa029c0310086100c00c801d003e3364b0180648087010c02e81050086014c92981cd01d23822032c0e9039a01740828e0880a700c4367805301ee374c02980430355014e08680438d9e00ec0188125220225aa01dc603006300c4029803b0dda17cc36785fd00ca525c17680430b5d019601d86ed00a61b3c30385fd11c6457401586f505da1abc13e812d062e57a41ad4043a26a28ba018c03b0dda014c2f9801d0062292c021404b8dda009e2b8920900ca009c025825680a7019c06c803b00ce02e4005802b0dc2146c32940438c0e214a01dc4d10076133c02989150be6583c21f827a807713445e6803b08fa014c4228cdf2c1d00ee03380070016134408080030086133c1f580531c1a016403680770126033401d40438006019c0038bcd0b22002c268810100fe01dc36e80871bb613440808067179a164403f806b1416014c04380d30d9e010c0058631262e07340668e52810f019c005808d012501fe005863b0ad9013e0278243010d01e60198255152e18b425288c880e701340428094807301740e68345023100d601c92ff0069015e04980570dba066a017c601005d0096257802480df))) (q (q (ReplayFast.packedGroup 4 0xb14011867512a1009686181548043153c0aa40178c8a007498b40138c8a07242fb800100120074008800d00320174009958d0686001401c81191e021c9450e8fd521de4a249668fd301b5004e00e84ce801303cc00e80190042042c26783fd00125964030803280130064010810b01e60074006801b0012168c4eb807b002d002600e80190042133c1fe8123021603cc004807b1fe2137400988388013003400d801d0032008426783fd0216001c07981010022005c01482f3247207849e193cf09ba137c78080b100b201c401b8025004e1b7c0044027889a02146a5805b1a890096006807715f6024a00bc6df099e0ff4006914b1a6a01f40518017089a0f54035864906ca265a010c0f32ad645d48b980bd1496043420185d922121ab42e480bb0de6331a00fc0d70069007637886f5099a007c00e8bf703261ab42d180191b42224466c401f8022440426686f10b92007601586f5000a21c401682f31fe6077c77d95e88023180c2ff800d0006016400c80df0172002c06c8007009e1b747e287e100bd0036303800d0022134401584d324a61b042fe83d70006048c00e917f007a4e7200ec601001a0ae400885fd0d820f5c09184d1003e00ac26992e92bd20114057812b0039007e00684d10056180426992e900221b042fe83d70246) (ReplayFast.packedGroup 3 0x1b8400a8069012a010497f40158dc2007c02c821b03ee3fe43e387c1216e1f34a9c801505820da41a68e8f007e016c74683e71ba9007600c800d067e1344015811f0246052caf483d3174d005e000801309a200ac37086f50dda0014008800d00123c042e383eb0bee016400192530032054c087801f002e007403b804d0a6608cc0768080803b0f7c0fb80731a1d005e03483df0105004e00483eb000a0044006800124a60174268802b0dc2011c00f400989a60006000801d0b8e133a000c01d0022003400c80090006000432285f70392016400984cf2b1a001400b802f067e00840a78fd300ea332401280ad045e)) (q (ReplayFast.packedGroup 2 0x141904013811a015a007c00d00020362004c001001a003a002c001001a003c05c40018032004400092530c8a17dc00984d10dda4a1c00b802b0dc21bd4002800d00123c042df85c707fa100c1f580590006007c19f801d2b1a1aac956801500ee024c57d801b18f601e4271811d1c3200f4255817e802b) (ReplayFast.packedGroup 0 0xd0002002c0088003000e00240098009001e0034000800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41964 : (runProg 6 (evenMask 217) (s41964,get4 s41964 0) p41964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h4 h14 h26 h28 h30 h64 h78 h84 h90 h93 h102 h106 h107 h108 h116 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41964 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z884 26),(R Z4764 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u106 Z1753 106),(R Z5662 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7297 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1114,(R Z5067 u84 84),Z1114,Z1114⟩,⟨Z1950,Z5848,Z1950,Z1950⟩,⟨(R u120 Z2912 120),(R Z7485 u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z440,Z4206,Z440,Z440⟩,⟨Z1352,Z5218,Z1352,Z1352⟩,⟨Z2316,Z6939,Z2316,Z2316⟩,⟨(R Z3234 u64 64),Z7638,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4512,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1580 93),(R Z5459 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2495,Z7075,Z2495,Z2495⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u3 3),Z4809,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u107 Z1808 107),Z5698,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2758,(R Z7328 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z315 7),Z3883,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z5116 u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z6067,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z7516,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z525,(R Z4326 u102 102),Z525,Z525⟩,⟨Z1379,(R Z5260 u102 102),Z1379,Z1379⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6965,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨(R u126 Z3303 126),(R Z7701 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4624,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z5495,Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),Z4845,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u116 Z1850 116),(R Z5737 u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2803 126),(R Z7373 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4024,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5141 u84 84) u102 102),Z1182,Z1182⟩,⟨(R u120 Z2073 120),(R Z6891 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7557 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4423,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1443 u90 90),Z5296,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2428 107),Z7009,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3341,(R (R Z7744 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z801,Z4668,Z801,Z801⟩,⟨Z1652,(R Z5600 u102 102),Z1652,Z1652⟩,⟨(R u116 Z2590 116),Z7202,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3806,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1088,Z4887,Z1088,Z1088⟩,⟨(R Z1922 u102 102),Z5824,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2854 120),(R Z7434 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4146 u84 84) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1228 120),(R Z5177 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),Z6916,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4472 u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5437,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2454,(R Z7049 u108 108),Z2454,Z2454⟩,⟨Z3390,Z7797,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z845 65),Z4707,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5636,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),Z7240,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4772,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1768,Z5683,Z1768,Z1768⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7303 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨Z1123,(R Z5072 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1986 7),Z5856,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7494,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u106 Z470 106),Z4223,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1363 u28 28),Z5239,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,Z6946,Z2323,Z2323⟩,⟨Z3257,(R Z7663 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z716 7),(R Z4527 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,Z5481,Z1585,Z1585⟩,⟨(R Z2503 u108 108),Z7090,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R Z4827 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1820,Z5704,Z1820,Z1820⟩,⟨(R Z2767 u125 125),Z7336,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z3915,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5123 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6099,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),(R Z7524 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4343,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1388,(R Z5264 u102 102),Z1388,Z1388⟩,⟨(R u126 Z2377 126),Z6976,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,(R Z7714 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z758,Z4635,Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),Z5501,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7159 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1051 93),(R Z4852 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1873,(R Z5742 u102 102),Z1873,Z1873⟩,⟨(R u126 Z2816 126),Z7387,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4042,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R (R Z5146 u84 84) u102 102),Z1196,Z1196⟩,⟨(R u57 Z2100 57),Z6895,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3057 121),Z7580,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z575,Z4442,Z575,Z575⟩,⟨(R u93 Z1474 93),Z5301,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u107 Z2433 107),Z7022,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3355,(R Z7753 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z805 u78 78),Z4675,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1656,(R Z5604 u102 102),Z1656,Z1656⟩,⟨(R Z2611 u122 122),Z7209,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3569⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3821,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1097 u30 30),Z4893,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1930,Z5830,Z1930,Z1930⟩,⟨(R u120 Z2859 120),(R Z7445 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4163 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5185 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6921,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7606,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u14 Z654 14),Z4487,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1553,Z5442,Z1553,Z1553⟩,⟨Z2461,Z7056,Z2461,Z2461⟩,⟨Z3427,Z7802,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z853 65),Z4730,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1706 u105 105),Z5641,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u116 Z2649 116),(R Z7250 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),Z4780,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1789 u3 3) u43 43),Z5688,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2735,(R Z7310 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3875,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1127,(R Z5094 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1993 7),Z5864,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7500,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z499,Z4235,Z499,Z499⟩,⟨Z1369,(R Z5247 u102 102),Z1369,Z1369⟩,⟨(R (R Z2342 u105 105) u125 125),Z6950,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨(R Z3261 u125 125),(R Z7688 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4534 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1590 93),Z5486,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2507,Z7107,Z2507,Z2507⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z4834,Z969,Z969⟩,⟨(R u4 Z1827 4),(R Z5727 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2772,Z7342,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z324 71),(R Z3980 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5130 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z6363 u28 28),Z2041,Z2041⟩,⟨Z3018,(R Z7530 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z546,Z4350,Z546,Z546⟩,⟨Z1392,Z5286,Z1392,Z1392⟩,⟨Z2403,Z6986,Z2403,Z2403⟩,⟨Z3322,Z7726,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z771 14),Z4648,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1638,Z5508,Z1638,Z1638⟩,⟨Z2560,(R Z7169 u108 108),Z2560,Z2560⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1058 93),Z4876,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1893,(R Z5749 u102 102),Z1893,Z1893⟩,⟨Z2843,(R Z7401 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4047,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1206 u56 56),(R Z5167 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),Z6900,(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122)⟩,⟨Z3071,(R Z7584 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z595 u108 108),Z4450,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u93 Z1484 93),Z5306,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2438 107),Z7039,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3373,(R (R Z7759 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z809,Z4688,Z809,Z809⟩,⟨(R u1 Z1663 1),Z5626,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z7221,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),Z4900,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1937,Z5837,Z1937,Z1937⟩,⟨Z2866,(R (R Z7449 u28 28) u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z405 1),(R Z4172 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1277 121),(R Z5192 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z6926,Z2262,Z2262⟩,⟨(R u126 Z3207 126),Z7613,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u14 Z667 14),Z4494,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1562,Z5448,Z1562,Z1562⟩,⟨(R Z2475 u64 64),Z7061,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3441,(R Z7814 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z864,(R Z4753 u84 84),Z864,Z864⟩,⟨Z1724,Z5649,Z1724,Z1724⟩,⟨Z2658,Z7267,Z2658,Z2658⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,Z4805,Z924,Z924⟩,⟨(R u107 Z1796 107),Z5693,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2744,Z7321,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z308 7),Z3879,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5098 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z6039,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),(R Z7508 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4248,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1374,Z5253,Z1374,Z1374⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6955 u108 108),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨(R u126 Z3293 126),(R (R Z7693 u28 28) u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4546 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1595 93),Z5490,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2518 57),Z7121,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z4841,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R Z5732 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u62 Z2789 62),(R Z7349 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4003,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5134 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),Z6887,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7542 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4363,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1430,Z5291,Z1430,Z1430⟩,⟨(R Z2423 u43 43),(R Z6994 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3328,(R (R Z7737 u28 28) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z783,Z4655,Z783,Z783⟩,⟨Z1644,Z5593,Z1644,Z1644⟩,⟨(R (R Z2584 u52 52) u58 58),Z7183,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z4882,Z1076,Z1076⟩,⟨Z1914,Z5819,Z1914,Z1914⟩,⟨(R Z2850 u56 56),(R Z7413 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4131 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1217 120),(R Z5172 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2232 107),Z6909,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7590 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4463,Z599,Z599⟩,⟨(R (R u93 Z1495 93) u125 125),Z5431,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2443,(R Z7043 u28 28),Z2443,Z2443⟩,⟨Z3384,Z7769,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),Z4702,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),Z5631,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2640 116),Z7227,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5061 u84 84),Z1108,Z1108⟩,⟨Z1945,Z5842,Z1945,Z1945⟩,⟨(R u120 Z2908 120),Z7467,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4184 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5214,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2300,Z6932,Z2300,Z2300⟩,⟨Z3211,Z7620,Z3211,Z3211⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4506,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1574 u29 29),Z5453,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2482,Z7068,Z2482,Z2482⟩,⟨Z3449,(R Z7829 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z877,(R Z4760 u84 84),Z877,Z877⟩,⟨(R u106 Z1740 106),(R Z5657 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 Z2694 116),(R Z7274 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R Z4766 u84 84),Z887,Z887⟩,⟨(R u106 Z1758 106),Z5680,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7299,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u14 Z265 14),Z3862,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1116,(R Z5068 u84 84),Z1116,Z1116⟩,⟨Z1977,Z5849,Z1977,Z1977⟩,⟨(R u120 Z2913 120),Z7490,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4207,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1355,Z5220,Z1355,Z1355⟩,⟨Z2318,Z6941,Z2318,Z2318⟩,⟨Z3246,(R Z7639 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z710 7),(R Z4523 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1581 93),(R Z5460 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2500,Z7077,Z2500,Z2500⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u3 3),Z4811,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨Z2761,Z7331,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),Z3885,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5119 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6075,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z7517,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4327 u102 102),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1381,(R Z5261 u102 102),Z1381,Z1381⟩,⟨(R u62 Z2362 62),Z6966,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7705,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4627,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5497,Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z7147,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z4847,Z1046,Z1046⟩,⟨(R u116 Z1856 116),(R Z5738 u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2807 126),(R Z7379 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4026,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1183,(R (R Z5142 u84 84) u102 102),Z1183,Z1183⟩,⟨(R u120 Z2075 120),Z6892,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3048 121),(R Z7563 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4426 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5297,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2429,Z7011,Z2429,Z2429⟩,⟨Z3351,(R Z7749 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z802,Z4670,Z802,Z802⟩,⟨Z1653,(R Z5601 u102 102),Z1653,Z1653⟩,⟨Z2596,Z7204,Z2596,Z2596⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3808,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1089,Z4888,Z1089,Z1089⟩,⟨Z1923,Z5826,Z1923,Z1923⟩,⟨(R u120 Z2855 120),Z7437,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4147 u84 84) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R Z5178 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),Z6918,(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨(R u62 Z3181 62),(R Z7596 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u93 Z644 93),Z4482,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5438,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2455,Z7052,Z2455,Z2455⟩,⟨Z3422,Z7798,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z847 65),Z4715,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z5637,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2646 116),Z7241,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4773 u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1771,Z5685,Z1771,Z1771⟩,⟨Z2719,Z7307,Z2719,Z2719⟩⟩,⟨⟨(R Z294 u78 78),Z3868,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,(R Z5089 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1987 7),Z5858,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2920 120),Z7495,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u106 Z481 106),Z4227,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1364 u28 28),Z5241,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,Z6947,Z2325,Z2325⟩,⟨(R Z3258 u125 125),(R Z7669 u108 108),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4528 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1586,Z5482,Z1586,Z1586⟩,⟨Z2504,(R Z7097 u28 28),Z2504,Z2504⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),Z4830,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1822 4),Z5707,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2769 u125 125),Z7337,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z3955,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5125 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6103,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z7525 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4346,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1389,(R Z5266 u102 102),Z1389,Z1389⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6977,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3318,Z7717,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z761 14),Z4643,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5502,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z7160,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R Z4853 u102 102),Z1053,Z1053⟩,⟨Z1876,(R Z5745 u102 102),Z1876,Z1876⟩,⟨Z2825,Z7391,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4043,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1199,(R (R Z5147 u84 84) u102 102),Z1199,Z1199⟩,⟨(R (R Z2105 u42 42) u43 43),Z6896,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7581,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z578,Z4443,Z578,Z578⟩,⟨(R u93 Z1475 93),Z5302,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u107 Z2434 107),(R Z7023 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3357,(R Z7754 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z806 u78 78),Z4679,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1657,(R Z5606 u102 102),Z1657,Z1657⟩,⟨Z2613,(R Z7211 u108 108),Z2613,Z2613⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3822,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R Z1098 u30 30),Z4896,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,Z5831,Z1931,Z1931⟩,⟨(R u120 Z2860 120),(R Z7446 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4167 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5186 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2259,(R Z6922 u28 28),Z2259,Z2259⟩,⟨(R u126 Z3201 126),Z7607,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u14 Z657 14),Z4488,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1558,(R Z5443 u102 102),Z1558,Z1558⟩,⟨Z2463,Z7057,Z2463,Z2463⟩,⟨Z3428,Z7803,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z854 65),Z4731,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z5642,Z1712,Z1712⟩,⟨Z2651,(R (R Z7253 u28 28) u108 108),Z2651,Z2651⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4782,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1790 u3 3) u43 43),Z5689,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2740,Z7314,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z302 7),Z3876,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1128,(R Z5095 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1995 7),Z5865,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2928 120),(R Z7502 u28 28),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R Z514 u3 3),Z4239,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1370,Z5250,Z1370,Z1370⟩,⟨(R (R Z2344 u105 105) u125 125),Z6952,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨(R Z3263 u125 125),(R Z7690 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4535 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1591 93),Z5487,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2509 57),Z7113,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,Z4836,Z971,Z971⟩,⟨Z1829,(R Z5728 u102 102),Z1829,Z1829⟩,⟨(R u62 Z2777 62),Z7345,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z325 71),Z3983,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5131 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2045,Z6884,Z2045,Z2045⟩,⟨(R u57 Z3019 57),Z7539,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z547,Z4354,Z547,Z547⟩,⟨Z1393,Z5287,Z1393,Z1393⟩,⟨Z2404,Z6987,Z2404,Z2404⟩,⟨Z3323,(R Z7733 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z773 14),Z4650,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1639,(R Z5587 u102 102),Z1639,Z1639⟩,⟨Z2579,Z7176,Z2579,Z2579⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1064 93),Z4877,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1894,(R Z5752 u102 102),Z1894,Z1894⟩,⟨(R Z2847 u56 56),Z7403,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4122 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u56 56),(R Z5168 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),Z6904,(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7587,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),Z4451,(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨(R u93 Z1485 93),Z5308,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2439 107),Z7040,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3375,(R Z7762 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z810 u78 78),Z4690,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u1 Z1666 1),Z5627,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z7222,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z4903,Z1103,Z1103⟩,⟨Z1939,Z5838,Z1939,Z1939⟩,⟨Z2869,Z7461,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z415 65),(R Z4176 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5209,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2264 u42 42) u43 43),Z6927,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨(R u126 Z3208 126),(R Z7614 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4495,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1563,Z5449,Z1563,Z1563⟩,⟨(R Z2477 u64 64),Z7063,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3443,(R Z7819 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u26 Z866 26),(R Z4755 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1734 u42 42),Z5652,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,(R Z7268 u108 108),Z2659,Z2659⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4806,Z926,Z926⟩,⟨(R u107 Z1799 107),Z5694,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2745,(R Z7322 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z309 7),Z3880,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5100 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z6047,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),(R Z7512 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4251,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1375,Z5254,Z1375,Z1375⟩,⟨Z2348,Z6956,Z2348,Z2348⟩,⟨(R u126 Z3294 126),(R Z7694 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4547 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1597,Z5492,Z1597,Z1597⟩,⟨(R u57 Z2521 57),Z7123,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3757,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z992 u28 28) u52 52),Z4842,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1839 u52 52),(R Z5733 u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2790 62),Z7352,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4004,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5136 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u56 56),Z6888,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3031 57),Z7545,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z553,Z4364,Z553,Z553⟩,⟨Z1439,Z5292,Z1439,Z1439⟩,⟨(R Z2424 u43 43),(R Z6995 u28 28),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3333,(R Z7741 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z790,Z4659,Z790,Z790⟩,⟨Z1646,Z5594,Z1646,Z1646⟩,⟨(R Z2585 u58 58),(R Z7184 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z4883,Z1077,Z1077⟩,⟨(R Z1919 u102 102),Z5821,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2851,Z7418,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z363 71),(R Z4139 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z5173 u84 84),Z1222,Z1222⟩,⟨(R u107 Z2233 107),Z6911,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7591 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u14 Z603 14),Z4464,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5432 u102 102),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u107 Z2444 107),Z7045,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3385,Z7771,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),Z4703,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1680,Z5632,Z1680,Z1680⟩,⟨(R u116 Z2642 116),Z7233,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R (R Z5062 u84 84) u102 102),Z1109,Z1109⟩,⟨Z1946,Z5843,Z1946,Z1946⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7469,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4187 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5215,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2304,Z6933,Z2304,Z2304⟩,⟨Z3231,(R Z7623 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4508,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1577 u29 29),(R Z5456 u102 102),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2484,Z7069,Z2484,Z2484⟩,Z3451⟩,⟨⟨(R u26 Z878 26),(R Z4761 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1741,(R Z5658 u102 102),Z1741,Z1741⟩,⟨(R u116 Z2695 116),Z7278,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z4767 u84 84),Z897,Z897⟩,⟨(R Z1761 u102 102),Z5681,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2706 116),Z7300,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u14 Z267 14),Z3863,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1118,(R Z5069 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z5852,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2914 120),(R Z7491 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4211 u102 102),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1358,Z5221,Z1358,Z1358⟩,⟨Z2319,(R Z6942 u108 108),Z2319,Z2319⟩,⟨Z3254,Z7660,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z713 7),(R Z4524 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1582 93),(R Z5462 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2501 u108 108),(R Z7078 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z943 u3 3),Z4812,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨Z2764,Z7332,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3886,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1146 7),(R Z5120 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6079,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z7518 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4339,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1384,(R Z5262 u102 102),Z1384,Z1384⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6967 u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7707,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4628,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5498,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z7153,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1047 u29 29),Z4848,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5739 u102 102),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7383,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z334,Z4027,Z334,Z334⟩,⟨Z1184,(R (R Z5143 u84 84) u102 102),Z1184,Z1184⟩,⟨(R u120 Z2076 120),Z6893,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3055 121),(R Z7568 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4427 u102 102),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1445 u84 84),Z5298,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2430,Z7016,Z2430,Z2430⟩,⟨Z3352,(R (R Z7750 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z803,Z4671,Z803,Z803⟩,⟨Z1654,(R Z5602 u102 102),Z1654,Z1654⟩,⟨(R u116 Z2598 116),(R Z7205 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3818,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1092,Z4890,Z1092,Z1092⟩,⟨Z1925,Z5827,Z1925,Z1925⟩,⟨(R u120 Z2856 120),(R Z7440 u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4159 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1235,(R Z5181 u84 84),Z1235,Z1235⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),Z6919,(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨(R u62 Z3182 62),(R Z7601 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z647 u78 78),Z4484,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5439,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2458,Z7054,Z2458,Z2458⟩,⟨Z3424,(R Z7799 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),Z4716,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5638,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),Z7243,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),Z4776,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1787 u3 3) u43 43),Z5686,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2722,Z7308,Z2722,Z2722⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3873,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1125,(R Z5090 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1990 7),Z5859,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7496,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4231,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1365 u28 28),Z5243,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,Z6948,Z2330,Z2330⟩,⟨(R Z3259 u125 125),Z7673,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4531 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1588,Z5483,Z1588,Z1588⟩,⟨(R Z2505 u108 108),Z7100,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z4831,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1823,(R Z5725 u102 102),Z1823,Z1823⟩,⟨(R Z2770 u125 125),Z7338,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3978 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5126 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6191,Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R Z7526 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4347,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1390,(R Z5267 u102 102),Z1390,Z1390⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6978 u108 108),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3319,Z7718,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z762 14),Z4644,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1633,Z5504,Z1633,Z1633⟩,⟨(R u121 Z2551 121),Z7162,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),(R Z4855 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1879,(R Z5746 u102 102),Z1879,Z1879⟩,⟨Z2836,Z7398,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4044,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1203,(R Z5165 u84 84),Z1203,Z1203⟩,⟨(R u106 Z2180 106),(R Z6897 u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3059 121),Z7582,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z584,Z4446,Z584,Z584⟩,⟨(R u93 Z1476 93),Z5303,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2435,(R Z7027 u108 108),Z2435,Z2435⟩,⟨Z3359,(R (R Z7755 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z807 u78 78),Z4686,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1658,(R Z5607 u102 102),Z1658,Z1658⟩,⟨Z2626,Z7216,Z2626,Z2626⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3823,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z1100 u30 30),Z4897,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1934,Z5833,Z1934,Z1934⟩,⟨Z2862,(R Z7447 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z396 1),(R Z4170 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5188 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2260,Z6924,Z2260,Z2260⟩,⟨(R u126 Z3202 126),(R Z7608 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u14 Z663 14),Z4491,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1559,Z5446,Z1559,Z1559⟩,⟨Z2467,(R Z7058 u28 28),Z2467,Z2467⟩,⟨Z3430,(R Z7808 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z856 65),Z4732,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1715,Z5645,Z1715,Z1715⟩,⟨Z2655,Z7265,Z2655,Z2655⟩,Z3623⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3690,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z917,Z4801,Z917,Z917⟩,⟨(R (R Z1791 u3 3) u43 43),Z5691,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2741,(R Z7316 u108 108),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z304 7),Z3877,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5096 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z5868,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2938 57),Z7505,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4240,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1372,Z5251,Z1372,Z1372⟩,⟨(R Z2345 u125 125),Z6953,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3291 126),(R Z7691 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4539 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1592 93),Z5488,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 Z2512 57),(R Z7114 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3753,Z35,Z35⟩,⟨(R u4 Z973 4),Z4837,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z5730 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u62 Z2780 62),Z7347,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z326 71),Z3999,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5132 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,Z6885,Z2048,Z2048⟩,⟨(R u57 Z3020 57),Z7540,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4356,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1426,Z5288,Z1426,Z1426⟩,⟨Z2411,(R Z6988 u108 108),Z2411,Z2411⟩,⟨Z3325,(R Z7735 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u14 Z774 14),Z4651,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1640,Z5590,Z1640,Z1640⟩,⟨(R (R Z2581 u52 52) u58 58),Z7177,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1067 93),Z4879,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1897,Z5817,Z1897,Z1897⟩,⟨(R Z2848 u56 56),(R Z7407 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4123 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R Z5170 u84 84),Z1210,Z1210⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6905,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7588 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z597 u68 68) u108 108),Z4455,(R (R Z597 u68 68) u108 108),(R (R Z597 u68 68) u108 108)⟩,⟨(R u93 Z1487 93),Z5309,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2440 107),Z7041,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3380,(R (R Z7763 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z811,Z4691,Z811,Z811⟩,⟨(R u1 Z1668 1),Z5628,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2637 u52 52),(R Z7223 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R Z5058 u84 84),Z1104,Z1104⟩,⟨Z1940,Z5839,Z1940,Z1940⟩,⟨Z2877,Z7463,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z418 65),(R Z4182 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5210,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z6928 u108 108),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u126 Z3209 126),Z7618,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z674 14),Z4498,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1571,Z5450,Z1571,Z1571⟩,⟨(R Z2478 u64 64),(R Z7064 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3445,(R Z7823 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u26 Z873 26),(R Z4756 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1735,(R Z5655 u102 102),Z1735,Z1735⟩,⟨Z2665,Z7271,Z2665,Z2665⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4807,Z935,Z935⟩,⟨(R u107 Z1802 107),Z5696,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2746,Z7326,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z310 7),Z3881,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z5101 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z6055,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2942 57),Z7514,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z520,Z4319,Z520,Z520⟩,⟨Z1376,Z5256,Z1376,Z1376⟩,⟨(R u62 Z2351 62),Z6958,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7696 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4548 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1598,Z5493,Z1598,Z1598⟩,⟨(R u121 Z2535 121),(R Z7124 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3759,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4843,Z1023,Z1023⟩,⟨Z1845,(R Z5734 u102 102),Z1845,Z1845⟩,⟨(R u62 Z2792 62),(R Z7354 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4006 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5137 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2062 120),Z6889,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3033 57),Z7547,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4367,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5293,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2426 u43 43),(R Z6996 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3337,(R Z7742 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z791,Z4666,Z791,Z791⟩,⟨Z1649,Z5596,Z1649,Z1649⟩,⟨(R (R Z2586 u52 52) u58 58),Z7187,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1079,Z4884,Z1079,Z1079⟩,⟨(R Z1920 u102 102),Z5822,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2852 120),(R Z7419 u108 108),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4142 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1223 120),(R Z5174 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2234 107),Z6912,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7592 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z625 u29 29),Z4467,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5435,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u107 Z2446 107),Z7047,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3386,(R Z7772 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),Z4704,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5633,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2643 116),(R Z7234 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R Z5065 u84 84),Z1110,Z1110⟩,⟨Z1948,Z5845,Z1948,Z1948⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7470 u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4195,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5216,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z6936 u28 28),Z2310,Z2310⟩,⟨(R Z3232 u64 64),(R Z7629 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4510,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1578,(R Z5457 u102 102),Z1578,Z1578⟩,⟨Z2489,(R Z7072 u28 28),Z2489,Z2489⟩,Z3452⟩,⟨⟨(R u26 Z879 26),(R Z4762 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u106 Z1746 106),(R Z5659 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7293,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z4771,Z909,Z909⟩,⟨Z1765,Z5682,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7302,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨Z1121,(R Z5071 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z5855,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7493,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4212 u102 102),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1359,(R Z5236 u102 102),Z1359,Z1359⟩,⟨Z2320,Z6945,Z2320,Z2320⟩,⟨Z3255,Z7661,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z714 7),(R Z4526 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1583 93),(R Z5463 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2502 u108 108),Z7081,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,Z4826,Z956,Z956⟩,⟨Z1819,Z5703,Z1819,Z1819⟩,⟨(R Z2766 u125 125),Z7335,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3903 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5121 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6091,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7523 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z531,Z4342,Z531,Z531⟩,⟨Z1386,(R Z5263 u102 102),Z1386,Z1386⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6971,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R u126 Z3306 126),(R Z7708 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4631,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5499,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z7158,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u29 29),(R Z4851 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1871,(R Z5741 u102 102),Z1871,Z1871⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7384 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4030,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1193,(R (R Z5144 u84 84) u102 102),Z1193,Z1193⟩,⟨(R Z2078 u102 102),Z6894,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7578 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z573,Z4439,Z573,Z573⟩,⟨(R (R Z1446 u84 84) u90 90),Z5299,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2432 107),(R Z7018 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3353,(R Z7751 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z804,Z4674,Z804,Z804⟩,⟨Z1655,(R Z5603 u102 102),Z1655,Z1655⟩,⟨(R u116 Z2602 116),Z7207,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3820,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1095,Z4892,Z1095,Z1095⟩,⟨Z1928,Z5828,Z1928,Z1928⟩,⟨(R u120 Z2857 120),(R Z7444 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z387,(R Z4162 u84 84),Z387,Z387⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5182 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z6920,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨(R u62 Z3191 62),Z7605,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z653 14),Z4486,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u126 Z1541 126),Z5441,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2459,Z7055,Z2459,Z2459⟩,⟨Z3425,Z7800,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),Z4719,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),Z5639,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2648 116),(R Z7244 u108 108),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4778,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1788 u3 3),Z5687,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2725,Z7309,Z2725,Z2725⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3874,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1126,(R (R Z5091 u84 84) u102 102),Z1126,Z1126⟩,⟨(R u7 Z1992 7),Z5862,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7497 u108 108),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z493,Z4232,Z493,Z493⟩,⟨Z1368,Z5245,Z1368,Z1368⟩,⟨Z2336,(R Z6949 u28 28),Z2336,Z2336⟩,⟨(R Z3260 u125 125),Z7675,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4532 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1589,Z5484,Z1589,Z1589⟩,⟨(R Z2506 u108 108),Z7102,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),Z4832,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u4 Z1825 4),(R Z5726 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2771 u125 125),(R Z7339 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3979 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z5127 u84 84) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,(R Z6311 u28 28),Z2035,Z2035⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z7527 u28 28) u108 108),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z540,Z4348,Z540,Z540⟩,⟨Z1391,Z5285,Z1391,Z1391⟩,⟨Z2401,Z6981,Z2401,Z2401⟩,⟨Z3321,(R Z7723 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z770 14),Z4647,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1637,Z5505,Z1637,Z1637⟩,⟨Z2556,Z7166,Z2556,Z2556⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,(R Z4857 u102 102),Z1056,Z1056⟩,⟨Z1888,(R Z5748 u102 102),Z1888,Z1888⟩,⟨Z2842,Z7400,Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4046,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1205 u56 56),(R Z5166 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),Z6898,(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7583,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z594 u68 68) u108 108),Z4447,(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,⟨(R u93 Z1481 93),Z5305,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2437,Z7037,Z2437,Z2437⟩,⟨Z3372,(R Z7758 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z808 u78 78),Z4687,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1659,Z5625,Z1659,Z1659⟩,⟨Z2632,(R Z7217 u28 28),Z2632,Z2632⟩,Z3574⟩⟩,⟨⟨⟨Z194,Z3824,Z194,Z194⟩,⟨(R Z1101 u30 30),Z4899,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1936,Z5834,Z1936,Z1936⟩,⟨Z2865,(R Z7448 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z398 1),(R Z4171 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5189 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,Z6925,Z2261,Z2261⟩,⟨(R u126 Z3203 126),Z7611,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u14 Z665 14),Z4492,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1560,Z5447,Z1560,Z1560⟩,⟨Z2472,Z7060,Z2472,Z2472⟩,⟨Z3437,(R Z7812 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z859,(R Z4751 u84 84),Z859,Z859⟩,⟨Z1718,Z5648,Z1718,Z1718⟩,⟨Z2656,Z7266,Z2656,Z2656⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R Z4802 u102 102),Z922,Z922⟩,⟨(R u107 Z1793 107),Z5692,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2743,Z7320,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z306 7),Z3878,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5097 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5871,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z7506,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z4247,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1373,Z5252,Z1373,Z1373⟩,⟨(R (R Z2346 u105 105) u125 125),Z6954,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7692 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4540 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1594 93),Z5489,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2515 57),Z7117,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3754,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z4838 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z5731 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u62 Z2781 62),Z7348,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4002,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5133 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z6886,Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z7541,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z550,Z4362,Z550,Z550⟩,⟨Z1427,Z5290,Z1427,Z1427⟩,⟨Z2417,(R Z6993 u28 28),Z2417,Z2417⟩,⟨Z3326,(R Z7736 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z777,Z4654,Z777,Z777⟩,⟨Z1643,Z5592,Z1643,Z1643⟩,⟨(R (R Z2582 u52 52) u58 58),Z7182,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z4881,Z1072,Z1072⟩,⟨Z1911,Z5818,Z1911,Z1911⟩,⟨(R Z2849 u56 56),Z7412,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4124 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1212 120),(R Z5171 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6906,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7589 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),Z4462,(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨(R u93 Z1490 93),Z5312,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2441,Z7042,Z2441,Z2441⟩,⟨Z3382,(R (R Z7765 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),Z4695,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5630,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2638 u52 52),Z7226,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5060 u84 84),Z1105,Z1105⟩,⟨Z1943,Z5841,Z1943,Z1943⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7464 u108 108),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4183 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5211 u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,Z6931,Z2295,Z2295⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z7619 u108 108),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4500,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1572,Z5452,Z1572,Z1572⟩,⟨(R Z2480 u64 64),Z7067,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3446,(R Z7827 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4757 u84 84) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1736 u42 42),(R Z5656 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7273,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u3 3),Z4808,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u107 Z1805 107),Z5697,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2757,Z7327,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z314 7),Z3882,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5115 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R Z6063 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2944 57),Z7515,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4322,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1378,Z5257,Z1378,Z1378⟩,⟨(R u62 Z2356 62),(R Z6961 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3302 126),Z7698,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4623,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1604,Z5494,Z1604,Z1604⟩,⟨(R u121 Z2538 121),Z7127,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,Z4844,Z1030,Z1030⟩,⟨(R u116 Z1847 116),(R Z5736 u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7372,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4022,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,(R (R Z5140 u84 84) u102 102),Z1177,Z1177⟩,⟨(R u120 Z2064 120),Z6890,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3045 121),(R Z7548 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4422,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5294,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2427 u43 43),(R (R Z6997 u28 28) u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3339,(R Z7743 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z794,Z4667,Z794,Z794⟩,⟨Z1650,Z5597,Z1650,Z1650⟩,⟨(R u116 Z2589 116),(R Z7192 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3805,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1082,Z4885,Z1082,Z1082⟩,⟨(R Z1921 u102 102),Z5823,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2853 120),Z7428,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4144 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1224 120),(R Z5176 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2235 107),(R Z6913 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7593 u28 28) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4470 u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5436,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2451,Z7048,Z2451,Z2451⟩,⟨Z3388,(R Z7778 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z843 65),Z4706,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5634,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2644 116),Z7237,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R Z5066 u84 84),Z1113,Z1113⟩,⟨Z1949,Z5846,Z1949,Z1949⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7479 u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z436 u105 105),Z4203,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1341,Z5217,Z1341,Z1341⟩,⟨Z2313,Z6938,Z2313,Z2313⟩,⟨(R Z3233 u64 64),Z7637,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z705,Z4511,Z705,Z705⟩,⟨(R Z1579 u29 29),(R Z5458 u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2490,Z7074,Z2490,Z2490⟩,Z3454⟩,⟨⟨(R u26 Z882 26),(R Z4763 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u106 Z1752 106),(R Z5661 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7294,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41964 ok41964)
