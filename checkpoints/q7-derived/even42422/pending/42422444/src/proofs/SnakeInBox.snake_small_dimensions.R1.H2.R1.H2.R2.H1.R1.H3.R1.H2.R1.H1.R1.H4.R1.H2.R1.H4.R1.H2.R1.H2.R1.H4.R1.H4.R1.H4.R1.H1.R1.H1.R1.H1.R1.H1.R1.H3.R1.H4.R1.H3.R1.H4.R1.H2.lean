import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s33563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 827427) (lf 981879282806915112) (lf 827427) (lf 827427)) (node (lf 15369543813) (lf 8486484175180238897236) (lf 15369543813) (lf 15369543813)) (node (lf 131407277777063) (lf 5903624713299868942348) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 1053968763756265512) (lf 103915728511117) (lf 103915728511117)) (node (lf 129207314800843) (lf 1103473178103300116) (lf 129207314800843) (lf 129207314800843)) (node (lf 1648378493627121710) (lf 1071938082557263892) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 14161240211) (lf 954857688062918700) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 9150611975841031946284) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098997070629994644) (lf 1103492972668338246) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1693419988264484952) (lf 909815091028377632) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12684796045) (lf 1008916276754251848) (lf 12684796045) (lf 12684796045)) (node (lf 12953575611) (lf 8412670162993851039802) (lf 12953575611) (lf 12953575611)) (node (lf 15101321423) (lf 891800691847462920) (lf 15101321423) (lf 15101321423)) (node (lf 3195157) (lf 7969885257028256448574) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1116992771199516712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 1117019159478976598) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 6125012663782550487052) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 3187075) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 837764094462738476) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1103500666297057306) (lf 6375989323) (lf 6375989323)) (node (lf 16040943791) (lf 7305676347593705472022) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 864791193073483830) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 8633941017687197483062) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 675616911396012040) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007725) (lf 1071957877524906022) (lf 1007725) (lf 1007725))) (node (node (lf 6375858207) (lf 1035944469373550603) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 8043735284817523802176) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101313240) (lf 1044926379994693640) (lf 15101313240) (lf 15101313240)) (node (lf 3178785) (lf 999910174259544138) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 1053947873035026472) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964745) (lf 81372115009544) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608659657) (lf 7969885229540465754124) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433735) (lf 126452897726475) (lf 1433735) (lf 1433735)) (node (lf 35737416572945) (lf 7822320301741961707564) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396644407632502259728) (lf 134701315129382) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 6272613645666841002010) (lf 811091) (lf 811091))) (node (node (lf 14564139159) (lf 900822184887795719) (lf 14564139159) (lf 14564139159)) (node (lf 11585104751532957843482) (lf 981884780365398070) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117015867454554312) (lf 891794094777597960) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3187075) (lf 8560262121186212380714) (lf 3187075) (lf 3187075))) (node (node (lf 1297071879269629968) (lf 1026940568519524363) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1597507) (lf 9150611986836148224064) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 111063023042568) (lf 15772475619) (lf 15772475619)) (lf 3244331))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 8633913991695816810634) (lf 123151745466408) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128107668906183) (lf 134705073340424) (lf 128107668906183) (lf 128107668906183)) (node (lf 109412288176132714901618730) (lf 891813891221798932) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 5436219409) (lf 119855827861544) (lf 5436219409) (lf 5436219409)) (node (lf 417811) (lf 1008900880974135340) (lf 417811) (lf 417811)) (node (lf 48933972369429) (lf 16443179088) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007269) (lf 7010510433512864399392) (lf 2007269) (lf 2007269))) (node (node (lf 14698143899) (lf 954868683179196480) (lf 14698143899) (lf 14698143899)) (node (lf 1548475) (lf 8634112154473037873206) (lf 1548475) (lf 1548475)) (node (lf 122060489244874) (lf 82468740972552) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227913) (lf 972885284000301124) (lf 3227913) (lf 3227913))) (node (node (lf 15101075617) (lf 1053967666190827620) (lf 15101075617) (lf 15101075617)) (node (lf 46734143692867) (lf 9150566955237920948296) (lf 46734143692867) (lf 46734143692867)) (node (lf 134155989721284) (lf 909835981346619400) (lf 134155989721284) (lf 134155989721284)) (lf 3359031)))) (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 368645) (lf 1053936877918584872) (lf 368645) (lf 368645)) (node (lf 47833655337027) (lf 9150593983432754987092) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 828743704692031500) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940485) (lf 3391859) (lf 9731940485) (lf 9731940485)) (node (lf 103365704237196) (lf 7084369473998944649260) (lf 103365704237196) (lf 103365704237196)) (node (lf 1654980) (lf 1103500665894404116) (lf 1654980) (lf 1654980)) (node (lf 1958123) (lf 7010456384819777716246) (lf 1958123) (lf 1958123))) (node (node (lf 5704425477) (lf 1008900883591462956) (lf 5704425477) (lf 5704425477)) (node (lf 11437512780695877238806) (lf 7379535399074901999670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641470487) (lf 1103509465343000646) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456473) (lf 7305703377987562766374) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103364428988556) (lf 1053952273028038728) (lf 103364428988556) (lf 103364428988556)) (node (lf 105015911309471) (lf 8412697184591615311930) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708908190) (lf 999887084514967560) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 891820483728162884) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 1008908577555300392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 8634103167064992415834) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498665) (lf 720652911562194956) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 8486340038001930223660) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 134702523744288) (lf 7449862223) (lf 7449862223)) (node (lf 1949928) (lf 855785094336987158) (lf 1949928) (lf 1949928))) (node (node (lf 10256777044239291965446) (lf 981884783385329718) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 8043681236124437119030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 101164465094664) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007229) (lf 891803991053746214) (lf 2007229) (lf 2007229))) (node (node (lf 12819112095) (lf 1117009265149542484) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 8634031095177303195712) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 882798990016725000) (lf 1859683) (lf 1859683)) (lf 3293473))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1008916274136809512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 134701314785288) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016101) (lf 7305586274501646270484) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695919) (lf 100064618266664) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 8412616112101741101100) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107603027) (lf 134701583564842) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 828753601236353050) (lf 2023669) (lf 2023669))) (node (node (lf 14564139169) (lf 954865384644313146) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559963) (lf 1053942375477067830) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133398278171) (lf 999880487445102600) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 882802289357127728) (lf 3260675) (lf 3260675))) (node (node (lf 12953329823) (lf 1117012562409111563) (lf 12953329823) (lf 12953329823)) (node (lf 6644342851) (lf 8412670170690432434248) (lf 6644342851) (lf 6644342851)) (node (lf 15772442787) (lf 127555697704968) (lf 15772442787) (lf 15772442787)) (lf 3457325))) (node (node (node (lf 79791760605864921497911300) (lf 3506533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703019) (lf 136347495612456) (lf 3288703019) (lf 3288703019)) (node (lf 127557845983430) (lf 1103464381473275916) (lf 127557845983430) (lf 127557845983430)) (node (lf 129207851638955) (lf 7305793440084505690132) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 96767761850508) (lf 125351036780555) (lf 96767761850508) (lf 96767761850508)) (node (lf 12282388643) (lf 1116987273641639980) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 134705745166440) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 7305676353091263610912) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073901723) (lf 1008911878707740736) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 8265006138411358617658) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 720660604922314760) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 108863999836230) (lf 3178765) (lf 3178765))) (node (node (lf 352291) (lf 1117018059967332363) (lf 352291) (lf 352291)) (node (lf 11953940559313576148996) (lf 9150593976835685220424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029942616103) (lf 1044943972181000200) (lf 61029942616103) (lf 61029942616103)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 900819985864507432) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687899719) (lf 1026940568519524438) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 7453151215494289850380) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11610988677) (lf 3252619) (lf 11610988677) (lf 11610988677)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 3288719399) (lf 3288719399)) (node (lf 13557596300) (lf 1103490770423824406) (lf 13557596300) (lf 13557596300)) (node (lf 16040911055) (lf 7010483406417541988374) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 1026915282369413164) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 8412553067204515938358) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 134704670638160) (lf 65426780905495) (lf 65426780905495)) (node (lf 1121531563521933528) (lf 855785095410728998) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214846487) (lf 116557561380948) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 8634103149472806371386) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 101166210138120) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 1044942872669454404) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 1116994970222805032) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 8634103170363527299168) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 828755799320117260) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 7822284272944942678060) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1103503965234642976) (lf 14966972615) (lf 14966972615)) (node (lf 1900720) (lf 1071957876451164182) (lf 1900720) (lf 1900720))) (node (node (lf 12282224791) (lf 1026920779927552054) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 8633977046484216512566) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 972854491231649800) (lf 15101272277) (lf 15101272277)) (node (lf 16577716415) (lf 909818389563260966) (lf 16577716415) (lf 16577716415))) (node (node (lf 14966579355) (lf 125353386082390) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171361) (lf 1026926274868330560) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024067) (lf 882802288551657480) (lf 6913024067) (lf 6913024067)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 1117002666804314152) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333810761) (lf 134702925594632) (lf 57730333810761) (lf 57730333810761)) (node (lf 1117020816129425608) (lf 720657309608706068) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731789) (lf 105562176487464) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 954857684774584364) (lf 106114751766673) (lf 106114751766673)) (node (lf 102157552558725185994768402) (lf 1103492971191943216) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023651) (lf 765696604417376282) (lf 2023651) (lf 2023651))) (node (node (lf 118759605141654) (lf 981886979388424203) (lf 118759605141654) (lf 118759605141654)) (node (lf 105015911211163) (lf 8634058111277509328950) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961290) (lf 720658405899026440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326211) (lf 909823887121399856) (lf 3326211) (lf 3326211))) (node (node (lf 1319057) (lf 1035951066443415563) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 1008916274136924232) (lf 14161584323) (lf 14161584323)) (node (lf 6778806341) (lf 104458973855752) (lf 6778806341) (lf 6778806341)) (lf 3309873))) (node (node (node (lf 106507) (lf 3309929) (lf 106507) (lf 106507)) (node (lf 3288702989) (lf 1117012562409111592) (lf 3288702989) (lf 3288702989)) (node (lf 12175328513094792527882) (lf 1103475376589717516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207784521898) (lf 7969885233938512265236) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5570207763) (lf 126453166161960) (lf 5570207763) (lf 5570207763)) (node (lf 837769598262853778) (lf 8634058105779951190060) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544200349672429617172) (lf 1103500668712976446) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 7986667575) (lf 101165807829024) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797005) (lf 1035933474257109003) (lf 10805797005) (lf 10805797005)) (node (lf 35738356211759) (lf 8043681238323460374586) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 891797393312530440) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 1071965575314260038) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 1117019159478976523) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 9150620998433449492552) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 122052099571720) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 1008906378532012072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1053965465221333078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 8559955859918876213260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 8633895976193365557292) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 1103509462121775126) (lf 5436465223) (lf 5436465223)) (node (lf 16040943847) (lf 7305658333195195957270) (lf 16040943847) (lf 16040943847))) (node (node (lf 14295408773) (lf 1053936880133685292) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 134706147213392) (lf 1777753) (lf 1777753)) (node (lf 1121530463204868280) (lf 101166210482214) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228112411) (lf 1008922874092453972) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 900825484362317888) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600517664) (lf 909818389160312840) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277083) (lf 1044943972181082182) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 981890277923356712) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 9150639028225121796196) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 101164465651724) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1302667) (lf 102263641554955) (lf 1302667) (lf 1302667)) (node (lf 35737416622121) (lf 8412580083304722071596) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750363153) (lf 101166210834470) (lf 53331750363153) (lf 53331750363153)) (node (lf 974899) (lf 8191246163922941165590) (lf 974899) (lf 974899))) (node (node (lf 12416376981) (lf 1053942377691824182) (lf 12416376981) (lf 12416376981)) (node (lf 1531963) (lf 8265096208204882935862) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 792714901499052040) (lf 136904298930377) (lf 136904298930377)) (node (lf 16510599358) (lf 8560262118987189125158) (lf 16510599358) (lf 16510599358))) (node (node (lf 8191210140627843104918) (lf 126450683002891) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305118368) (lf 8634085138372831739968) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504023779) (lf 1044931877552914440) (lf 15504023779) (lf 15504023779)) (lf 3309863))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 1026937269984591912) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135754527527676485877828) (lf 134703730999304) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 109412288176133265261609034) (lf 747678907372978196) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288473609) (lf 116553870016523) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 8486457131592242069548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 134702926594110) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1071957876719599642) (lf 1859763) (lf 1859763))) (node (node (lf 10404368998033136959498) (lf 1053944574500093963) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 846779546229620890) (lf 9150593966940080570422) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825607806998102042) (lf 101165136265224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3547567) (lf 1044939579503476798) (lf 3547567) (lf 3547567))) (node (node (lf 15100813457) (lf 1117015862219309152) (lf 15100813457) (lf 15100813457)) (node (lf 15235342531) (lf 1117002666804428872) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 107757508788232) (lf 128108474425541) (lf 128108474425541)) (lf 3424565))) (node (node (node (lf 1155211) (lf 3457387) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292748) (lf 1117015860944044072) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15772278987) (lf 134699570298892) (lf 15772278987) (lf 15772278987)) (node (lf 7315693613) (lf 909808493958610964) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 837764092583575563) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 8634085127377715462188) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 134703328395332) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023655) (lf 882793493264105504) (lf 2023655) (lf 2023655))) (node (node (lf 12684845197) (lf 954873081225707592) (lf 12684845197) (lf 12684845197)) (node (lf 96111964126363120197550110) (lf 8633977048683239768122) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909938767) (lf 792721498568917000) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 122058139484240) (lf 3260687) (lf 3260687))) (node (node (lf 15235113123) (lf 864785690750451752) (lf 15235113123) (lf 15235113123)) (node (lf 125908377215173) (lf 1035944469373567060) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608643271) (lf 1071975465952673800) (lf 128108608643271) (lf 128108608643271)) (lf 3309887))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 90117) (lf 90117)) (node (lf 368681) (lf 1008900880973791272) (lf 368681) (lf 368681)) (node (lf 125908377182341) (lf 8634058127770183745620) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288199) (lf 6124985642184786214924) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887652990688889487364) (lf 3342703) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103365905588394) (lf 1117019159478976552) (lf 103365905588394) (lf 103365905588394)) (node (lf 129207314768067) (lf 134702523645972) (lf 129207314768067) (lf 129207314768067)) (node (lf 1648378493358686254) (lf 5903651740395191353366) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7748434236364146507923) (lf 954857684640038923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 8634112148975479734316) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 134703462613062) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161192) (lf 1044923081460154400) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 87971266199692) (lf 1026930675263766600) (lf 87971266199692) (lf 87971266199692)) (node (lf 12953575607) (lf 8486457139288823463994) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 909815090625380360) (lf 15101321375) (lf 15101321375)) (node (lf 3227925) (lf 8560181067388035842110) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 900822184887795752) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486173379) (lf 8412724223781565628506) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 6272586616372495335436) (lf 1908841) (lf 1908841))) (node (node (lf 647179) (lf 3219847) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1103509462390210586) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 765694405394120726) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632915856606773254) (lf 900819990092513334) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 9150449851752004452406) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 720652908340805640) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007709) (lf 8560145025396877279270) (lf 1007709) (lf 1007709))) (node (node (lf 86441664369572614550798358) (lf 1053958868151468043) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115691421881) (lf 8265096213702441074752) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709958062240) (lf 1071947978161569800) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211553) (lf 999917870841004112) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3490135) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 954873077803057192) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 134700240912392) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016103) (lf 999876089399083020) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695879) (lf 136348502523915) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 900814489246040108) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1513262256791027728) (lf 1103500667102363686) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 811059) (lf 828750302701420570) (lf 811059) (lf 811059))) (node (node (lf 12416458901) (lf 900822189115768890) (lf 12416458901) (lf 12416458901)) (node (lf 11585104749883086422042) (lf 1008906378532274230) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 909808493555515400) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 891813893100847152) (lf 3195139) (lf 3195139))) (node (node (lf 1297089471455674384) (lf 1035947767908483083) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 4765294659) (lf 954873077937373256) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 12348686344) (lf 15504007363) (lf 15504007363)) (lf 3260715))) (node (node (node (lf 40134926016521) (lf 3391845) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 125351037157416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906181) (lf 134705744510984) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411962059) (lf 101165002522644) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715085) (lf 123154362794024) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1026915279752052780) (lf 3959873587) (lf 3959873587)) (node (lf 51132995625029) (lf 134704671424600) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007253) (lf 7305658338692754096160) (lf 2007253) (lf 2007253))) (node (node (lf 12550627475) (lf 954868683447631936) (lf 12550627475) (lf 12550627475)) (node (lf 12953559213) (lf 9150639002936354357302) (lf 12953559213) (lf 12953559213)) (node (lf 122060489244826) (lf 972859988789870600) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260681) (lf 1044942878038360132) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454609) (lf 1053967664244621323) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530236715075) (lf 8412724213885960978504) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 108857020432392) (lf 1892455) (lf 1892455)) (lf 3408183)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 827437) (lf 1116987273641295912) (lf 827437) (lf 827437)) (node (lf 56629748359235) (lf 8486529211176512684116) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526567) (lf 7010429357724455305228) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11611021453) (lf 3424627) (lf 11611021453) (lf 11611021453)) (node (lf 103365905588364) (lf 7379517379178834346028) (lf 103365905588364) (lf 103365905588364)) (node (lf 13557596300) (lf 1103473178237517846) (lf 13557596300) (lf 13557596300)) (node (lf 16040943823) (lf 7305604289999667413014) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243039678052057092) (lf 1026915279751708679) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015777091763) (lf 7822257256844736544822) (lf 105015777091763) (lf 105015777091763)) (node (lf 47834326425623) (lf 1103512763877933126) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456441) (lf 792724799251415078) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103364831641740) (lf 1117002667811340360) (lf 103364831641740) (lf 103364831641740)) (node (lf 12819325111) (lf 9150566947541339553850) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 1044923081459761160) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 7969885260326791331908) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 1026922976333217832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035941177416278150) (lf 9150612001129799385178) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755017) (lf 828753600296828940) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 8633913990591875072044) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1103490771094913056) (lf 13893198023) (lf 13893198023)) (node (lf 15973810352) (lf 891813891356016662) (lf 15973810352) (lf 15973810352))) (node (node (lf 84023517546408279781031942) (lf 1008906381149601846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 8265042165009354391606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 882782497342062600) (lf 66526426865737) (lf 66526426865737)) (node (lf 1999036) (lf 7969885243834116915238) (lf 1999036) (lf 1999036))) (node (node (lf 14966595743) (lf 119852807929867) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 9150539929242110165056) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 891806189405683720) (lf 6913040483) (lf 6913040483)) (lf 3326241))) (node (node (node (lf 565253) (lf 3473755) (lf 565253) (lf 565253)) (node (lf 90068884532267569981440010) (lf 1026930672914726952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745221) (lf 134701583253512) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241481) (lf 675621313334919188) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600842271574581133446) (lf 100059182333963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 8486403088396713525292) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 1103512761998884906) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 6494019610548032061466) (lf 2007267) (lf 2007267))) (node (node (lf 101165808402580) (lf 954865381221548043) (lf 101165808402580) (lf 101165808402580)) (node (lf 103916399583387) (lf 1116992771199778870) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398212635) (lf 1044916484389896200) (lf 51133398212635) (lf 51133398212635)) (node (lf 3285391) (lf 891809488611885104) (lf 3285391) (lf 3285391))) (node (node (lf 15100813471) (lf 1026943867054456839) (lf 15100813471) (lf 15100813471)) (node (lf 5033746499) (lf 8486457146985404858440) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 130854232637448) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178801))) (node (node (node (lf 9740205152082650513412) (lf 3539301) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131661) (lf 1008926169741606952) (lf 26941055131661) (lf 26941055131661)) (node (lf 127557845983428) (lf 1103466580496564236) (lf 127557845983428) (lf 127557845983428)) (node (lf 130857656139978) (lf 882786896194338836) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1204243) (lf 125353654517800) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 8265123224305089069100) (lf 12282388627) (lf 12282388627)) (node (lf 12544200349672429731908) (lf 1103490773108179006) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8121147447) (lf 7305703374689027883040) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 1026926277217255488) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 8633941019886220738618) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 765696601867108360) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 972886383511928902) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 1053968765702455398) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 8486529204579442917448) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 1071965570347876360) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 954863182198259752) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687883331) (lf 1117012562409111638) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 666609716033650700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155205) (lf 3375481) (lf 1155205) (lf 1155205)) (node (lf 4228259887) (lf 8264961094718503436332) (lf 4228259887) (lf 4228259887)) (node (lf 1605772) (lf 1103492969447112726) (lf 1605772) (lf 1605772)) (node (lf 16040911023) (lf 7305631311597431685142) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220741) (lf 1035922481355735084) (lf 1220741) (lf 1220741)) (node (lf 105015777091735) (lf 8486340043499488362550) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 118755510911056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521933496) (lf 882806693175001126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4228128799) (lf 981901276059746388) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 8634112156672061128762) (lf 12819292319) (lf 12819292319)) (node (lf 53332555735073) (lf 855775192826560520) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162395) (lf 8560262135479863541828) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 900825483422728232) (lf 7046766631) (lf 7046766631)) (node (lf 48933166964805) (lf 9150612004428334268512) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738601) (lf 7453250294686092181516) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 864785692227010604) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1103509462792863776) (lf 16040714439) (lf 16040714439)) (node (lf 1007735) (lf 882787995705966614) (lf 1007735) (lf 1007735))) (node (node (lf 100615985488019) (lf 1035927978913873974) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622839) (lf 9150485880549023481910) (lf 16711622839) (lf 16711622839)) (node (lf 136903762026697) (lf 675621309442588680) (lf 136903762026697) (lf 136903762026697)) (node (lf 16040845503) (lf 972868784883367974) (lf 16040845503) (lf 16040845503))) (node (node (lf 12819095703) (lf 125351037157387) (lf 12819095703) (lf 12819095703)) (node (lf 106115557105825) (lf 1053947873035206720) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024035) (lf 891809487940616200) (lf 6913024035) (lf 6913024035)) (lf 3211559))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 116554004594728) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933703852041) (lf 134703328296968) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 828753600833699860) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 105557411561483) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 8043735273822407524396) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 134701986218032) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 8191120065332397817882) (lf 2023635) (lf 2023635))) (node (node (lf 118759605141652) (lf 1026922978682372154) (lf 118759605141652) (lf 118759605141652)) (node (lf 855787295844221098) (lf 9150566945342316298294) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357961242) (lf 747680004065902600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 972874282441506864) (lf 3350935) (lf 3350935))) (node (node (lf 1581217) (lf 1053965467167572064) (lf 1581217) (lf 1581217)) (node (lf 15235326147) (lf 1026930672914841672) (lf 15235326147) (lf 15235326147)) (node (lf 7047258181) (lf 972881979022753800) (lf 7047258181) (lf 7047258181)) (lf 3326257))) (node (node (node (lf 221195) (lf 3359083) (lf 221195) (lf 221195)) (node (lf 7315267629) (lf 1026943867054456872) (lf 7315267629) (lf 7315267629)) (node (lf 12175328519692063694858) (lf 134702523580428) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1071985919098699946) (lf 8191246162823429537812) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 128652189450280) (lf 1812127763) (lf 1812127763)) (node (lf 417813) (lf 9150566939844758159404) (lf 417813) (lf 417813)) (node (lf 119311307530437) (lf 1103509464806129726) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040055) (lf 7305766425083811184672) (lf 2040055) (lf 2040055))) (node (node (lf 12684894363) (lf 1053947874981527616) (lf 12684894363) (lf 12684894363)) (node (lf 35738356211743) (lf 8265042167208377647162) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034775) (lf 84667764260872) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 111063023091786) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 1117021358502264843) (lf 12013854883) (lf 12013854883)) (node (lf 14295834821) (lf 9150639012831959007304) (lf 14295834821) (lf 14295834821)) (node (lf 108203214782563847118798886) (lf 127550328799240) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1026920777309929512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1117015860944044118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 8781316788803793485836) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385041) (lf 3473785) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 9150404810258172526636) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 1103512760656707606) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994831) (lf 747680006884605974) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 1116987274648551468) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 864791189785149494) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 1103503968992739416) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007723) (lf 972878685722574886) (lf 1007723) (lf 1007723))) (node (node (lf 6375596059) (lf 1026937272333533268) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 8043681241621995257920) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738332016672) (lf 91264834125832) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293467) (lf 8191327255104513048646) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 3288670217) (lf 1008911876090232872) (lf 3288670217) (lf 3288670217)) (node (lf 57729796874311) (lf 134704670924888) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757367775272) (lf 972878683977744396) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1433739) (lf 109960223064075) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 8486367059599694495788) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502259728) (lf 1103489671985922086) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007715) (lf 909809593470238742) (lf 1007715) (lf 1007715))) (node (node (lf 14563860629) (lf 1116992772206690358) (lf 14563860629) (lf 14563860629)) (node (lf 34638576050203) (lf 8412670160794827784246) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 101165002031112) (lf 15101272265) (lf 15101272265)) (node (lf 15973728446) (lf 7969786166841337839658) (lf 15973728446) (lf 15973728446))) (node (node (lf 1318945) (lf 136348502523990) (lf 1318945) (lf 1318945)) (node (lf 869299194305052832) (lf 9150593972437638709312) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772459235) (lf 104465953177608) (lf 15772459235) (lf 15772459235)) (lf 3326247))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 1035944469373550632) (lf 129205167022243) (lf 129205167022243)) (node (lf 99135754527523827993837576) (lf 16442327048) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 109412288176133265261609002) (lf 8560036929110215540756) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5435957257) (lf 9060401192) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8634031084182186917932) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 134703329247300) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 891797393983979546) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 1116994971229945914) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 8486529194683838267446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 882787994900283400) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 1071961177267748926) (lf 3383707) (lf 3383707))) (node (node (lf 15101075617) (lf 1035953267681312868) (lf 15101075617) (lf 15101075617)) (node (lf 14161633475) (lf 8412697192288196706376) (lf 14161633475) (lf 14161633475)) (node (lf 1099005867797004484) (lf 972885277557686280) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3473717))) (node (node (node (lf 1269899) (lf 3162479) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 1035953265466703912) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 1103500665357533196) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 972858889278717972) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 864785695515344940) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 9150593961442522431532) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098997070630109332) (lf 1103500669115629636) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023607) (lf 891800692518862880) (lf 2023607) (lf 2023607))) (node (node (lf 10805747853) (lf 109960223178824) (lf 10805747853) (lf 10805747853)) (node (lf 11732417495893935505438) (lf 9150485882748046737466) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913153249393756454942) (lf 101165807435784) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 130854232637520) (lf 3293455) (lf 3293455))) (node (node (lf 1017911383730471075) (lf 900814488306286632) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 125907571875973) (lf 1053958868151484500) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643239) (lf 1044957166320730120) (lf 128108608643239) (lf 128108608643239)) (lf 3326271))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 155653) (lf 155653)) (node (lf 6778363945) (lf 1026915279751708712) (lf 6778363945) (lf 6778363945)) (node (lf 8412670170696942895236) (lf 9150566961834990714964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288167) (lf 6272559594774731063308) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1206973497100812292) (lf 3482023) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 96768634470540) (lf 1117021358502264872) (lf 96768634470540) (lf 96768634470540)) (node (lf 8634058124478159274122) (lf 1103490770289606676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503516619794991923246) (lf 6272586621870053474326) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 94567060389932) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 9150620983040286703660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 1103500669249847366) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 828755801064947750) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 103364831690900) (lf 1026930675532202056) (lf 103364831690900) (lf 103364831690900)) (node (lf 12953575599) (lf 1026922976333447226) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 87966299193352) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 972881979022901310) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 954865381221548072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 927851487757353094) (lf 9150593986731289870426) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755045) (lf 7453178237092054122508) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385031) (lf 3375485) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 8264979109117012951084) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1103473178908606496) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 7305703369191469744150) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777031044682629126) (lf 954863185621057590) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 7822320307239519846454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 747674506507681800) (lf 66526426882121) (lf 66526426882121)) (node (lf 893021) (lf 882796791798988838) (lf 893021) (lf 893021))) (node (node (lf 10805829787) (lf 1117009264881107028) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 8412670166292385923136) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101313184) (lf 792726996127137800) (lf 15101313184) (lf 15101313184)) (node (lf 3244321) (lf 1044953867785797712) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 109956934729768) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852101) (lf 134700509380616) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257865) (lf 1071933684510752780) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433759) (lf 94567060045864) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 8043681230626878980140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 1103509463195516966) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987))) (node (node (lf 14563942549) (lf 900822184887795723) (lf 14563942549) (lf 14563942549)) (node (lf 105016045559987) (lf 1026920777310191670) (lf 105016045559987) (lf 105016045559987)) (node (lf 52233044189211) (lf 81369229328392) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 972878686393663536) (lf 3227907) (lf 3227907))) (node (node (lf 10625756967207516225552) (lf 1053962166686400523) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 8043735289215570313288) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 118759604551688) (lf 15504007331) (lf 15504007331)) (lf 3309867))) (node (node (node (lf 9740061023700435124228) (lf 3424613) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 126450683002920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118760746303684) (lf 134706147213320) (lf 118760746303684) (lf 118760746303684)) (node (lf 131407411962027) (lf 7305766418486741418004) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456909) (lf 125351036780551) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 1035922479141011500) (lf 3691405347) (lf 3691405347)) (node (lf 51132995624981) (lf 118759604838488) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 747685504442744864) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 105562176667712) (lf 14698111123) (lf 14698111123)) (node (lf 1581245) (lf 7379562422871689527354) (lf 1581245) (lf 1581245)) (node (lf 122060489179290) (lf 999881586956746760) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293449) (lf 1071964475802632260) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 1117018059967332359) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 8486511190180933402696) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273482311) (lf 972886377069330440) (lf 57731273482311) (lf 57731273482311)) (lf 3424567)))) (node (node (node (node (lf 286731) (lf 3162439) (lf 286731) (lf 286731)) (node (lf 10773348923201055637508) (lf 837769590141796392) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 47834058006599) (lf 8634103163766457532500) (lf 47834058006599) (lf 47834058006599)) (node (lf 127008828350631) (lf 7231790286609372577804) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187981) (lf 3473779) (lf 1187981) (lf 1187981)) (node (lf 1433647) (lf 7822239236948668891180) (lf 1433647) (lf 1433647)) (node (lf 13557596300) (lf 134702523662358) (lf 13557596300) (lf 13557596300)) (node (lf 16040943791) (lf 693636811356061718) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220755) (lf 1026915282100977708) (lf 1220755) (lf 1220755)) (node (lf 101717107957927) (lf 837769592020877366) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 134703731048522) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 7969786164642314584102) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302559) (lf 116557292945492) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 8412724206189379584058) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 1071944679626637320) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 8560181070686570725444) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1035930175722176552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 9150639022727563657306) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500754985) (lf 7305658327697637818380) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 9150422824656682041388) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 134700912476192) (lf 14966972619) (lf 14966972619)) (node (lf 1949872) (lf 101165136740374) (lf 1949872) (lf 1949872))) (node (node (lf 10671546515) (lf 1026920779659116598) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 8412616117599299239990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 891789696731021320) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577847519) (lf 8191246172719034187814) (lf 16577847519) (lf 16577847519))) (node (node (lf 10671579287) (lf 123154362794070) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 981890277923536960) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 972870983906312200) (lf 7181475939) (lf 7181475939)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 1035937872303685672) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 134701985955848) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835899593) (lf 7305604288900155785236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 102263641554984) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 8633977040986658373676) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 134702523875376) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 828755800259641370) (lf 2007251) (lf 2007251))) (node (node (lf 118757994446996) (lf 102263641784378) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911276715) (lf 8265123229802647207990) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 1071938082556772360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 7969885249331675054128) (lf 3293443) (lf 3293443))) (node (node (lf 12953329823) (lf 1026943869403299936) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 8634031099575349706824) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 882809985133166600) (lf 1876069) (lf 1876069)) (lf 3211569))) (node (node (node (lf 9740205152083120300038) (lf 3408231) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3020251149) (lf 1026940568519524392) (lf 3020251149) (lf 3020251149)) (node (lf 1663051) (lf 1103469879031496716) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 7453376399873705295892) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1543675923) (lf 126452897726504) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 8412697176895033917484) (lf 12550824099) (lf 12550824099)) (node (lf 12544200349672429731860) (lf 1103492972131467326) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986798679) (lf 792721500716531744) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539877081226) (lf 1026926274868150283) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 7822320309438543102010) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869909) (lf 792718200033984520) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 999907981276201030) (lf 3244301) (lf 3244301))) (node (node (lf 3422871587) (lf 1053968763756265483) (lf 3422871587) (lf 3422871587)) (node (lf 14295802051) (lf 8634103157169387765832) (lf 14295802051) (lf 14295802051)) (node (lf 56631493189671) (lf 111056043720712) (lf 56631493189671) (lf 56631493189671)) (lf 3440955)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 100061329932328) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687948871) (lf 1026943867054456918) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 7969660049559096819724) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1417357) (lf 3408249) (lf 1417357) (lf 1417357)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 134700241387542) (lf 1695823) (lf 1695823)) (node (lf 1958095) (lf 720658409120333846) (lf 1958095) (lf 1958095))) (node (node (lf 1745045) (lf 1035922479140667403) (lf 1745045) (lf 1745045)) (node (lf 135802505339063) (lf 8633913996089433210934) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 134705073340496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 891813892429758502) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375612447) (lf 981901273039798283) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 9150639005135377612858) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332287299617) (lf 882796790993436680) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 972886377069412422) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 954868679756480552) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 9150621011627589025888) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 7969759128750899150860) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433745) (lf 9060024331) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8043645201829859950636) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1103478676869480486) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 891795194960723990) (lf 974947) (lf 974947))) (node (node (lf 819742003734659206) (lf 1035927976698888203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 954863182332723254) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 720657306387382280) (lf 14564368585) (lf 14564368585)) (node (lf 16510730462) (lf 999890383050244134) (lf 16510730462) (lf 16510730462))) (node (node (lf 14966579351) (lf 125353654517846) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 8412697187890150195264) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459523) (lf 96762392346632) (lf 7181459523) (lf 7181459523)) (lf 3227943))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 981901273039798312) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874249) (lf 134703462531080) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930565173323) (lf 7010510426915794632724) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 5435957261) (lf 109960223064104) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 8265096202707324796972) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 1103503966308384816) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 101165405175834) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1026922976333217803) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 8412724203990356328502) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357895706) (lf 765694402843820040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 999895880608383024) (lf 3449251) (lf 3449251))) (node (node (lf 1843361) (lf 1117015861950873696) (lf 1843361) (lf 1843361)) (node (lf 13624729795) (lf 1035937872303800392) (lf 13624729795) (lf 13624729795)) (node (lf 7315693637) (lf 1044939574134423560) (lf 7315693637) (lf 7315693637)) (lf 3375413))) (node (node (node (lf 352267) (lf 3391851) (lf 352267) (lf 352267)) (node (lf 59926672416781) (lf 1035951066443415592) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291233317385788735498) (lf 1103490769752735756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 8560181044298291658772) (lf 7315742821) (lf 7315742821))) (node (node (lf 10134659219) (lf 136348502523944) (lf 10134659219) (lf 10134659219)) (node (lf 20669939732) (lf 8412724198492798189612) (lf 20669939732) (lf 20669939732)) (node (lf 117112149942421) (lf 1103512763341062206) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 855771895499833376) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094669) (lf 1116998269764829248) (lf 10403094669) (lf 10403094669)) (node (lf 34638576148527) (lf 8412616119798322495546) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034767) (lf 972862187813158920) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211535) (lf 1071967774337515594) (lf 3211535) (lf 3211535))) (node (node (lf 15235080355) (lf 819749693805658152) (lf 15235080355) (lf 15235080355)) (node (lf 15369576645) (lf 1008922871206690900) (lf 15369576645) (lf 15369576645)) (node (lf 108203214755541699262988326) (lf 999917870841004040) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1035927976698888232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 1035953265466703958) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 7305586270103599759372) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 7379535393577343860780) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 1103475377529241626) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 8191102048734865047574) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 47830836371475) (lf 1116987273641295883) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015642841239) (lf 8412580088802280210486) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603593) (lf 1103509466550960216) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007707) (lf 999900283486847014) (lf 1007707) (lf 1007707))) (node (node (lf 4228112407) (lf 1026937269984591883) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 8633977051981774651456) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944727638820388896) (lf 972868784883023880) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326235) (lf 8560262136579375169606) (lf 3326235) (lf 3326235)))) (node (node (node (lf 73733) (lf 3359063) (lf 73733) (lf 73733)) (node (lf 7046832169) (lf 1026926274868150312) (lf 7046832169) (lf 7046832169)) (node (lf 44535120453641) (lf 134699569741832) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257893) (lf 855760900383555596) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695883) (lf 9060401163) (lf 1695883) (lf 1695883)) (node (lf 26941055115281) (lf 8633941012189639344172) (lf 26941055115281) (lf 26941055115281)) (node (lf 1513254010252492816) (lf 1103490771497566246) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007699) (lf 972859988790345750) (lf 1007699) (lf 1007699))) (node (node (lf 12416458903) (lf 1116992771199516683) (lf 12416458903) (lf 12416458903)) (node (lf 11585104751532957909034) (lf 8634031089679745056822) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950553) (lf 855765297221763080) (lf 16711950553) (lf 16711950553)) (node (lf 135255903944894) (lf 891806190077001770) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 53330676293663) (lf 136347495612427) (lf 53330676293663) (lf 53330676293663)) (node (lf 869299194036617376) (lf 8486529200181396406336) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789635) (lf 107764488110088) (lf 15369789635) (lf 15369789635)) (lf 3162411))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 1053958868151468072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125765) (lf 134704670638088) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261412394) (lf 7305703368091958116372) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288604689) (lf 5771689995) (lf 3288604689) (lf 3288604689)) (node (lf 450611) (lf 9150539918246993887276) (lf 450611) (lf 450611)) (node (lf 981901281160872082) (lf 134703463465030) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1108019663920054450) (lf 7969885237237047148570) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10671579283) (lf 1116994970222805003) (lf 10671579283) (lf 10671579283)) (node (lf 12953559227) (lf 8634103147273783115830) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 891795194289242120) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 891820490707484740) (lf 3178761) (lf 3178761))) (node (node (lf 12953329809) (lf 1035953265466703883) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 8486484168583169130568) (lf 15235375299) (lf 15235375299)) (node (lf 134155989721314) (lf 999906875724562440) (lf 134155989721314) (lf 134155989721314)) (lf 3506485))) (node (node (node (lf 1400971) (lf 3244399) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1053967664244621352) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772246211) (lf 1103512759985618956) (lf 15772246211) (lf 15772246211)) (node (lf 61030076833871) (lf 999880487445594132) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161207443) (lf 864785690750451723) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8486529189186280128556) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 1103509465208782916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 7969885240535582031904) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684894357) (lf 981894678989979720) (lf 12684894357) (lf 12684894357)) (node (lf 11732412989545260630046) (lf 954865381355978810) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 855771894291628040) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 1071975470918910040) (lf 3326223) (lf 3326223))) (node (node (lf 335907) (lf 954857684640038952) (lf 335907) (lf 335907)) (node (lf 15369674949) (lf 1117009263874195540) (lf 15369674949) (lf 15369674949)) (node (lf 135805726957799) (lf 5534689831825006821388) (lf 135805726957799) (lf 135805726957799)) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 827433) (lf 1035922479140667432) (lf 827433) (lf 827433)) (node (lf 1630279) (lf 8412724220483030745172) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 6493920523659648335884) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887652990688889487364) (lf 3359091) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846773498580123788) (lf 6863008545114027376684) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13624713357) (lf 134700107169812) (lf 13624713357) (lf 13624713357)) (node (lf 16040943847) (lf 828747003898052630) (lf 16040943847) (lf 16040943847))) (node (node (lf 5704425491) (lf 981879282806915083) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578646) (lf 9150638997438796218412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 972886379418288198) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307046488) (lf 828759099599880230) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 103364831690892) (lf 1035937874518523976) (lf 103364831690892) (lf 103364831690892)) (node (lf 12953575583) (lf 1053944574500323386) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 972865486348091400) (lf 14967070879) (lf 14967070879)) (node (lf 3162391) (lf 1044939574134571070) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 102260353220648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 8486529214475047567450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 7305631306099873546252) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 8412553061706957799468) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 747685507328426016) (lf 7449731143) (lf 7449731143)) (node (lf 16040927409) (lf 792716003158392854) (lf 16040927409) (lf 16040927409))) (node (node (lf 10256777044238822162438) (lf 100064618528822) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 900819986804178998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 792710503452475400) (lf 53332287332425) (lf 53332287332425)) (node (lf 208915397443676) (lf 7969876236634862157862) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10805829783) (lf 1117009263874179083) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 8486457142587358347328) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101264032) (lf 101166478606344) (lf 15101264032) (lf 15101264032)) (node (lf 3277089) (lf 1071975465952673872) (lf 3277089) (lf 3277089)))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (node (lf 90067113590792198824411146) (lf 981894675969933352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 134700912082952) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 8560262104693537964044) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695903) (lf 94567328481320) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 8265042159511796252716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 1103512761730449446) (lf 5839167571) (lf 5839167571)) (node (lf 13651140118577370775602) (lf 6272640667264605274138) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14564139157) (lf 900822189384204346) (lf 14564139157) (lf 14564139157)) (node (lf 105016045559979) (lf 1035927976699150390) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398278219) (lf 972858889278226440) (lf 51133398278219) (lf 51133398278219)) (node (lf 3252619) (lf 1044936280431722544) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 1117012563415990362) (lf 1319071) (lf 1319071)) (node (lf 5570601027) (lf 8265096218100487585864) (lf 5570601027) (lf 5570601027)) (node (lf 15772442819) (lf 122058139484168) (lf 15772442819) (lf 15772442819)) (lf 3326251))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 128649974693928) (lf 1417261) (lf 1417261)) (node (lf 127556839325892) (lf 1103463281961631756) (lf 127556839325892) (lf 127556839325892)) (node (lf 131407411765419) (lf 855765298430066708) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 125353386082344) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 1053936877918928940) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 134705074077790) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 8560036935707285307424) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698373275) (lf 981890280943468608) (lf 14698373275) (lf 14698373275)) (node (lf 1548461) (lf 7822284280641524072506) (lf 1548461) (lf 1548461)) (node (lf 120410617757850) (lf 1044917583901540360) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326217) (lf 909835988728627270) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 1117018060974129252) (lf 319523) (lf 319523)) (node (lf 11953868501719538221060) (lf 8634085142770878251080) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029942616135) (lf 999907975236206600) (lf 61029942616135) (lf 61029942616135)) (lf 3522871)))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 56628003282983) (lf 864791188308672552) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630151028807) (lf 9150611997831264501844) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941383) (lf 7305577262904345001996) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11611021453) (lf 3506547) (lf 11611021453) (lf 11611021453)) (node (lf 3288719403) (lf 819749695953223724) (lf 3288719403) (lf 3288719403)) (node (lf 1654924) (lf 1103489670912180246) (lf 1654924) (lf 1654924)) (node (lf 1958119) (lf 6125039690877872898070) (lf 1958119) (lf 1958119))) (node (node (lf 14295408787) (lf 1026915279751708683) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957911) (lf 8264979114614571089974) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907479) (lf 1103500669518282826) (lf 65427317907479) (lf 65427317907479)) (node (lf 136904835801273) (lf 8560081975002093977638) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846491) (lf 116554004594699) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 8486529196882861523002) (lf 12819325087) (lf 12819325087)) (node (lf 53332690018337) (lf 792724797103849480) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 972885277557784644) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3277139) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 1053944574500093992) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 57731273269289) (lf 747674509326467084) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187979) (lf 3506557) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 7379562415175108132908) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1103500666699710496) (lf 16040714443) (lf 16040714443)) (node (lf 15973810352) (lf 999900282413105174) (lf 15973810352) (lf 15973810352))) (node (node (lf 12282159251) (lf 1026920777309929483) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8486403093894271664182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493385) (lf 76971182751752) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577847487) (lf 8560181054193896308774) (lf 16577847487) (lf 16577847487))) (node (node (lf 12819095707) (lf 123154631229526) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171377) (lf 1008911876090413120) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 101166881308680) (lf 7181492323) (lf 7181492323)) (lf 3260709))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 129204361732267) (lf 1053952271081603112) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259970569) (lf 16443179016) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016073) (lf 7305631310497920057364) (lf 16712016073) (lf 16712016073))) (node (node (lf 1140957193) (lf 102258474024971) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 9150485875051465343020) (lf 12953460911) (lf 12953460911)) (node (lf 5839151123) (lf 1103490772168654896) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 7453250302382673575962) (lf 2007219) (lf 2007219))) (node (node (lf 118759605059732) (lf 102260353220619) (lf 118759605059732) (lf 118759605059732)) (node (lf 105015911276699) (lf 8412697182392592056374) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 693636807732150280) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 8560181059691454447664) (lf 3318163) (lf 3318163))) (node (node (lf 15100813471) (lf 1035951068658057312) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 9150539933640156676168) (lf 13624713411) (lf 13624713411)) (node (lf 7315693667) (lf 891817184522125320) (lf 7315693667) (lf 7315693667)) (lf 3244337))) (node (node (node (lf 1138699) (lf 3457383) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 1053962166686400552) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175256455500754599946) (lf 1103473177566429196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857655943338) (lf 891794095449096212) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1812111379) (lf 126450682626059) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 8486484153190006341676) (lf 12550824083) (lf 12550824083)) (node (lf 12544182333624451366932) (lf 134702925742142) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798647) (lf 891813892027105312) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797013) (lf 1035933476472012864) (lf 10805797013) (lf 10805797013)) (node (lf 35738356244511) (lf 900822185827434554) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 882790193923571720) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 1044943977549987910) (lf 3260685) (lf 3260685))) (node (node (lf 6644097059) (lf 1117019160485757030) (lf 6644097059) (lf 6644097059)) (node (lf 15369543875) (lf 9150611991234194735176) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 118753162035208) (lf 61029808136231) (lf 61029808136231)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 981884780365135912) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1035951066443415638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 8191020978444014092300) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 139275) (lf 3424633) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 8486322023603420708908) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 1103500666028621846) (lf 5436465227) (lf 5436465227)) (node (lf 1958063) (lf 828753600967917590) (lf 1958063) (lf 1958063))) (node (node (lf 14295408773) (lf 1053936877918584843) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 7379562420672666271798) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 134705744511056) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9187586568371679461560) (lf 909828290939273254) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2080595991) (lf 1008922873824018516) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 7822320312737077985344) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 891803990382395400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244315) (lf 999907975236288582) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 105558888153128) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 9150621013826612281444) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 7969786150348663422988) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695889) (lf 100064618266635) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8265006130714777223212) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 134702523793446) (lf 53331750412361) (lf 53331750412361)) (node (lf 974931) (lf 7969885235038023893014) (lf 974931) (lf 974931))) (node (node (lf 10805764245) (lf 1053942377423388726) (lf 10805764245) (lf 10805764245)) (node (lf 136352328261814) (lf 8043735279319965663286) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885013) (lf 747678904554258440) (lf 16711885013) (lf 16711885013)) (node (lf 16510730430) (lf 1044926379995037734) (lf 16510730430) (lf 16510730430))) (node (node (lf 14966841503) (lf 126452897726550) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118384) (lf 8412724209487914467392) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181459491) (lf 972874282441244680) (lf 7181459491) (lf 7181459491)) (lf 3260711))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 1008922871206674472) (lf 102816082649251) (lf 102816082649251)) (node (lf 57730333745161) (lf 108859906113544) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076604459) (lf 7305658332095684329492) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 116557292929064) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 8412670155297269645356) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 1103509463866605616) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 999900282681540634) (lf 1859795) (lf 1859795))) (node (node (lf 10404224882845061103626) (lf 1035930175722176523) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855787295844155546) (lf 8634085132875273601078) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584816600607743361050) (lf 792716001010696200) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 891817192172601406) (lf 3514795) (lf 3514795))) (node (node (lf 12953329809) (lf 1117015860944044043) (lf 12953329809) (lf 12953329809)) (node (lf 14161600707) (lf 1053952271081717832) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422340206660) (lf 891820483057057800) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3391797))) (node (node (node (lf 614411) (lf 3441003) (lf 614411) (lf 614411)) (node (lf 7315234829) (lf 1053965465221333032) (lf 7315234829) (lf 7315234829)) (node (lf 14698537163) (lf 1103492968776024076) (lf 14698537163) (lf 14698537163)) (node (lf 7315742765) (lf 8781541973183208931348) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403094675) (lf 136347495235595) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8486511174787770613804) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 1103490773510832196) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 7305793446681575456800) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684845205) (lf 1116998268757737483) (lf 12684845205) (lf 12684845205)) (node (lf 34638576148511) (lf 8486403096093294919738) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001999) (lf 747685501624123400) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 118759604551760) (lf 3244303) (lf 3244303))) (node (node (lf 12013887651) (lf 837764092583575592) (lf 12013887651) (lf 12013887651)) (node (lf 13490495621) (lf 1026937269984608340) (lf 13490495621) (lf 13490495621)) (node (lf 131407277777123) (lf 1044953867785797640) (lf 131407277777123) (lf 131407277777123)) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 1053942375476805672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768159698950) (lf 1117018059967332438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 675616915288408076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253963) (lf 3539321) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 7822257251347178405932) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 134702523695130) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 8560036930209727168534) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832446984211) (lf 837769595309211702) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 8486367065097252634678) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 666609712007053320) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 1044936279760633894) (lf 1007675) (lf 1007675))) (node (node (lf 6375596055) (lf 1035944471588290644) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 954868679890862144) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179297) (lf 999890383049900040) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490079) (lf 8560289158177139441734) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 1035933474257109032) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745223) (lf 134700106678280) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835916005) (lf 891789697402585100) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302663) (lf 123154362793995) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 9150449846254446313516) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513262256791076880) (lf 1103492970520854566) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1007667) (lf 8560289131788860375062) (lf 1007667) (lf 1007667))) (node (node (lf 14563942551) (lf 864793392096739386) (lf 14563942551) (lf 14563942551)) (node (lf 11585104751532957909018) (lf 9150539923744552026166) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885001) (lf 882786895388639240) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 7969885246033140170794) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293649) (lf 136348770959446) (lf 53330676293649) (lf 53330676293649)) (node (lf 869298094524989600) (lf 8634103152771341254720) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789603) (lf 108863999754248) (lf 15369789603) (lf 15369789603)) (lf 3195179))) (node (node (node (lf 1368199) (lf 3539297) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 1117009263874179112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 118755510910984) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288167125515646877738) (lf 792714903646765076) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436088337) (lf 9328836648) (lf 5436088337) (lf 5436088337)) (node (lf 483379) (lf 981879282807259180) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 134703731900490) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 828753601639006240) (lf 2040053) (lf 2040053))) (node (node (lf 12550660251) (lf 900825487650652224) (lf 12550660251) (lf 12550660251)) (node (lf 12685107373) (lf 9150611981338590085174) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 909809593067159560) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 107764488208452) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 1053967664244621319) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 8634058121173113978952) (lf 1613893) (lf 1613893)) (node (lf 134155788370116) (lf 1044942872669356040) (lf 134155788370116) (lf 134155788370116)) (lf 3522869))) (node (node (node (lf 1663115) (lf 3285391) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 1117018059967332392) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772377291) (lf 1103469879568367636) (lf 15772377291) (lf 15772377291)) (node (lf 13503516619794991923246) (lf 1044916484390387732) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013756563) (lf 900814492534374444) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 8634103141776224976940) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 1103512763743715396) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 8560181050895361425440) (lf 2039929) (lf 2039929))) (node (node (lf 12684894349) (lf 981894675969933323) (lf 12684894349) (lf 12684894349)) (node (lf 106115691405495) (lf 8265096210403906191418) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321435) (lf 882793492458504200) (lf 15101321435) (lf 15101321435)) (node (lf 3178773) (lf 891817185193279550) (lf 3178773) (lf 3178773))) (node (node (lf 368675) (lf 94563771711528) (lf 368675) (lf 368675)) (node (lf 14295801989) (lf 8412697198885266473044) (lf 14295801989) (lf 14295801989)) (node (lf 131407277777095) (lf 5682263784414951669772) (lf 131407277777095) (lf 131407277777095)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p33563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44762ca84baa13b069c0654fbfa13a092a2a7c07d1f7d152e2a7854b1f8143a62c581c48ef31de405647538a76169a043c753010d1e1643f87848eef015405680550eee22443c590e90245446e03a9096a23341dc3ae474f80aa01dc3a790f2a22f1e5440751159ff21882885c0ad0796442c3ba511380f201fc24750eb879643aa82bc29720ad444641284c0903f228c40f510f80fa0a8c065477380aa02b43b988a10eba01a400390e2a21b0b54065510b9146207c237510980aa4422842c0ad210a0492884c0670012105a242c07f0909441e02f82a50195441622484baa20306640399100a1df0154877510385fe41aa880c0f305fe425a87fc039010d43f62f78682a1f70cbc09e83268ef702b43bd90f990a2220434150f7854a1ab2879c49700aa0f2c87950f580aa43ce21e8418a07702b481d8772a1e343c4056505fa0be02b2878c777213201a2877c00900cd1df63be80aca1db015409250eb8cae11d2874c2f704493f3e2c88fce901b40ec40650e7a13220a23a3c0550e8d43963b980aca1c7416c10d50d3a1a602b2444c8a911121b1a870c58b0981437e02a8231007a019286ec2d30775436e84c87cea0a7414c03650d981ae08d4148906aa1af015401f844f00cd43561cc82c8a11b1644260506b80aa423442887b904320044003906aa11b01543b2878f2119434e3bc87f790fe1fda868d0870f2d41ce00b80ad20e61d0a3e2c8510f89205e3fe8816a19f21443cd47538ea602b2866c775015941d619d80ad20ea055a7e7c0ad09823f3c3b950cb85521aa2864d0af0741431e07282d8a18b426c0e050c380aa033c0418067218342643b650bf81e6048a123c33b048d42f62b584cb0ae6154a85dc095051142e603a8246a16f0aec1d047eb91521faa85ad0870f4942ce43f87c28b4714642d150b1905a1ff43b850af912e200a856c8510e9942ae1528224a1531c0c853c727112a22a445347578eae20e2852d0010b31211e4548846912f226444b50a38ef602b2419c8a910651fa616f82f48eb70e6c3ad87e88f031e04451875ea1430b7c19f87e91166224c381509f8492427605690730f7d1ef645087bc8f6b22443da509b8f4a42664488760a0c3016411a9060a12f015c05690850255424e45987e88f9b1efc3e682c4a0c300ec032476b91461daa82ad05505893f0636387271f82221a430c6c720c22182841c8a30f7d1ec602c90928ea71dcc45087688e9f205c05687530ef91d063d887b90e821d3c3ae8815210520463bb80ac8e8f02b43b987770e821d1c3ae88112107420c034509591222042849c1eb043542461e5850d083d423e079874aa11b01940028122a117020c161876b0f9b228c3e65089a10a02b23a5c74b0159421e448878aa10b1e2c44887768e971d2c3bc47d18e9e1f42841c00908311e1e4508786a103015c01e80d720ff0194829c0ad20a61d7283ec87f0f311e361038c148e971d2c3c68122a0cf419c3d8507b832e048a83cc8a10f611e564518794a0ef228440650758f2a41ce4518774a0e31e840e1505fa0be1dea837c0b305b141b63c6887f0f6d41ae091806520d31e1c833c8a10eb941963d1906391461e02830c8b3110d416603e90589fbb01fc7ee505f843241763a787b890eb22a443a505b8f7202b43a7877aa0b30ab4130505783d6086282ac0ad0f96414e4508772a0a301841e68428914b2294393416d80f605b2827c68f0e6d1f9e37183f309f11d663ac87e6a09b07cc0fa86dca01b0d94806504b8a6e412636f83350e291d5e3ab889ca08f0d94822c6e30e55410e0468492a04b40943f45041912a1f5e45487d68eab225c3aa8803073540fe356903d856e0e6a81dc741104a12f281cc6ed0822144a81bc6f720471b7c19987148fff1b7c811475b8eb61ffa81ac39d060e40ce3ff87e191661f82818c3610e5540be29f901ea05b0d84815c6df0e553f862918ae28fb30bd43938fe10fb140a616e82110609222e44586c6906b226441a50278de61cda812c8b31125408e3218710a043039c16c501f8dbe193c388501d83b6169a80dc831107b22cc41e501986aa0d5c176825ea02f22643ec50158776404e16b82cf0195404604681d9030d403e0fc82af04bd40360eb808d030d402e3658fc4a0130ab412e50078556097a802c3fd0911400e23f8488a003225c44c88588bb71b842ed4fff8a3a3ff626384ea9ff70e041aa4ff980fe12ac1ea8484887f10fc6f7843b1bc910fe7f78df3087e378a7fbc35f06b13fd605980b70b113fce25881b50b113fc61b1872a9fdf114421c8de8884b018421240018012001400084990872141c20b81251fdb204c7f5c87f0f193fa62138fe78bf2180c36e4fe5817a030c01a4fe38e4e21947f0c89911553f7e03084ab08493f7625684849fb71aa435882a91fb312d40654fd7835616227eac497097d1c6636f87189fa71b7c37987149fa312ec4068fcf914220927e6c7270736229c45488009f971b347e4c3670e553f1e3668fc586ca1caa7e1c551108b1c9c4228fc1916622927dfc2af04c13ef60f8825c9f772254431c8a910c53ee63098fac9f6f15ac2a94fb58c6e14b43834fb38dd61c127d8c4d509ae00d27d7c71f05c60dac19e4fad83e20aac1164fab8ad61c742b984cb0aa13ea67d48b270a5a2d0a7d4c5230a4a2caa22cc41108b1) (ReplayFast.packedGroup 6 0xdf28d9c485079e124a8d8c3cb088646be20c9119a23201a28d6c4b1034a15740ec8588a357010402b80d1010622648d4c7870ed10de6149839906f1469e01f80d90482113c03451a58b8219aa8d1c03f086e10648d0d11900cd4576041915d0385467e1cc8193218946760ce82ff0245466e06a8045010546663ae8068a15b42b410d5091852e07ac19d82ff2121434e2e490d2a32f150c2c4460f8c12183c36e516d807245b21ecc6fb0e690f5e1ec83d70db941d603a829920e93efe03a829906763efa8cad06704350ece1d9872aa123424412551938d2a1cd28c8c2a701ce0eb416c518f8ae6070a8c6c1e721be419c10c4f67893a12647ba8f670bfe462e22f8426a313126c42e518780ba06cc0655185875e1caa8c1c039089245ba8c0c45300ce45fe3b3882d098145f601c8084a2f740cc1cd51798d3e1cd2838c78720e145de2dd85daa2eb06cc15383a906260e528b9c6890cdd45c62b5882ea13b017484e516fa142019a8b6c769010945ae2a1815aa2d306dc1ca516785021caa7ecc1b71fb1459634580caa2c70d9c144516181ea04d28afc1c3010a45763b587a2a2b70f4c2025159896210b27ecc2b51fb1455e258842aa2ab16ec33851538f061db28a8d0630215453e84d81c2a29b0f342588424a2971e4c0ac51498eda02128a3c2df0679451617b8394a28716540e1514188be109289fc5ff085944f684988a4a2770f34212513985ee0cda89ac85d0efa1d7440b9134a26f114c036513580d2002420b5133824a1e1c3bf51318a1a04aa897c4e9021544b609290d102b143d687a8394a257042c894c7850e91449e1e6842ca23f178c2165105a13201a2880c4b3079a109a87fc0d908a63fba848d0910f8143d615a8734a1db12cc06550eb879a117c20250e58a26438e42186c6a1b303cc0c7876d0ed21dbc84387930f4e048c0ab81c105ee0ce41cb8394a1ab0f3420243d387a60f4436e50cf83362172861c06520d241ea7f7c49d09791f36147826903d21f3412440d381a6010c1388feea1431d7c3b58084a1231ed482b508d82fe1caa845d0570f6e3fac83d4325864a1b54196477780be1dda840c1a1219d02b60cf80ac9fdf01c4845408780e2021a7f4c05921c53ede37590a0916701847f4474f893e1d3a3a0c05b0e8122c60c89080848f01d412348af81b64412456c49b211922ae14990d4915301dc87548a7853a4402451c4a12121228603890c2887f188c21f48998322447a448c19121d922360c890d89117126487a488580e243fa441c4531fdd01a602a806880cb0154032406b80aa01aa033c05500cd01b602a806c8cc31c6c330465d8e36197232fc71b0cbd196e38d865a8cb31c6c32c45598e3a15622aac71d0aa9154638e855082af01cc0ab421980b20862124c07504910566039815882b701cc0ad441b80b6106a20cc05b0831020e038808288e301dc238441780b6105a20fc05b083d107602d841c843b016410e422180b2088210dc0590435087e02c821e8257015c095412580ae0492093c057024d04a602b81288247015c091446f80ee11ba239c07708e502160388084849701d4125447580ee11d219ec71f0679155e38e85568aa71c742a948818e3a3eda1a1c71f06850d0638f8340867f1c7c19f487f9132222a420c89910811f9644c87e490cb2264432487b915222323a2c8910e891e0e448878290bb2284872473f91421cfa40ec8a110f52026450881c900f202440347f390121fca3efc8090fbd068e42e81a290b7217442d484d90ba2132421c85d108520e642e88389037217440d4879910a21e2437c88510dd219e44288668ea322cc3a84873916621ca3fec7fd1105214e3fe8852905b1ff4416485190a22202438c85110e1134643f84d08f4f21fc3d3474391461d0a405c8a310151eb645187ac8e4f22c4393488f915e1c9a446c8a70e4d221e4568726905f22ac39346c7911e1b1a3cfc88d0d8d1d4644386c689a320bc26841a38f3e068a00bc751002d1d363a680168e931d2400b47458e8a005a3a1c743002d1cfe39f8016a18b035c02a90c4a24b0cec0cc829906f1448e15686890702099282bc05920ad41ee079805720f544860c79120a157017c85550bd8e3a42f2807c07d201d401e03e9006a01301f480445dd8dc217727dcc05f1f71089602f8224845b017c116422980be08a2113c05f044d08ae02f822a84cb01f4132425d80fa097212fc07d04bd098603e82609f7b01f47de426380fa098a388c6df0e2113ee37184fa884f0184213413580ba04d22f0c6e10bc1177e37085de8a031b8c28044fd8dc613f227cc6e309f113fe37184fe8e271b7c38947178dbe1c5a38ac6df0e2910a603084288857018421547ff8dea1ffa7efc3d51fbd3eb602f8faca18b4314032512180e603bc0ab50d38b8e00d23e4c8850f911d863b088910f9e4352830c0d920c142fe1b1828285870a4c06e8399058542d611782c48f7f06643df90b503811e2e3e088910f161efe0cc805905fe42fa3ccc825097d1dd60398798815b1f043df889111461e2c3ba80ad0249433e867812b0f1e1fe41be50cf8af2434c1be442d80c210b2056c57901591e660ad8799049542ce344873a8f3342cc3cc47f990a21fe23dcd0cf0f71208e3fe88228f2722843c9505ba0b60882856c017215a1ee288fc0ed0245)) (q (ReplayFast.packedGroup 6 0xfac1fd8034a56714c48fb4f659eca372c21b8f70a32b465403446418c82176a958c6ef0b5e3f02827c6f9209d4abe1b2902aa55b1bd43895221a4421662955c6c7255320e427552a78b1242ca952c5890e754a8e33d83690e6d4a8644a87d70fd14a7e17a929d8fbe227c382529b85ba0bd294cc07900f604540c4528d86ca01e403d928ca52f128c3bd529590a2428a949c2b70d593696118822f1b494a46370872aa51f01fc03d857f0ac94a360ed8186a517091432d5289899213b2943c07f00f649fa942c4ed25070bd4940c7df107549fe2698566a4fb0d9403c807b03a6061a2fbc5f70db949ee1b1807900fa0a2293cc8790fdd46c624f91b091df23bc32d5277860e49b438152758e3e21ea939c07f00fa45ca92dc71f24b549be375926ea4e31fac3f1526f860e1c14936c759113d1f6616f87d8a4d700e403390c1110949a60e983b8a4cf01e403d81d5030d47ee8fd84eaa4cb1a243565263855607c41135261889e08fc2e98a4aa1af435c92fd0690245497635a86c10a2509de13b887aa4b719dc12288a521260cf292cc1f703f21b7292bc075051e428a92ac05903ce1cfa8c5c3cd2315494e07383b505b1494625183cb0bde107a927c0f32109493603b84a110b9492e14e81a110214926329825ea48f039c922c1a90195490e07392418356032a91fc4b3085548f60d4922aa4773bbc7a18f57247306a415383ad072948de079819700ae433440890970e861ed42098220a46b3eec3815233a43a032c03d8358a463429c7d951a1a342105a917c0e31c25446624c843d223210723e6c6570f9948b60cb80f302ad48ae1538394a4530a9c16c5227a1ce12f2912c26b20c2488e8608082a443216c447512f809244ba90fc6570d01487603e82ad0195486e3368ff88f031134274878100cd486607680f31bfd1e063c0810aa42f1d0c3af508580ae4212868c19702ae43440925215811e0a1a909c1ad01f204d2901c4ab240542260c89089025148460d78351055a0e52907c3512011483680b8802a4170dfc1738352a41302540c55207898e146c27652058dee1924389520387aa109a900c6df1f9147fe38886d10bb947f632491e0a3f720e444751f98ad616628fbc4d309f5473e33a91cea3eb134c27f51f38c96176a8f8c09502ce06228f7c4d307fa13fa8f6c0e70b4206ac7ed51eb910e21e432f51e98b5247661fe85dea37f1fb480b87e8a27b16ec335510d83b60ee24f8c47f0ac127b642b859693a3059c2b149c38b7e00d24dcc89d0e09255e1fa8492922b225438245558aaa0bd23e4c11909fd19762df85bd0069155635c8704868314a427583df092509e632e855513a2255c4dc85810b060d0442587c9118201bc03880750d521ab415b89c313ba09e448a49dd859a44324e1c8c100de0d044248897138627c4324902713ba0a9c33c80cb05aa24524e1c6230dd21c0a4abc9570cbb1a2432e89ec92af0d0442787f30e6a1cec364836923b21caa32ec341109621e442787f300e601dc03a867b0cba198433b86750d8624544ee83430dc2255c2acc35f0e550d062aa89d10ab20d0436987350d2a1a5c39c88c100de16944d0c1a903be032a1a0c55513a21564460806f00e601dc89e89a10b46270c1a091e70e75168e2b691be86830da42aa89d10ab22304037807300ea158c0b3895723ce1cd436485a30681479e34b869503b216928f2c6970195477e3748705238b42bc1ce41d983b2072c065513d8aaa27442ac89718a62168249ac11509f5168e37989f10fd620042d189ed0e361bec49a807306d21cbc7db86230e561aac1b282b7073625c22d1c6f313e21bec37286d10aaa27442ac868921661cac336836906ca0d8415691d9072a1fb40e588970b461c122acc07300ee15c42bf89c31372132c2ac4ca18a3e4732477c879110d1556477855512ae0d8439586cb0dc2277433a867913da24543448c7784aa19b22aac8ef0e4a4714039807700e201d465089dd0cea19e44f689150d120d9c04a87350e6e1cac63b857106d211fc1a089c30fe221342aa4ca199422684477872500e601dc03a86e10e560d9c48a82df0cee0d0c4f687f10b761a24426866b237e11fc4e14ca191de1b8c3958367122a19e433b89dd13da32761fe8c6b8b76177a477cc6b0ade2684371872b06ce23bc48a4c6b918201cc0388075227a270c8ef895706c21cac36686e30dbe1b3c4d089f10a52059c6358563193a0d5464f8ca10b0e161415691b923c7051c0c247278e4e1acc38248ef840623ba8f0c5bb0bb9477e38f807300ea229416f9093068547768538700a27b1c748e2807300ee21148df8555134215c437187390e560da489e91d8a3b709541a951d980e601d41b0834112ad475e1c091d2a3ab0b4c35651d38d121cda8e8c2df068514ce299901ea39f01dc03a91c0a39b429c38251cb83760eea8e4c73106a947164dc86f313e2148c37d89350d9201d48e289711f6622543f58faf2062255a8e2c9b90de627c429186fb0dca1b248e251c3a17a470c42451c5926a47144ab91c786ba1caa8e2c07300ea0b8c1a187ed2387225c382465d80ee01d433d86890cb947062d6865e8cbb19744f651bf8992155a40ac059102a425482e91bd9022003410d51bb80ee128c42e51b980f2038c06551b7879a1174212479f8be621bc3cf51b58676) (ReplayFast.packedGroup 6 0xb6435850038ade017441c885b240e1664489c1050376052a482c36125f10efe19a87e50a6e0efc6fd49018a7e248a41bc53f130d0efe32483be906300fc03383e910161d7a1dfc6430fca4c64082853f203614641df898313b626c498e899a877f4c643f281450a7e20c41df88d5040a23fa418d3190fca0514082853f2036009c00c84050c4620c41df88d7040a2402418c7e50a3215bc1f284f1106e20c4433883d077e244c2d585d70cf224144f5c4c72071244e4db89130cf227aa1dfc36305a60efa4f5c7e50a32131c81c83e5065a030c05f85d7257249744f5843d200616246ee501b8fca14644c08997139a0f9432189ad139e131c81c901b09dd4c762b784c72072406c903531b887a112432484051eb94c6602e931583a6052a986d3091b7934fe0308d3f087a11247344d3f80c235042188d3e9f3f10f42248f5c9d7f0bfc499492d80c224b47cf84551bcd37ee3798712925b10f421d8dfa8fff01846fa843d1f351f963f2832d00c23f4c37983330e2224b446d88c90ffe4c3475f8de48fff036c46d88e3116a018402f805d00a64c3446a84b7087a3adc3ff812111da3cac80fd0df0eba085c42e492d80c2017c80f892d087a08c4795492d80be367432487ff1259407e324901f206f081c4c147e580c21f9447188db0a424c1446a46478c8e11a23f2c7e51d1f0cd47e947e5a06e01849828e8f065a1b7c06080bf0162018498a87e50872114c1178db305b21a9c395902706be0e5298ac06111061f92747d3151d1d4c263248404a3470f0c8d15307840e25aa747c0611d1e4c1632784689d3b018402f8d9704763c22747c32d1aca030c05f806100be26044bc85951d1e3c5479693051dc53a3e06180bf00be01744bd85071d2e3a7474793058b12050c8fb4d6580c2017c21c84531b2d0cb619693090de60ccc6b2930510aa1bcc80f806100be01746cd8e9b260e3ca298bc05f1b3608ec7855311a6224c5a98ad30d262a4c5e4c0851d13594c5698693118a36149c4bd530d8de6407a982c6f311c64c347aac52111b5215642a87ff1eaa148498248558ffe407c42a492d840e24b410889da9acb4c241998d65065a4c42989c22f046236da988c05f1e661ffc98882311bdd4c464648f8511d93e9e0308df90bde37927cbd0db05893e16030805d1d7a3e5417f85ef1f0a1ccc7d34f55925608444e74d65865a35947d14ebf8ffe235420888ec9acb0cb47aa8d652612018402f805d1f2e3a7475c844106663afc46a87e592461ffc3f24ebf80ba018475c805f1d3a35943278ebf0bd608e43ff88ec87cf202c1f3530f9256273c10888e29f2f01847aa85071f2d4c3680f88d49acb018402e8df51aca141c6f3530b8462236a7aac05f1e6a236c19686f31be21c4439a82350d4e3d52984c32d1fa54c1e220850712f54c164db89270422236a981c22120da04aa6dcc22f1b714bf61b38095051548261b39208a5f3059c0c24ee7a4aa4c0c42e4e9f8822236a486c203040e243272dc05f00ba0e2c173832e93db406c275485592461f961088986865b146429f85370fca0cb47bc47e58a6e14fc379851900c2017c38783350666051c0a489ed10aa4bf402f87e5130e273c4cf89b7126615bc26386f10b2e215c42c8833108213ac2898435086e36823f2c06100be017497c897b135a22f44c6892712ca18bc2b786ef05ba3b9c74f8f2f1cb6165c0df81bd01da103c42c90850fca4c0e1b88304a5f34c044c089790ade4be42cb530180c2017c31784111e5d4be6263885710b220cc42084eb20720f7c10385e1130521564f692ff25f20844491892b124e215449252ff80c2017c97ec68f0c3d4be64e7899f126625bc2b7859710b2217c4208807045e0e6c4db84c70de20bfc28a461d80c2017c30e49ed80c2017c47188db11aa235c2b784c70b2e215c42c883310823ffc81c83e511da239c30ec5b90c390cb697c86f30e26190c32492fd004e00642028f65065a261c4cf89db07ca08c46de432d804e0064202821113da0cb27b2c061046236fa4f6c5ef1ec90cb602f805d13da0cb44914f6580c2017c02e8f6508221ccc1968926a5fb009c00c840500c2236c46a88d711da239c20883e51eb94bee0308dbf046a3d0a4f6c05f00ba25ec4bc8981130e260c37684c70ade08442d5892307160cac4a182db0e3e22244f652f980be3c62871c6ed21c640e242ac56f098e40e42cb883d10a94bde02f805d07060c92884c763102610f4884437983260de297ac2911fd11d063a0821aa06b065c0cc9034a5e71b5c36d81faa5e3099412f82e725df0d7c1aa52ed878610cc20b52eb83ce4ba614f821aa5cf12ec882d10510514b962598426a5c73b8c21e8ee4a5c31bec39b52df8aba05b296ed04d04494b6e2a6815aa5b30684150837ca5af015c0cf90a2a5ab0f7436e52d3816202bc1e7805100694b4614b8220a59f03f409a512d832e03cc89642bd80ee195c0f582bd04364b3c3dd42bd857a1f1e12487c7259f1ff433f42bd857a4a5694a867ea59b471438352cb86ce061c964c18b01ee05b2963d1b3091d482e1ae920aa58b01740f0814ca587017c113802b01954b0644a88630bad4afe34792bd8df21cd295dc6e70e014ae61f292b78b5a175a942c6b70d724a1295ac6fb07061ce2320c47f09210fee2dc8640850f0d9c04a828687d7))) (q (q (ReplayFast.packedGroup 6 0x22f479f87331a79267e4f7899f136e142c28884ef0eae1c02620c51900ba34cc0c88c4100be34dc6a48c3f0c3e10bc06180bf00c2014c19688bf135a16244ea85410822142c288840d09a6273c27f86f91a8a4c0421d80df0e02225443189d30dba188416d8733111234f40f7829d05fe416a4e9c3df0b5217642e089cd13a619d42eb461f8b160b8430f8e671a8946ee40990951fd6204400581249ccf162c7334fa3842223d221ac4351bb1399e30f8e669ec716e42ee4db99b72368240dc81b1139377606180bf09f2134c2c48df508663772733c2e1065a399c9278dee9ccf0b84732c1471b85187e30f8e67028e3992733ce670c460b847b1844123761c1c44e889f10b6201c7c2c59b00be400c06b805f00ba3af47998fa3032200f40f38065218a1d7483c8f8507364c8e14e91029f0b017c799805d1d7a0a444468f8504354c8611888f4a3773d8c22082e1065a017c47a900384623cca7b1c32d249e0b848014e678c3e39941708e671ec6051c22b900380c23e527b1c32d249e01840a38f9c9ccf1104732861f028e110c1708fa48c3f0b84733861f088639fa30fce67065a018402f8e571cea08e430f905f11d9187e31588f48c37187c368861a9ccf0b840308e6f1cca0b84220805f1cb201747258623065a08c47338e5f116a23d438386a7113a3a0442d84a7053e22c42cd4e679cf639f402f8e59052203640f3823100ba392c0a48e510322437c881875d1cce41e4399821b0bde3a02796c03920fd39961708e631cca05141708f77065a493a732c05d02a210bc196854109ee399275cceb9089e10dc7b74eb99eba110c7b14e6580c20b84726cf69096f10dc7af42e1885e0cb403087e505c236fc2298f9f1ed612dc7308df989ee150225bc2e100c21f946df84531ed6017475584b9085e0cb401d80ed096e164e3af90630216137c2a044b780c236fc02f90df1e290b863f2806100ba0b846fc8eb885c312e43f2900305c2164c0a484b7018602fc0308f2d1ce616242a18e65002603cc726855f1cda11bc4109099264139960308e4f00be395c86f85430322017c0308e5700a61d743c38793233a05647328e4d0e66157c73b8e6d053e46ea990c05f00c2437c72b531f8abe123a796c42f065a12e43f2900305c2164c2a084df01da37e402f80611e5a00ec08587851dbb1d8c86f4df9a00610bc19684b90fca0b842c985410dc6052406180bf0b121cac26984ff1bf21f762af84870305164e229806100be01746828f2b1ce2053401d90df0ebe1dac395817f010a3902170c1432006112422a84530fca12dc25c842f065a01840138019028e3e2c77e859305c23b7408a840485c3018402f81471e56017475b810505c220fc44a8707263e0bd43ee88391ffe04544d2531f8d8a1ae428942e1832204143eb82f521be0b74170925ea63b1e1c091531ba5821c1a986c8b510b94bfe23f866a9f030a0416c4f3f85fe0a748444edd80ba018475b819100be3cac01285cd046200f486f81e70eba1d7c3c387ad112204a4106800b01e60bfc13388b11dba3e0414b920f1e7d400e1969003249f14b429089baa0071f940308de72006017c6cb8c5700ba357425b84b9085e0cb406180bf00a637940a381491a8236040768191249e15042c4854309a613fc8a9874b102243343be82fd05fe207c3fe8dcf0e6637ac34086830b5e085487184cd0e8a11bc0208de1090e34b28a9c05f00c2454c6cb524f80c201746ae819101da017c6cb908522a70a7c14e8deb0e66373a801c06118aa01dc0398de11ae2157c8014d67812a124a496c4d30b11230621787ff865a15023f2c43d087612dc25c87ff125a372421d805f087a36846b384391bee051c0a48d4b1b1603b40c8905f0fca375439986a88fcb014c17f829d0e961f9420888c0a0bf1be497f47ff886210f421c832d018602fc3ff8ddb1b7a377482f858909a6051c27f505f886210f421c8ddb085e15024f6c3cb08dd1ffe217832d13da15043ff501b832e493a801c0bf00463e9e818816c9bf3159c0bc848e8fff009c00c842f13da101431e843d087610e425b84b9065a1ffc02f8d9d00ba358c75f90030e663e9c4cf88c113de37e43838191113a216c97c500380be36740f3805d1ac6014c6e98737033a0bfc14e86a71b6e08bc45a905e9bf3017c6ce80531bf23e9c14f877a9d7f017c6ce805d1ac61bec39686f90e623e9c75f8dd293db1b8c395904706ce10bc19680c101620b64356868f07fa1942489d2a10e0d24060429153021520de03880771a52121c6e047e5917a42121dfc29f0522372c3538dae865b0cb43f2901b0e1e0efc29b842f00c2009c00c8837263636fa41bc42f004e006421e8431261920167cf8dbe8e13131c4f69038877f1f941df89012036193c4bd86f10a6e25e4263851913021c3c80188bb065a018402f805d00a6009c00c88d50c86192441b8983080a08442d58f151b223a5c65c8f130826036c08f86c7007e0b9490b8066877f406c327805d0fca406c387870900be0cac16d832506d20efc28c895f130214dc4bc897b20061f74402805d05ea244c1ce531980c236fc21d8dc8a60301846a5843b1a814be62b78598a35f005400391ae9acf018402e8d67087635726c5c0611b1610ec6c0501b877e406a92ec8e3139e4c3c980501b8dbe1cac06080b106ce) (ReplayFast.packedGroup 6 0x267c0bb8437087a051c73541779a72267c0a3817683df017c6cd80df1aed05de0f78d4102ee0174207850d1c95103e0f781771a82129469c842f0c3e017c02e8d45088639fc7258e59033e103c70984871cf234cc72f807700a64caa699c0c1016246148b382d8881f10bc30f8039019e103c72f918500be396406080b100a60b6435382671d020a7c043440f819e00e402f8e5900a608d420741ef9a8210f469c843b133e05dc2528e491a9607bc02e8d33033e014c0a48d3501be12fc412924d10ba350c03884871a3d39264cf8d391a8210f40bb8591029234d26a0cd39133e05dc0308e631cde35042c881491c9d35060308d4108aa39d472b805d1c92067c24d80db00a639b47334e77905a12fa72ec1e70431395e02f80611cae0a4414f8e5d0d4e39da736c06100e201dc70784871cd9398e69c8e61828e267a6bdc0bf00460d840b64d3b9a76398421e8e629a73267c0bb805f00ba014c69c84a51af6398c6e18ead1e32067c28681451de200f411880d700ca1d7483b8787025222440058013203e107a6bdc1771a72267c2b8843d1a7605146bd85910b4a017479f8d589a73267c0bb80611cc23da40a28eef0b2201846df8d391ddd361e3748704933f05dc2b88ed51e56267c73d8eb71dfa16840a18d869dfb3adc2b884390a0616844d6814326493ade030857100ba378c6f28d5d0b1a14142d089ac9cf73cac030805d1ea6359475b84531d6a3d2c2828e7a9d6f01846b2857100ba3e547a68eb7093608d414885a102863bf42c888bf11613d4e02f805d088210f47998ebd264e3d4a996c70320820bd2995c0d9046a0a4442e90850eba001403253298eba0192993c50d1cf708d446d4e7198ba1caa4cfc061133e39ec73884531cdd39ee220843d1cf5267e030899f1a813b5676a93011e554c962c78d84a6030ebc06080b125eb0d9c16c4f2b80c23cac97a84411eef10f47bb52f59ed6416e2298f689183018445e843f118210e46f94ed5885e0184395861f1daa3de421e843708823e3a7bccd03089233da45ec4411179361e02e8d871bde358c2c88f3f8a1a26b2460c061087e37da45ec43d08863e920bbcf7920b6110421e88bd118205dc79f8f76a53b07ac7f4524f8c3e33ea82dc8bd118205dc7bc806120b6114c79f8f68a0b7018479f8f6a8f630a5c3d84f9d846246327bcc177118222f47958f3f8286169a795c0611b7e371421c8dc2881f0a440f38271010e020c207876d1def1ed410d4ed580c2317462a843318a5399611792f49beb1bcc388461f804e006437186e1080905de0bb88bd0c3e051c6e3461f917a23040bb8df50c3e0304058805f0b3e39940a38d91189e35ec3958ed5052e0a741488da71b7636bc13d83a505b13b562188dbd106e037c02e8d59032212640298e6790ba1e62732c8bd02ee399272dc16705ce0d526fac1771e7e22f26eec6fb1cb505de45e817708920f7c6fa4177918222f430f842f00c2017c02e8053004e00646ee859f1cce035c0a385311dee1014370872b02ee34e47b48ead1daa3c6403980f3007a079c86f875d0f0e1cfc20488909a73035c030805f00ba10f47558d391e293bde7cf8f5e9d7f4a743f44e6780c2051c728cef1087a3bba6fccef7087a3be26eec0611bba051c7b64ddd887a051c7bc48c18c3e23046ee8f9d139d37766ee832d117a10bc6fc88bd118237747288e671d7336f42188dc29ccf37740a388bc9ca30cb421780611ca2051c6fc8eb89ca310bc01380191ca213dc31e84049ca310f46fac061028e39326eec8c10c3e377421e84411e55377630f832d13aa377482f89cf0c56399c6fb4ddd9ca2230430f832d13aa01743118e671bea358c6ee8f9d139e26b42888ebf0e02400e311806100be225443189d30d1e18827cec41113593946460861f065a27544cb852b1ca23e746ed84311bdd3e7630f832d13aa265c2958e5100ba358c460806107be10fc3838895106613bc28589ac9ca3187c19689d5132e14ac460843d1e5524b621e8f8e9183187c19689d500c2394449689970a5623047c5cde51ecb3e2c2248f94925b3d9445e892d1ca201840a38f9f1c993e6e1b389089ecb22f44968f3f80c2051c6df492d9ca2030c05f80611cce3e6c49684f89ca3187c45e80611e7e13dc6b28e671ca13cfe19689d500c2265c2958f3f1ca2359279fc06100be051c78a8f6511c53cae02f900311c539f635c82f49ccf187c1968e6713a939ce44a87d72535399e29289ac9ca3351c6f24d6580c2017c7958d651e5135266a4845308aa3e726a4cf9508ae3e6245ec61f117a35240308d4100be351c72b4d49917a01846a08e6f08a639c406d8e7300ba392402f8e570c3e167c69c8e4e9a7b18ac82f89ce917b22f430f8d3d1a91353611a88e29a9310f402f8e591a8f08c44714d3d917a110421e861f00be017473e8e4b1cb239ec2cf8e5101ae34e60c88d37a29e437a0f7c05f1a6e0a7c1488d4d0d4e34e20f6c1ef03da1d42620c751112522f669d88bd1a6a05244cfcd470872351245ec05f1a6e352402e8d33085e018401380190376053428c8c410a7a14c46a28d3f260210ec21884050bb222f46a685ef133e26de37c8620917b01740dd814d1a8a34fc298842f2602009c00c840501be10c421d84990a7a146469988bd082218f44cf48bd80be34dc02e8d3300a6)) (q (ReplayFast.packedGroup 6 0x3b41a48f6901b60e7c7b6819f093625a466e80c1017e0eb469e812305ee34fe81883949a7b07b420780611ed2036c02f8f151fd63b724b4c05d00c23aac02f8f1500a60c947ab829d05fe22dc3a5439f881e01841a4805d1d5624047b486230a32017c78a8571065a0b844ea8d3d073e0da417f832512550e7e0308f4303763d5c1d68969073e42bc3834d3d83da01842078f690ae20b8402f8d4d1e2924060bb805d081e04140a7440f869207b4030840f1a7a24047a684531e95240669e842f1202187c1a4817703da423406c803b00c23594830875f0ed6021471f84531c8134f60a48348997b067c0914901869207b403081491979103e2178061081e2402696cd2d0892113c7cc4d2d9f1211547c64cbd9eca114c2268f8892030304395836724a51ffe0ce9322881f187c7bc434983da05dc03083491dde103c77587ff00c232ac69947ff80c200ec71380cf2292018471380cf00be3b8c84c90de881f05dc1a481ed00c2017474980ed020a017c77190610eba1e1c8ce8ef30ebe1eb4831803b0216137c77d805f00c23b8c11a842f0182009c00c8025089237e420285cd03ce083413382691dd20974907836103090d260bb81ed00c2017c02e80d712020d2405481911d323ad4752861d20c239dc3b3434983da05dc06b803b085e018402f805d06923ca475a8f4b01da418411a82910eba350c3c3858b1122103c7ca88b50ffd0d260f6817701ae00ec30e81c30f4a42641a480649213018402f92fb1e2918762c5861c920305dc0f68901197a34f46968397121132f6030805f197a1caa69ec06100ba32443954d2d8076064411890c49213041406080b124120b623ffc19101da035c01d80530eba1d7c3b1878710ba418c3d388910216070c26f858b0aee1ffa480c1ed02ee24042d2858b01ae00ec030805d1a5a242403287630f4e070c0c8818f1d1524261b28367018202c44844d2d9af605e498f49b9a63e05b2421c6e90a26210c4dc490198ae24040bb81050306240439481ed02ee34b430e88e3069246143c14d2d81ae00ec06080bf00c2017c02e8f291d6a3b6c0c88231218a430c1cb836105ee0bfc1ca8f7e920307b40308179120238fc30e805f00c2351c7164c5782ee04144cfc05d029524060bb8179120207b401d899f0c3a017c0308f29018202c4012836106ce0d9412e8f3d18ae0b647a54c5781ae00ec912499f8322035c06080b122ba350c133836512130b641a4490180c2017475a8e1d0c3a0304030805d004a0d841b3825d121209b475048bfa27246aa3c1c0c101623e021a4c2311d3909ae06080b1230a0b620f6c06102ee36fc0f6826b1b021e0c6f1858b00c2315406f83490e551e0e030805d1aba05dc6df81ed04d636040c880ed024a421c3d28de301be070c30ec59105c1143e02083a381a20212135c06104d605246f2426b885e09ac03084e91bae149c02e8d5d01da0e8c28780611a5a04146c0818b01a20d22287c1d526210e8e02f80611b2e01746ae8c55090e37846f18077092e34cc6d9829101c242140c881971b0205c46b8426b820a0e8c030805d04d634b428c8105029a018462a908c84d7018402e8d5d01da09ac6b8819722662402135c04100c201746ae80ed00be365c06080bf004605b4085877f0f061e1c3b6919d024a373c04c819106a2020c6c08dab04ce09ac9298db2874714648fb898c83db05dc030805d1aba03b402f8d971b7e07b46f183a31bca141428e8de70b4e143c30e8dcf233a1e2483188be9203010408548bf80c201746ae80ed02fe042c0208d2c8c3b18741d8806100ba357407680c1017e014c0b98d7100e622fc1ca82f722a61ccc6f5849d02fe1d2c06a8d2c917f018462a90309037042c386c7830f2d1876030805d1aba065c0b98d708a1f018462a872a874705dc0308dbf03da0524287434980c201746ae819101da017c6cb80c1017e014c0e187a50f46421c3ca8899233a0bdc6e783a3072a0ce41a491211ae1143e0308d8100c201746ae81911bc6162c076805f1b2e014c2878dd703ce012406f81c30f4a1eac3c1882d021612fc1f080a30e89143e06f806100ba35740c880470a1e457c696450f81be018402e8d5d0322017c6cb8c5500a6121c6998de11b6601dc24b8d3e8a130344480445b8bb60f8e36b84fe83db01846df805d1aba103c6f281491b0210bc01380191bc6206c2c881ed0e1e1c3429b83331c92101430e925c83db01846f181771b7e01746ae840f1bca05246c0881b0b22126c284850f01be0644076805f1b2e315c4ea845b07be01242238e490e02224c0f688bf00a60f8c4e6863d139e4c3c47182f7041e1d2a1f1c3e3097e20b400b481b80c201746ae840f1bca05dc082842f018602fc6f3832d05c216242a089d509a61ba427f83df08b7116c3118d3c88b71c0440d845a881f14142908525065a27520bbc40f02ee01844cf8eb91b7d267e0bb840f133d35fe0308d7f1b0a10c46c04e4980c239246eb8de3088e37a2724c4351bbe10c46f9499f9cc2267a6d8c4311b3534ae69784311a5535166d884311b6934fe1488e669a7301746ad84311ac110d621d8434933f34fc6a2440f9a721124207899f00c23da40a38e6e9a970bfc4464d43a29e01926a0c271010534e60308177081e3d744cf81471cd134d644d8706881f10f40bb80611c9a) (ReplayFast.packedGroup 6 0x14c1388086875f0124243821302ee03b40f6805f00a606441d78d2f1a4a349c06f861d0522164e3c181c2875f0644109817701da07b402f805300820344287915f0ed618741638d9b052236d21a2c19101ba42120e2c6df0a81012610981ed0b26012403880731a5605e46b984311add01260f68213068a0ebc6a2829106920c0c0a48d7f01ba06440bb80ed00a60b1c0e280531bb20f0c02481e70e850b1e3c4873f219907160f68213068a0ebc6a2829106920c0c0a48d7f01ba06440bb80ed086218740e283970732373441b81c2838b0a4406e819100a600940e287a50f521e0c84387d100ea01cc8ce82c71b5235bc6e68267241d20de0c880ed00a61e943c1908700ea01cc44c8da91ade1f9617b92108f071e943d0908710ba1cfe2068124875f084c1a48303029207b40bb8d7f1c921c3c2c98729075e1e0c13587e51a55164e109859318a61caa385c7fd0d05164e0f682130862316c395434580be36c46ca421383da10f421b817700760d241818149085e1c2c109873f01ae0d142c9883700ca34cc98b4837887a10dc02f8f2501da030c05f875d0f0e20241d688911e6a102420684870b123cc42a1846e8b27035c2178437087a1c2c029859321be20dc6998f48906f014c2c9842f086e10f4385803b01da1d743c388910812121c6998f5100ee49522c9c19101ae03b4830823505221d7484c878720f22244208840d23790d1606b8443087a00ec076805f00a620dc2c983451e6d20de06b843d00be38bc11890df0eba1e1c83c83ad1122467472184111c7a4bac3998e448b271c3c06b842f086e10f4385803b01da215441b859300c920de41b931690ab035c01d80ed00a60d1241bc72b075e09ac3f2c267117d0d1603883448e7f10bc21b843d0e1600ec076806100be014c6fc8ee50e7e38a403880cf068b079c1a290df0812485a39fc05f1dca00ec02981e7090e34cc7808eed00ee0f2c90b9060868b079c1188071019e437c3ae878720f24954092840b014e086a109c58b085e10dc21e870b0292084c1a2873f0163030405892f50e551cfe01d805f1dda3c2c06b81910462350a1a2c70b00be0cc41a2918504623c2a385c61f19f10d161cb803b1192236c09090c506ca32b439542138b1610f401d814901da017c02980d90e1601941a2875d0ec60e5c19887a7119222d446d8121081210340e2873f10ba084c772470b856e08d498b434581b2162c221843d007605241a287e51e050d16298814901b200ec032875d20f21e1c076842f00be1c2c30f83448e1710f421b8f251df20a44385434581da036401d80650eba1e1c83c858b085e018402f8027003210142ec834525c61f960c88d42868b0364148919d0b4a1cac3f2834505ee46323f2c43d1dea1c2e44881e70822086a1a2c0c1017e009c01183950afe1cc41a283b189ba1b721a4c177020a01743f28177069207b4221843700761104076842f00be009c00c870b076214341d687891376418c085930b09be3ce49848f26876307b43858837085e0d242208437249e05dc21e8303020a0174196814d0376166c42f88070e5606ec1d8897506ce246c85b88f4906f275479f832c8e1707b41a4843d0882017c79984430e1614342888701113a227c42d880704623e14471470b82ee0d240f68443087a00ec22080ed020a01744d68707029a22740dd885b0b3616741d6856f22a21e221a4c1ed00be0d2421c85071182366c41b89ad0a5a0c0c4d689bb06661c2c42a8f54906f05dc082805d0fcb07540a643bf873a0da439c434982ee041402e814d060607b46f7817701da12641df83491ce10efe02f8d9d00a60ed41d58db71ba60a4407082ff033a1d2c19888b68693126402f8d9d01da030405f8053004a05fc0b9836706c234c46ba825d00e2010406a81971b5a0a5c0f59075246e45146e9430382ee011c3f2834902ee01746ac80ed1b8607b424c84311b7a0c0c0cf850d12021e2498c805f1b22014c0f38743079637042438d2901aa0efc84247e5869207b46e18431106e36f2181cc57069207b46e184311b7a4c6421d8f2b0a32017c6c8806100ba371c2cf87e5060624ac19287330e62372c19585ef0db218844e74303865a27546e3805d1ab2017c6c8806105fe0c0c6dd8701112a1ccc39888631b9617bc4e789d30c41240662b834903da370c2188dbd263210ec795851902ee01746ac80ed00be3644030919d1b760eb46e3859f0fca0cb44ea87330e62372c2f789cf0c421b644e9832b10ce24ac44d83030e011da6020807101da06441d180d10eda1da4843874510ba084c09143498692035c06781ed087a01846708e39211a39421a4c1ed087a017c1a490df1e310d263af8349120205dc0f6843d0ed600ec24380851c7124060bb81ed087a017475680ed00be3c643ae803b1ee601dc1e59254881f01740a743ad833e1434092434983da10dc21e8f5e83db07b4030840f06923dbc22a8f688693018420781ed00be3c547b480db06920e7e3ae90de8693103c0f6817700ba018475580ed069224047b480db073e167c7b6819f093625a41b48cdd03761e1c09182f7075a40c491d43ad80c2017c78a8053046a0a44986439f83da103c030817700ba3aac7b480db00be3c54029839f1eda067c24d83ad1e8624241489061261a1d721d6c40f03da05dc02e80611d56)))) (q (q (q (ReplayFast.packedGroup 6 0x37826f3c48507ba0f3c2ed4de586620c9a45bc67b116d378613280330909374e28f852b17ad359638288950fae20cc6b24dcd912a1c0a6e3c8950e0d2f0e43d882f112a405c73e87028c3b148c2968bc2887f10fc30e4db79b52464a6dad29b241a0e826d8c38f1ab936b633a8bb69b570cdc0a54da98d921caa6d1c4af0d59366e0b38fcb0ac5366620885f09b2b19242ee4d8d90fe21dc32f4d8b87ca3ffa6c4c64f0d6136161fa85de9b0739cc7d94d81a38a3eca6bfc64b07ea119a6bed01705e935ee0d280ca9af310042494d7580ae42226b9c5270a522fba6b8c01712f135be0f882ab04c935a6379873897b3149c294851b17b1357e19b814e9abb357c3954cb19aba16342ca8cb09ac71c6c33a8d629acb13b436282f49ac716b48f54d61a14e1c1a6afc6c90e71357665785911a35356e19b8ce29aab148c8e64d5181b64b9a6a7c1b5026935360cc8fbe9a931c7c7db446f81b611ba0f6c62503d9351e06d91089a8b01649254d4381ae070a6a0c0db223134f614c91b48e9f036c3a7473f8dd21cfa21ac443086934e60cd92da9a6719d495c4d3181aa0212697c2a7248d34ae07990d09a5301040414d2786c247c2692c0d52305091e14c8246915b037c45648ab81ba22aa454c49f1151228e02d88a2914300e445047a983e61ea21ecc49707b1348e2b792069133015c44c4885819e2212690c35d1ff514260d8850898af19948074bbb85563ef24e9c5ef0e8125a60b38564925701cc03a91d0923712d415780ca921312c48db49018daa0d4a460c1db0b4922fe1738326917b0e0c97048b786d24b82441c2a5045521560728f80906f08ac15990f68f530c3411447998db60caa3c1d06900cd0b0e13482c28e8346bc3a0476983d64b4239fc51f098e145a2c9c43d1a5910fe2c9843e8c3b164c6f988831bed164e45e8d488a13040496f446f88a64472205c1e7053a08621f4c5c500690f661e2846e874717fc972434983e2401a181c04b088e174c1f442e187b20e52163c5c708fa19aa135c26b1746147c5dd426b8a36148c5d5421383a60d941dc41ef854a089a0f6c6e70b564b04381417782ee265c291898c82ef14a428f89ac816316ac3128703112a218c44487210bad00662f792e8802f01740f68017003202c4220843d1d7902c602e8d630872358200cc019002e07b421780b1086e07bc39540b1802e0174621872b0033005c0f6801907be10dc69c4019860600640a4805d002e07b40bb82131aa2356c6b0801700ba017c6a9830303da05dc24c80df008e079c9808d57052209ac0588d2084d718741388f9a84270524394805d00be00ec21e8e9b04623a5406b90df0eba1d7c3b582131d4e34cc1358e1f04ce020a109d07900ba017c74d81e70522086c2058d411c3e05e4746807301de49520f7c05d0c3e323a058c0b100ba014c0bc8d4f090e05fc0778d5f1aa20f2c0c790728163030402e802500ea01c40398d551a42353c13f834b04b9006602e80170032358418181ed03de10bc30f858b00ba05246a882130162355a109c05d00be354c0f38499052208bc10980df0f31084e83c8e9f0435006621781ed002e07bc30f805d060605dc060805f004e0064012803b087a3a6c0a48e9501ae14c420285cd0462079c86f875d0ebe20243b587ad0746083470f82671a66121c7538ebb04d2127c1e5847124923a8a0f7c05d1a7210dc21e8eb2810f15b426484ea8093079c7324017810e005c040848e802f07b40bb83030692084c0248087058e10bc30f814900be005c0f78d771b32349430e807705c234cc6c742e180be05246bb819101da0b84838812485c3017c0a48d770a1a367c1708293052a364c3998da285c3064407680530b25005e0bb81ed06060d241098049010e0b1c217861f029203b4029848f05c2360c00b8077079634cc2088d79008e079c1178291215910260bc872a85c307b40bb83490606084c0248087058e0b8406f81910b16102425cc7ab038510260f680df0b16126473b43af8eaa1c1a00bc42f0932187c07680531b06348c03b83cb1a6635e402381e701c20a4400b9085102e067c0ce92511b1235f43998d8c85c307b40bb83030692084c0248087058e1264217861f029203b41d78d831a4601dc20482e10972067c2869085052234cc6bc4409869201241818149042605dc0f68087058e362c387843b0a3226b44ea84110a221c044e786f920050ebe0bb81ed06060d241098049010e0b1c30e80df032212640e18e770f550b1e217861f0292009c00c83af080a14c420485091bda361469782c701ba1cfa163c0ed0e7e06441e5849f00ee030c05f805305220d14163850d103e37c48cb846e8a13017c6cd4409803210bc013840509be03b402f8041081214246bb440980a610221d7c14900be014c1d78d9b08133614020807101da0644068840907450ebe217861f0292361469783af0e7f34cc6da43af885e06446f6849f00ee017c6cd80ed00a6037414883450f0614341d7858b03850ebe19683fd0a81021e1d7808688131db43b59087058e049405584090ed10ebe21780490c3e0c0c058d1850161021e02484870426017c04380711a4a349c11788b4810f0124243834904260c0c0a481ed02ee04141d78d851af2348c24c80e1010e067c0cb8d891ad2157c6bd818a810f010402f8d770522) (ReplayFast.packedGroup 6 0x13242768105200e21fc8f1c20b15d1401e8478b4b23c615cc0aa90072441492e3478eb295a340b49248d551c3e44e4568820b1e95387e81886cf1c3d355633c867515b52b461058adb15a22a3438d8d549c3f059c70f524984162b72923c20b156148ee41e8892a3c72d8c54d8b4b23c62d4a91bc6f50c861c4a363c6f105ba1b1a7c6c6972026390406548bf85ce3e3445f50af86c200bc85752359ad2472c2c452338126062a500c207140121fe16e86f110fd48960aa8184a42b15bc7a5520d822a14dc27d520b8b5a196a7a1c71b1e85481e2b7856b17fd481638e871b15e147c638e871b185147ae10885f2a3c742f44268f34a397409c25a8d68a07b0fcc81e4e1fa3960d8487b8f8106b20d5401282ad071e387c06551cb8b0a11dc2b251c7895a16228e1c4af1d4e1212876c06121d9457e8af8880a383055485e51bd82ce49fa8d7cf8106b200bc8d751b587ae10b28d7c03309ba4962326c53f0c9a37d279ac71b1e69463637491c2a307032415792a4a2cf11b41ef8488a2bf212441a8086a2bb00bc01984dca2a705248f150198702406276dc705253e227c08288071db606128a8c6950d5132863748ca0a2730d8489c514f8ae24afa8a4c1550305220626488809dab482c1a486fb1da944e6801815f071639ec97091338d2a16225e5cbcb0c5618b45215119802e25f25e5cbcb0c6e296a601c71d0e36300a6bcc0931af13bae5ac85271665309616e86eb06092f662b7856d18492f3e15d839a978f2ce42958b2a8c3b2f1c5ec861d179d2fa601281fb04ae032a5e3cbc71dd62fa2884c56b18092f1e5fa8c090a4a2f1a87bc07b00563e025f4cbe90a3a306a868c34d09112f3e5fe8521179d432e25684af1d75432625a8fd6a18b0d841778035215f058c7c04ee387161bec83a8353027a3b8a177c2ed05de00d2856c07b00f2062280cc35706aa01f436a90189cff39fc83050a787020ee2847c71d0e3630b2393c89f0e4d40661c0901906ae42361578736a1131ba43758b42a0eb0b9c1c586fb1f1a0cba838c0c90b11418e1a98c570db941861c08738a083015c84747178c7e1c5a81ec1150a6a1402720c1d707751b1626286c51c813b561bf8ed4a03f1b848184d558dd63552720ce4109fd3efe29b8fbea01f081c504500783760612801c2e707160d52800c2e707160d4a798c71d1e613fee40083a09fc707b45814fcb8dd2473235cc6b90d661afc94f4fc186d21d527dfc1150a013ef6291852d17ad2bbe1058aee9f77082c1038a028def1bdc29b90229f6f082c5794f9b8b8a1b727cac20b040e282a7c6c34906a53e160498e4e9f030d641aa82ad04bd3de637191c69403082c5004f738dc640c27b7c52d17a53db608a84fe9ecb42943824f5f9f761c026bec10525351ae68e6882f0d7235f27aec5b90c7a176a77dc5af1df53d562928c149ea7080c5394f0b8cea3c2a7a8cad5040a295a7a6cb370ad62ce27a5cad30ad62b527a4c4cb15a13ca635482b70c461d563aa87029d330b9c1ad4e738cea48d495b4e1d856e3b6a6dbc4cb17f936c633c887a9a670f9469992a910d1304e2638c1293f31b848e349018416081c4fc434d9d420d347948e991c3a121401983cf1b6e1a5c12f8361206224043678db1208648ca6dbc7351abb1b24818434d9d42387403f835f0ab236dc6ae8db10d920e341a68e729e530d741c0873b120212bc34b8f29090939c673887009e873f8c95b4f3f844a188279ec1d50b493ce629383e509d53cd633b888e9e671b9c8e64f31899247ea795c2dd11122452794c03304bd3c9e2948b549e4b14642344f0b8cee2ae2781c50d1c2d3c061018a5889e34a0c2784efb882218ac2928efa9dfb1bcc8174efb8e0a226c43785f09df30b7437787509deb34bc35649c38bc2177420089c29de70da481e4e3f9c7e1ab271cce39180d3ad633d8eb49de3432c3584eed86664812775c51f0a562f42774c6f71d79387e0468e1e9dc70d2445f4edda026472a76dc1bb07413b5619888be9d7b0ccc3894ebb8de61cd275cc51f168939f63738e7c9d6f19ec3118eb5856e1aba759c6450d513ab629491cc9d4f0f6c96a4ea58c921aa2751c51f0a52305274cc0c9016e3a62750c36102ce158c74fc6cd0e553a6e1ae82e706fe0d5274cc2d91b453a561ee83cf0bbd3a4e2948d649d1b189495d426b84d62eba6b2d2851ac93a2e31186a89d0316e431e85dc9cff1b546904e7d8c4a1c0a73dc38b1cf31bec39c4e2d9c5a30ca480c9010e7139de26484c7182139d60a4832a9ce7277490a80ca9c4301cc038827924c617bc7104e71912a211c7d54e6f8fd20bd416e8b109cdb18dc3158a7a9cd709ec3564e69a0821c1a732c59920021c023e4c3ff0f91398e43b8865256d30662968525183139861b58d809cbf1b8c2ac4e59802e262a4afc01712bd395e00b89889ca314d43f34e4f87fe124a1a6c35f049a38748c98739090a0d341c783cf2466023c2494e4d8dd23552725c6ed1f8139260aa91d09c8b14a41a087069c8700bc0b64e41820a0bd270ec0271c3938fe15b83a09c7b43243824e398a462fda717c675238138b628d8c1e9c531bac3814e27838e032a70fc1d1030d387606184849bf31b847e44df187ba12121a0c89510660d026f6c9dd0d5937ae38d85af0dce22246e647d98e3e1f626f0c4af055e)) (q (ReplayFast.packedGroup 6 0xb62601c16518054976064925ca5bf0a8c154866ca5b70a8c12e52d5848a0cf2837c0c520dd497605b82d89a633a542424045808a34c25bfc1af02d91fee1e780348d031a045b9852b16fd1a06294925c86f70dec34087fd0ff52f1e0768124964b2f1c2968b24864f0c9c0a0832ea5a30ac411352c182e205d40a952b9865e0cda0aec15d030a069c0814db78a1a406a609c47b091130166db8c1318094aa60b085629667005c6d788d4964b2c94595852916654a162f78a82a5071bf48f886dca4ff00ec033525d8a5a2db2929c0fd0db94946263867723f549265638529158147c617491f0a40b2b3c57d852715b94466097814c9b5f44646d751f185d600d28f3c01711a947061598226857b0a7c15e51af80b24caa8c6cf1b0462371288cc23b045e36427a3cdc91e8e08d478f50f783160624857c1c702d941d6098814ca0c702542474eeb9dd62cfa6d7cf07046236ba824c2f107a53f2e29f87109c4f07447134fb797f63c1c11c8dae9ea3061c0a281889e9337dc4508e46961f0b7c16e8b0e9c3f238c31689ce92df2344316896e9ba707ac6a64c3594f2084461a4c0389b6158a5fdc237048236425e6c0270a32453c15f496992d2123a4efcdd3179a14945fd48bf972e14945cf487f87ca3d0a32fc01711fd16de12185b68cab059c2b345b788da197a013cf73004d07662d085a70b02076229cc5ad0cb1009e2db8026891707542b885a4804f009c70f848b0a7219547a8871d0ada13241058a991e56173c91846558916387c33a887f0ada277c264856d0cea195243fc5ad0e36082c43f45398a72082c56d45399c3e300c01385ad041614e4569448b857e0d8483a86fb071622fc0ea848a9e6b188c91045399e923cac54686fb0a713c0637e8618975b13242638bac804f16dc0134969895a46ca323c81f104d15f629e904887bb0d8487b82bf02ce3e048088025019611dc2be8968804f3cd401383dd0ada49221eece1f1f6d009e70f82bf215e0d8487b86df0de646bc78086dd07ba009401380610b96191c88c856d1ae10f761b086df0de6418c1c683dd0db90e3e1b0838f02be0d52771c38d0d2e1cda29cc2bf06c241d41c58ee3117e122e0a085a687bb057c36f8e1f06c243dc15f83dd091614e42e5801f080a3f2a29cc539229f07542d351398b021cea868c571218b479c39a4f35857e3cd481685d104162b7479883e5159e42360ea87529e9313247a44f359c3e40b47db46559e6a213479883df0ca9122e15f815f06c217148628093211a16040ec8df103160144245508d8e6a169435181d89b6f13246db43dd87a60f7424546478a72191a831d0630e6d3f2e24590cb09093c060af83610da6137401383d307b6122c1c6908d06a5122e2458171011a16942c080ca9db73054292903d17c52d362b68b4c87d3170c1f44ed587e612225e0c3ed09fd279641687aa93bf1c747e59231151d220606f903a90ff2b4c5488adf098e3caa422c56f14a90afe7b982be8cab4344244857108da15422e8c6790cea2c1a2dbc6cf20610afe2e8901f0b6e2bd415f8c07186219dc38d8e1f184615b46508c148b6f0afc2e8901f06c2195480c838102aa059c8f885b70a522204422887f209e2bfc5768a9515fa13242d78f2a91033b5432a487f86c240640af807b070219dc81889e10d921cdc439c6951f1921162948845169e46345a24845a40e48c22dbd01f0ba20d8432a901902ce481c8f88155181a2b5c5ff8677111e21342db4655857e174480f85b50ade14a44228aff1c3e2bb426488730caa44e454a46558e363ecc79588950b5e19544238afd229e1542439caff0e3632845714845857e407c2e885b506c2211470f91f110e6277c4f18c2910fe2b445ae487f899214a42b78d65020e04243758fb305ba48c47958895113e20cc4238807010e09cc0ff83c907420e6c76d8745037e06f41b88155102215d44404873a3e214a42b7867710fe0e2c37d9003200205541218ca1239a1ad435b8873182121fe2b786770a5248c41018a1a908b15bc5df871b0cee32845d845b7a17a2fda2dacf0115ad0afe2e8902d203e0d846198b01181e30e42b7871b0cee0afc80c815502ce30ac42290bd183d0afe80f902d160230e433b871b186615bc1b0888f109a0afc61585b52006470460f45b5960230e42b782bf185613242da871b0cee2d7c16e92b1209e30da2dacbc10cee1c6c90242bf8e3615bc33b887b1002223c42d8839105e2f044f489e506c2059c8018c1f16be146c2638d2310fe041408481070b6a16dc0c2874503760e742cc83a106e20dcc2bb82bf102148161b48fcd057629fa439cf35114a21344398553240a196a6e3c5290ade21ec79885d31b8d493e07084bca4431a3c354520ba09e2a5a69ac8671a69398e731920aa40b15c433d873ca3c718943198a749e571bac79550078cf219d45784f5184162bc2568c36115a117462e883611ea2401c56892050e36478a902c20b15f1478e84485ad04162b84549851f098e3caa803d02d04162bea568d00302ce44e22e8cad1205a174439086790cea387c5838ae7227214a437484c715321c1416e88950b9e22222e8cad10ade17442948e1f041648149188ca122722a3a2e8cad1205a387c2e8851b23c517462b7902d06c244e47db90070ba23cc2803c56f211e20bc44788391f6e) (ReplayFast.packedGroup 6 0xdb637980870df64d2c37c89ef0da60cdc1b6459d8b6626021b6c93b11c615cc4e38571018202fc030805f00ba0db47558f1505fe22ec4e8839486db017c02e850d1f463a5a0d1c6f312e9021e9a58087034615c447186e50da21b4c1b689650df624844af8705112a20cc16e929f020a16749a789608b3b15bc7fe83df13a224fc38f8e4d0baa177c4b5436d91c6259c2b98964810f068c47186e50da21b4c382889510660db438e85730ad647349a9898d010e0f7c2ea85df13610db61b686fb0dca1c1444f88070dfe4d2c49482dd253e041419b805f00ba052c0dd83a1056e36bc470457786d64d421b6c8e303461b949a586d30ae2158c0aa859d032a06fc1b682dd253e041417b81bb0dfe01746d5436d91c61b4c2b886e50e0a22543f588b9002e014c773857713261bec49989d11ca2247c49293610e3e0b7c9a8836d23a2131c0838109102207a444485b10e8916760d188e30b3a15bc4a68ea89dcf1bec4934ea99d521bec4924ea9802e4ccc4c9c6fb124525360d188e30b3a15bc3728705113e201c1ce8895108e005c2b886d50da60dac4a68993266627444a1494d93a22532499c6f91265167637288e30e0a227c40383a1113a216c2ce80e100a60e7414981a109361b4c2b888950fd622e400b903a9177018402e8ea90a1a3d5a0d1c6fb0df2238c3728705113a216c9af935d112620f43f080170dfe01749ad8923130e22ec16e929f020a4d8c0d1859b1dce137c97c8541037605322cdc89f100e227442d81bf0b3603841d041a3837a04841b9901903454d8e07684cf0a293b9e023801700c2017c029810b0efe1e143b180671dce144c6cb84cd24a93b9e20a84131dcd4d6e47186e526ba1b4c9a58705113a216c7289361020a1bfc02e936326b624929b1c8e30dca4d74369934b0e0a227442d8e5126c2041437f805d26b6238c372935d26be1b4c9a587051ca24d84082889f100e1bfc02e936326ce36aa4c9c36906d625241b0835502aa059c85e8992a6cf017c0dd814926cb0e8415b8daf11ad4d8e364805d029a06ec6c0836b206225229b0c705112a20cc691929f05ba24929afd35d11c64d2c37286d312be4d7c7288960a6bf1bfc3828895106601746918f6526b304149ac535d91c64d2c37d86e50e0a227442d86ff0da6017449382dd253e04149a9898d26b74be49acc1bb1b554d5e3f593508fcf148c3f353558ab20afa45cc92b13a222e29a9c0171ca225ea3f3c01712f61b4c3f3535185be0cfa9a7c53523ed1f9e28c87e702ed4d361718304a6971b247e25315820a4c520e0c0d70382426c0335349886e3e42999c6d31ca14bde1fc91f29ecb15bc2948f64a42f1c7c8ccc2df0ea13f2e3eb871f05be1b143a849d59b2217bc6df4997807a49548cc4981a42e01a2471c8e3132e275400b89810c9e3f2c4cb86f313a9387e2868890939b0b8c1b58304932f005c4c089970c96081c4e649cf86624bda4cbd333139e1b9c70f89971b994d1e16986b0935b1a2489e4997802e26044cb93451399265e4d6801713024ccc4e786ff268e265c1f992b0a68f005c4c0806108cd265e419801713020f7c0f687251ffa0fcc4cb534580c235fa999c01713024ade322905ea3b70d7c8ed4e9d856e08bc74e43e387c6177a958c177134a146c4ea5297855e496497851bb8c2647026a3c4991a8d34f60cc8d3ca343025424845398cea14e26f0c6671bc142de33a92b69a53034469450818e364ac22a5c71d0a9540d602b9080a03701dc94b474b80ae1d2a80cc18f20693d9e24b8f66815b015c0564d3781ae34da7fdc05723753bd60c88bc696c7112401f80669123351c21e8feb1122004c00291a084ef01cc80d427596c61c8413a82771ff52d8e43d880104e20e82165c2d10596032a5b0c38107760b4480c45c38b861092590c6f30e6a0ad46b44a1f8df21a9439b493788223daa48ac93716922c842d285a70afe14c429e8b51167a2d8c26586e9143e2452590c9370a32169a50fc9371066211c2d285710afe2d442b689a1810e459c2a849398b06169249bca1f127224dc59087350e72464c15a89a09643160450f8939126e2c8477a8736964315fc2c08583126e1a5c8dc8968943f1bcc5b181e116421b940dd8a1f266638f415b86ad127224dc0e781df23c9287e0f08b210da61b2437286f916c21bcc5b18fc915322d240dd9345113e201c85b8a1ea68b1c1473e85190a4a2d7427c83f916614d0e29884faa38b471438151e58d2a47929a0c4770ac14cfe2c09192a67b0edc99dc2a924854ce61c3838501954cde0f183baa66b15fc2d250a786ba429a999cb3d0a3e2d22998c04f00a2060a997c66d17761882995c07900fe1242993c07b00fe159a4f6c54d13d94c9634986ae8b7b1b4c36a810287e316f41f885da9c6f02cc0e88e369e6315b4798531f8f2a1d7a98cc6110db93bae1b281db03152c965928eeaa62f16fc2ee53119ade1864987c6870d260992986c28905160b34132528b8b5e4a2a985cd71002e14a44c053098d1a4b7c3564b998c5a2f5245fc8bf0a3e14ac5cc530184d20e6a8a4c1bb22914bee1f884d509fd4bd61fe8f5ca5d31a1c33652e384d2451a79dc2031451390e721825c9c6f05b40c347fb80fe1fea71ac1b706a909b671a8f3b04da38da71ac26904e238d205dcab10ade2ada057c0af0176))) (q (q (ReplayFast.packedGroup 6 0x36426dccfb71e8d363e549820b16a926be6dc823d047e08cc6c74999887a10c46ef49919322147c29489ae932326442918998932f1b5c3698996a04b3ecc8128faea2c701e403e9162891b01fc03c83f509194e4e14c874aa72301e403d8143030d4e3e36a86d90c2d34b631184431a594ae62e98e0ca2ab01f403d838b1d31445e03f807d0ce113de27b8404a18301f403d8fbb86ba0d5a451c8a3222e34e27cdc53f1be939ae3448e6b0b393d7e019803105e134261b2929087c70ff41f14c218df23e6a5e3cf5f216d11ee1f6847b092113a603e807f22a9071e63181c71a2d1386860888487cf11e433541c7887a3422093c43d1a09030e64a8c91191e036c8d140b18186146408283e70162053a061cfbb0dbe1b3406189ba81634e3c37086df272a3eec9c8812701ce2f1c1f385190dbe306c4d780b1038e308495c4127824e4e3c37086df272602c627084e9178e3eec37085291d4602c43228c16a73706a439c53998abe3f5a9c3c1711889335e06d80d919a5237e86d82c8824f4e449cc83e711be1b7c6318c9919ae00ec07680d9024d2f1e7dd9386824f019c3ae8787178e049c67982f707560cda95cc6c90d9e1b7c69783b5220e4ae29cccfbb0dbe1b8c9cc421d83ce08c410e5399885e18729c3c6df0dc618721f3c6e31f761b7c30e842f272204f4627803b11be338406d80670ece20b49c384e907cd4e1e67086e30dbe1874217938719ba1e0624c84bc87cf4e4409e8c4f00761e04033801307ce1d7a9cbcc0f040e297a7ddc1d527213d4e7dd8f5315e94e469c786e10dbe4e449cac529272729a41038c1ea723041428c93908f1b1e3453053918dc248242d38fbb18294e3e37086e314a6081c5fb538d8dc21b8c9c5cc07040e295a74dc1671d354e268ea82be81631b9c17980b090c321842eb4bc7833a2f1a9c3cce908be336a9c2c0db16c53d0e33a8f42a7071bac8e251ed8dc21b8c86a4c218d5212cc2344bfda6761aa246fc6230a321b7c5fe8c2111b629a446f852923da2982610c6230dc21b7c4da8c1f0c52488461049b58c46146437085290c6630544da89b123db1ac48f685a697fb1b7c3718bfd0dc21b8c5fb863314a54e060ef85a6a6ff1ccc356537d85be09141a151eb8dde47aa9bdc6890d514cf66cf88830d55429e1c091cb1ad2409c1ae933d214d4de6045828aa6ef1b8c7e443db87b6156c2424e69820a1fa428c8e68a6eb09447fb537385620c4496e53718c8648829b7c3fd09f14cee25a933aa6db12d425691a49c6b06c471a534d8df21a6430c4f0f84224d326dccdb9046208ec787536b847a08bc6d040d387320a4c06949f7954e081c4fb52e98b824ba29b4c68723494d9e3948184a6c30a7410f535f8bd63e8a4e9c4a713a54d760678068a6b70abc13253598dde08444e6475b9f5e0dac3ad5357a6721ce29a9c20704062a528d4c03d23514d3e120806ca69700f4033533381e6049298fc0f302b14bb61b28186a503496412e41c1832207028fcd259201147262fd86dc9d13064c74451a9847601928afc3cb093e10628a1c03900cd2c9e37586e9164d0cfe171833e9c4701d40398e22a123382c6fe8dff1c0642447025049806600c48245131851e0b2288ec043010943c606f9142a1bb07c41558224a0e730bc6058529186d406625583d508593e8e40a84191f2f003c00a8fe89dcf10e488e4eab895212742cb4ea989521a12749c05700b20c22728c47f0acd367e159822a9aef03647cb8068994f15cc8fc475789de1d5c6c349ef9126361a4cbc68f0c2d264e24b84bc92cf170430c468b9b461a2c335436386c643724b0c259049a0afa4a6c05521e124fe03e8079050a231a499c60723151f4e07082c5097a20b43e94929807603bc06b8159263e019a3d4c7a9085a46d401983190451248624c850725d9247e1ea8ff92436170421648c3893e0f2c20b48bb81de063c0ac41f984c209740fc866a8b1f163c0ca8d428f0300ec3c048b9832e04921d3c3a70e55215e0cf91308a1f143c8d488988fcf16ec33645d58d121aaa2d8d35710011676344866c882714dc7e9436d8fd24a04691421581b201a20dfc231132d047e3748ebe810f15bc74940538de6238c02987e7010d030e28c893502ed021e02986d31376146449a92b080a74d2c36886d311c6021c1b6832d0b62396445c8e51134a15bc02981bb25f2247c42b887b106617547fe4053865a1b4c37288e303461be44f786fb1cb224ec16e8e51134a131c2b78413082a10bc46186d100be014c2ce81bd037e22ec3f1883f10ae165c48f80c30a2a047c10a40c3865a1bec49d88c30dca1b5447180c3017e017c02989cd060a256c1b4837106c2238442e8355138e16243ae81551b3e2d8c8af421585ba085c10a85ed20e6012c95548e18daa1b4c470491f8daa1b4c38e871f138e256c470c16713a20d848e448bb85ba01743eb883305ea3ff4082814b029a175443d871d0e3e271c4ad885982ce0d848a945d587be17542ef89e68b3b131c2b782dd25f2215c42c885f0fae20cc420880705ea3ff428a936307420e7402582ff194e35dc444823b01b2167245cc08706da0cb472c86d31ca2021c1b6832d0df624ec16e934b0b62238c372805d134a15bc2638513107e21043eb885905ea4d642cc45b1810e0db419689ba86db021c1b686f31375) (ReplayFast.packedGroup 6 0x1ebc13e86a70f0a030c0dd8c431896316c40f807501be12740a38d750c3e317240fcc431896316c61f819100ea037c24e80ed0e951ebe35380c318c91e1614b829f1995187e2d387ac8a1f01d49c940c3812a030a270c7850f5d049e0938d10818700f416980c309c2036c033875d0f0e187c63986df066e143c17b8c67103e05240a08c6d113231a240fc50f18ce31ec058914f0f59143e36f833705ee051c09c814318f631a42d3850f18d9187e27080db0186209a287c7ad032204a2270c81f01871ca414480c30dc21b7c133842f19fa1a9c32885e309c231e468c861f1982017c30381f121ba340c17b8437088233e4688848f0ff601446438ce1062e052464a850f1959187e11892eb0c3e1eca270c6df0dc210bc67e86510d4e1ca414482d304ce036c229843d1836138436f86e10ca2437c637860721ba341466e82f7062e051c0a48c91190a143c6554c6f8dbe32dc6618337028e05040a482f71902322c8d58ca489c3099c2704c1b8bc631f463a860718de08c486f906725d526d6877888a904f099c935481f98f2099c45043ad9326195c10ec827103e11c20b8c72905aa277488780790511030e08680c282bb065c7f5907d0f4e04948c7815881eb46ec30386a88187030c36786cd0e520572061c171018604fc4da40c38d9e1b3408182d301d61b8407a8171059a008c01489dd18361254018801d005e1b7c371803d075a337c20280c319fa019c3b3882d21c21502061c4950dc21b7c3538651018608743ae934b21be2d8c21e8cbb0c0e33da10ec6df0dc219442f184950f0e207410e8c9b198e12ac2444cc78bc61b2c3648f3f05ee048c05386829937178c67f8cc72346181c685421da0f21e1c118919d043a4bac3d882f719ea484466540c38bc6326c64780c316c6181c3ae8c8b20f208c49754cdf81ea00f424a842f1907489c03343ad81ea00f40758171059a008c01489dd183600c400e802f05aa3254641875d0f0e337c67d8d03075a34549cf84ad0c8a34341138077079649546604cfb896611843544cdf892a015437086df0dc6101467c92611a2e1a9c3288d190bc6468c68184ab0962181c6868d151982067c14f924c990703d4018801d0dc21b7c371934b21be10bc67e8cc1080a19443038cf918ff10dc6814c1b81b6035c656814919c105c60b880f501d60b4c01e81bf05ee04bc0a78c971836048c7f5876318fe019c06d8d1098ff03d4018801d0dc21b8c217840519f611246884c1b85ee029c04c819d1f3a33c41888cc2837f1b7c6ad417181ea0b3428c80230052099c0b8858b0b4e168492184b1095a12540df813d1836321c01e878c983700ec058878d1a06141c64a478d81b646020dfc51901d600bc0a7812f01f2089464f8ce119ba337c65b807301b6114c1e581be82e31b7c371861d085e1e3436786cd02e2040c09e8bf5190505c60b888a118ce2fd63d680b08f1b1eb43c649b581f24d9a3d6c6e10dbe1eb49c6851f1866081c53c47ad8dc21b7c371851b0a464e5a3c6c6e10162321c63f85d38b2a1e32261c6df0dc62fd453089b51835071e259842c81eb03d462d412d8a3e2f4a07ac2d3003a20ac0978c43006200bc37086c90d9e1b8c16680f5038e101409690eb0c8a118c62a822718ba0cac2838143016230fa096c12d01ea0b4c415812f18860bdc075802300521aa499d8c610936067c0918791105a12f406a80951879071e09680f505a620ac0978c4300ae0bdc0758023005200bc166826718a6012c0e38c630d52174c99d8c61033e048c3c4876b0f5a466c61e827d189601d40f48743041a0f0c1198c55237631220e3cc53105604bc6218023005200bc36486cf0d4e319424e81c70c8a089c197832b1a5e05240a1846518ba30fc25880b10a0a31820e3c82b025e310c17b86e10dbe19442f181c718aa0f0c20c880f10261dac7f5919b20f64e1c61e41c7825e008c01486c90d9e1b7c3718607065e0cac6978149096231742d0861c825b03d4169801d105604bc01886e10d921b3c36f86e3085e071c202865118a610c42228c5518ba181c73a40f585a60074415812f18860bdc37080eb00621b7c3718c4701ea10bc0e384050ca21a9c0c8812318a6178c632878f0862417462a860718920a7c0f3822081eb311c169882b05ee03ac09680f501ee310c622819702461e4441684c290571b7c19b8c4e8987037c261859518ba051c627412d988e037c16a82cd10564e7c3538c65093a04b441384bc825b319461f8031004600a436586cf0d9a099c841876b1a5230f413e866d18960a6c0f482490cae31642568fdd0196157c09681029057311c06f8c61115a164441587a7032a070a9cfc02300521b3c3668fdb036a06c408150b1a16212f29cec131065d33f60e38cfd1a2e340c2218c5aa623498c1444cfda22633f40e3842f0e520b5416686a919f247b41449311091d33f60e38cfd089e345a9cac4a9116133f60e38c5a8c3f1dac44241c7838e111c2248c62838f10bc30f81c719fa47b602791ec838f071c21d845518a9187e354842f0dc21b3c39486e305aa0b3467e848f0512199c30f83cf095e443c202801f272a0992988c6670d961b24367872900c212cc1e691ed01964b9400f9311272b38d41a64cfd99fa115462949678d0e259a7dbc013082d37267a38f1f046237227a3c233047e)) (q (ReplayFast.packedGroup 6 0x386c02b828d21f2495a110c33b02b500460ce805705fe419c40890970f6a00441105067801600349814fcf856230f470142bd89460af26a0cdfd063e382a31ccd1f0c26383c3008e19019a00f4221823f00d21d743b286390fa2381c162c28f04d20b1231cce130c72126424e8e0f0c26386a31cc0e71c02384c06680b3007a178c03a8c670c72383c6a08fcf05320a6c7058e1b0c1618448338dfd216b1434845c7331c2d419e18f813501f6494a7e7c055116221746fe818f032637fc705831f242518e60738e011c2602dc01e86071c32115464085e30eba1d943b3907910e220b47e78e030c0e386411f84550c7211bc95c91b71c293f3e0f482970462086a781ce131f4e033468f8e1301ce38047818e03016a419c7078fcf044d419e0738e011a3e064403a80551c26033421e88910a1a4d2c70b875d2132217418d829b1dce382a7e7c033016e10b27d3c49709323cfe70890191c1d3c0e03a8191052e08c44589323093612747058e171dcf1ccc70d4e758a1a322a21bc1951c0210dc68f4e67a0ee31947dc8fad1c1e178c300841d088638626adc49b1f9d34a624e8e129a33194c1324d0b8d4e386267fc1930526217218dc07505322042187c31b061e33f609e8e0886370504704430f892a319c68f8153062e0c6c1878e0319fa08e47098e19093212747078e1b0bfe46d267ecd1f05ee027424a8e1518ce054c18d830f0626382c709849908a6383c03691b50eba178c83c936099f70864833806c99eb08c470483171c05337e70483171bf9332e3538e1a994b465c1ec443798f6016c70380e1047600f4034875d20f23294701829103ce306c10c8e1b05ee12d42578e171c2249340cf819b086e37f2652cc7b1c0e038411d803d00d21d943e8875d20ee32942f18cbb1c3612d42578e171c22230c28685031bfa331e09f8e149977381c11d80e1052a498c16282691c0932968798e11095e17f470d4c9ba45e347c63d823b007a3202645c1351bf9321e24e8e1a990b3f647814c8181b601a263ec0e1098131ee21e8d1e98f309a485a4c6f862e38222fec43d0bf93186217843b18c11f1e14d87c698db12b41ed4c69a1ba31961888e0898c33f7c7074c51a0f637fa627c0752539312e7028c45a42237fa61fce13187b306c68f40158bde129c84a87b50832005400c4c1b81c20a7c11a8bf5887a274a496c55f1ff11a4611b829103ca001c0f58e05055a097c13382c50d221f3a44cc6530cfd209e001800d23290fde2f186130bfe380c70c8291046e384c68f8455104e0fdc708482780ee125c3b943f78bfe38647098d1f08aa184c70182370bc606ac63387331c16209c6fe83f705fe38349b09067234d209e11b85e3104e0bdc9b090790eba4d3a304c06d1a3d0fde6fe86131c060184889933b1c0e0a4470980e10e66382c0ce8e0b00fe018499d8e070bfe38643098e03046e06ac63383f7103e347a1fbd14d0c1201841e7807f07ee0fcc413928301fa156c26e4827826a4b3c07d860e903f440c6fe481d831a319c3998e0b033206746ff8dfd0abe03e47d345fd893217f414a84990d051ebe2878e088f13498c70247858f0a090468f47858bce10ec24c8785083242543c44785887612643c287899052493a3c2c00901c210ec348d09900d2347a2fec81d104a493a2fbce090ba7050468f84411c29143e09e8e01031e10de9098dfe87470d1c1b39008865317f42fb427d88be0e8a119c3670116062a0b8d1e50d59050e0a1892d1bb5050e21884371bdd030e626839918a102c619d824a8107036c88289928087030c0218c4702e2050c0a4813d187e317462180b10a0e141462a8c6100c2020a0b8c0c3189d03d632886a8810706ac25881708087030c169804305ee20aa021c1bb01860b4c133823300be1e144158c5b1886037c0c88043029630fc18891ab01da22646288c3d0f1209f48418c4b03d2143c1238495093631140b881b118c1010e16980c30f0a310c62d882b0ba608cc02f86c90d9e1ca416a82cd028e0ca402180832622089c40f8033092a10b2041c22301e9010e36486cf0f0a0b4c061882b0ba6051c1948c4318b608cc02f82d518aa126440f823305a6030c41587292622088c61e8c5b01be1e1462185d300be06ec16682670512010c34886a90c8a1ebc0db817126da35bc1a8808321b2311240fc19101be01e413e81751896311403a80f320f61d2c843829b0f4a31940e18fd90b2231823d7c6df0dc616942a046918d224c3c1c481708f0b174c06184c28ba706ec06186e118ba169c62d87ad0ba50cae25991bb0c2600cc21642338186312406182330656130e0a08c4e8657030c0dd8c5d0b4e313c09c8bf5187d08ce261823301861b2436782d304ce20ac6218c55187a0cac0c880d1235630fc0a38c5d0a0e04a43c8882d18b6187e24c8ee6898708cc02c81bb01861b2436787290dbe0b54169826700c21ebc19b832f188630f40c8807101a246ac61f9391028e31742d38c5b0b2a130c3538c65053e127473344c398ba1aa46318fd918c21414261423381861b2436782d30c3e207c3c286cf0d921b7c1698337065e1aa4061806104fa12cc0b881af1886312c6318c450466422a40fc61f19fa09f40618c630466310c6258c5b18aa064414b80df09324d7a30fc61f0f5f030c36486cf05a61e16195882a8c3f) (q (ReplayFast.packedGroup 6 0x3edc42b426980ea0a6c253805b041e1df440b885d0eba10f44da41ad80b6083c3be881710ba1d7421e85e3136901ae03a826920a9018e68f80631c26229c70780c708a611246288e1480c7384c10788a71c1e018c701806b093a126c24b8e1b1c2e38440da81b703620f546fe8e0b1bfe0bfc68f88b120f608e47f58e190ec609f40d2cb631c1901ae68f8e13041e018c701806b00e6000c0058dff035a06bc6fe8e0b0f064672035c1a51c02384c10780631c0601ac70c82391162385c03681a78ece20b4456406b80c6380c0d38e1b21de069c70d8e13041e01ac0318e03031a1dcc11a90ea834f384c10788a71c1e018c7018059031a031c14f881121322d8c70683cd22810696709820f00c6380c0c681a7034a06a42f38dfc8837381c6658e18841f036c68f406b9a3e178c4538e0f1c26018c7018059031a01ac20d92031c2201dc81d406b80c6380c14e8217041e382c634806a8837178c4538e0f00c6380c063841b1c2a3214706918b1c3208e445c80030f79321670980631c0601640c6803f16c61ef43ae82110f0e2174039800b1bfe048c0d68dfc8837229c70780631c060634230845d1c32383411c803f129a01dc20d48a79c26018c7018059031a229c6fe81b3035a06d40d38e0b1bfe385c700829d00e6037c68f843d1ab5002603380090831229e709849900c6380c0c688a71c02037c642850d1c2e06dc0d885e79c1637fc90c829d05fe179a67acfd10839321670988a71c02126406f88911a3d229e709849900c6380c0d281ab0352347c6ff8e171c16036c28688a688170bfc2054c69a0d201b2628d1b71c1922e60318e03047222c470b845700da1d7484c87871a8a382c0d981af1bfa37fc282921911711ef60318e0300b2063483f80731bfe06b40d787bc9163018c701818d036a06dc6fe93231c151ef640f8e0a8c230994242833922d5106e80c8e10817f115405f43db81b2347a161c0d9235101ae0d981af18a237f2031cd1f007a01ac0d38e0101ae01540da8e170366382c031818d00ca426416190dd1c0a0c6c1dac49b1c250b0e637806a8253319470540b18c0e089a035cdfd00d602c205fc49b129902c670080c7018a02fc05c8e2680d7347c03180d70252386c03581f11c0a00f4032875d0eca1e1c3e883b51c1602c41618d0a876b06340d78c8524320492094cd1f1a5200f4031861101ae063409480650016497a094c05500c6063406b8611218641fc6ff82a1035e382a031c18d018a347c031926304561ef470282f719ea386c03a829b1bfa382418883db1c2638047d380db034a48643a540638836386468f8055031a178c30086071c36383c25380631bfa06cc0d681a71c1637fc70082a100e6035c3bd4063883638643008e1b0c0e383c2538d1f076a018c70b81b7035604a21dac41b1c3238241da8643066d0ed668f8e090476381c1da83a902530f6c70040639c1e143470d85e3031a0bdc0948791102e1ea420f8063001e004c3a582a1053631a4705441b847e347a035c0c5044e18048dd8e0f1c32031411281311bfa01ac2868e17036e06ac0588e0080d7031411281311bfa386417b82270bc6063409487911fd6205c3b18d1f088601ac004841a901f126470947bd847e08ec68547a98a1a1072308c2f721ba381403a829b0c22203c68f461185ee4374702829b00ea03141158d1f016222c470c84a70c0e383a1edc0b11c32347c06b8e0b031a031402a83db05ee43741158e050c0e18047078e1b094e0c6c84c934b087a384a1edc0b11c32347c06b8e0b018e319c11d8e071c121a9c70d83db1c1e181c3d443db831a0a8425383db0a1a385c0d88dff2432179e039874a87b73fec6ba80750373003c702841f0bc6498a058cd1f047e06e470d8d1f01ae382c0c680c7018a015463385e705ee00f46cf822521ba01942f186110c260794702875d21324134707829906361ef48d884a51c22385c1ed81b10ca602c46ff45e79a3e035c0c680c7007a430c0328dff0eba1d7c0d887871016385c09481230a1a14140098e0f1c2a46dc70683031c2506e668f80d7037237fc0d885e6a4a722c4927d0dd00ea38122f3c67b0e7506e6927818d1a3e01cc0dc8e0f0bce129c221823f0e8d06e60dd811b02aa06e4039924f018e19ec68f8c6724a600cc0fa81f1085a08fc30a88b1209a128c8cb8e10a4a7493c68f8d2901e601cc0c680c50eed493e0628d1f01360a6c1508e051c1607c40d981af1bfa37fc01e823f218646d617b8224a3573fa442e80072651466e030911301960a9c75b8e06a32b0a7c24a8682984300bc18f9180901f06a40db8e01272a385a08ec1f11c0a01d46fe91950562143470b81b703ca178c6338c85101e3084708811d1c25308605b81f103e6171461091978cda0f6a407cdfd0a1a385c0f2802b004a032c2568e131c22347c08ec3cb00b600f4879874f101e04743a14c8583e238140158025232e184c31c8c851c1d465e01981c7216a383a8cac1f11c0a00cc01580250536386c7818fd91c2e1434707918f8c26071a781c29b1c360a3c70386391e0546060d9813498d331a4702514da1ba3812882c507024638540c881491c01440e1529221044d43e61528cf504554276073909ca1df0a44875c6a71c0d109e217844f084e0f347064d0b9a16381a86cc5e3055638141528e070566) (ReplayFast.packedGroup 6 0x2470580a11c120c4c28740a1892a04a4701805901f237fc039809b0ef2428c3be907d10a2208c0508e1b05f212ac2568e0f0bde2264017834d04c911ce4458d1e85f303e46ff8073013612540948e0300b21de483e877d1046028470d8811212a03ac0178e110442099419c8d391c2e12c470785ef079617dc20c42219c22386c24a8073013601643be88232146214432982210a9a385c2588e0f0bde19fa110c49508e5028624a80eb005e12cc25a84af1c1e385c708854d1a720f2c05040098252380c02c80f91bfe01cc07d809b01d600bc1b48199001218543a2907d0442125425984b5095e1df47078e171c22208c2a68d3907960cec305847484431d1483e80090c2a03e46ff83690252380c07e80fb005e319c11085e30c1e0ca47078e1906020d6c17c8e0486b7066404d80eb006207ac19d8c4f0f62056c24f87b30a86384484184850ca6092a180c2391a3d0be634c835a84431d1483e80090c2a03e46ff819906d204a470180fb01d600c401788a31a160be47088cf506b63f74702854304410be601880091a16185407c8dff00e6026c0cc81291c06016407d80fd1146428c3e287450fee41f41b480eb005e319c332835b1c0a1cb40f5833b1a7a091c36e8d4d02b60c0417c85a90cee152a332c05918ce194c39686dd0cca322a685c0090c2a03e46ff8073013606640948e0300b200c407d80fd11461df4411874520fa0da4075802f1c2e342c708854d1a720cec702835b0ca6346623a83cb1369342e6ff8cf519fb158c2424cf580b2194c3338c8b9ba638124dac1c71c1d228e0e3879d901e383a3a2c0090c2a03e46ff81990252380c02c807301fa03ec04d8c670ef2384c24c84971c1e384430790188e7b1cb436e4009801218561078e128c17194c1ad8e048013386c30580f91bfe01cc04d81990252380c02c86390efa208c85188510062002470b86150bde17a47078e19203210a4708845f1c2615341ec8e0c8c2b026c75486530c29002631c803122b2383c70481291c0617bc02c80f91bfe01cc04d81991022426484a85d30012347a31cc4a709463cfa305c6f90c15185607c8dff03320da40948e0301f6026c017835b1c0a347c6948231189d182e70d80f91bfe06641b481291c06016403980fd01f6026c0758031005e319c36e85c106b638140f5833b0c16092c32b8e111a521de483e815b0a863f7439e460b80e6026c07587c3210641f4866815b094e128c2a18e0f1ff238421adc26525de097a094cc6f02510c7e30686150db9028623a83391a31026e18f8e1b01421a6404d828d005e089a18fc09b051a00bc11282a1063e382a191c031231d0c7e632809a825300bc11240a181360a3401782250136028470d82a1025104ae191812a8143026c14680eb005e028425984b5095e384c7078e171c220d6c11682f718f60c7c6fe850d10ae0c8e7f688c2863f00bc04d828d06b608b463380f901fa0c8c18f8e0b252e26d21adc6a30143026c1468023005200bc03180cb014209947028639044d0286014828d0046026c018801d005e319c17780a1044e182c98c40a1806200a4011801d05de0ce404d828d01d600bc07e84db020237f42428dff1c2202842f186131c1e0294451908a814b4bbc1a4835a814308b41c592f11d31026e1468023005200bc0318e0305220a5c7038e050142026c4ee825e8137380c14e8e0b053e386c8458e03052e381414f8e1b0cce3844329829d1c16026c1a88dff067202ac075854d1a721e7441184728137380c1488e0700c600a414680a11a3e0a7470580231a5e38040658e13052e381414f8e1b0156026c018802f18ce099480482d1072a0bac3998c8b0d32385c07e81c71bfa387c70740a19c060a7c70d84af1c2212cc70783cb096a385c14b8e05053a382c05280a1051a03ac017869f04ca0ce41a88dff03ce34e43cb8745199700f468f4c8b8e5e199436e4c698e6a1b443354c218342143c1898e0a843b067c0ca8dfd19fa38020f2c0550b1a126c107885d104a22ba05fc033085a40640e38429092a12c47088e1b1c2e01dc0f28e0303e2381432b80bf08c2117c70a8d1f1c1a16341e2821d115d02fe0f88e050536385c1078e191a3e08fc01e80bf033e06846fe8c211c1507962588e17092a07946348e191a3e32162f4829f0472086c3dd87fd232931a6217846108be385468f8e0d0b1a00fc630c2311aa131467ef848e873f00bc0318c8b093a083c2f1805718a20e7c70181f10c0e381470c80750536428c42e8851104a19fc32b8e1118c212f21cfc20f03ca0a7c68f8231043641e41cf4c51805600940cf8191033a385c7008e0b096234ba4dac2991c0922e60ce909900ae083c18d8e050eba002c42e829d0526380c70381f124c618048814789833a015c107803d11621d7484c90770f0e048c0058013114e386c1958e0f0932222c18d85e30f1122c61078c6716c638341e98067085e10f422a8e0f1c32181c21448a7893a0a8440847bd9c1606746fe81930f0704f47004215846a08522f3c497097509a606b8066835b10f425381ad0342067c0ca8e0b1bfa380413485e30bcd09a621e84a704d2179e107813f1c2a140c2c68cf484d317bc701831f110506b621e820f094e016c14d80750ef221743be8feb0eba205c0d682690bde380c44182f7007a01a487c8dfd0a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde60048dfd01d60674091431f8c261aba00cc0091bfa015c04d8031063e0a9415382a31c06382c702819d00ea006430a881086b741b43b4431f801237f404d80eb0062008c014806318ce032c06680e71c26347c700819102461d2c7f5807300061d8c6ff806701fe040421784551166386202cc0290046018c06580091bfa00bc633819f0322065c70b8e011bfe46b407f831f044d005603a80091bfa026c075802f033a005470380591c060a9415e874b065334a470d8613044d0af61528221805e46d202cc0091bfa067403a805701360bfc1108495096212cc3bc8e171c361fdc96c4015801237f40ce8057013600c400a8e0305fe016424a84b10966495c70b83291c35005600a8dff020203fc0048dfd033a015c0178c67063e0af40648495096212cc11692571c2e386c17b83298ff24b6215ecc67002a37fc07f8101063e11ca110c0091bfa067404d803105fe016600c87f506f900663da911f0ed100560048dfd033a0da412180eb02aa00540ad854300b2006470182bd1c223fe4329822121210af607580091bfa067400a815b013601d42a180590032380c17f90351c2e015c018842d0bc60af43b48e1b0f6e0fdc3fb83791c01016625884ab1c2e15347084019813600246fe819d00ae090c00c925710a200c402c8e1b08e6178c306921b0497384432b867e81fb425c07cc2f704510066018849500320166309842c8033125470d84a3123e384200ac0091bfa067403a8057013641f43bc80151c061254018842d0c2634a470d40158f361fe43e287970f6a07ac17f824704320aec89240098062005470d8019136a002400a8e1b0552381c1598e0304420ad470583db0136382468f85d3027a01b43b08e008033002400a8e1b0566380c1578e0503d60aa470383db056a382c06480f91bfe03f407d809b18ce178c30783291c1e386411b835b0f72086a00ac019001203e46ff807301fa03ec04d8c67002a381c15182a51c0a380c12587b308ea178c3d88d1f0472386402c8fe71c1d01667018059094e185486644758496002400a8e07054a380c02c80f91bfe0064039809b0c7243347048d1f01ae1e0a239c0310859092e07c8dff0012005470382a71c160a8c702833b054a380c0f580190192026c075803121061e54125815b0ca6195c2a184851c21005600480c901fa03ec0188c67002a380c2398e0f063e10b2239c0151c060f6c68f84a7005e03ec07e84731c1203e46ff801900e6026c01783170452178c2e9874688e7319c1208e191c120c5c11486052391005600a8221846a347a094c06d085e109200acd2907b6347c00c805901f237fc039809b1022002406480310252383c2fb8014825310b421285e3085e1dca00cc009019202d407c8dff01fa03ec04d8031004600a404c819b031e066470b8e011c163f6469782b11c36347c7038e03046a006470789d30882331a00cc06318ce466c70c8fe70859002607e80fb006200a463380190442386c23a8e0f0012380484e8e07085a3adc7f38e188013088470d8d2901f237fc0c7854b001238441108e1b08e600a401180630032032c06681291c060164039809b01d600c40178779214641f44288c4f0d0a381432986108a9711d470780090a1f38442f1901888eb088470d84730052008c0318019019603340948e0301f237fc04d85ef094e11d2004c2211c3611cc014802300c6006406580cd0252380c07c8dff0136128c0048e0f0bde11d62878e01031e11d2287c0cd245e128663d89d31a3d00261108e1b094611cc014802300c6006406580cd0012382c0948e0300b203e46ff80fd01f6026c0188c67085a10942f186f9085e1b742e085f91c32406c341818f10fa38043da909d04361a4470344758bee3e8a110c4730052008c0318019019603340048e0b0252380c02c80f91bfe01cc07e80fb013603ac018802f18ce1cbc39986dd1c2e066c1108e11094249342a6877921461df43e5907d20ba208c69c833908ea0994702905705ee0e541cb90130592381a23ac6530b823462239c0290046018c00c80cb019a002470581291c06016407c8dff00e603f407d809b0062319c1808e1908e6383c459842f08be11847068e131a3e385401f82351c0e34bc700818f04d207943ae8e1710ba1ccc64344738052008c0318019019603340048e0b0252380c02c80f91bfe01cc04d80eb006211cc70d85ef187e129c7038d2f1a3e3804709818f1c121de4851874f22ea41f44288e110672056c2a186850ca61212239c03101f203ec07e80190052008c03180cb18ce04a470183011c320ca445180cd0012382c02c8dff00e6026c39786dd0e66385c0cd877d104627b470882218cc633f2050c3131c1100660048e0b0252380c02c80f91bfe01cc07d809b016e125430a80a10032383c2398c3f1c0e38248ba83a91fee0b6200cc0190252380c30a80a11c0a07ac0048e0b01f237fc04d80eb096212ac2598e171c22386c0cd854d0cae1dd419c8d1f046a38248ba8e06803304a470186150142381407c8dff01fa006470784b1095612cc70b85691c22386c0cd854d0cae088453740199c2604a470186150142381424a805901f237fc039809b003211ce70d84b5095e385c708819b0a9a442a00cc1eb092a03e46ff809b003217bc3dd8c4f102e066c2398e1707960be62568e108143) (ReplayFast.packedGroup 6 0x347a014ce13001a383c00c8e030c2a026c250401180460064701800d1c1e00246fe809b0c2a00a470d85ef0022382c1538e071f9e384a014c0230032380c0048dfd013603ac15a82af1c1638140ce82ff2235008e30a800d1c1e00246fe85071c2a0064701800f1c2e00546ff80eb004606440ce81211c02382c2cf87331a3e016470d8e110bde0f2c709888b10263fac8828e0880470064701800d1c1e03e47058023054e0ad47038c3f1c35008e01180990052386a011c0091bfa0064701802301f2382c0068e0f001e385c02b809b10221df484c87fd01fa1ccc3418e1a81fb08442088608804700246fe809b01d6008a07cc0091bfa0064701809b01d60bfc011c02301f2386c04c874a81f300246fe809b01d61d2c014c00d1c1e006470185ef0cf6003c70b80151bfe00c403a807704f2381470884ad0abe121433489b680470064701800f1c2e00546ff800d1c1e00c4064802300ea01dc7028e11055e157c2428e1b0cd217bc4db8278804700240118dfc8033006401482a51c0e0f6c0048dfd0562382c0ce90d88053003c70b8019055638141598e1b00ea026c1528e0707b600246fe80570562382c0ce877d104603e442e87a10192018c0148e0107320674874858881f300546ff800d1c1e150c2af88a91c2100a600c82ab1c0a01d404d82a51c0e0f6c0048dfd00ae0ac4705819d0efa208c1598e1b0192003c70b80151bfe003470780290a0e38542cf80591fae38442a188a8805300641528e0707b600246fe82b11c1606741558e0500ea026c075802f01f9006668f80091bfa384c30a809b01d600bc0148777033a382c017801880b312b49cc4029801a383c21e800f1c2e00546ff806300ee000c7088067095a157c3b38589105a4382007c02f0052380c02c82b1236a00a47018059056200246fe819f001a383c28680151bfe040407f809b01d600bc63388570f22205c30a909700ea01dc0078e051c22107c1a885e31ade08b433483210db90166705800d1c1e03ac0048dfd00b2215c3c88817210e00a4701819f0a1a015c04d8615212e0c6c0dc40598052380c15e8e0707b60bdc0048dfd033e00bc11490d9044900a60148e07001a383c07c8e1b0bde04a40048dfd033e143400a8dff0136018c02c8075012e419c702801105ee382c70483a906a20e52094c00d1c1e00246fe80eb05460a9c7028e0b05fe0d6c42b40598c2a016207cc0291c0e00246fe819f001a383c286809b01d60aa430a9085013300546ff8031005e01d403b8e0501323842014cd1f07b600246fe819f001a383c28680151bfe026c018802f046a00a42f78e1b00b201d403b8e051c220abc04cc4af0cce09940b5848480b300246fe809b033e0034707850d01d64212014c8151f2e107a00ac0291c36005470180091bfa065c039800d1c1e026c07586151c2612646db874b0646385a014c615001237f400a8e03001a383c2538197013601cc02b90a310a243f200ac02f002a00a41ed81ef1c0d00a600a8059005e03e40144059801a1e7200ac02f002a0ac400ccc650449005630a85e31c16005470c85fb0c0200640068e0f1c36129c014c0091bfa01cc0cb802381d6026c3a54019801a383c70d84a7001237f40cb807300ae026c0758031005e0bdc15e8e0707b6089486e90cd21460324702879510a20cec0ad85430cda121412540159c160034707880f001200340aa8623002a0acc30a85e31bfa065c0398e0f00ae026c851877d0ff2205c1108e13087610641e58e111a7a0df470283390cce35ba00ac5bd271e185c36b8102801b347c02c85e300320bdc0048dfd013600c40118029002a380c17f8e0b1c12003404c819f0322065c70b8e011bfe12c41d592111a5e381470381eb046a086c83c875d025100360048dfd003200547018e0905fe382c68f81a500b2178c17b8057013600c400e80230052018c6338329001a381c1d48e13072a083c37c82ef07ee08e470c85f90bfe1b7470d81011bfe01cc3bd43f7801237f400c82ff1c16026c02c85e3034a0bdc704800d1c0e0ea4709820f189e38149088dff00e6079c7f4400d81360f6c0d280590bc6347c11a8c4f1c0a00246fe801905fe382c17b8049001a01cc1cb8c44801b0f6c02482c9001a3bdc3e74329854e0ab47038e0507b608d462740159a3e069402c801905ee00246fe8057005e181c85590dd044a38647038e0505620f6c1208e0b033a005492b836b0fa244c20d2c019001237f4709849d0936386c70b81a51c060c8e17f87331c15016601880590859027610784bc80b300246fe809b01d6125425884ab1c2e3844709819f00ee083c8428e13041e00246fe8057092a12c470b819f013612ac708807710ba1d7401885050852385422e8e0d16c6347a00cc0190962385c0048dfd092a067c709820f01d6026c2558e1100ee1d2a00cc031084a10bc02c8feb0ec6347c04e8e030032381c70983db16c64d3c70689331c31069624e83231c3500660178019054a0ca204ecd1f00b23fac3b1878f20ba10bc04d83f7034a381c04e8018834b10bc04d83790472386422f81a51c250de61bc806887ef08d410a8379800e086202cc0091bfa0de470583f70152065c00c8dff1c0e03fc0808d1f00b2380c11a809b0062319c21685e30c1e087c70d870b0f750166158805887ef00246fe80eb0245)) (q (ReplayFast.packedGroup 6 0x178c80c91271c22020c70640239c26003c7078d1f006e01ac701823507b602fc0368e0d085e44ea00cce130032003c707803700d6380c1488d1f046a0f6c0118e0d007e11244a6882700ee143a011c0eb1c0a01f400c800f1c1e018401b806b1c060a4468f823507b6015403183cd0046204403b8e110956032c1578e1b0162178c41380f9885e3f7a058c00f1c1e01dc70884ab00d6380c8c582790bd23862011c00f1c1e008c2128023001e383c2558e1100ee10a42f180b081d7384c00c800f1c1e00dc0358e030522347c11a83db00aa01d462792571022178c4289099017e38341e6802324064b94708921f1c35008e68f803700d6380c2178022817f00fc2248c808163006401b806b1c060a4468f823507b601548d540199c260ed470b803700d6380c14883db1a3e08d405880191c16003c7078061093a125c70d8e1100fe3f62058c00900c60c3c09a400f9c26101c01b806b1c060a4468f823507b6018c60d800f087a126470d80b11c0a01f415780cb00ba37f407c88b5017d02c60358e031a3e00dc11a8c1b1c36101c00780b11c160ad407580f91bfa461c03d8dff0336422a07ccc67032e06446ff8e0102e61caa075c06b1c0601d424c8d1f087a00dc148823507b602fe02a9052816301ac70181eb00ea126468f843d006e0a4411a83db00aa414c68f843d006e01ac7018291046a0f6c67d819d025101ae01b806b05664a4a035ce1300be00dc15b8d1f00c602c470c91130482115406580f901d6383c3c28e1b00d612d4257822d1c2e384417b80bf19be143409588c3000a205c3b380fc81f3386401b82b701f20c7c70740f98bc6347c22a803707b61e1470d84af1c2243cc40b8767269d02c601b80b11c1e03e42f186011c3617f468f40f98162383c01b82b71a3e018c01e823b01fa1d943e88cbb044e01ac96140b18c0e02c201bcd1f1c0e00dc70c812101f2380c303809881f3347c1188e13041e381c090806101f2018c70481ad221e125425884ab0966385c7088e1b03ce01dc975829f20ba07947f441ad9c12384c1078e070242018407c80371c32347c02a80631c0a01d414b87b10f6a41740dc81ad0196125425890a31c2e079661092d71bf906b6702807f11e206b470841b99c0a01d41078d1f00aa0aa41538e1b1c161ef445341ad8bf217fc3398e1b0cae23ca0d2c03f0105048670780f91a3e384c107843d093204840d28e1082530bdc3d78dfc82430484031807f220e380c7078d1f006e38643538e1b1c260a7c1188128834b203487941299a3e083c5fa41219c1e319c094812124b904a6133803701f2125470c8d1f18ce1a9c70d8e130e5609ec70281e9035a1f1c70b865705f104868c28e0881fb10f464040838892020a07cce13006e38643538e1b01f2380c2f78e0f0bc603f49018e11094601dc030829f1a3e0154031820f0242443c2588e17046200f40948e1520fe06540cf8e01027e37f2094c4530b1a4b9a090c20f006e38643538e1b01f2380c2f78e0f0bc603f49018e111a3e381409090511c190486251812081fb03e470180371c321a9c70d829f08be384c70680fd00c601848878e050bc64064709849d041e347c7088121878a195c238882121322d8a07ec4b10956385c708807708be38342308e151a3e08740f240f98bc603f201bcd1f006e178c07c81a481fb026468f40f9806e444c03185e90bd6386c70782a921d900de68f803700be380c11c88ed006e03e4030805f0c46186c39992be81f3347c02f8e030472017430a8e0b053a006201bcd1f047e03e470d91130c46347c03180fd006e380c30d8121221e032c7028615054e01d43d88e0b0f6a41e43ae806d1a3e113c22b8e0d1c2a24246948d451c2d00de07e80f91c36444c0319107006e383c709820f025100de24a80090846384c0dc80371fca088c1cf41b99a3e384c22a820f244e320207ecd1f01fa069604c8e028343413411341299a3e110c01e84950012018c8d880691c221d7425690771c2e10743d48cdf1ce903f607c8e1b1a3e018c14f8121221e381430a87b120f21d740948e0f094e03f2094cd1f084e1822090cd1f03ce321207ec4430e8103e68898d1f00c60aa470980cb095e38442598e0f21e6205c3b38455041e332c0334011852a2042007ce0f1c060a4402d820f092a00240318c3d1c3612bc25a8e111c2e01dc1e58c7b001e428c42e881120ba1d7484a84171cea0bdc1bc8d1e801f06540cf8e011bfa004468f800f118501ae15b8e1b096a385c02d820f092a07c4702828f086e01aa075ce0707b612cc2558e1b1c22089c0f88e05047a1f3205fc19f03423502058c0bf0161026e258842d01363854229820f00660f041ea8e11092e498c8e08e05075a386a04dc9090136455c706901908c200fc7088e190132381c1208082813710bc22a8e190c0e455a04cc8831c2600a670482f7062e0c4418c830d1bfa1e247054023846a0f6c84c806c803337f40ce881e802b0f3413e40118a06331a006d20f07460a2a004cc670062003470780151bfe03fc0808009092a129c252849f1c36385c708855f090a198c39e40099c26006430a800d1c1e31ec68f8009001f205c3b3806c801300347078c7b0052386c0078e170032347c0048dfd0136015c01180110c2a026489a88c3103a3842014c0290033006470180598462) (ReplayFast.packedGroup 6 0x1572107c6cb041d17de2e0934c8bd7033c8a145e985a642fa2e9c03926b916f60388e2285db0bb45f445698e3a371a24ac4951ecd15761c291828aa7162c90a454d8cea398a2a5c6311cd902c62af80b08a1f03440e14503832e4cca0e6c1cd077913f61b0836725b513de16f8c4084670d4405980b516fe390c07b823288671b4c3cc414389ee050c22084390866376227bcf8b09ee11342228de289ef3e242298dd6897b20147b4420f8da21b6410744a5823204441f444a187ea1222115c2b1045512462a8846d091111d636d86d320c21574690447386ba2d8221bc6ef1e1d10b632586b088570cd485344278d1e22f2211d0a51b0d107e2c29192883b022c074441b88d6449c234424b86ca092a20cc22303f50ffe26492890aa6041491243f98b4a073c0ef91e50e6a1cec35686c90df60a9c69f43f787224b821edc08f12d10ede31782111e5d013e202804f091d07b60f683df1cfa22547e58892876b01c402a80cf1e590eb633a867915790eae2c38c68874f032c2c2869f18d10e8e2c29178850b0a2c142835f26b50e7e5fe86b086fb01d484f437980a213da1adcf5f07ad0aae1558738865340cc18243238dd642a208ec36902390c8638f82e31111020e04186d71ca10c7e2b78eac8633081c51143178a46361a187d013001d0c3686986708603126444842f98cea21fa15ec6011b3d0ace1fa85e085570ee41db933b0e6d03ae25680ea854b0f5c212427d805e00cc4e1840484bb01448ad424b866249a2123c689117908fe32591e0847b1be439c422da1ea1ce2112c23b233d08862c7909b04d1087e8789065225d08760f5878b048d086e41786bb0bad086632d92790679083e1eb842883e700cc12e8263055e0b1a0f8c6f90de619420f2c47f22e506e629491dc835b0d442844173836e413a095c68d22c904a61ff84fe82431a1c759411d84860cf2075c3cf090902fe03f84ad248102c60d891c681530d9488640a7a67e4e0406540a187e6140204ec3f909fa1b5c8f9409b83a60d8a04cc0350b92096c041c47f0ce1018e5ec91091811016604983ff092100de15a924480473f1416c401181ba0042007c3650775003606f91888017013c3fd400988f24692003c00b05ee008c70180091bfa001c0078f032299002e0118e03000e00246fe800f00163c0c702400b80b2382c0118e03001a00246fe8d1f0016003c06681f1006e37fc01e90c280b3003c709800d001237f468f80070156029c06682a1007a386c032875d11724c7201bc233241d00a619b870f0299008e68f800b1c02003c06690df0ece20b4003829d1c160a7c70d8e130522381c3538e1908aa22b4845400d800e00347018291053e0c0420d400d800e02ac68f800d1c160a4c7038e130052020a006c00701560032005c007001e039c70382931c160a3c70282951c360a4470180ab001237f468f800b1c1e008c3ae90b51ccd008e00780e71c0e002c64d8e0e8017001c1498e0b051e381414a8e1b0522380c6328fb8800f001c4078e0f015200246fe800f019a02dc68f8d291c26386c24d84970016385c7088e0307aa1ccc7059323060244fc70c400b901e383c68f849b093a385c70d86130135001e01180071c06002c006cc65001237f400780cd016a347c112822b047608fc7038e1901ce181c7098e011c1e0474448400b806e03ac3b287d1001237f40cb8dff0046001c701800b0132381c02c8e0503e2003202cc00f019a0b1201bc023000e380c0058037001d002e0048dfd001e033405a8d1f00c6319c03a8073013e000c0058e051bfe01940f883510eba483c3c3812304660e9c8a2400780b2003c06680a11c0e02741cb88df00b2003c0668d1f00ca03ac0018006813b02847038059004600246fe800f1a3e02c4003819f0322385c700922f01d61d9c416809d1c1e306c773409d801e00246fe81911c0248bc04e800f001237f40c88e01245e067c70b8d1f0892114c05f8e0c81d7003c0048dfd03223804917819f1c2e033468f8b6300da383463d84531c1e02fe4848e14800f02847038059001237f400780cd016e347c02a885d102241fc8d7875d0f6a001c036821b085e10442f1842b1c1d02c60048dfd001e033468f807500e6027c7028dff0fca41aa050c059004600246fe800f019a347c0738e01032241ac70482f70752026403a8073189502660048dfd001e039c7008191006f384c06680b71a3e015442e907f0eba00fc03691371c1a10f470a91b71c1d008e0048dfd001e033468f8e0b0046380c17f8f9c804700246fe8d1f001e00dc70380e71c02008c70592530107347c01e800f013200246fe8e13033a033402a823f2156437470c81f31c0a181418d9099116100de68f823b1a3e00f40048dfd1c16067468f8055001e033483f8023001237f47058d1f047600dc70182ff119500de92780238046380c01b8e1280d708ec05f40378052347a011c2f7001e03347ce8d1e8013002403181350046028470540238012018c09a82f70046380c00780cd1a3e0a747ce40238012018c63781348033148c2948b9e801f003c7078019004612c410e8e168047003c707803700d6380c00c80831bfa0674705806300c24874702829107b6008c3b287d118f1020e709800f1c1e00dc0358e030522347c11a800900c604d417b80230eba41e410c821f000e))) (q (q (ReplayFast.packedGroup 6 0x8bc6c940c1810e005c08f82b905ce0c2c36a83331cb223544c385b1113621bc37381770c46080c47f80c100ba009497091d30cf61a9c1428e5704ca16bc14185f302f208bc1188da51ada08746ab42b9823e017c02e82b906d21bec19742b9810e047c1998e59002e23540d189870b62227c403889b10de22543f586e702ee188c10389830dc2017c02e8755073a0b0415c823b1d3a08bc6a98d9303220c541df86dd098a005c6ee894305be0cf46f582430b3a26221dfc2f7002e16a42f984a70f0a37749a8894282ef005c10389830346017c02e85fd0bba3d8c36c86d1130e0cbc31686e71f81047e00b817711aa047c101865e823f05dc0438017023e262c46a83bf040e260c8ff8147029248221dfc01711aa192481b432985ba199213ac677210105de0438061066e14fc982411f8c3e021e04381a306520efc08f88e3131a0c5c44a87d70dd205dc02e82750296041475f929b1292377449242758376238c4c68317113e201c02f9364823f09d408f43bf80ba047c29d87568653021c08f879b134a09d629a8115081d021e08f879b0346017404381050aaa238c029814f029614640dd879d0ae209d419486350e0a227c40383be8653017c02e832506d20e7496688031e8e225c6c388da84eb068c3cd811f010e1554471805d020a053c28c814b03761e742b8805f137615cc4e38275064a10cc6ee83690ac615d44ad427583461e6c08f80870aaa017408288e30296053c28c81bb0f3a26ec13a857100a624ec37882dd0e720da499083288f3b017c02e92f910be201c1ce83a106d20adc192879d1b5e23d23cec6351ec91556082853b081d09d6030805d1ab214346df4087823e1e6c2aa8275010e238c3ccc05d0ead09d60d1879b023e155426f842f00ba26ec0a8814f037605ec0ea88e3256215bc6e28ce51c7609d4450475783aa05422aac5190aaa35942b7853b11c515564dd853b11c6348c1b6883b12b61f7c6ee929b1275047e2aa899f020a1e6c72c80170182017c02e80250eae35c40a885191aca15b44be897b0dd2047c94f894305b60b741b0816712463d441ac8433012a394412f47578aaa04544cf455580ba017c3ab832506d215540dd81a30f36396400b897b0f3a477a3abc55503761e6c72c80170346248c3ce8fb3113e201c1d082b70f3115560dd855507be1e6c72c80170eae248c3d8840f0a3214c47d988e312f63db444e84d310b6329c4be47578aaa0f7c02f805d08663db22aac0170aaa1e844c1455583461e6c3d487570376017402f832506d239643d987af029e04140ea930b0aa91ece0d1879b0f521d5c0dd805d00be0c941b484331cb2005c4bd87b3081e14648ef47b3828a4dba3abce5900ba267c0a88757022a35c23abc519020a005c4bd84c70ead1ea602e87a902a2005c49181bb00ba053c3d8c1050f36396437581a300be0b749968db517f6479a3d4c0170f42260c3cd8e5912461bac28c8705113a216c3d481bb028a1ec429888e312f6329c8f7897c8f631ea43cd87af83aa15023d4c79b1cb2005c49186eb0a321c1444a87d71afa267a3d0c20723cd1e763ce852b0a4a26323cec97b0a3e25e23cdcfd30a7e005c36f88d504063f2447f479980be2cca30ac64f1bf5068e0d1895f0c2a192c98388d08347257c0d1895f11a21e64325846312d608146b388fa8f33257c03087991afe25aa3ccc95f00c2119c4b286e90f3214641ef8bc70d521a244b9479992be1e640d1c975034640ba3ccc62320be25ba3cbc23b1b3918d637486eb124d0aae99c82aa8c531e5c3148c370c6a2fc2314c62f0c522fba3cbca5114fe189c54145938b2637cc9a48f988c0f2fb492d8ac8855f19ac33882af2501164e2c986071bd1116e1fe845a8f1f1bec3c7409d8a6a02723c8c36b1e1e49b42d8478f857e0e2c8e9478b80f635ea254c74b2409128e24e84a909463e823c4c07100ee38923c2c07320811e0e36e84db89b6136401a41ef83de4704357477d8a3e14a453045c9893a130214bc5a703561682124c1eb052e0922129c5c904a619b22e9c5d3032e06440ce8ec48ba7174c0c781991d21174e7448e82800f01a42e9803b000d1dee26d81028eef01f448d477580e6433a3b9c03d18c11da628285028ec3033c4e9474f8b8e1724087435387020d741a9474b8a5614a45634747840628c23a2c10d03051d0639b933b0e710a3e03a828f10211cf650c8a210a52284a1f5c64b0bc24c5c1f5470b8daa1b6430c45d18ba22c0433b8c388ddf16bc955469f88fe469234cc2a50c411a469b786d723b115d60aa85748d0b1484265857321c51a0e29a80a08cff1a2439a432986520e72339c57724e24d62334d2a11f691996375932c8c730fd48bb45b18dce18b438145758b620e721a2c36b05c63ecc6c0926f112a227c0ca80ed1dea1fac40390871f5e0cfc1cd87a500ea0a3c89680dd068a15d40e14631835208b230fc6ff066d1856030846912bd15561ce880110061f5c44b85548c273b2c7608ec71d0a22346b546119b5a2ee214cc29d05323c12307c0fb230110a637484cb0ae61c0491d8512822f14d421284b1257e10a2087c10f022e00d2287c18f0a1d18360c789288c17037c30f46098ade3ce2303c43b133118161b28e408bfb08ec9b540d181a244722fdc0d9269d17e62e68bcc804f1734013455d818a) (ReplayFast.packedGroup 6 0xbd45e0412982ee0bd42698128862f082c563430b8b76167210dc2f502ee134c9a191f70a6e048c38d8bf317ae2f9c18b830b11c24a1c269821b08b50c2e38d8bed0dc6048c2ac820b1599086e00b889510c6225c27f83df0dc6048c391871b0e42188c10d8bed25f6100c2ec82ef0db90bd60bb84d30246041418586f30a6e1c4427c83df065a188c391871b0d7e1c8417a87db202e219c10d864917d90cb600b86f309a64a1c371874f08fe1b7419685668663005c86943158e461c6c39086b917e50c2e0bb830b0afe25c2185d045002e05dc943810506161d3c2698123062a159c1a58670862b005c0918177250e0414185874f06290cb61a791d2862b120c087825b0b390c2e391871b0e422fcc5f38bd70a461ae2144c57f0e69096623f866f068e1caa10ec481074d05de0bb8d5d0245078e1c686a10e6d05de38e81e317c205dc5cd871b17be048c35f86b30d12474c9b88a4706d20e2c5ee8b2904221ab418282b722f5078e38e817717361c6c5ef86b30d12474c1b48f290d5905de091871b0e3a0e040bb821d0afe2f7c8e9801702ee08742bf871d0e362f7c2c0858302460e04860835d0daa0d4c12c80cb03c6405210ec71d043a1c6c5ef817702460a2436a86d10e5a348415cc0b10cd50a2638e821d0e362f7c8eb8122843b048c1c082890d1208748e94289802e0a240bb85870b0a15c4091838121820d74391871b0d662f9c15c8bf31f7a3b7473242b9802e048c1c090c108550a2600b81230702430421580170c4605dc2c3858502460e04860871b05122fcc80985d48513005c31181770b0e16142b88123070243041ae9013077606ec2ea81bd8e461c6c5f38bd71f7a108a0bbc123070205dc0918e7f02d2005c09183810e7643041ae887282ef1c6c38e90b317bd048e38f871d16e2048c5b981bd03764cd2091c71f02462d9438d8b790e3a2dc44a3817716f60a2437c8b77057218b451142b98e3e251c38e8b710e362de40918b6502ee2dec5b7852305121be45bb8247161206f439186bf0d661aec380889b1126227443787e110b6288c10891eb060a0a84755819306f50a2600b868904a30e8c12841778e3e05da0dec0170e3a1c7c5b8812316ca1c6c5bc81bd16f61bcc1d189470d1209468e99339047b0b5c35641bd8e3e1c6c5bc871d16e21a240de821d8da24bfa0dec0170e3e1c6c5bc812316ca1c745b88b6f0d12251c8e9841f0e6a0e1c80981bd0c4617520dec71d0e3e2dc439186b30ae215fc5b985231cc9048e38f812316f605de0bb8203144505de38f86df02ee1caa091c1230e3e1c6c5bc871d16e21c8c35e86b309be06f43408705112a20cc27583df18d62dd41058a9d012a19020dec71f0e362de438e8b710afe06f4369867e837b1c7c38d8b790e3a27c45b841238e3a1c7c5b887230e422db426981230d72146449a41238e3a1c7c5b88b6d1282251439186bd0d661c8408292b323ee2dbc5b98519062e1c9c449889d100e1d64023883d10b608742b885970b32144c28a93630b3606f424c810b0efe1e1c42e812306e20e6c1488c24843b1c7438f8b7109a61c6c4f88b78834714f42d0417786c20d9c54e405f8df208f439a83690cf60cf4361865a80bb1c747e14053802e025414492fd059a0b5490481890f16418c23c84ad08ee014c1a6930c80a700bc12890ae804b088c780401780be009419a805f004a01740d188e3065a15c402980170e2a412c6b483810a7e35c44bd8943262a0db2030c29f0ec10096207802500be01740308623074205dc47188db0dd2148c38088951066074c10e814b0752014c3538736843b041408a8d2311ad05de01280610c460e8415c830b020a1e6428c821d02ee017c46d88d711aa1ba42638701112a20cc277900b07be0f942ef88e68573017c19891e70c6a232415c811f85ba04149964061804a23d4012811f00c211a48f3411f862a009402f806108ce14ec29a83df11c6273c31a83bf112a20cc46b88db0ade047a207c025081e239c10592fd1189103e9a28314877f018438187050c463c921d0c02511e90c5601291e68617017c02e81e102950b061178c48804b017c0e9802500be0d94948890c8573017c29d92c4843b14ec3cc4215898e4aaa0d1c53d0f3105de2988798804b017c01285e923aa448c1b1414d83c21d4a08fd2b11ff904761b08e5a818341e43ae8214810f0dac9808fae80bf017c10e81770182021c08f83330a6a37740a682b9010e047c1998177043a030429a8ddd029a047410389e6823b021c08f833302ee087406085350a7637740a680530c5a16c4373889511261fac0d189b11336254c263871f05be1d446f585a913c2167408e91d28347021c08f833302ee087406085351bba081c0a6c8f511ce23b446b88db119a39f437385ab098e1c7c27b405f843a05dc043811f0666017c47a88e711da39f437385ab0416224c4628ddd119a1c7c16f875111b64ddc26388d680bf017c10e82071361017e15c86ed023e021c1608ddd0346238c10e833300be017410389e712a60c5c291889f1d7e201c082814d03760e8411d822f1b390b0684680c0857308740bb820713b50a1638d8fcc843b4d140604177a56e0306043811f0666005c72c88d5040e260c0bb863d023e021c1998e59002e23540bb86230346017c4c386e705720c2c06087550476)) (q (ReplayFast.packedGroup 6 0x1ade38d8b90825b04b45e446a186ce02540c3469d900e17a234cc1db001d120e34d869d01950efe24191a484c7496413140a585ce06d40d880a5065d08661b5821885731a248e990b30daa1b4415c8354869f09146c6405d869e01741df41ed8b561b9c0f643db8b020f6a1a7c34f00bb4ddc02e468b8c5a2faa1fbc53507ee032a2a2d3810195145626585450a29199683883948cc71cec0d482e08cbf075c0e48fd7002e059c7dd465da22615520b6cb7f02da19062c187388c6b1ce486487368c6305b4976462188fe46f230fd29b0c0f04142f4460587be1b1479545e9a412387497e45d586ce42ea2e7cbe50a462f520dfc6d70db61a62054c531229d01760df805d0702430405483350af90b3e2c181d9266e14d2054c05d015206fa0ecc2d70b9d02a61c0904f0152057c16982bf0ca24dea0afc3812182003c302815f0392238429a873682bf0e04860800f0c0a072429a830d254a1b44345938881530e04860835d03b602a41dd82d7059e07648a9815f0b9f0c6429a9138861b0e04186906086db1ba485441bf86da06fc36f903100b9005e00b87768b37005c3c542ab802e0aaa2ccc0170f05136e00b84da8b2f005c3a0410f802e043a1f5c01707d515f600b90a6894b005c25243f9802e0fe21cfc017073d02fe00b80be84fb005c13e43e9802e0fa2053c017014d04ae00b812a8017005c0054037802e00da0b8c01702e115a600b92828ac7005c32e455d802e4d5a165c0170595155600b93388a6b005c8f24513802e4cea27cc0171c4d13de00b90c489df005c8f8440f802e3e32177c01705dd100e00b89c287ff005c88743ab802e490a1c7c01724390dee00b8d2e86a7005c4ee4351802e46e21a5c0171fb10c6600b9012862f005c7ed40cb802e032a01ac0170069096600b8fb0837f096402e85410c3a40c4367838f037e047637d838b1cf60474186d1330e6d096600b805d04b21bcc771853d22260a5c0534259861a01741b09267002e0c5c1b0872b04b21b3c36486cb0bf20e3c771933f23a61674065835120210c5e00b857f11c24312186c01717de261402e8361061a07545e9851f1aca361c0828895120a1cac419884717b61b2486883fe861b15b42488bda83b3005c0ec405d86da0c5c957831700ba480418c834b06a6100c1bd856f04160c3404c8acd15864dc42d684c705be392c565437b80ba0c5c90081e486a71b7c3958367069d0d2e2bf928f0902103a18bc36d00ba0d2c128831508560c6430e8353062e0dec2b784ee86a702645f78be317da2b242b7867705be48c43038b2d06d2092a10ec0170d1249cc23f821d03ca0eac6f6434b80ba0c6418a849103ca0d2c1bd80990c3a13bc2b78bd117ce0d4c26386e90b5a13da277c30d013220bc452889706a613bc2d684f904162b0a27cc099098e1ba48cc44ef813239345eb43539b0e2f421a5cbef17c60d4c5648bed0ade19dc1a541e58d1211fc0f292ff03f21b44254c2ad23a5124600b857f251e0fe2241cfdf0c41094600b83650d1249cc39586c904a1087600b80c9016e031c10e4481802e1bec8624219848a0862143c39b04860adc1434469a3f61adc8e64433866a37ea215c57f1181108e379857c87b7005c889858313ba1ab434483db23c9103e3798d690c62169202ec05d0dbe3f241df834e8807081c52443bf8416081c4fd434f9592080c52543478a7a453a02ec31500ba0d3c5e4405d80ba0d1c30e83a78a3240721d1c08d1c6d0d1e18a834700ba0c541d1837b17dd0e8e264809907460e9c33c830d048e2a2c2e78f2a874f15b42648099111e20bc798884d112e0f7c7469231092215c495f92b5165d0c3e889830e8747005c1b2872b0d92402c4c28ac9061e0e8c33b8bed0d1216748e987350cd615741c384ad0196390c80643a38ada02649188b2d07430e0c125431986322dd2187c01706ca1cac364933f03b623042c1901326fe0c3a1c6c68f0d59017602e836d97920c541a7c20b1581017618a805d068f0d1c5ed405d862a01741a784a904160d4e6b98be2869f0d4c1b68679159e2b1c1a78ac286db0db41bdc20b159d0db62b4831686a72fbc5f18bd3069f15b42648d870ae62254419884713410d2e04c8f331ac23cd45f543159f920a2602192fc84cb09949ad82ad0e6d06f67e4804324c901760de8289062a01741a3c20b1589017602e832d8a32453a02ec30d013215b426491fb07be1224236848b00b90c5604c8bdb17de2b245f6856d0cee32845e9430d8cf219d456642898d120b1c35486ad05121604212865103e20bd62e0932e85131a242d290b30e6a1bec91e42599f92025483180431b46086e93291b2837b02540ea8f3d0b064b2a0d1c2d902ef03940c3416b8c6618945264123802e39440b589f108fe0d44186866f1fb202242474099837a05dc09180990dbe4d520bbc1770afe068c04c41bd8246026437986df02ee1a2412c409981321c6c10d8bf313be0bd40bb857f0ae21c6c10d8bf302460c54082828903790bd60bb8ea102450a260dd89048437086c04c861d043602642a081230d1230ec0bb82890da2096612c91d285131a2497f8176843705dc10d857f0dae1b442b086630511086e0bb81230afe1a2439d859d05120d1c6d441298bb21b7204cc17709a64a1c091821b02520bd400b8e5102d6026217ac17709a6) (q (ReplayFast.packedGroup 6 0xacc013c82309a20aac37580190e02225443a886317462ebc5db8611098e16b485b832107be2da42db802689a3208c00c883b09a118a604a880e89a30aac375871b09a22e940dc80531e1513463758701112a21d438d86750c5206e4268483b820a360a411c823104f04541f14823a6ee1cfa078c6eb0e0622543eb929b11261f8416e8e93008e1c0c44a88750e3616b48e78e730402222407883c7225244ba20ac703112a21d433a85ad082a39ca3fcc2ab1046205410187f8904728240438a2e904329f41018afe903f0fbc609481d9436082c4fa48178b5a105485b48158dd61d541178c248f8b28ec0dc8a348567192c159474d8b5e08449ac85f5153a1044550462d846a18b239fc901147a080c55c45498ade363a2a3cb67048a2ac2271c6751f66224c38d86eb05ba138c8e6429b84160a6a268d24717490a6e02591cf0b5a1c6c37582dd253608047958e93078e03c43a687490f8a13442a385490a7238bc2bb829b217118a633a86288cfb2cec1058a8c85fb131c37582fc8c5316b45e3841587be16da17ec5af1bd610442fa82fd0e7d0e262d7867d082a17c2052c3890149014e1b3805287b715fc1ed416b82d618a22e4c0e10b911e4637387908853148c214427d805609f23c4c4ad232d0c0606b8300804b1714012460f80e61e2218ec31d0c1d204e26a8bc0901f15bc72243418ade0d02406c71b11dd201602a8980881f0d9420741b98ade06e20aec0f302b90bb601582ec844b00f4112427d803e09f2401c0dd19fd00360ca800c8e971d2c90247fd9c4216f23fdc863041616b485b8a8f150e0f7c3748fca8b6f17542db91a08ff30dac55546058e0e22543eb88630e3616b430290b68e9749243a5852d15a9138e2d68e7309c61d423fbcb3b0ade2d523facaf50ade2b5a3e6cf4d0ade2d323d4d207180d1ad641790a910ca1ad437486eb0bae2d123d0c1db1dd603dc976470b967a2a349be8b0a8d6f1c7c38d8b14864b1adc1928b388d6f14a42918b348d573f8457a46379d722cea316c2911aed189636d86d525ba1c2a155c315055506ce0da81b30e71152e37586e716b510b65c4857317090c9628f8b4282d305a419285650db638d2192c1690acd0aae15583250c4610b41f986b11de2410c16c442da08e0aae19282ab0a9610b407289568a97188c15586e10d623bc401142cf8e3e1c6c51742ab859e0aaa20dc7cd16750b3e16786230c6d0b3e889862306ca230416785830b021aaa155cf350a963cd418f845b0556106a21acbb70ade2e9220dc2bf0e0a227c4038f350c5a1adc18f86ff0c461ac499e82b7066e37241cd843506d6189450d42ab9e6a0c941b291130c461ac48a8872b05ae0c6436482ab0aba06c48a9841a8c673a8c71c42cf8e660b3a22dc6e708b518b63168a2b0c4a28b2316c6330c5a2e3a35bc7a10c4a18cc51f454b8f521bfc35b91e30a951f965ab856f16791f7e3ef8a950cea2a623efc6770cf22d721d6c3ad1e162efa210c4210b111ae66aa8ad70cee3032337c6b914e50d3e171834e8c6f1aa434b86b120420b642d293350eb113ae59886771515116e37486eb168d0c96192845b0cdd10d65408a1d140e28b43e78a3e864b10d4192415f85a6057a21acdf90cdd0c961928f3506c24a440b543259e6a0c9479a84eb086a02645e5816b0c4617742d48f2b098e2b0c295c203148913ae79a8bcb02d60c7c31b862b0a56281c5408a2d143a1f3c6848a3e886b0c7c508862d165d05b669684351bae111c6f1416182da05842bf822c88d311a435e84ea88d311a47fe89ff0cee299a0a5c13502951f6e292852b17ed1f3e12290248f9b15b45a7461987d218623e3c0c520e11ef626588428f630e4437d86410a62029a18fc31f08b61ec23ddc71f0e362aaa2a9c5531e9615b457547b98b02032a0e3c1c722b21cd23dbc6fb1bc91ed627c818a8f630c7c31182b32226188c1c8874f0df61ec4320933f01961ac407380e5266a4b1a3d8c31f0c4617743d8812f0dfe1504889831f1d02188c2df81ef0db21bec19783930d621aa429a80e70f691df638f871b16d50e461c8869725c11dee53a856f14b51d863be877a864b2f2c19287610a3e2e62192c6370c561494532413182620c923dac10d2231006600c8baf0a3e2e8a3d9c6d90bb91ec68898623080717841f7840288b7444c31183f107fa116c2ed810f8b7e043a320c6fb072619023d7c67b25c11d3e311937a8a7714a45fc431f9e6a05ac29d8ad1063e3cd40b5853b8a761d3a18fcf350f5e152c18f8f350c5a0c541018afc863f3a2c515868914fa3cd453d86e702d60c7c33b831514090c7e38f903d063e29623d7cf350c4a18cc18a820b140d1ade29486b720e51ea6312863323c614a452d47a1977a18b451e46b78c5a2962345c71f0d6d152e2a58a728cdf3cd40b5454b8c5a30ba0b5c54b02d6152c3458a4a83f307e4337479d86321ac23cdcfbd17cd1aae18c86aa8f331b8c26986dc8f170d4c35847838dc609642b4477b94a6148c52b47778722032a30dc6d7094a13ea2e1c61b0c3212c42e14761948a147c52147598d6203944b4474fa226188c3a74757a042169a3a7c5a1073e169a3a0c13f0b491cee0db80ca8e4f4ad425a88bc8e471c7c6d8471583be00da2a2c53b052f0a5c2a246c382ca1dea352c6a50d46032a35cc52314c5) (ReplayFast.packedGroup 6 0x148c38088951066224c0a78b3102c22cf46c584c71ffa2d741ef86e120622c5490b85a90bbd058608d801916921ba41558b570a461c0444a86ff26ee2a6415f8b150e4608345ae414f8032046c0a7903d1679053e374801902360aac5ab85230e0222544198ffd07be359c54c82bf162a1c8c1598b5c82370aac00c8325029e0be40b08df903aa1b8437f9113252240c474083f90b4e4cd422d89690a321c0c0c08dab112a224c08d87eb107a0a6c2b68a910406285a14dcb350e16145459b4161864a0be40a7801902c2075438d82ab0e0642a44498677107a37e45468a8f211a169428f84c709d615c47409039152d0586740845a829f058400c814f064a0be420d893105350be6054832482c300641a0814f064a006415582f903aa105404a920906ce1b943748187021a2cd40b0856d02ce2d0217cc3170649053e1558019064a053c38d81d505f22d1459d86371aca328408292090fbd0be638d8675215242343748b2705f22cd20a7c01905560c94298871b06de19d43ef80191262053a1b7cbc3020a0de42804325879e006437f832508d20acc592433d951a15bc5494325864a00641e78827055637e415f87cd0a861c1c44a87eb0fae0cf42b78a930406286219eca8d16322c2c385820905be1fa4122833d01de0dba1e7c32500320f3c2668469099d13361e7832500320aac383889511260afc26884cd099f152433e44cd899e1332268c56b1b1d133e26f87eb0fae1fec54a8b111cde4df4104824501de451c1b7c10b06de16da266c7fb16390f3e192801905561bfc1e78469099a1fda234d03d1f510f3e26783cf0e0e227c4038468899f1c1c44a887510c61c9440b87f688d304542f443cf8e0e225443a88630e4a205c58e4325879e11a400c871b05560c943838d61112a224c4198df90cee00641e7832508d22a3454784c71ffa1ba41ef82bf1eba2a1c54b85af242d11a61e780190dfe11a41b984cd840e1cf2234c3cf00321c6c1558707112a227c43d88070cea1f7c58e8b3b0c0e35921e7c3cf0dfe08321e7c0190e360aac1e7846916aa19d484490a888d3148c29684690cea2d12234c71b00ba1a0c0828bc2879f006438d82ab1ac24ddc3ef437987be1ad21b9cf2716750d069a9881c80330dcc1a08019079e0aac3758378879f00641a08abd040629021bcc703112a224c44f87eb0fc2201c80f87f886e70dcc1a0801906f217e441043798dd60aac38188950fd6224c3f0889f100e1fe21b9c019177e00641a0820b15790d0637582ab06821c0c44a889f0fae201c30f434186ce00645d9834103aa4a448468095092648242d39063079e0de21a0c0190dd60aac5dc85230e0202549bb8ba9098e0d0208fd16306a64de406540f18f52481c2b68c228033047c07886eb00320aac381889f100e0dcc28c85a7222606ec0e784cc86e7146434883098dfe0acc30e43078a5a149460b411f8dfe047c375801905561c0c44a87d72536041416e81d50b16224c3f091130b4a15fc2c1858112d20cdc0468dab0a6a032c08d81350d5a0c249378031056e0a8c1b98fdd1c7a34dc6e08dcb0cae369a0f4c0db00cd047e07881e90b9a1bac00c82ab0e06227c40388950fae1bfc16e929b0c3e0afc74082b30a820c1c19b846920a23dac08f856f09ca37ac53a820315ed047e08f8b7d170610445b644698dd61c0c44a87d72536173438d85df099e083c08f8b7d170624dc5b6430781e200641558e810dd61c0c44987e1112a1f5c94d81e90b9a226c43788330e361bfc8e68677066e0c1c26783df08d23ff43a68ae4899f177c7b085a909ce3caa183c11f153d08361fe811525223db436984d7092605fc6d591811a9e1ce2100c4cb1df107a615580f10dd61c0c44a87d7253604141f1411f8dd61c0c44a87d72536011c16e88930fc21fac3e7836b0aee409440a830701e607a410684e1021503c6155811f040203c4319812da11a04b2266c1df0a6a38fa096c7db02590a6e2bf83f884031bfc14d86eb00320aac38188950fae4a6c0828201113e201c30f84d103aa0d840c292131b550a6e00c829b0dd60aac381889f100e22543eb861f057e134214dc019055608063758bc700961c0c44a8875239e16b433a88930fc21fac3eb871b05ba4a6c10091cd1e56138c749829b099a133c895411f8dd60aac38188950fae1bfc19b937709f6047c15580f10d56080c33744fb8dfe0cdc37582ab0e0622543eb84fb023f35f408f44fba6ee006415582bf0c0a1346375870311261f841bb87cf06d62054502437793ee080c51543178a620f6c2d042fd85fa3dbc60a42fd8a4a01720a7c3db07f1047e29884fb02a6053c26b81cf0269009e3ac831680330064013811f0152075484682ab0dd622fc38088950e363a04948836705ba16942bf8bad111216bc51f81b984062aea08fc0a925220d9c55882031469009e1558019004e1cfc0ea9208804f1bac08f40199046006438d82ab0dfe13442a0802703722adc33b86eb04061f120dcc6ff06ce025441d81892426357a013c4d1004e1b8415586eb1046006438d8377037219dc17e8fc915650bf633b86eb0e02224c41e889b10de131c3148aaf1d020bf455d437780320aac3758701112a20ec3f587d7173e1c6c94d804700a60afc2a38ab116ce451c8e8867706ee03bc726810b0ad616de8a5877e89a3))))) (q (q (q (ReplayFast.packedGroup 6 0x418c81881bf04c502461058207118d00967b981130b82445c343936925d24bfc23e802501222eec1298645077d094e37187c90d6502462e08253012100969b4847d0b821a1c97f91170cda0094048c36701221e0a1dfc6d3077d191e2918e7087b31e5c32383d88f5302d405983948f4317fc91f479b8c9201723cbc497115d1e2621887808f0b00fc033938501ae3b921ebc1a9035635a20e3c3d7038d1afe1b58aa08877115421d8dce857b220c15e86ac888f007422343f1854e409a115c22b1b3e409a1d8c05500b636fa0f9d157247e1cd20eac5890e69043e96891c1204d04060ea9335203e1bec37086bf0b7607cc0468d79208613bc1d886dd02021d1204ec64b25ee02741f8810e8cb722dc32d477f8dc21bec34491d306161cd489e8393071647e425687018ab616222edc6e90dce305a107c20f20a2176a361c22722ba06821f7c3ef080213ba35eca790ade297a336c6fd25d22eec4b3456d8cda295c2b68a6a8cdb15ac4224621946a15bc51d45cf840e173a30fc20b0baf081c2e345cf8416282225ec51d07cd120e2b684c70a3a34ca0d1c1a30bad0f9e26386ed2555068e35e81a310d104be09786c2869302344b443078e024da215cc4830cd9078e18385ce834720e4304409181220d2200dc01b005a10149954131872604c2089c3150225058e36986d707cd044e18780190b9a058c08985cd0dfe0c3c00c816322264994344937b0e1641bc92e861f0ca248ac23191d320861b441ff84bc82c70c3c00c926520de49740b18361206236a415c86cb232216740f192110345058e0f2922b254d044e79e81d50152423488983612062058c08986210d9e1b2c12d808d1c6a04aa310c48f0926062c23e837886631b8c269862108fe1f2472889f102ca0cc497f872d055d151e1b08e9f0a8d0c3e3a7830e8eef134c3b9416382c604340c247738b0a4d022e2c36503164bb40868b7e861f411c18a81d3061d11362e2844d1d0d17160cb819b1d5d0c3e3b9838722260c3c0b8808d0b891a8e2c286a325790c3e2e68773061e0d9437f83a90e5633a46548f5305ae0d946d4872b075219748c984ad19c212242ca861719c51dce1b2839707761dcc03c808d0eed1d8610387608eef1cac6d487390e6e12d415486a70196488499e8cb3198a33cc0da81b11a2e326465180df0f7d1dce1b2830f03164bb40868773057e36a439c81b113711dce6d491d284b70b1c336825b0069044e08992328eb30234247454788fe1952254c66d0cd625842a341ed83da2c0a1f3c4a90b39087609583e6824749cc344821d25fe1b5c368812323a5187e92e85a70c3e0dec36887368e9f1d3c155414d829a0172126c24d01951afe32086fb02561cd497085810eed10661c584188d6717042b44549a5d243742a445c583ba03a21c4cbc30d661afc99642eb8dda0e22099c2eb0265098e2e282628eaf1b5c3c4465f896a197a1fcd11307f11d3685687b48d0b1c74342473f87061eda39ec1970f090ef60ee83bc86470c8c6b0472385ba0b7c506470b8a922eec97447019fbe0bd2360c9e511591ad67af8ea68acb01ec03f85648d573fd400b467d856e0eba338cc190f3519be263921688331a249704349803a046487b426385d210620dfc6fd069209842a78263019206fa318c1db0f4218c232bc93903b118fe6e2823b1e8918de04c8c5f1a0e10f46894629839e077c095461fa5be1d5a30bc4630a81184624f87728c0b4b7c86346038c46478415541338df604ca2f9c16d08ce01722e3ca030ade27f22dfcaf90cea2bd22c9c0790b2516de2b181fb0b31164e1e7826d127d15de353857688431a3c32284208aff0e4c3bb4133872604cc197457781d214d22a4c6890df2492c1dfc5c1077d151e23c80ca8a7340340654531848a496c951880c88431be495e87370c2e06dc210451fa4b2099228dc385143d145637582e324ed11a67168c0e845308a4234931689f7146c59f41f5845243740fa859c89d71d8453c8a690a36297a273c68922e619ac36884a8869f19dc1a744e588220eda271c62322ee0aaa254c4cf09520f4e34483d323a513861b58aac89a31c7c38d8b94899f153c82c8736899b161c95443d3a2d21cd207ec03d01f90ec61e983b0897b04ac33644b78dd21b9c60e44578b5617ca041c57701063eba225c2e306d649ba1f9c56f1719020e121815501050dce1f9849286470c8c1b941f38b8e07cc22544519baa3e1c21e8f82889f26444d489d90a3626fa226c19f1dad112e23e8670887f440421f4415889a105422b844b08a23762226c415089e11342228df2889f377c2298f90888f00c42024415882a113c22384491bed113e6f7844f1f490bd634382f488b716fc2ef4325864a116a234d0dd057a1f9a20dc41b1b21116e7b58f771b89106e78a843d1e3110567c98f8f08aa376a1e7d3130f2e3c321bcc05108090b2614880d9046a019616490db00c90dbe30182a482db05b42c9429b897a0a6c25b8dc2864b0c946e184391b7d0c96220905a862f455c91f8eba85f318fc956429b9f3e10c46de420d910e219c1f285d70d8247ea0b0c3db0b49029e32086fb22260e44053414f90c621d485b91670a71046e3748efa8033006408d89150032046c5ab814f0fca15ac08a8b5123ea0ff45ae805304162a620a7c11b00322d2437482ab16ae) (ReplayFast.packedGroup 6 0x16540728f0700d60b8c05b83cd084a117c78f8db90bf61d943b387d1105a22ac2e4822286df020478d8d91067a38ac0718edf1e3216540728f0700d60b8c1ef836f0f0a1d9c41685c90f2e3c8478b83d51fbe45642ff846a81030fcc71580811e2a364478c849905c6033491385ea87eb0cf471543f381023c5478c80e501fa3c640408f1509320b8c066922686df364478a82e3019a00fc033875d0ece42644168f1901c63b7c0728f070932016c17180cd1326130478b858b01623b24039818f1006004600882239e221ccc79040bb84461d9a040c06b05c63c6405b8cb712123c4c05d8f1f010238ac0728d911b723c1c8d38765034a21c478b90190bc61d3c31d408180d62424040427193263c5a040c081092502ee230836f22ad01ae0358f1d016602d405b8f190b223b7c1a88e2b01ce3c1c13880b3016a02dc78c85911dbe0d447158d9109360b8c06690b1110901ae78e806b017638aa1c1c1371d2d0d0e17190990bd501ae0358f151e3a039478c834301fb36446d780fc86871d9c41682e31e32126c1c1406b9e3a01ac1a140bb9b223c6424d82e3019a45fc17185ea80d73c6424d82e307e620a484c806b1e0e039405d8e2a80d70a541718d9100d617ec78f406b9e423c6400a806b1e250fce1718f190707033425d43439e323c7424d833d1c5603940718f070686364476f8f1905c6033402a8829104a4264006800300cd0d0e1718c7d1e310cf66c8803905c603348b742e39e3202dc21782e31e36111421c8f1322763c52171c41b016e0b8c8db8f1285c73c640dfc4491b2103c63998f10817717ac6c840838de63aec8b4873680c72094237405f810603c405d82f700be0cf400c80630c9206fa078c05f00c603c4101862081e3018c10180f082cb0b8c1a140f1817603c4171833d00c60594910877b068709142d7875b1d6a0862078c06304ce0cf415f820301e10cf60318267067a1ed40f2433d8686018a05dc0bb00c6080c3a240bb8176188c18f8ee9067902ee05d80831dda0cf21a1c2030ad90cf603181bf84061af205dc0bb037e1dec7408082837f018c13380bb0ada1ed40f2820b00be1b9c38188950fd606fc21a83f3067a22dc25241bf8dce1c0c44a87eb0fae018c1338391017615b43da81e5037e1bfc02f8621222603c43f484a5020a0acc1b48e7925c2161c29a84eb0a820234821848f04da40843ee42cb8cb6451a05dc20300c5020e03182670c3e3d4c2b785b480bf0b2c041806304ce1ed405d87251a12094415583a122260c3c1f987f707ea1bac17182451b9a1a8c28d87eb10ea017c1a1858702aa14e219ec0630e4a1b9c381889510ea4a2c031820b07e90b2e684808300c6099c3da80bb06ca36a47e39327067a0fec1c182ca87f7020c99380bb00c60c3c1f987f70a960b8c3818251059622541fa83690fd64b5219ec251055502ee684833d255e02ea1facc310ade303219ec20b00c50b2e20f8737099a103a0b2ca770ade2972078ca290ade2892041c33d1a1203c2031c0630742020a031c2cb01060fd46fc816500c60c3c07842cb87ea020c7f8927b0d9a1dcc26682cb25f90fce1f98b8087eb020c2e382071a121fd20c4c18904863922041c31501050cf6103856c85130a24818412f8e0e244c2ba889e8177303c2b78c32810705943df85d70fea180c0b285d70fea1efc2a987b50f360b7c04183f507f6410c635932b0e2e1edc00c8deb098a13343b983f6810705943df80bb0aa61ed43cd874b0e0e22543f580830df605942a987b50f7e175c3fa879b05be1d2c74087171226041437081e50722133c3db8deb098a4c9c0d0881f1af213bc09785b681070cf404180188f7f2b742b78afa8f6b151c15f4745942615bc50c41658dbe1cac1b381650c921d120b2c36702ca1d162eb87f48e2f2bdc2b78ad882cb1ed41b3855306c247842a785e11d020acc6ca840104fa470436b9327080605946018717090e0e7c3a247b795f215bc56d47b586ce1ed475287f48f6b0d9c30f479b953e15bc55247838a3a27aa38bc56709b74bcc26d46f588f2123a359c19303323b0a33cc2dd0609181e1b582868aeb201c30342878aea04143f487d50fae424c4008287228d15d604a8367241206240dd8574887f0c5454182031609105621f84148cdb1e6c6fa41038dae1b6408144f389e610121bfcf7b1b9610f47b8424b86fe092a30dcf950ad329fc297c203160114ae37a8716894b4b8c3aa447d8c9210ca053c519014d0fa62958ac3077e37e45e942198cee08621dfc5cd00b9028629786e30b4e02840be872a846f104411b424181da32f211ccdbb1e2208e47ac4237877e09046f482371b2d090612082351e5d0efe7a78db304723c22131c0d700d909866e18f191ed23dec118928484b3037c260425380b601dc24f8810845f0a441178e5c844720b43c440539ff246dc24440258e9e009404886fd00a506fe15f826081230c3c00c4053804a1b8c02984d3208e4a1c3e480190446014c9438025208e006426987c90db20fa4252812e80a706fc36b85a90122186c25284ff07be014c28c802504a619e498d42538a3234d485b900e81234a641b38090837f444c0df87c902261b8c111c56907da204c24981810e5506fe01286e30db63e14889811304b2088c1298ed5037d094e8e19114837f3e1488982590dc6)) (q (ReplayFast.packedGroup 6 0x414432183cd022e1502005cfdf203224b423085f680030004715818101f9000600080e31e2636440058edf1e3200442d385a51212106a005c0e31e2600040b781cb03b63b241c18d91019e01540388f1900163c7c009800d0932125c78a8f1708be3f7a009cd91019e45b2006c1970f0e1e4c42e907b245a0a341ba82f706720e54788400b80721154002c5eb019e4282000cf19001a3c6c00085951dbe04dc8898e971e32003478d80051e2a141c0058d90800b034478c80451e2600040068f1b0b2a3b7c0368f1d03560144001845f0962449c37c8012800301b478e80451e26003478c80d10006001409b8e970002127424c84971e423c5478b845f00fe02fc78f806b1b721c6434682ab14f100060368f1d000a06ac0228f1300a2003478d80d1000600042838f15079a117c8ac86f92226004e352810d0c31000600280131e2a00040cb8152802701b478e81ab1e32000c2588d912226036c065828d04ee054a000c00d1e363c64068842f0002004c3ae81e91b21004e83b8787082e004c09240059b223c6476f800d01a210bc0088e2b000a0542008c0df02fd00166c8806d1e3a003478d8f1901a210bc0ba8ec9031e43c43d287a30f5642643ca882d04d200140ac85431fe60042036c00d1e363c640688d9100da02ac76f406d80da0e0a055c42f0d82163a036cf19001a3c6c068842f033e14146c8806d0f0e02ac0928edf000a0882036c42f00d902ae3c3876902a501b606d849b0b1a4442022c00d1e363c640228f1d0b1a126c6c893850ece20b4457404da70a3642022c0451dbe3c640bd8d90808b0f7c0068f1b1e32034408a8cb70b2a011474b81b51b22119423593851fe61d743b18543101245843d383d91fa602ac78b844f1d920f5480c855b0a1e3f9c715804d09dd01160c88f19001a3c6c2ca811521e21e943d19095210e1e543b58921008a3c5471584b102ea3b24079907b02ae4c7c7e985430b1206dc788821306d609aa006cf1901a210bc28c814502763b7c6c88e9700da3c5422e84611e263c7c9c2875d1012064c78e80ab001a3b220c9d3850ece20b42c8849b115d02ae25880b10362329478b400da70a1d7c405875d0f0e444c78a819100aa037c0018cb900e6140c83d86f10156003442e8f1d093a3c841a58f1105f60c0c1e383c921c902ae9c2875d0f0e41ec3b3882d007e000c14680ab03263c4412c85911e3a12c439d419386e20702036c1451dbe364478c80df01a210bc0c9846300da1db40df917d1c5506fe6c881451dbe04ec74b81911e32037c06883010a1a3c740c98463037e3b24039842f01e63c7c1ef850b0a2214fc28c811519723724131875d20ee1e1c83d803d03ee121c78b41f780be0f2c8af88050bca0b94955875113de297a036cd912132372403641bf9b22034421780b103623c5c0df90990bd605d471541bfa226000c4148253051a032c25a8fef1e41064e09d8e97028a3b7c78c8d910602143478e8499080e037c0688cb91e26119c01f93850786468c311875d0ebe42643c381931d9202c424441938602142c288819100aa037c03980f320f61d0c17285b311121e7c3f188a7060905fe01c916e82f705ec0c940d182fe03440a28ede81a336440688f131e3206fc7898f19270a1d9c41680d70f023c547ef82708327349471540d181a205fe08a8f1b1fa61872068c11501a2106c02e854102bb19246fd40d1a226043408a805121aa0f340bf8ec9006a158c0688df904fa00547908f1b02ba09f478d8003196e008c06280c905460a9c176918b1e0a3c44295833b0e961a043a3415d9b223c1c1618767105a43fc78c40d1822a014486a8df902fe3b24484813b028a3c742268d911d2e3b7c06b815d0ec61dbc06b805500e6000c65b827d01a20b0c00a8e2b1e0e3c84243802309460a343bc417f82ea3142005cd4700163fac76f850302a705bc76440ff9dbe05fc07eccb70e5503ee1bd86ae81e31264042c0d521620212040c13f1d2d01ae24e849b1e42144c78e4003800601aa031c8530971000e82180031b2100463058f14800703c476f8f19016e018c74b819100063c6c2ca800b1e2a0f34212845f01021d8c3d38d428017141c180400381e23b7c0318e97032201540018f19019a242478a849907ea039478380fd21320a3c78281f7002201dc0398f171d9203fc005401181e23b7c4848f1507ea0394783805500c63a5c0c88f19093203f484c80fb002103f607e8f1881f703c476f89091e2a0fd40728f071e32126402a88030eba03f2031c05501e23b7c00182e31e320334059831d01f604d478882e900c6394c0a9803b1212019c78a875d09320fd4072800b1e0e3c5c03b880280c7000c05980fb026a0ba418e8f1101e23b7c78c813b25a63c6c78b8077092e064c78c90f100c61e94783834301ca38aa078c0b7016a02cc1a883f481c736446928f188103364417185eb04c638ac0728db88007020478d8d91067a38ac0718edf1e3216540728f0700aa0b8c06682231e2a12640788f21052a17243c68825000600ec42e8e53031e05d476440f19e32088c78a8499067a38ac0408f1b1b22038c76f80e51e0e01ac171836f04d2000c078806380aa200c031436f9e32088c78a8499067a38ac0408f1b1b22038c76f8767105a11ba111c36f1e26020478d8d91067a38ac0718edf1e32) (ReplayFast.packedGroup 6 0xcb404841659eaa0172048c51900be05bc08a850107be05a433882ab07fa059402e8091216e082c29283a110d62b8434e8bae82df40f402f41698a5a148c81e83e882cb0ff476d415d89a647d4243856682b702d499f8053052e0d240acd37b24ca118c072849282af160c9cd893882a714d40658737054e1ab20a8c2a907e1051618f8702827749d47e5805e826f3bb429b805f08fa1924740853f01fe083c0b680ff0c9214641ef91fd1b2a16a436887130276051474086df02a228745098137097905460a286490a321bc416e8151042a296c3428a5510b237e4512816513f9054654083e714b9051681682ce827728d45078a41098e3ff438d88390d8d04de818872282670f44279411f8102079207ec61501f9045e0cb931e80131a6c004410d8e360d3a03ec07d0b25042e0ed865e82030d9c08f40ff80ba019c07f8a33066a03f207fc0671bf227ec07f8a231d023a947768649149a1a245088165149d03fe816806681fb057402e406781fe019c524801300b9019e2c58a4914a20404085805d25ea0ff452686e70e06225444987d70d8a03f45118081148e019c1f4410b94a2040452480991486017c29487071ac2225444f87eb100e01745288a330dc237e4740903113f6293451186770dce293c25280870d120da49708a108203180c02e40ff9a120172060c03d018208ba07ed1e9242d03ee2d783e681f330d45ac40f1a67a3682077c369086d038e3688d8481bf0fac099878a81b71ab4970839306a503568e98ef324c90346376862f1b31033e81886cb095103363708ff0817f02fc6fc80ba817f3cec55240bb971a081c514408f9536138455f4007819e488c003405388561242013c5bb25ed008e125830e8027004c37d80be8027008c01386490b4e004c2d28161266a25a42c086e10e56014c49c8e812226162c15e808f0cf61ab418c80e524520cdc00c8001087e05e42f780ba811f3a0401382bd0026008c2d293350c92023c2d3858100a624e4889858b017e1cc439686ad03b20cdc00c80011eea09847b88dcb06fe184205fc0230b4a004c99a8969127216040b09113017e1ab439b831901ca48a205fc0130046169499a89691272444c055c08d0a69023e74a8fdc809b296c1018ad8804f008c99a89390b4a444c0098026805f2b3c1018a508047008c324853d23fd008e0f081cf03be3a0400980230b3e00bc354864b22ae023c9708019057a0cdc21f8325000201341188a50811f077c0e78023005e1ab40f083db245100be8898534804707841fc401389d2004c01186290d59008e370872b0b7639ac00986e1076616ec9849020802749942dd93090dc21cac009828101ca008a009c5bb261213a437a80131272032a009c48f08fe16942d3849312120ff493285bb1b0a4c24370872b09d2194c2c580b3019a0b5416b8e8106161a249318ea5206213f40808e43005e48ac19b81350762004c2e980bb011e0a7c055408f811e3d6a05dcf571b7e3bbc3598d3681571ff425385ef2529023e14e8f7b1d623dc476c849905fe1cf2042c40509250206040816720621ca4367835881030d84042847f011e0d34040872b0d9e3e0471a825707b9023e2af834c810b40c4366865481030d7c6cd808102d21cac021828b0506023c00b86ac8103366c1af855f08ee1cac1af86cf008638d49778359071e023c1af828a80db283c3178b1e80d7114421d8f7f08863742033c6e907fa138c323846d2009016e108800080a30d9c04a81890ba901364ea8dca808b14d48ea40418dc21562001d38b000637e456a403b8b5e086201cc2ab06d9000e1018a5680033644009842f0002394c01d8f1901b6019c3b3882d000609c2009cf1900063c5c0098f13078a364406d8449077e20c2009c013079a1094828801309624afa009cd9108360004729803b00063c5c78a849f1e32036c641400d82161c3445d400b9156200c3e5400581764e12001c00500723b7c0018f1d032a3c64009800380063c5401c8edf001a00047298fdf001610bc23090191d92364430685430bee3fe2009c0391dbe037c78e80410089000e00080391dbe01ac764818f00e601340288f1900263c4c03f80031ace06141b0805b051a032c0db8f1105420a6479086670a9d016e218849900b62202035ccb70811013678c80391dbe037c02640519e3200e476f80df095a013678e8041032a01162c881c28083004c78987a52132013201cc0131e26003403f80031e32364402a80db270a1d743c9803900823c5425583d51fbe118478f813f1d2e011406580bf0b3606340d48f1d1d92435c788849b0eea0a8414c83751e42199c0ad85430909011603f800d1e32010478a84ab20323f7c230813f1d2e004c7898d91270a42640628f191b22036c02a8003008a3c440ce932500d60ffc18d8f04808b0ad407d404180263c4c6c893850ece20b406d80130f123c4a01cc0011ca603b40404013890e00160028e2a801b001471584871e2603fc0008e531e36003476480ef031e087c78c401181de206c890400d800a4b047154005801a3c6c78c80011ca601040028f17092e02142298d90800b004407c8d910002394c02080048023003478d8f190002394c0208f15087203c2006c0011ca601046c880051e3236446928f1301aa10bc20d845501f20f3478f849522fa1dc441684bf0b16))) (q (q (ReplayFast.packedGroup 6 0x2a8a04bc097176a081c51c40978e3e0c54925809702262d3c613879114d9025e925874f0df6026c02f8097013e028c2948d61200e2bb433b8c2881472b4c1058bfe813f474c9328369056e1d541d786e7031d026e1c886fb22261904240933f02b6032a04bcc2304162baa03bc0770c963614250915126f637c203bcdf9158a080c07f407380ee37e403b805d00e60064846816880ef407c5008aed00eb080c53640738dfe048420c81f502260cdc5a78c2700b629b2038c5850b0e0c62037c5850755018e5a5805b14d1014602881cd02e1014616b83bc806f07740a94035820a1a0a011c10500a1005e01a8017006e225401181450dd2237410389b2806b005c01b8895004605143738e8104f1008e01a88cb002e00dc44a86eb0e06188c9bd8022806b008c00b8037112a16c401a403780c600dc3f5802300de327404f406f80c61fac4958207119d018e7b98037862a018c01b806f1206081446c406f806e082c03b8073108e168c48387eb004624ac2a388f880c7008c08f901f00e100de423802300e601dc4ce85a3023e2702011c023002e0aac0318037239d018e037889500c501be42387eb004601cc03b806f0416020448b89c50ab2168c37189a2806f21dc44b80368047005c01183970032018c44a889f0fd621d4403809704f2026c1b4838b00de01d433d903e8137025c13c8063112a21d43f5801700460e5c00c809b00de1ebc03a409b8146005c011839700321bec0098e79014a047203ac07700ea026a051c09704f2018c44a88750fd6005c0118397003201dc03a89e3013e16bc1c587af0cc1025e03188950fd6005c01183970032413c1c58e81013d00d62a482788047008c01a80171a12028c187892f11d21bac04b82030c464d1c48740a3802e0c7c0118035048e109c0b792bb04f1025e3818016804700d444a809700461fac05180ab002e0c3c3f58875239e091c03740ab802e3a6c18740a38102027a011c89510ea211c3f580170046027c8e7806f048e0c3a04fc92b12a901c642387eb00e601dc04f892b00e1027e3f5892b1295008e00b802306ba01cc03b89c10b4641144ce409793f2025c44a409b8b5e198204bc7eb019a24ac47c8203119d01c62d1895080df24ac4ac4035806a37e4469820311f9018e00b82ab006f05bc383403592da081c4694017806e065c031803706ce005c0388075012a37e44f4806f139200d44258879239e27cc12a8c711f9101be04a806f02ce4044350860f0b7a072c23b824c80c700dc00b895d12561fc4426803500a6272201ac03700e601dc2d19377134d005e01b89d7002e2724031884f0fe6070401b803515a224f2031c073217a26f200bc0370216005c01b897700c6247449581a90fd6041440085e8806b00dc4eb806f00c6247404b895d0136017c2b589c9012a349c23d81670232044401a409b806e01dc03a81bd13e6358c6fc89e8812f00dc00b860712ed018e0df8037802e026c81692010dbe025c051809f00de01cc03a86f3033e432c05880ab1ad23aec590819d1da603943d486b5006e3b0434484851da2150c2c880630af503961c980e4833b199c26740e580de032c17b807300ea16f4766835101ca0c4c1888612815702c40cf92010de61b7c0398075033a070c81391d301560ccc76640ab8b7a01bc0e385870155071e8e18f5f1fb9070e0589201033e06742de81b721961bcc03781ad811a054a0ced0cb0de61b7c2678667204e06dc38091f88163067c37992010dbe02c426786671d76409c0d691f88163067c0e180b11ad22c840d7819d0729067e90086df033e10240e392010de601cc03b80751d9e133c15681f900ee01cc03a8ecf24021bcc34484ce838f4804379807300ee01d40e38ecf23a6133a0e3d201033e070e36f8408833f1bcc36f807700e201d4719860f099e067c6b490270a12315c157419f8de601c403b80751c66133c30786df23f20ab40d781ad0d120b820cec07100ea0ccc718409ba40240ac1b080a9013601cc03b890311f224ac3f8884d0b46014c483409b8416080c00988e8802f005c211819d0136005c0ed82d326fe16920cec8f7123a342410289e8832f06fc48e4017802e065c0cf819d12ba0e0404dc8f70406026c48e419d80ee01cc00b8197033e272482389a70b46067442741c1925625720dfc20311ed06a68df892a833f3a3c03783350a7e14dc0cf89ab12fe2654263857d12a224ac3f688350c1234244e0419f80de0cd4747853f0a6e067c42787f3125615f40cf8849108220d44a5894f128a13242b986090f06255417c8278833f01cc03b85a31f56263a0cec7f31255042e040895c802f4abc00b895d12561fbc43c8d0913d2473c12889f2802f0d741c0847502ce195447089d1099a0d5c39b80170216199c2394197a55e275a0b2c24702c900d601a82ef26e9065622d8226832716e4210418f8a5230020c4c1c9001d061636f86f3038d05fe38e820082f71bb43788a1c82eb081c0ba417986f6165a0b7c165074e029e00c80a702cb02440b283090c6505963b08091812205bc0b2409182ca041404882ab0ce20e2433a85190d220bf20b7d04503020dca0b2c51901220aac0bc816f0d0619c40b28f4307be14020bcc52d0a461a0c1f4417584062b8a0b7c51907fa14020b4c6fb06be400c1c590011cf606c435587368123) (ReplayFast.packedGroup 6 0x178c5cb86491d4a03bc774923f163213945cf402f8c9200ae03080071a1200640888e810192004c015804d00c600ec1b48061002634242f083df0f66044474080070192017c017806b10663ff40368b19151a01f459e406d8422000419b81851f3613941018ac080d700bc031804d0dda00ec1b48061000e342400c85e107be1ecc0888e8101921f8c4008819107e01ac814808f1bf637d40c28f9b0292026458b8b1900da10443c184590b223bfa04cc39b179e0adc11b8a8a811f2a6c5e78b2280d721b43f18063009a1bb401d836900c2001c6848019002640a45ab85af16b2004c7cd8b2b1d4a19ec068402f80c601840038d09003217841ef8e810026032402f802f1bea03f415f8098809b018c01d836900c2001c6848019002617841ef81111d02032402f843f1bea146402687e3100201ac09b8a7480d701ac58f8bcf152d01ae378806b021619e2035c5fd073501364198ffd0099018e740806314ca080c57240639a12001c740811100c200640318f9b0f660614009803b06d2032402f806b142a299c4ff8a371d4a0b742d7867b04320afc513406b80d62c6c5478b4900fb0aec33b828480d70fa43178211076e03c421e8f3680c70cdc031403b80fa020400980c9000e3a040888d0900c20064015807d0bc20f7c3d9805f00d600bc6fa902701fa19ec047809914ca299c4ff8a27146e1c8c01d4099859e004c09b817b098e2c3c53b86ef14e9023e0098a15026e2862035c0190056150c02f808f1bf637d40c28f9b1ad2051c2b8814901f2027403586b7013203ec0578b0b150e494458640fb96922cc43848b3c815f0b7c10180ae8133080c54b406b80be026407d810306d601aa07dc2031595026616e811909ca026408e80ff01f62db208ec36b0ce6364c770860d1ca904661f4862f04061afc791409d813a06e416e877d0232080c559411989ca2e7407d8b96813b2c5c0368b1f1636104404e40f981f2042c1018a88821708440dc40f99ad215c402f80f902162c2c5898b090e122c32085c2110207080c55440ff96f22c545c384e5172503e602f80f904062b345738b0309ca2a6207cc2df0e3e080c057821106d601ac56540af951a482c07d8a8e811f006419b82390406023a015c5191bea0cdc275802b000101f668481110192004c2ee86d122a21cdc39c86971fea162416c81b1135e01f428c871109d501f603080071a1200642f083df02223a0400980c900be177488986d122a21cdc39c86971fea162416c81b5135e00bc6fd8711028e040c201402f887e29a45108a5f150a0b7438d80fa805710fc07c821109f62d2a003ceed0216018437d8119099e00bc0a2811d00260e4406482b30c3a3a04015807d03e6001c0ca8143079e03fa003c14500260e4406482b30c3a3a0408e802b029a02340a2801307220324159861d1d020474015814d016e1bec01784010bb2018408c84cf00fa1ab40f9857702b6018437d84cf04da1b8436e872b091e16640be8c6d03f61ce41888dc50c7e38ec192803d000d01f60a680b707221bec37086a70632431c39a848f09261d5c094402b8056089c39f80af00f9056e698848e823b1b64889811c829b0e4406581710e4e49720a2c6fb1d0203241c886e101720e4c73c8587036a1b0c19786d9023b0fbc2ef402f8df604443d9802f00730e4c9ce402f87220acc08c811d0d52018400986fb099e3a040f980c90c3a017c35890c7082a18dc1f4802f00720aac7a08e4704de3d2208ed15122261e7208cc0130df601848aa8e7b07160294970853501023fd2088d3171d0207ba085c01301920acc2a040fd8026000c09b8a5281df4c5c08740c987fa12241fe80c900c23db42698c6d232634c2064c6d307fa3db2053c7370c6a1a9c1dd4061993a16ec2ef8d090d123a944d68e810616004c3bf9019014e3eb4009823f066e121c30e80011b8a38ec8c68f7d1ed60c9403040a78d123a94009823f0a81024606280c9070a1a5c9524027804e0c7c3838091048e05ba013c027063e05943834027828a1b9c374831f0e0e1bfc013861d249614ec2ed4027863e1c1c0538419028a1b9c372802703c64ddc1834027828a0c7c38380a70dce1ba4013924b14ca081c25b40918df64cfc28c80a70d1249cc8e986ad06f6169a00bc52701220832005c0170015039600b88028093005c02440ad802e02b2071c0170e91037e00b9054819b004c328406380c610fa058c173257d02ae9008a00814706bc0d88d6881431c3c14d409f8de64afc34786430b850276000870f1e5d02461f286bb0e42068a039c03500e6017477e8c2b040e29c2039c01300e602445f08e810cda3a94324937b17ba1a546f3853726f62f7c2d7866d0a3203f404c8bc500be0ccc59483e905ba131c1f3827507be468456240918c9618e40718013091a02440c9864d087e2bcc61685af013a017c04b82bf1715025e33b82df0a6102463258013032601dc99e8f9b087e29c419b805b16a501de325931722a207bc06f407385662f8419a80fc806b00d4684807300ba1d3c1d081d3061e29b45a78e2911261f841018aed2496057c1b18c2701de2e22039c013029900d6039807700ba1d3c04b924b01222e2425b82df006a4cb2048c113072202848228ed506e61d3c04f885524ca368c0488485122604144094097812e2e2404fc20b062a)) (q (ReplayFast.packedGroup 6 0x1b7c37187a101a6310c62e87410a81034e02e86df0dc6049c2a085a5027e325421e8c9081a333dc67c843d18a5033e0218cd3189a069466840bd896644fa04dc0430d5a1ac437087290dbe1b8c05e809b015e1804066d263050601f204dc0430d5a19ec35886230dc21b7c0668651085e033c04d843f0dda16ac9328a85029e21b422b85f105d6143468a8cd50522082c3e940cf8dc21b7c371803b14fd0336021838c817b010c356868f0dbe1b8c05e803b14d102f60218729015e498c14186e102e9027628c85a1013902e60218cd701c23132059cd4b191902be057823b058102be0218c4d046232d2025c043199e33ac65580d318e900f601e804b18a5029e7ef8c5123da1222050c6c90d9e43ea04ec6e10dbe1b8c27587ad040e18cc60f409b8dc600ea037ccaf198633c406b829d00dd010e02180878dbe1b84371807d8076186a037c1e7046233ea02ec06f005e0172037c07d00ba001c043806f0069023e08a874c810f017403e8acf00264a44740809901920d8421f8bf30006017c5bd85af012d01f66fc805c80df026402e40638076303c90085b48077018c01a800f00061a248e98735036e00ec91592648077000c03180350d121cd48e981b724e63b8c1b0803b02ce107c065926500de05da01dc063006a0d8400186890e6a474c0db9273007640c493280cf011a1b2c073859d0466061a031c3150076018c20c800323a60e4c344873507221a240fc84ad00cf047c2c44063862a003c01d805f004e225415f8007008e21ec1d686b900ce16fc294806300ef19d42e74063863e2a9c57f8063209e1a3c1b4867d0d59018e013889315fa16bc0318ae280cf082c33b820314f9011e3dd820b0d1500ee001804700760e443208003267e0402023d33f0dfe00d493980108077444c1c8864100064cfc37f84f7019600ae029809b069210649bd870b0199004634486a90d5a055c0a981790b4e15240ac80cc80071bcc37c801100061b44344866b0d5211e498480cd24e61512008c6c91f921bcc37c86fb000600440298035180a00ac21f808f211e1b942e8803b00ba011c1f2862710c20b7448a8b4b09062d4a023cb5f183e0b7428e848b21c500ee8468002806b003c00c402b8026000a008c00300261bcc9cb86fb0006044c09686fb001e044c00c8b3b00761b943828895113e1fac40380111702019c2da401186d6021c1438ad680071bec37c86e500ee00ac0078019022600d4001803b0e0a2254449889d0fae211c3f0885b013a2cec6058bf72536011c03e8bff0ae6329c85e817f0996210c00885ed139900d637d802b0226003c00c807700be1be437286d1006a1c74264809d0e0a2254449889f1066211c3f0880709da1a24335846d0aae15440cd857121660da40508c2f16aa272c60a8bb71e6640a46128d810af20e6c10b80dd04e6037a050cfab168a2ec41a282dd1a5649ba04ec02b0df6003c048c099003100d637d800f0032026437d800f003201f401a86f90da21b2473b8c23184e30445da8b4f0822167442190310486409421640678da21b54033408f8b5616bc61c407d8da21b4c97f872d13e1019e8ed872f18ed00ae03e802b0de6297c6fc820315b900ae03e86f30df210fc03b86fb0dca1b4c04780991bf2134401586230c96024416e809d14f229a45058a8500ce28c426385af021a1a14871846d14e215c42b0409d813a080c574409d813a080c556409d898e08441018acf160e10442d7832110da17d2048c091144102666fc8060812337e41018a9a811f01f46fc8061057d01f603e86f314fe1bcc18a852e80fb1bcc3648fc91f2901de379861d0df601dc0b78113047e18ca03bc6f30c3a0acc37984eb040e11a2038c0a102d901162578070801f34241b28da906ca1cac022838723a60e841878045070e01dc371863303920d9405980b9018e15740d883b9001e0aac05391531a3901161b28da906ca41140078077008a01f415f808f22260d9437f80910e5614d4354817101961cdc39a816f075212b467186170911023e1b281d7201a0234964407d80ee0d94007872b20161b24889807d03ae4034046818b01ee0c341d1407d825608740ea404580fa075c93e804480fb01f41b1408b8e7212d439b407d80fa075c32e807d03ae02f4022407da4f601f405b804480fb15540458381001e171203bd28d001e01dc03e8385070218c4460808d0f7101f60ed928d0cae1a6203bc1db251a0e1c32b818880e31ad4242406b80ee1cda007c06b001e444c038400f80d6074c2c2800f0e6649f403bc23d0aa901ae035867f00d61b4c4f8406b80d63fc42b286cd0d921dcc39c855505a24bf2035d2b51a123f1c3b9836522260aac03587df1b520ca42ae810503ae02340c5406ba56a02041878d090d160aac029904700be0c8a017cdf9005d018e376866e809b148481c40398df600e2020c71d22e100ee0358ba7146a081c5d280410c9a00ea020c041163228d41038ba500d62e9c5d58337003208a402d4041946a081c5d2806b174e258c003807700c61bec026800317560c7c51a8207174a2e7c5cb806b174e10442148ba1083e150401388950fae258c0208b670fd2041403e817920ea0d4a03ecbab00d62e9c93286ad175201b633d811a809b28d4009804c80d73a045d282071469018e51a803b009b081c5d2403b946a) (q (ReplayFast.packedGroup 6 0xec054878f022501563798643246e027c82792bf0d1e0ac4188805500e6265c258806e81030c542b4403382ba060a010c4f506f1007600f801d004200cc17884dd009101fe413803a8047008c3f44045a07a00ea000c001008901f6000835a80f700040d040758002147a039c0010c4901be00082a480d3000412e40658002412202bc00123f101560009372809f00048c2404b80023fc2024c0010db9010e000872a807f0004006856b20622bd457080bf0b5a1ba409d4033803e00842e540318226006600780331762003c0198b1d0dd601740188bb70a5a1c14449883d112a211c01d8019007e00349bb811e807f14b42b984cb1f5640e42369369177900ce01d803326ee0d02019c00f0032194c02e86eb006200cc01f836b05fa1c14812844b1cc22254449889f00ae06443f587e1100e0cfc4e6839b01e60a440f5824901ba1f043e1837d210e41f408b8125015a10343de403f806600ec01bd3771ee62a9a019c0310dd6003c01d801904ce045417e8705112a1fac42392731ee6139c0b1846d1eda121c0198b85017e3eac198800c80670dac7309149067d00c6054803a802b00047e2400d801a02ac00a800d006248045764031805e003200ac00d005e01d2006c0010062003401d8827002a2d3c013889f100e225443a87eb0df600cc5da937715da00dc81880d5171230a412286770b5e0b2a00ac03100764ddc019801504162ad2015c6410902160401583f6802b00dc03980310dce18ac381889f100e003401d9377104e082c5488015007b1bec06a4037806200ec9bb803d001a00c401d9377104e00cc5da8b4f15da309c013904f112a227c1b4838b0fd6201c1cd92e317110036018803b104e00dc01f800d1e6a309a01fc037006200ec9bb803d804a2bba01bc03105ee01cc3158113001b0004018803b00661cac1b086eb26ee137c4138bb515da2e2416f836b0a2a4cb41048d49238a03b4006401595e200c40198019004e225443182ab15da42dc1ef85ad0fae224c01d86c50bf22a8c90b86e9002900ce0078031862a2bcc1018a70805b000481840159822082c56f400b8076180c3488e6907c5001637d8419071639e4052915525c21a5404087b10b11000600280430d5a1ccc01886cd005a00542b3800500861ab425a800b00661b3c39486df07761d4c2c481b5007220ac19b8ccd19b200040598ca88063005400280430d5a12d40d5869706a2123a00ac00500861ab425a807f00621a5c3998587019600dc1a88043005a00cc00a86df01420774415833719c2333466c8c9f000233746398293033208d424c83b4806f010c00586ad000a1ccc03f84b50062161c34b80cb0066005436486cf0e521b7c07483bb090e1194193882b066e336c6668cd907e632a401f8399059100c600280430d5a00b437086cf0e521b7c371803b0e660d546f082830c3500b600286c900f606c401684ad0062121c821815280630014016855f095a010c10d402d891200c401980af07be00b412180430dc6188c356867b007a00ec01b403d8086499201bc6e10dbe2a142a68a7e805b010c394802c8067002c02187290d621914931802d8506021a00ac00b00861b8439486df0dc600c432280cd002a002c018846118ba316c02187290dbe1b8c0168c470b4e165401983bb018609aa019c0430d5a1ccc002402d80861ab40168005096206ac01982b506a2124a019c0a1000a06ac00a84b10d9220ac88980368063010c358402d8016010c22f86b0802b002c02186b108be11843228cd70d5a005400284b1085e1b7c37180bd06564064016803d015e01a43b3882d006213ac0218cd7001610bc01e80af00d21d9c41686ad0b16169c0dd80330092179c67c4049801610bc0218cd7015e01a43b3882d0eba41e435886230dc21b7c067899319823254148862d0816030403282672706186a019cc93197e1ffc38a8cec8063002c2178d111326343a00ac0050962002c21780430dbe1b8c0da86b10d5a118405e832b005a00c4057813505ee005439984eb014201ba00ac7530e2a0282005c0a70016017400a844108a6340a00ac00b00ba010c35886ad18b610e42228c55002a314a005c00b014e315402e803318a610c462d40338016317401984c3188500ce00580330dc21b7c0b5865118c500ce005803300861b8439486df0dc60a2c03e40338bc6010c6268005090e1ac43568c5b18b212d434986010172125c6248049031a06441a88c468017029c02e800b0066112463f403381a20172005c00b1a0a1b8c36f854100861ab466786e30dc2006c002859f0066340424380e9069608ec0254033800a167c655858b1a06010c3568ccf01b2015424b8fd5104a03943998cea80171b84371801b00ba0014021843d1a22026c2cf86ad013a013c68680330782127c656804319a6335c02a800504760b0c005875d0eca33bc40487d106960ad423882c5083a194c12f8cc8813b32b40218cd3000a121c074834b044a33ba04dc6e300ba10f40e28d1080cb036403240058136027402186b101a6035c66b80df192a325c23084631922001464740df81ae010c35880d3085e037c2318141027e336c6738ce11952069c9c240df8086035c66b80d3085e02746888ce31a36126c09e81391962322426090e724fd035e04d809d1886130c62e40d38136027402186ad0d62) (ReplayFast.packedGroup 6 0x62a00040028391000e1bcc00880030d12474c33f81f90726432c0334003800e000c32780130012414490184888013001c00086f32046001c001864f00ba000400683910de600bc009800900f6043c00f81328013001c001870f0c9e0174000800d07be00bc37986f700120b6c17980691a75002600380030e1e146418a802f0012444c00087250dee04c435c814d09e202dc0e8808d020a15dc0c1848f258e157c75d400980020c540048007005e002c37b80628017081c003800904161bdc4fe4009862a001400884df00be000c003864f00ba00bc31180131ea6005c293837705ee1c7c93a87d9105e20fc0848107106a002c5028afd12162b8c0fe80088017041c08481ff040629ec4728a6300131bb426384112072145c7ff824107c23fac0714007862a00b40018015000e008a002c0110f1d0006016800080071ac400180010012000c00086fb1d7a008c00180010df60b548a8911306a615fc0bc8e7903621a82001c28900224dec15f4001802a000c3798013005e002c0008005003a3bf400c800e802b000c379800b002600bc0008005003a193c02e831700320032000c0010016000c3798011002a18d41eb8665045900560018413000614dc00186f30016004400a923503660004388811500510016000800b00061bcc0088004802b000c37980150e220004299802f0036135c26a91811f7e0084014401ba41a000a00ac537000500060018e8f0a6e000c3798e8f222600bc00a864f0e1e017400080b7018e464c8e584b102e248e414d806506f2111c0a5400180061bcc88980151d1e1c3c327800b005e01ac34480010d4e01442aa848f0912022400cc065080900562198002801f0c5c2f9400b802a000c009822b2226002c00783d70146133426d93310126124a007c003005e003c37980190d5a1a5c8898123083e032c1169043011a01942478c6d09f248341bc87dc801f444c00186f3083e054400786a700d6020a007c0030032444c379841f02f2054418a802f00261aa43888713001e013c2f990c720de051c24787dd0459006677e8002801f01f4972400d80e2050a005c12300061bcc03a84d3099e099400f84d9005e010c13d827f1b120212002c3d30f8e19fa001c013106e0c5400180610045000e00580030192008a001c013000a16bc008805f0006006400780970019006600980050406006402d8015066d004e1c68013249602c495f8011004a3a0400d84ad091d006e1a98589250e006a012d24b00aa1a3c354863d0045004e34786ad209e010c1538281074a431a008d1130022014c0548003267e055c0d692c680231a24008804b0d5a0a240b083db059a198a008c0250d12004c81e86a9004e07c49398347267e0042013c34701350096939834700064cfc04d8010800b001421f4023800a186a00cc0051535003e0028a30801b0014505400b800a00346fc800a801b0014040820b062a2c1a005cb0704062a12004cdf9000d001600480050dfe00ec04c803e801300247408023000a048400c4009800a00242e091170d0e036c002868700164ba417386db0dfa015c970400b808a001400486fd00de002c2e080491d0200342e086fd0d0e0bd434f82c70d5a092c26e8605088e124a006c00500121bf403785c1222e002c02484d70d0e0bd43568f7904b61814727400b800a0024005803b06ce0254047400b8b82445c05a80c5049e0ae2002c03b000a01fc9bb8f5300764ddc04e8034800b00ec9bb80050406003c0058005004a0eb401d903d00ba00d40138893107a008c57f8911006e19a408288130062003401980b7011a121401584928067008c488803b207a01740078391029a0b640588ae30d5a01b457e400d922240f402e86fb00b21d64277814d0f3201240588ae3001a131457e8573009900c601a83910df61b5c36c80310eb20534058807b007100c601d86d709fe00d437d802b1be203ac8c9402b807640f4013889f100e22543f586ff00560da48278e790ca20e7c3ee402ba6a20e740aa81bb0065009601d858b057e40f402e80350722003c013889510ea225c37d80230082003488984d3099a1ddc05287c901960fb4277808d091e1e6423685a904062bfc01b86590cd219ec08286ad25c20b840bc87dc8017032401d4005800a002c01280070069009604c8004801737e4002c00b007640f40028030801700ec03f8023001e28f451582df11d6002c81e805d006214b418f80270df6244c0978895113e225c0828a050fd6201c01e839114fa19dc9be92d5008205541b4800d0066022c27c400b804a002c023802311d61bfc02183670055011e009800b804629cc80f800b017d00960078091004600648468a72804700ec0118e5f0049008e0898027112a1f5c02387eb00460092023c09f0226009c44a831f004a0254431849307be42dc1038a2e807f1a2481e80f4804b027c089831f010e218c01280790926082c1ef90b712310096089803b013e009c44b831f010e218c03985cd0dfe00ac105802501762aac33a90b700820f7c052800c804b01cc04f85cd0226011c04380770dfe00ac105803b004a009c449831f10c6173443d80a107be07b401f80a5808647d40c08492814342dc7f1409f8b9a1bfc01d8689207a009407a409d8dfe026e889802a810f2254013811280e7)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33563 : (runProg 6 (evenMask 217) (s33563,get4 s33563 0) p33563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h64 h68 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u82 := (R u18 Z864 18)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 (R u18 Z873 18) 26),(R Z5065 u84 84),(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨(R u102 Z1757 102),Z5763,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2646,Z6886,Z2646,Z2646⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z1116,(R Z5183 u84 84),Z1116,Z1116⟩,⟨Z1911,Z6118,Z1911,Z1911⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7166 u104 104),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4214,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,Z5301,Z1359,Z1359⟩,⟨(R Z2188 u110 110),Z6630,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7474 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4486,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u127 Z1583 127),Z5545,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2435 127),(R Z6786 u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3413,Z7778,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5100 u84 84),Z943,Z943⟩,⟨Z1797,(R Z5809 u107 107),Z1797,Z1797⟩,⟨Z2665,Z6919,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),Z3866,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5226 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z6278,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2866 127),Z7231,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨Z1385,Z5439,Z1385,Z1385⟩,⟨Z2247,(R Z6714 u68 68),Z2247,Z2247⟩,⟨(R u62 Z3181 62),(R Z7596 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4571,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5609,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6816 u68 68),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3469,(R Z7834 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R Z5123 u84 84),Z989,Z989⟩,⟨Z1827,(R Z5959 u68 68),Z1827,Z1827⟩,⟨Z2695,Z7018,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z328 71),Z3955,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1199,Z5248,Z1199,Z1199⟩,⟨(R Z2055 u56 56),(R Z6430 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2945 57),Z7295,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4373,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1471 u30 30),(R Z5473 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2289 u107 107),(R Z6741 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3318,Z7683,Z3318,Z3318⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4627,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1659,Z5641,Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,(R (R Z5158 u84 84) u107 107),Z1073,Z1073⟩,⟨Z1852,(R Z6018 u68 68),Z1852,Z1852⟩,⟨Z2745,(R Z7130 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z344 7),(R Z4158 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5278 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2140,(R (R Z6550 u28 28) u104 104),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7414,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4430,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5499,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6759 u68 68) u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3353,(R Z7744 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z803 76),Z4678,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1714,Z5685,Z1714,Z1714⟩,⟨(R (R Z2612 u82 82) u118 118),(R Z6863 u68 68),(R (R Z2612 u82 82) u118 118),(R (R Z2612 u82 82) u118 118)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 (R u18 Z881 18) 26),(R Z5069 u84 84),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨Z1767,Z5772,Z1767,Z1767⟩,⟨Z2651,(R Z6891 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z286 102),Z3835,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5209,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6154,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7179,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u26 Z460 26),Z4226,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1365 u28 28),Z5419,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2202,Z6646,Z2202,Z2202⟩,⟨Z3105,Z7581,Z3105,Z3105⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4498,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1591,Z5560,Z1591,Z1591⟩,⟨(R Z2449 u107 107),(R Z6790 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3424,(R Z7798 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z5108 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1815 u107 107),Z5824,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2670,(R Z6941 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5230,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z6310 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7248 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),Z4338,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1390,Z5446,Z1390,Z1390⟩,⟨Z2254,(R (R Z6721 u28 28) u68 68),Z2254,Z2254⟩,⟨(R u126 Z3206 126),(R Z7613 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4584,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z5613,Z1637,Z1637⟩,⟨Z2507,(R Z6821 u68 68),Z2507,Z2507⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z5131 u84 84),Z1046,Z1046⟩,⟨Z1831,(R Z5978 u68 68),Z1831,Z1831⟩,⟨(R u120 Z2703 120),Z7046,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4130 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),Z5252,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2089 57),(R Z6474 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),(R Z7322 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4382,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1476,(R Z5477 u107 107),Z1476,Z1476⟩,⟨Z2302,(R Z6745 u68 68),Z2302,Z2302⟩,⟨Z3323,(R Z7707 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z787 78),Z4643,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u1 Z1669 1),Z5666,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2551 121),(R (R Z6846 u28 28) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3531⟩⟩,⟨⟨⟨Z164,Z3782,Z164,Z164⟩,⟨(R u18 Z1077 18),(R (R Z5163 u84 84) u107 107),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6034,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2764,Z7145,Z2764,Z2764⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4167 u84 84),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u121 Z1276 121),(R Z5283 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z6562 u28 28),Z2151,Z2151⟩,⟨(R u57 Z3021 57),Z7427,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z641,Z4442,Z641,Z641⟩,⟨Z1553,Z5514,Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R Z6764 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,(R (R Z7749 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),Z4687,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R Z1735 u38 38),Z5691,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2620,(R Z6867 u68 68),Z2620,Z2620⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R Z5090 u84 84),Z926,Z926⟩,⟨Z1773,(R Z5790 u107 107),Z1773,Z1773⟩,⟨Z2657,Z6895,Z2657,Z2657⟩⟩,⟨⟨(R u78 Z290 78),Z3854,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1135 7),Z5214,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6206,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u120 Z2857 120),Z7193,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u78 Z473 78),Z4232,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1372,Z5425,Z1372,Z1372⟩,⟨Z2209,(R Z6674 u104 104),Z2209,Z2209⟩,⟨(R Z3118 u128 128),(R Z7588 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4556 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1597 127),Z5573,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2463,(R (R Z6808 u28 28) u68 68),Z2463,Z2463⟩,⟨Z3430,(R Z7810 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z973 18),(R Z5113 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1819,Z5839,Z1819,Z1819⟩,⟨Z2680,(R Z6972 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z319 71),Z3879,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5237,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z6338,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7256 u28 28),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),Z4348,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1426 76),Z5450,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2281 76),(R Z6727 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 Z3256 127),(R Z7618 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4598 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1644,(R Z5619 u107 107),Z1644,Z1644⟩,⟨(R u57 Z2521 57),(R Z6831 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z5136 u84 84),Z1054,Z1054⟩,⟨Z1835,(R Z5994 u68 68),Z1835,Z1835⟩,⟨(R Z2716 u84 84),(R Z7077 u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4138 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5268 u107 107),Z1222,Z1222⟩,⟨Z2105,Z6510,Z2105,Z2105⟩,⟨(R u121 Z2955 121),(R Z7338 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4391,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1487,Z5484,Z1487,Z1487⟩,⟨Z2316,(R Z6749 u68 68),Z2316,Z2316⟩,⟨Z3327,(R Z7718 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z4655,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R u65 Z1694 65),(R Z5673 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u18 Z2570 18),(R (R Z6851 u68 68) u104 104),(R u18 Z2570 18),(R u18 Z2570 18)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3799,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u18 Z1088 18),(R Z5170 u84 84),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R Z1894 u38 38),Z6054,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7154,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4172 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1282 u90 90),Z5288,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2162 u58 58),Z6586,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3034 57),(R (R Z7448 u28 28) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4451,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1558,Z5524,Z1558,Z1558⟩,⟨Z2401,(R Z6772 u68 68),Z2401,Z2401⟩,⟨Z3380,(R Z7753 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),Z4703,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z5700,Z1746,Z1746⟩,⟨Z2634,(R (R Z6875 u68 68) u104 104),Z2634,Z2634⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R Z5095 u84 84),Z938,Z938⟩,⟨Z1788,(R Z5798 u107 107),Z1788,Z1788⟩,⟨Z2661,Z6899,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5218,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z6226,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2862 127),Z7220,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u78 Z484 78),Z4240,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1376,Z5433,Z1376,Z1376⟩,⟨Z2242,(R Z6686 u104 104),Z2242,Z2242⟩,⟨(R Z3123 u128 128),(R (R Z7592 u28 28) u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4564,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R Z5589 u107 107),Z1614,Z1614⟩,⟨(R Z2477 u64 64),(R Z6812 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3446,(R Z7825 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R Z5119 u84 84),Z980,Z980⟩,⟨Z1823,Z5858,Z1823,Z1823⟩,⟨(R Z2689 u56 56),(R (R Z6996 u28 28) u104 104),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z3919,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1187,Z5241,Z1187,Z1187⟩,⟨Z2048,(R Z6411 u28 28),Z2048,Z2048⟩,⟨(R u57 Z2941 57),Z7275,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4356,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1447,Z5466,Z1447,Z1447⟩,⟨Z2285,(R Z6737 u68 68),Z2285,Z2285⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7628,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z754,(R Z4603 u107 107),Z754,Z754⟩,⟨(R Z1655 u128 128),Z5634,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2535 121),(R Z6837 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R Z5151 u84 84),Z1064,Z1064⟩,⟨Z1839,(R Z6006 u68 68),Z1839,Z1839⟩,⟨Z2740,(R Z7102 u104 104),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z340 7),(R Z4151 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),Z5272,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6534 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R Z7361 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4407,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1498 u125 125),Z5492,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2321,(R (R Z6754 u28 28) u68 68),Z2321,Z2321⟩,⟨Z3339,(R Z7739 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z799 78),Z4668,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1701 65),(R Z5678 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R (R Z6858 u68 68) u104 104),Z2589,Z2589⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5176 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u102 Z1900 102),(R Z6082 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u62 Z2790 62),(R Z7158 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4199,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,Z5294,Z1352,Z1352⟩,⟨(R Z2183 u110 110),(R Z6610 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7463 u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u78 Z686 78),Z4474,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1574,Z5528,Z1574,Z1574⟩,⟨Z2412,(R Z6782 u68 68),Z2412,Z2412⟩,⟨Z3386,(R (R Z7760 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z856 65),(R Z5060 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1752,(R Z5756 u107 107),Z1752,Z1752⟩,⟨Z2642,(R Z6880 u68 68),Z2642,Z2642⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 (R u18 Z875 18) 26),(R Z5066 u84 84),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z1758,Z5764,Z1758,Z1758⟩,⟨Z2647,Z6888,Z2647,Z2647⟩⟩,⟨⟨(R Z268 u14 14),Z3825,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1124 u82 82) u118 118),(R Z5185 u84 84),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨Z1914,(R Z6130 u28 28),Z1914,Z1914⟩,⟨(R (R Z2850 u56 56) u63 63),Z7173,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z436,Z4215,Z436,Z436⟩,⟨Z1361,Z5303,Z1361,Z1361⟩,⟨Z2194,(R Z6634 u104 104),Z2194,Z2194⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7481 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4490,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u127 Z1586 127),Z5546,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2437 127),(R Z6787 u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3415,Z7780,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R Z5103 u84 84),Z958,Z958⟩,⟨Z1803,Z5817,Z1803,Z1803⟩,⟨Z2666,Z6920,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z310 7),Z3868,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z6286,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2868 127),(R Z7233 u104 104),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4322,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1387,Z5441,Z1387,Z1387⟩,⟨Z2248,(R Z6716 u68 68),Z2248,Z2248⟩,⟨(R u62 Z3182 62),Z7603,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z728,Z4575,Z728,Z728⟩,⟨Z1633,Z5610,Z1633,Z1633⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6817 u68 68),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3470,(R Z7843 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3722,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1023,(R Z5128 u84 84),Z1023,Z1023⟩,⟨Z1828,(R Z5962 u68 68),Z1828,Z1828⟩,⟨(R u120 Z2697 120),(R Z7028 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z329 71),Z3967,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,(R Z5249 u107 107),Z1203,Z1203⟩,⟨(R (R Z2056 u38 38) u56 56),Z6434,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z2946 57),(R Z7297 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4374,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1472 u30 30),(R Z5474 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z6742 u68 68),Z2295,Z2295⟩,⟨Z3319,(R Z7690 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4631,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u1 Z1663 1),(R Z5663 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3522⟩⟩,⟨⟨⟨Z160,Z3776,Z160,Z160⟩,⟨Z1074,(R (R Z5159 u84 84) u107 107),Z1074,Z1074⟩,⟨Z1858,(R Z6022 u68 68),Z1858,Z1858⟩,⟨Z2757,(R (R Z7132 u28 28) u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z362 71),(R Z4162 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5279 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2141,(R Z6554 u28 28),Z2141,Z2141⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7416,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z631 78),Z4432,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 Z1541 126),Z5504,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6760 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3355,(R Z7746 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z804,Z4679,Z804,Z804⟩,⟨Z1715,Z5687,Z1715,Z1715⟩,⟨Z2613,(R (R Z6864 u68 68) u104 104),Z2613,Z2613⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 (R u18 Z882 18) 26),(R Z5071 u84 84),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1768,Z5774,Z1768,Z1768⟩,⟨Z2652,Z6892,Z2652,Z2652⟩⟩,⟨⟨(R u78 Z287 78),Z3837,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1128 u82 82) u118 118),Z5210,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6182,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u120 Z2854 120),Z7181,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4229,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1368,Z5421,Z1368,Z1368⟩,⟨Z2204,Z6650,Z2204,Z2204⟩,⟨Z3106,(R Z7583 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4506,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u127 Z1592 127),Z5564,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2454,(R Z6791 u68 68),Z2454,Z2454⟩,⟨Z3425,Z7799,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z5109 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1816 u107 107),Z5826,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2674,(R Z6961 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),Z3876,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5231,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z6322,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7250 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨Z519,Z4342,Z519,Z519⟩,⟨Z1391,Z5447,Z1391,Z1391⟩,⟨Z2256,(R Z6723 u68 68),Z2256,Z2256⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),Z7614,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4591 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,Z5615,Z1638,Z1638⟩,⟨(R u57 Z2509 57),(R Z6822 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3738,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1049,(R Z5132 u84 84),Z1049,Z1049⟩,⟨Z1832,(R Z5982 u68 68),Z1832,Z1832⟩,⟨(R u120 Z2704 120),(R Z7048 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4131 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,Z5253,Z1210,Z1210⟩,⟨(R u57 Z2095 57),Z6490,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z7332,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4383,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1481,(R Z5479 u107 107),Z1481,Z1481⟩,⟨Z2304,(R Z6746 u68 68),Z2304,Z2304⟩,⟨Z3324,(R Z7713 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z788 78),Z4649,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u1 Z1672 1),Z5667,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R (R Z6847 u28 28) u68 68),Z2556,Z2556⟩,Z3545⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3783,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1079,(R Z5165 u84 84),Z1079,Z1079⟩,⟨(R (R Z1870 u68 68) u104 104),Z6038,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7147 u104 104),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z387,(R Z4168 u84 84),Z387,Z387⟩,⟨(R u121 Z1277 121),Z5285,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u58 58),Z6574,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3022 57),Z7437,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z644,Z4446,Z644,Z644⟩,⟨Z1554,Z5517,Z1554,Z1554⟩,⟨(R u62 Z2351 62),(R Z6767 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z7750 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),Z4694,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z5693,Z1741,Z1741⟩,⟨Z2623,(R Z6868 u68 68),Z2623,Z2623⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,(R Z5092 u84 84),Z928,Z928⟩,⟨Z1779,(R Z5794 u107 107),Z1779,Z1779⟩,⟨Z2658,(R Z6896 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3858,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u7 Z1137 7),Z5215,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6210,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u120 Z2858 120),Z7195,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z4234,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1373,Z5426,Z1373,Z1373⟩,⟨Z2210,(R Z6675 u104 104),Z2210,Z2210⟩,⟨(R Z3119 u128 128),(R Z7589 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4558,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1598 127),Z5577,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2469,(R Z6809 u68 68),Z2469,Z2469⟩,⟨Z3441,Z7813,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z974 18),(R Z5115 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1820,Z5841,Z1820,Z1820⟩,⟨Z2681,Z6976,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5238 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z6342,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2938 57),(R Z7267 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z531,Z4350,Z531,Z531⟩,⟨(R u76 Z1430 76),Z5452,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2282,(R Z6731 u68 68),Z2282,Z2282⟩,⟨(R u127 Z3257 127),(R Z7623 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4599 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1646,(R Z5621 u107 107),Z1646,Z1646⟩,⟨(R u57 Z2522 57),(R Z6832 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3500⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨Z1056,(R (R Z5148 u84 84) u107 107),Z1056,Z1056⟩,⟨Z1836,(R Z5998 u68 68),Z1836,Z1836⟩,⟨Z2719,(R Z7097 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),(R Z4139 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),Z5269,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2115 121),(R Z6514 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),Z7340,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4398,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1495 u125 125),Z5486,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2318,(R Z6751 u68 68),Z2318,Z2318⟩,⟨Z3328,(R Z7723 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u78 (R u76 Z796 76) 78),Z4658,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨(R u65 Z1695 65),(R Z5674 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u18 Z2576 18),(R Z6852 u68 68),(R u18 Z2576 18),(R u18 Z2576 18)⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u18 Z1089 18),(R Z5172 u84 84),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R Z1895 u38 38),(R Z6062 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2771 u125 125),Z7155,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4176 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5290,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2164,Z6594,Z2164,Z2164⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7454,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u78 Z681 78),Z4454,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1559,Z5525,Z1559,Z1559⟩,⟨Z2402,(R (R Z6774 u68 68) u104 104),Z2402,Z2402⟩,⟨Z3382,(R (R Z7754 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),Z4715,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1749 102),Z5703,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2635,(R (R Z6876 u68 68) u104 104),Z2635,Z2635⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R Z5096 u84 84),Z940,Z940⟩,⟨Z1789,(R Z5800 u107 107),Z1789,Z1789⟩,⟨Z2662,Z6900,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z305 7),Z3862,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z5220,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z6230,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2863,(R Z7222 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z493,Z4246,Z493,Z493⟩,⟨Z1377,(R Z5434 u107 107),Z1377,Z1377⟩,⟨Z2243,Z6690,Z2243,Z2243⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7593 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4566,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5590,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),(R (R Z6813 u68 68) u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3447,Z7827,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z982 18),(R Z5120 u84 84),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1824,Z5939,Z1824,Z1824⟩,⟨(R Z2691 u56 56),(R Z6997 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z3927,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,Z5242,Z1193,Z1193⟩,⟨(R Z2052 u38 38),Z6418,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2942 57),(R Z7278 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4362,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1461,Z5467,Z1461,Z1461⟩,⟨(R u76 Z2286 76),(R (R Z6738 u28 28) u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7639,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z758,(R Z4614 u107 107),Z758,Z758⟩,⟨(R Z1656 u128 128),Z5636,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2538 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R Z5152 u84 84),Z1067,Z1067⟩,⟨Z1842,(R (R Z6010 u68 68) u104 104),Z1842,Z1842⟩,⟨Z2741,Z7105,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4154 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,Z5273,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z6538 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z7378 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,Z4414,Z625,Z625⟩,⟨(R Z1499 u125 125),Z5494,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,(R Z6756 u68 68),Z2332,Z2332⟩,⟨Z3341,(R Z7740 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z800 78),Z4674,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1703 65),Z5681,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u118 118),(R Z6859 u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3818,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R Z5178 u84 84),Z1104,Z1104⟩,⟨(R u102 Z1902 102),Z6086,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2825,(R Z7163 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4202,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,Z5296,Z1353,Z1353⟩,⟨(R Z2185 u110 110),Z6614,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7469 u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4478 u107 107),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1577 u63 63),Z5530,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2425 u63 63),(R (R Z6783 u28 28) u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3388,(R (R Z7762 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z859 u82 82),(R Z5061 u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1754,(R Z5757 u107 107),Z1754,Z1754⟩,⟨Z2643,(R Z6881 u68 68),Z2643,Z2643⟩,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z877 18),(R Z5067 u84 84),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1762,Z5766,Z1762,Z1762⟩,⟨Z2648,Z6889,Z2648,Z2648⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3830,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z5188 u84 84),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z1923,Z6142,Z1923,Z1923⟩,⟨(R Z2851 u63 63),Z7176,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z440,(R Z4218 u107 107),Z440,Z440⟩,⟨(R Z1363 u28 28),Z5305,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,Z6638,Z2196,Z2196⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7568 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4492,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u127 Z1588 127),(R Z5553 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2441 127),(R (R Z6788 u68 68) u104 104),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3417,(R Z7787 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5105 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1813 u107 107),Z5821,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2668,Z6926,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z312 7),Z3873,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),Z5228,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z6298,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2869 127),Z7241,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4330,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1388,Z5444,Z1388,Z1388⟩,⟨Z2250,(R Z6718 u68 68),Z2250,Z2250⟩,⟨(R u62 Z3191 62),(R Z7607 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4582,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,Z5611,Z1634,Z1634⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6818 u68 68),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3471,(R Z7844 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R (R Z5129 u84 84) u107 107),Z1032,Z1032⟩,⟨Z1829,(R Z5966 u68 68),Z1829,Z1829⟩,⟨(R u120 Z2698 120),(R Z7030 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4122 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),Z5250,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4375,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1474,(R Z5475 u107 107),Z1474,Z1474⟩,⟨Z2299,(R (R Z6743 u68 68) u104 104),Z2299,Z2299⟩,⟨Z3321,(R Z7693 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z783 u12 12),Z4635,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1666 1),Z5664,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R (R Z6844 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3524⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3778,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1075,(R (R Z5160 u84 84) u107 107),Z1075,Z1075⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6026 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2758,Z7138,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z363 71),(R Z4165 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R Z5280 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2143,(R Z6555 u28 28),Z2143,Z2143⟩,⟨Z3018,(R Z7418 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z632 78),(R Z4434 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5509,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6761 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3357,(R Z7747 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z811,Z4685,Z811,Z811⟩,⟨Z1726,Z5688,Z1726,Z1726⟩,⟨Z2616,(R Z6865 u68 68),Z2616,Z2616⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u18 Z887 18),(R Z5088 u84 84),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1770,Z5775,Z1770,Z1770⟩,⟨Z2655,Z6893,Z2655,Z2655⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3839,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1129,Z5212,Z1129,Z1129⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6194 u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u120 Z2855 120),(R Z7183 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),Z4230,(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1369,(R Z5422 u107 107),Z1369,Z1369⟩,⟨Z2207,(R Z6654 u104 104),Z2207,Z2207⟩,⟨Z3107,Z7584,Z3107,Z3107⟩⟩,⟨⟨Z705,(R Z4554 u107 107),Z705,Z705⟩,⟨(R u127 Z1594 127),Z5566,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2459,(R Z6792 u68 68),Z2459,Z2459⟩,⟨Z3427,Z7801,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z5110 u84 84),Z969,Z969⟩,⟨(R Z1817 u107 107),Z5833,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2675,Z6964,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z317 7),Z3877,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5233,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z6330 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z7252 u28 28) u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),Z4346,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1392,Z5448,Z1392,Z1392⟩,⟨Z2259,(R Z6724 u68 68),Z2259,Z2259⟩,⟨(R u127 Z3254 127),Z7615,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4594 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,(R Z5617 u107 107),Z1640,Z1640⟩,⟨(R u57 Z2512 57),(R Z6825 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,(R Z5133 u84 84),Z1051,Z1051⟩,⟨Z1833,(R Z5986 u68 68),Z1833,Z1833⟩,⟨Z2706,Z7061,Z2706,Z2706⟩⟩,⟨⟨Z334,(R Z4134 u84 84),Z334,Z334⟩,⟨(R u120 Z1212 120),Z5254,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2097 57),(R Z6494 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2952 121),(R Z7333 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4386 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1484,Z5481,Z1484,Z1484⟩,⟨Z2310,(R Z6747 u68 68),Z2310,Z2310⟩,⟨Z3325,Z7714,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z790 76),Z4650,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1689 65),Z5668,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6848 u68 68),Z2560,Z2560⟩,Z3546⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3786,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u18 Z1082 18),(R Z5166 u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),Z7152,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4170 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5286,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u58 58),Z6578,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3032 57),(R Z7439 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z651,Z4447,Z651,Z651⟩,⟨Z1555,Z5522,Z1555,Z1555⟩,⟨(R u62 Z2354 62),(R Z6768 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R Z7751 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z825 1),Z4695,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1743 102),Z5694,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2629,(R (R Z6869 u68 68) u104 104),Z2629,Z2629⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,(R (R Z5093 u84 84) u107 107),Z932,Z932⟩,⟨Z1782,(R Z5796 u107 107),Z1782,Z1782⟩,⟨Z2659,Z6897,Z2659,Z2659⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3859,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z6214 u104 104),Z1977,Z1977⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7197 u104 104),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z4235,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1374,Z5427,Z1374,Z1374⟩,⟨Z2212,(R Z6678 u104 104),Z2212,Z2212⟩,⟨(R Z3120 u128 128),(R Z7590 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4559,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,Z5582,Z1600,Z1600⟩,⟨Z2472,(R Z6810 u68 68),Z2472,Z2472⟩,⟨Z3443,(R Z7823 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R Z5117 u84 84),Z976,Z976⟩,⟨Z1821,Z5845,Z1821,Z1821⟩,⟨Z2682,Z6978,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z321 71),(R Z3903 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5239,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z6406,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z7273 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4351,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1439 76),(R Z5464 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2283 76),(R Z6733 u68 68),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7624 u104 104),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4600 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,Z5626,Z1649,Z1649⟩,⟨(R u57 Z2524 57),(R (R Z6834 u68 68) u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,(R Z5149 u84 84),Z1058,Z1058⟩,⟨Z1837,(R Z6002 u68 68),Z1837,Z1837⟩,⟨Z2725,Z7098,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z338 7),(R Z4142 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),Z5270,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2117 121),Z6522,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,Z4399,Z599,Z599⟩,⟨(R Z1496 u125 125),Z5488,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2319,(R Z6752 u68 68),Z2319,Z2319⟩,⟨Z3333,(R Z7724 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u78 (R u76 Z797 76) 78),Z4666,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨(R u65 Z1698 65),(R Z5675 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u18 Z2579 18),(R Z6854 u68 68),(R u18 Z2579 18),(R u18 Z2579 18)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1092,(R Z5173 u84 84),Z1092,Z1092⟩,⟨Z1897,Z6074,Z1897,Z1897⟩,⟨(R u62 Z2777 62),Z7156,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4182 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5292,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2171,Z6598,Z2171,Z2171⟩,⟨(R u121 Z3046 121),(R Z7456 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4462,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1564,Z5526,Z1564,Z1564⟩,⟨Z2403,(R Z6775 u68 68),Z2403,Z2403⟩,⟨Z3384,(R Z7758 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z853 65),(R Z5058 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1750 102),(R Z5754 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2637,(R Z6878 u68 68),Z2637,Z2637⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z5097 u84 84),Z941,Z941⟩,⟨Z1790,(R Z5802 u107 107),Z1790,Z1790⟩,⟨Z2663,Z6910,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z306 7),Z3863,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5223,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z6246,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2864,Z7224,Z2864,Z2864⟩⟩,⟨⟨Z506,Z4247,Z506,Z506⟩,⟨Z1379,Z5437,Z1379,Z1379⟩,⟨Z2244,Z6694,Z2244,Z2244⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4567,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5594,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R Z6814 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3449,Z7828,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3716,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z983 18),(R Z5121 u84 84),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1825,(R Z5954 u68 68),Z1825,Z1825⟩,⟨(R u120 Z2693 120),(R Z7004 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3939 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1194,Z5243,Z1194,Z1194⟩,⟨(R (R Z2053 u38 38) u56 56),Z6422,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2943 57),(R Z7283 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4363,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1469 u30 30),Z5469,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u76 Z2287 76),(R Z6739 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7668 u104 104),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z768,(R Z4615 u107 107),Z768,Z768⟩,⟨(R Z1657 u128 128),Z5638,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2541 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z5153 u84 84),Z1070,Z1070⟩,⟨Z1846,(R Z6014 u68 68),Z1846,Z1846⟩,⟨Z2743,Z7121,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4155 u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5275,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2131 u107 107),(R Z6542 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7379,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z626 78),Z4415,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u126 Z1530 126),Z5495,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,(R Z6757 u68 68),Z2334,Z2334⟩,⟨Z3351,(R Z7741 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z801 76),Z4675,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1704 65),Z5682,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2608 u82 82) u118 118),(R Z6860 u68 68),(R (R Z2608 u82 82) u118 118),(R (R Z2608 u82 82) u118 118)⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3821,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5179 u84 84),Z1105,Z1105⟩,⟨(R u102 Z1903 102),Z6098,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2837,(R Z7164 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z428 65),Z4203,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5298,Z1355,Z1355⟩,⟨Z2186,Z6622,Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z7470,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4482,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1579 u63 63),(R Z5542 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2429,(R Z6784 u68 68),Z2429,Z2429⟩,⟨Z3390,(R Z7765 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u26 (R u18 Z866 18) 26),(R Z5063 u84 84),(R u26 (R u18 Z866 18) 26),(R u26 (R u18 Z866 18) 26)⟩,⟨(R u102 Z1755 102),(R Z5759 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2644,Z6884,Z2644,Z2644⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 (R u18 Z879 18) 26),(R Z5068 u84 84),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1765,Z5768,Z1765,Z1765⟩,⟨Z2649,Z6890,Z2649,Z2649⟩⟩,⟨⟨(R Z270 u38 38),Z3833,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1126 u118 118),Z5208,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u102 Z1957 102),(R Z6150 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2852 120),(R Z7178 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u26 Z450 26),Z4223,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1364 u28 28),Z5308,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,Z6639,Z2198,Z2198⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7578 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4494,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u127 Z1589 127),(R Z5555 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2443 127),(R Z6789 u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3422,(R Z7789 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R Z5106 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1814,Z5823,Z1814,Z1814⟩,⟨Z2669,Z6939,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z314 7),Z3874,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z5229,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z6299,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2911 120),(R Z7243 u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4334 u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1389,(R Z5445 u107 107),Z1389,Z1389⟩,⟨Z2253,(R Z6720 u68 68),Z2253,Z2253⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7608,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4583,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1635,Z5612,Z1635,Z1635⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z6819 u28 28) u68 68),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3472,(R Z7845 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3735,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1044,(R Z5130 u84 84),Z1044,Z1044⟩,⟨Z1830,(R Z5970 u68 68),Z1830,Z1830⟩,⟨Z2700,Z7032,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z331 71),(R Z4124 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),Z5251,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2086 57),Z6446,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7320,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z588 76),Z4376,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1475,(R Z5476 u107 107),Z1475,Z1475⟩,⟨Z2300,(R Z6744 u68 68),Z2300,Z2300⟩,⟨Z3322,(R Z7695 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z4642,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R u1 Z1668 1),Z5665,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2550 121),(R (R Z6845 u28 28) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3525⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3780,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1076,(R (R Z5161 u84 84) u107 107),Z1076,Z1076⟩,⟨(R (R Z1867 u68 68) u104 104),Z6030,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2761,(R Z7140 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),(R Z4166 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R Z5281 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,(R Z6558 u28 28),Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z7421,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4438,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5511,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6762 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3359,(R Z7748 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z4686,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R Z1734 u38 38),Z5689,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2619,(R Z6866 u68 68),Z2619,Z2619⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z924,(R Z5089 u84 84),Z924,Z924⟩,⟨Z1771,Z5777,Z1771,Z1771⟩,⟨Z2656,Z6894,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z289 102),Z3840,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1132 7),(R Z5213 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6202,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7189,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u76 Z470 76),Z4231,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1370,Z5424,Z1370,Z1370⟩,⟨Z2208,Z6658,Z2208,Z2208⟩,⟨Z3117,Z7586,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z707 7),(R Z4555 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1595 127),Z5572,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2461,(R Z6807 u68 68),Z2461,Z2461⟩,⟨Z3428,(R Z7808 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z971 18),(R Z5111 u84 84),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨Z2676,(R Z6966 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z318 71),Z3878,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5235,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6334,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7254 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4347,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨Z2279,(R (R Z6726 u68 68) u104 104),Z2279,Z2279⟩,⟨(R u127 Z3255 127),Z7616,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4596 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1643,(R Z5618 u107 107),Z1643,Z1643⟩,⟨(R u57 Z2518 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1053,(R Z5134 u84 84),Z1053,Z1053⟩,⟨Z1834,(R (R Z5990 u28 28) u68 68),Z1834,Z1834⟩,⟨(R u120 Z2709 120),Z7075,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4135 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),Z5256,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2099 57),Z6506,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2953 121),Z7337,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4387 u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1485,Z5482,Z1485,Z1485⟩,⟨Z2313,(R Z6748 u68 68),Z2313,Z2313⟩,⟨Z3326,Z7716,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z791 76),Z4654,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1692 65),Z5670,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u18 Z2567 18),(R Z6849 u68 68),(R u18 Z2567 18),(R u18 Z2567 18)⟩,Z3547⟩⟩,⟨⟨⟨Z194,Z3789,Z194,Z194⟩,⟨Z1086,(R Z5168 u84 84),Z1086,Z1086⟩,⟨(R Z1893 u38 38),Z6050,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7153 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4171 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5287,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2160 u58 58),(R Z6582 u104 104),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3033 57),(R Z7446 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4450,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1556,(R Z5523 u107 107),Z1556,Z1556⟩,⟨(R u62 Z2360 62),(R Z6771 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,(R Z7752 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z827 1),Z4702,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1744 102),Z5696,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2632,(R (R Z6874 u68 68) u104 104),Z2632,Z2632⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R Z5094 u84 84),Z935,Z935⟩,⟨Z1787,(R Z5797 u107 107),Z1787,Z1787⟩,⟨Z2660,Z6898,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z302 7),Z3860,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z5217,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z6218,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7217 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u76 Z481 76),Z4239,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1375,Z5431,Z1375,Z1375⟩,⟨Z2213,(R Z6682 u104 104),Z2213,Z2213⟩,⟨Z3121,(R Z7591 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z716 7),Z4562,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨(R Z2475 u64 64),(R Z6811 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3445,(R Z7824 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨Z977,(R (R Z5118 u84 84) u107 107),Z977,Z977⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨Z2686,Z6988,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z322 71),Z3915,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5240,Z1182,Z1182⟩,⟨Z2035,(R Z6410 u28 28),Z2035,Z2035⟩,⟨(R u57 Z2940 57),Z7274,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4354,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5465,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2284 76),(R Z6735 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7625 u104 104),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4602 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1654 u128 128),Z5632,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2525 57),(R Z6835 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R Z5150 u84 84),Z1060,Z1060⟩,⟨Z1838,(R Z6003 u68 68),Z1838,Z1838⟩,⟨Z2735,Z7100,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R Z4150 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),Z5271,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2119 121),Z6526,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R Z7359 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4403,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1497 u125 125),Z5490,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2320,(R Z6753 u68 68),Z2320,Z2320⟩,⟨Z3337,(R Z7734 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z798 78),Z4667,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1700 65),(R Z5676 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u58 58),(R Z6856 u68 68),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u18 Z1095 18),(R Z5174 u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u102 Z1899 102),Z6078,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u62 Z2781 62),Z7157,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4183 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5293,Z1341,Z1341⟩,⟨Z2177,Z6602,Z2177,Z2177⟩,⟨(R u121 Z3048 121),Z7461,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4463,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1565,Z5527,Z1565,Z1565⟩,⟨Z2406,(R Z6780 u68 68),Z2406,Z2406⟩,⟨Z3385,(R (R Z7759 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z854 65),(R Z5059 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1751 102),(R Z5755 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2640,(R Z6879 u68 68),Z2640,Z2640⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,(R Z5098 u84 84),Z942,Z942⟩,⟨Z1791,(R Z5805 u107 107),Z1791,Z1791⟩,⟨Z2664,(R Z6912 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z308 7),Z3864,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),Z5225,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z6254 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2865 127),Z7225,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z509,Z4314,Z509,Z509⟩,⟨Z1384,Z5438,Z1384,Z1384⟩,⟨Z2245,(R Z6713 u68 68),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7595 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4570,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5608 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2487,(R Z6815 u68 68),Z2487,Z2487⟩,⟨Z3465,Z7830,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z986 18),(R Z5122 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1826,(R Z5958 u68 68),Z1826,Z1826⟩,⟨Z2694,(R Z7017 u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z327 71),Z3947,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,Z5245,Z1196,Z1196⟩,⟨(R (R Z2054 u38 38) u56 56),Z6426,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2944 57),Z7290,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4370,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1470 u30 30),Z5471,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u76 Z2288 76),(R Z6740 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3317,Z7669,Z3317,Z3317⟩⟩,⟨⟨Z778,(R Z4616 u107 107),Z778,Z778⟩,⟨(R Z1658 u128 128),Z5639,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2542 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3764,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,(R Z5155 u84 84),Z1072,Z1072⟩,⟨Z1847,(R Z6015 u68 68),Z1847,Z1847⟩,⟨Z2744,(R Z7123 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4156 u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5277 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2136,(R Z6546 u28 28),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z628 78),Z4422,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 Z1535 126),Z5497,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R Z6758 u68 68),Z2336,Z2336⟩,⟨Z3352,(R (R Z7743 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z802 76),Z4677,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1712,Z5683,Z1712,Z1712⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z6861 u68 68),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,(R Z5181 u84 84),Z1110,Z1110⟩,⟨(R u102 Z1905 102),Z6110,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2848 u56 56),(R Z7165 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4206,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5299,Z1358,Z1358⟩,⟨(R Z2187 u110 110),Z6626,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3071,Z7472,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z692 78),Z4483,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1580,Z5544,Z1580,Z1580⟩,⟨(R u127 Z2430 127),(R Z6785 u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3412,(R Z7777 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u26 (R u18 Z869 18) 26),(R (R Z5064 u84 84) u107 107),(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,⟨(R u102 Z1756 102),Z5762,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2645,Z6885,Z2645,Z2645⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33563 ok33563)
