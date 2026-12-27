import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s32881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 35736342700049) (lf 900818891990007836) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033730115) (lf 1103473177297993736) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962027) (lf 1071939182068744214) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1188959098322862084) (lf 3359103) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637157) (lf 8855464070661142249516) (lf 11879637157) (lf 11879637157)) (node (lf 15772246211) (lf 1103500666968145956) (lf 15772246211) (lf 15772246211)) (node (lf 974899) (lf 1071975465952673872) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1026919677798285323) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 8412697182392592056374) (lf 11879702695) (lf 11879702695)) (node (lf 135804653068487) (lf 6125012661583527231496) (lf 135804653068487) (lf 135804653068487)) (lf 140754603065566)) (node (node (lf 48930482233365) (lf 1117010364392734806) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107957927) (lf 126458199326806) (lf 101717107957927) (lf 101717107957927)) (node (lf 14899937440) (lf 828753600296828940) (lf 14899937440) (lf 14899937440)) (lf 3178785))) (node (node (node (lf 1138821) (lf 3342681) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 117658213859356) (lf 2886000675) (lf 2886000675)) (node (lf 1459221259480481796) (lf 1103478675124649996) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676909) (lf 972878685319921696) (lf 15906676909) (lf 15906676909))) (node (node (lf 80999653353768227677749252) (lf 13422911512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 8412580087702768582708) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1103500667773452336) (lf 7449747535) (lf 7449747535)) (lf 2007269)) (node (node (lf 10403111059) (lf 1026920779927552054) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 1053952276853243968) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384969) (lf 7969741112153366380552) (lf 14564384969) (lf 14564384969)) (lf 3252619)) (node (node (lf 10671579283) (lf 1144040758518464614) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 128658296356966) (lf 12953526453) (lf 12953526453)) (node (lf 15504007331) (lf 5903651739295679725588) (lf 15504007331) (lf 15504007331)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 900818893063749676) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 1103503964429336596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090855) (lf 891813892429758502) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385055) (lf 864776899690758172) (lf 385055) (lf 385055)) (node (lf 1351106279510458404) (lf 136351522422836) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1513271052884099088) (lf 1103503967784779846) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16712130743)) (node (node (lf 98966516703378) (lf 1638539) (lf 98966516703378) (lf 98966516703378)) (node (lf 3557187619) (lf 8855464081656258527296) (lf 3557187619) (lf 3557187619)) (node (lf 122060489179290) (lf 891787497708175368) (lf 122060489179290) (lf 122060489179290)) (lf 3195149)) (node (node (lf 88521223397517) (lf 12885426200) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559221) (lf 9371981935014948159574) (lf 12953559221) (lf 12953559221)) (node (lf 6912794663) (lf 828753600833699860) (lf 6912794663) (lf 6912794663)) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 1035937877001551916) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125705) (lf 1103472079396962336) (lf 119310502125705) (lf 119310502125705)) (node (lf 9372026984762366017710) (lf 8781623053369664536624) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1695903) (lf 11543085067) (lf 1695903) (lf 1695903)) (node (lf 8707655931444491223180) (lf 9372062981116543303732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775720983) (lf 6493920521460625080328) (lf 52232775720983) (lf 52232775720983)) (lf 2105581)) (node (node (lf 100615985488019) (lf 15301959780) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973740181) (lf 1035947774485250138) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967038159) (lf 7231790286609372577804) (lf 14967038159) (lf 14967038159)) (lf 3326229)) (node (node (lf 4228128799) (lf 1117012562409111576) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 9150639028225121796196) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 6125039690877872898070) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881)))) (node (node (node (node (lf 548869) (lf 3260753) (lf 548869) (lf 548869)) (node (lf 10625612834976808763408) (lf 8855247889082935050268) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13624713411) (lf 134699301715976) (lf 13624713411) (lf 13624713411)) (node (lf 1071986469458690218) (lf 828750302701420570) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 13490069641) (lf 3473791) (lf 13490069641) (lf 13490069641)) (node (lf 11879637129) (lf 9150666019036560490540) (lf 11879637129) (lf 11879637129)) (node (lf 15906463941) (lf 134701314981926) (lf 15906463941) (lf 15906463941)) (lf 2023669)) (node (node (lf 11879587985) (lf 1116991672695062580) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 8486529194683838267446) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571270) (lf 6125039683181291503624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105599)) (node (node (lf 10330573015638421454856) (lf 1080983764853276679) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 828762948696850582) (lf 139652339056726) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6913040483) (lf 792710504392294412) (lf 6913040483) (lf 6913040483)) (lf 3326241))) (node (node (node (lf 1138823) (lf 3244383) (lf 1138823) (lf 1138823)) (node (lf 11476967587) (lf 131951865233436) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 1103500665357533196) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574827) (lf 1071944679626883104) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887652997285959254020) (lf 117656804573208) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129204361732267) (lf 963880283500363828) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 134703329247300) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 125357211287616) (lf 12953460909) (lf 12953460909)) (node (lf 136354006221000) (lf 765686707604766728) (lf 136354006221000) (lf 136354006221000)) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 1144046255204073483) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1116998273120780468) (lf 131957099724906) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6778560549) (lf 7305604288900155785236) (lf 6778560549) (lf 6778560549)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3359083) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 900819992575393836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007486189767) (lf 1103472078725873686) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203907735783) (lf 999900283486847014) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187979) (lf 963856091224653852) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 8412697181293080428596) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 134706147213392) (lf 5839151171) (lf 5839151171)) (lf 16577781975)) (node (node (lf 1237015) (lf 126457260073062) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8855491103254022799424) (lf 12148170915) (lf 12148170915)) (node (lf 23354621980) (lf 8191246156226359771144) (lf 23354621980) (lf 23354621980)) (lf 3326221)) (node (node (lf 88521223348365) (lf 125357748158488) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 8634112174264247173210) (lf 12685058205) (lf 12685058205)) (node (lf 131407143526599) (lf 828755799856988180) (lf 131407143526599) (lf 131407143526599)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 119858310889516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514207752328) (lf 134700912328736) (lf 110514207752328) (lf 110514207752328)) (node (lf 9372022478413690945710) (lf 118759604551760) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1140957193) (lf 1080958476085461003) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 981894682144096310) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 7453151213295266594824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1941693)) (node (node (lf 819742003734659206) (lf 15704342539) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002857885867424759972) (lf 1144034165542338650) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17114587295) (lf 7969660049559096819724) (lf 17114587295) (lf 17114587295)) (lf 3277079)) (node (node (lf 6375596059) (lf 1117018059967332376) (lf 6375596059) (lf 6375596059)) (node (lf 106115557105825) (lf 9150639029324633423974) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121098341) (lf 6125057705276382412822) (lf 8121098341) (lf 8121098341)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3227987) (lf 155659) (lf 155659)) (node (lf 106113677893777) (lf 8855256896282189807644) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 134699301863432) (lf 14161600707) (lf 14161600707)) (node (lf 16175177963) (lf 6125057710773940551712) (lf 16175177963) (lf 16175177963))) (node (node (lf 221195) (lf 85771235328024) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 100067638165556) (lf 12416491657) (lf 12416491657)) (node (lf 15839346884) (lf 1103512761730449446) (lf 15839346884) (lf 15839346884)) (lf 2023651)) (node (node (lf 1812111379) (lf 864791188308672523) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 8855473083357955145782) (lf 35737416605713) (lf 35737416605713)) (node (lf 9076798002144061472918) (lf 7305649318299359805448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249018049)) (node (node (lf 10404368998033204142090) (lf 1080989262411497479) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1107986675685179542) (lf 131956025983066) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7181459523) (lf 6124994653782087483412) (lf 7181459523) (lf 7181459523)) (lf 3211559))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 8412697168098940895260) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 1103473178103300116) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324327) (lf 828759099465662500) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10537246853) (lf 126453166161944) (lf 10537246853) (lf 10537246853)) (node (lf 15772016811) (lf 1117002670831239220) (lf 15772016811) (lf 15772016811)) (node (lf 14966972619) (lf 134704671424600) (lf 14966972619) (lf 14966972619)) (lf 8523800663)) (node (node (lf 29139004465171) (lf 12886007872) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833297) (lf 136352327729216) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586635) (lf 7453277314084833198088) (lf 6107586635) (lf 6107586635)) (lf 3383707)) (node (node (lf 2214830107) (lf 1026915279751708696) (lf 2214830107) (lf 2214830107)) (node (lf 12617924762) (lf 139654083887216) (lf 12617924762) (lf 12617924762)) (node (lf 1099008066820260004) (lf 6272613642368306118676) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244337))) (node (node (node (lf 4630683653) (lf 3539307) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 9371765739143089799212) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 134700241240086) (lf 127008023109831) (lf 127008023109831)) (node (lf 140203907735727) (lf 999890383050244134) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695889) (lf 1144000076588236828) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 8486529193584326639668) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 6124949611188743929864) (lf 14430134467) (lf 14430134467)) (lf 2039929)) (node (node (lf 47830836387863) (lf 139651399606398) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 14631370842) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451407) (lf 5682263784414951669772) (lf 69825364451407) (lf 69825364451407)) (lf 3260687)) (node (node (lf 720662262378037388) (lf 14630469656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956087) (lf 9150639022727563657306) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805726941351) (lf 891813891221798932) (lf 135805726941351) (lf 135805726941351)) (lf 3309887))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 131952938975276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1103500666699710496) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 1071964470836232254) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 819754091852234763) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748119) (lf 5903633718300100444168) (lf 119311441748119) (lf 119311441748119)) (lf 1720444884563640414)) (node (node (lf 7896026205551422750854) (lf 16107266160) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424645268) (lf 1144039663100477540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140202699579599) (lf 828747003226963980) (lf 140202699579599) (lf 140202699579599)) (lf 3490073)) (node (node (lf 10805829787) (lf 1117024657037197336) (lf 10805829787) (lf 10805829787)) (node (lf 869298094524989600) (lf 9150666053121420951658) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61030076604459) (lf 747680006884605974) (lf 61030076604459) (lf 61030076604459)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 864779649745649808) (lf 8486367050803601473564) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 1103464381473275916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 792721499508572192) (lf 16175177957) (lf 16175177957))) (node (node (lf 1269899) (lf 100064886702104) (lf 1269899) (lf 1269899)) (node (lf 96768164659336) (lf 8486322028001467220020) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 1103489672657010736) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 10134659219) (lf 12214255627) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 9372026953419035902006) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 189124053770326) (lf 7231871349203642138632) (lf 189124053770326) (lf 189124053770326)) (lf 3162371)) (node (node (lf 120407194837147) (lf 1144039658134208523) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 128658162139236) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789635) (lf 675621312126959636) (lf 15369789635) (lf 15369789635)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8855473069064303984668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664488512300269574) (lf 1103489670777962516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110620845065368920025317422) (lf 828755801064947750) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 139271) (lf 139647305891864) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 125356405981236) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1103490773510832196) (lf 16040845519) (lf 16040845519)) (lf 7986667575)) (node (node (lf 99516339626131) (lf 1035933476740448320) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607889) (lf 8855419045659984740416) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 101164197216264) (lf 122610245066907) (lf 122610245066907)) (lf 3260681)) (node (node (lf 2214830093) (lf 12080021528) (lf 2214830093) (lf 2214830093)) (node (lf 1581245) (lf 9150566962934502342742) (lf 1581245) (lf 1581245)) (node (lf 1892455) (lf 7453205263087864905748) (lf 1892455) (lf 1892455)) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 8855301941074556616748) (lf 12148056197) (lf 12148056197)) (node (lf 8486466157489772093574) (lf 1103500666028621846) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140203773485231) (lf 972878686393663536) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302663) (lf 864785690750451723) (lf 1302663) (lf 1302663)) (node (lf 103915460010125) (lf 8855473082258443518004) (lf 103915460010125) (lf 103915460010125)) (node (lf 981902380672499858) (lf 630578719991365640) (lf 981902380672499858) (lf 981902380672499858)) (lf 9445854497302812229816)) (node (node (lf 84023517438318590189256710) (lf 14630838362) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 16107765872) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967070935) (lf 6272559594774731063308) (lf 14967070935) (lf 14967070935)) (lf 3178773)) (node (node (lf 846764701413179532) (lf 16107044888) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 96114251527134608588390430) (lf 9372063002007264231514) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1108016365720846502) (lf 1071957876316946452) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408193))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 8412697176895033917484) (lf 15503646887) (lf 15503646887)) (node (lf 13893198019) (lf 1103478676735262756) (lf 13893198019) (lf 13893198019)) (node (lf 140753663541484) (lf 1071965570347958342) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5436088337) (lf 12080701492) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415255) (lf 828744803935240200) (lf 135804250415255) (lf 135804250415255)) (lf 140204310388959)) (node (node (lf 18143619768329) (lf 1026938369496236043) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 1144040762612105318) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967054497) (lf 720652910354235404) (lf 14967054497) (lf 14967054497)) (lf 3277083)) (node (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (node (lf 1153027619828400288) (lf 1103463281693196296) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1630361895557480490) (lf 972878684648833046) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 87045020344130017658339344) (lf 98966515908636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 1103475376321282056) (lf 5033746499) (lf 5033746499)) (node (lf 131407411765419) (lf 891795194960723990) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1188963496369373188) (lf 3383707) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416508069) (lf 9150611975841031946284) (lf 12416508069) (lf 12416508069)) (node (lf 15772377291) (lf 1103512761596231716) (lf 15772377291) (lf 15772377291)) (lf 811059)) (node (node (lf 11879456909) (lf 1035926879670681652) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 8486484158687564480566) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 6272586614173472079880) (lf 122609976533143) (lf 122609976533143)) (lf 140204243271902)) (node (node (lf 48929945329673) (lf 1144031961552699403) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957911) (lf 128657222615126) (lf 101717107957911) (lf 101717107957911)) (node (lf 140752388292768) (lf 7305658327697637818380) (lf 140752388292768) (lf 140752388292768)) (lf 3211553))) (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 119857237147676) (lf 3422871587) (lf 3422871587)) (node (lf 178127595151364) (lf 134702523580428) (lf 178127595151364) (lf 178127595151364)) (node (lf 1941677) (lf 999900283084193824) (lf 1941677) (lf 1941677))) (node (node (lf 9887580933094851559428) (lf 1105944) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10994466657705893576714) (lf 8486367063997741006900) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 1103503966308384816) (lf 5302214727) (lf 5302214727)) (lf 2007221)) (node (node (lf 12013723795) (lf 1035927979182309430) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 1144024269400817728) (lf 12953460911) (lf 12953460911)) (node (lf 16711885015) (lf 8191102041038283653128) (lf 16711885015) (lf 16711885015)) (lf 3260675)) (node (node (lf 120407194820755) (lf 1080992560946429963) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184565) (lf 131956831289446) (lf 136902151184565) (lf 136902151184565)) (node (lf 15772442819) (lf 6272586620770541846548) (lf 15772442819) (lf 15772442819)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 98967589650476) (lf 55528894341157) (lf 55528894341157)) (node (lf 118210990497987) (lf 1103512760522489876) (lf 118210990497987) (lf 118210990497987)) (node (lf 140203907735787) (lf 909828290939273254) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 647199) (lf 10470088732) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 139650057355316) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 184725470322704) (lf 1103512763877933126) (lf 184725470322704) (lf 184725470322704)) (lf 17114783975)) (node (node (lf 98966046916740) (lf 117661166649351) (lf 98966046916740) (lf 98966046916740)) (node (lf 3557187603) (lf 9150611986836148224064) (lf 3557187603) (lf 3557187603)) (node (lf 120410617757850) (lf 1071931485487349768) (lf 120410617757850) (lf 120410617757850)) (lf 3244301)) (node (node (lf 103914654638235) (lf 1026926274868150296) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559213) (lf 8486529214475047567450) (lf 12953559213) (lf 12953559213)) (node (lf 61029808365607) (lf 7305658332095684329492) (lf 61029808365607) (lf 61029808365607)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1053952275511066668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 1103473178908606496) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855513644349823500462) (lf 108863999754302) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695919) (lf 963864887586111532) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486540) (lf 900825490804703286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106488855) (lf 828743704423596040) (lf 48934106488855) (lf 48934106488855)) (lf 2105533)) (node (node (lf 118208171532435) (lf 15436144742) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447589) (lf 1053962172994764890) (lf 103916265447589) (lf 103916265447589)) (node (lf 17114587351) (lf 7305577262904345001996) (lf 17114587351) (lf 17114587351)) (lf 3162391)) (node (node (lf 6375612447) (lf 1035953265466703896) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 9150666049822886068324) (lf 175926223028256) (lf 175926223028256)) (node (lf 7584145509) (lf 828750302432985110) (lf 7584145509) (lf 7584145509)) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 106113677910173) (lf 900819991501651996) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 1103489669972656136) (lf 14161584323) (lf 14161584323)) (node (lf 1071986469458493610) (lf 720660606935629850) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 900799099506311300) (lf 3506559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416508041) (lf 9372026947921477763116) (lf 12416508041) (lf 12416508041)) (node (lf 13624713357) (lf 1103490771497566246) (lf 13624713357) (lf 13624713357)) (lf 2007267)) (node (node (lf 792721505079361672) (lf 1116991671687872523) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1450033) (lf 8855464076158700388406) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 828750301493461000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249067201)) (node (node (lf 10330573015638421438472) (lf 1117012562409111559) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1107986675685277862) (lf 125358956118106) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7181475939) (lf 5682272796012252938260) (lf 7181475939) (lf 7181475939)) (lf 3195173))) (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 136349911810076) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 1103464382010146836) (lf 15369576645) (lf 15369576645)) (node (lf 69826572574823) (lf 1071944679627030560) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731940485) (lf 125353386082328) (lf 9731940485) (lf 9731940485)) (node (lf 11611234467) (lf 981894682009878580) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 134703463465030) (lf 7449731143) (lf 7449731143)) (lf 8121147479)) (node (node (lf 7748434236364146507923) (lf 1116992772475125814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 126456722931776) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 7305676339897124077576) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 1286173) (lf 1144050654123114616) (lf 1286173) (lf 1286173)) (node (lf 12684976283) (lf 136355146301546) (lf 12684976283) (lf 12684976283)) (node (lf 1603336999258325028) (lf 7453178241490100633620) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3391851) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 100067101294636) (lf 11611185315) (lf 11611185315)) (node (lf 127008023060679) (lf 1103473178237517846) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192058063) (lf 1071957877524906022) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187975) (lf 1080949679992307723) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8486484157588052852788) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 1103503968992739416) (lf 6107586627) (lf 6107586627)) (lf 16577781943)) (node (node (lf 30238247673875) (lf 126457260105830) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170899) (lf 9371999937318829768768) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 8781541966586139164680) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 103914654638229) (lf 136352864600088) (lf 103914654638229) (lf 103914654638229)) (node (lf 12684992669) (lf 8855473103149164445786) (lf 12684992669) (lf 12684992669)) (node (lf 131407143526567) (lf 828759098391920660) (lf 131407143526567) (lf 131407143526567)) (lf 3522871))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 125355869110316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972888033719779464) (lf 1103489671583268896) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 130854232637520) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 1116987274648551468) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1026930678417883190) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 7969660047360073564168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140753864851644)) (node (node (lf 963857191810515078) (lf 16107044871) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424759956) (lf 1035953272043389028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202699612375) (lf 8191020978444014092300) (lf 140202699612375) (lf 140202699612375)) (lf 3293463)) (node (node (lf 4228112407) (lf 1144039658134208536) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 9150666050922397696102) (lf 106115288670369) (lf 106115288670369)) (node (lf 197919610028132) (lf 7305649325995941199894) (lf 197919610028132) (lf 197919610028132)) (lf 3260741)))) (node (node (node (node (lf 286731) (lf 3359063) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 900825489059872796) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 1103500665089097736) (lf 15235342531) (lf 15235342531)) (node (lf 15906726117) (lf 828753601639006240) (lf 15906726117) (lf 15906726117))) (node (node (lf 352267) (lf 94567328481304) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 7896026217641687826484) (lf 12416589961) (lf 12416589961)) (node (lf 13557596300) (lf 1103478677137915946) (lf 13557596300) (lf 13557596300)) (lf 2023635)) (node (node (lf 5570207763) (lf 109963377696822) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 9150620988537844842550) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 6272640657369000624136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105585)) (node (node (lf 10404368998033136959498) (lf 1080989262411497483) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107986125593821334) (lf 136354072559706) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 106993846205060452603936802) (lf 6272568606372032331796) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3227943))) (node (node (node (lf 1335435) (lf 3195235) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 8486484144393913319452) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 1103478675661520916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324303) (lf 792723698531827748) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11610988677) (lf 131950455947288) (lf 11610988677) (lf 11610988677)) (node (lf 15771984035) (lf 1144024268595511348) (lf 15771984035) (lf 15771984035)) (node (lf 16040714443) (lf 134705074077790) (lf 16040714443) (lf 16040714443)) (lf 8523800631)) (node (node (lf 29139004497941) (lf 12885426187) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 139650862661696) (lf 12953460881) (lf 12953460881)) (node (lf 6107521051) (lf 792708306576998408) (lf 6107521051) (lf 6107521051)) (lf 3178761)) (node (node (lf 15944730714125) (lf 1116987273641295896) (lf 15944730714125) (lf 15944730714125)) (node (lf 12617859226) (lf 139654620758136) (lf 12617859226) (lf 12617859226)) (node (lf 1099004218327990436) (lf 828750302298767380) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3260721))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 900825490133614636) (lf 12148121765) (lf 12148121765)) (node (lf 7896134315035445444742) (lf 1103490770423824406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203773485287) (lf 792726997066711082) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302667) (lf 810742494416699403) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 8855464075059188760628) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 6493884492663606050824) (lf 14430134419) (lf 14430134419)) (lf 206716307161176)) (node (node (lf 47832447000599) (lf 14362001415) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466531) (lf 15302459492) (lf 1466531) (lf 1466531)) (node (lf 12913148743045081579550) (lf 5903624713299868942348) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3293455)) (node (node (lf 846764701413228692) (lf 15301640216) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823350956063) (lf 9371999951612480929882) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407143297191) (lf 101165002522644) (lf 131407143297191) (lf 131407143297191)) (lf 3326271))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 136350985551916) (lf 15503515811) (lf 15503515811)) (node (lf 12175256455500754599946) (lf 1103512761327796256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7583965233) (lf 130849266335806) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473609) (lf 864790088797028363) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 6124994647185017716744) (lf 122610110881991) (lf 122610110881991)) (lf 1720444884563640382)) (node (node (lf 18143619768341) (lf 16644104312) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 1053968770064531558) (lf 1499191) (lf 1499191)) (node (lf 140202699579551) (lf 693631312589963276) (lf 140202699579551) (lf 140202699579551)) (lf 3162395)) (node (node (lf 10805829783) (lf 1144046255204073496) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620096901296) (lf 9372063010803357253738) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1630363545429098570) (lf 101165136592918) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3211609) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 13423050780) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1103472078054785036) (lf 1613893) (lf 1613893)) (node (lf 1974509) (lf 792721500716531744) (lf 1974509) (lf 1974509))) (node (node (lf 1400971) (lf 105557411430407) (lf 1400971) (lf 1400971)) (node (lf 101166211170440) (lf 9150404814656219037748) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465227) (lf 1103490772168654896) (lf 5436465227) (lf 5436465227)) (lf 1728691)) (node (node (lf 10403094675) (lf 963870384875814966) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 13423345728) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 189121973370904) (lf 7305658325498614562824) (lf 189121973370904) (lf 189121973370904)) (lf 3187075)) (node (node (lf 10537361555) (lf 1053968765970890854) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 131956697071716) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 7305586274501646270484) (lf 15369789603) (lf 15369789603)) (lf 3162411))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 9150638988642703196188) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1103490770289606676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361578709332567638062) (lf 828759099599880230) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 253969) (lf 774704907143184412) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 126455917625396) (lf 26941055131661) (lf 26941055131661)) (node (lf 184723389923344) (lf 134703328395332) (lf 184723389923344) (lf 184723389923344)) (lf 17114800375)) (node (node (lf 99516339626117) (lf 1080969473014235200) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 9150566950839874437184) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245001371) (lf 972878683709308936) (lf 122610245001371) (lf 122610245001371)) (lf 3293449)) (node (node (lf 1946329101) (lf 1116991671687872536) (lf 1946329101) (lf 1946329101)) (node (lf 1548469) (lf 8486529212276024311894) (lf 1548469) (lf 1548469)) (node (lf 6913024039) (lf 7969714097152671875092) (lf 6913024039) (lf 6913024039)) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 9150449846254446313516) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489704943750) (lf 1103512760656707606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773452495) (lf 1071957878195994672) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433735) (lf 109962705862663) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 9150620987438333214772) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 5534689829625983565832) (lf 1761367) (lf 1761367)) (lf 1121531563521802424)) (node (node (lf 84023517546404981246148614) (lf 15301640199) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328347856916) (lf 16644636792) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967070927) (lf 6493920523659648335884) (lf 14967070927) (lf 14967070927)) (lf 3195157)) (node (node (lf 1302559) (lf 16643981336) (lf 1302559) (lf 1302559)) (node (lf 11732696719070564040734) (lf 8855473108646722584676) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1071983720075411622) (lf 882786895388983316) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3440961))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 8855419034664868462636) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698537163) (lf 134702523777060) (lf 14698537163) (lf 14698537163)) (node (lf 1153054011731837104) (lf 8781623065464292442182) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5436219409) (lf 12080021515) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631495) (lf 7305586267904576503816) (lf 122609976631495) (lf 122609976631495)) (lf 1153061708850118878)) (node (node (lf 48930482233367) (lf 1035945571099918422) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512784544503578646) (lf 1144042961635360874) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248805025) (lf 7305631306099873546252) (lf 17248805025) (lf 17248805025)) (lf 3293467)) (node (node (lf 14966579351) (lf 8043555121041219354652) (lf 14966579351) (lf 14966579351)) (node (lf 9445602263833815416992) (lf 1103464381204840456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407546245323) (lf 999900282413105174) (lf 131407546245323) (lf 131407546245323)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 10625473221738958618640) (lf 8043591149838238384156) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5570650179) (lf 1103478674856214536) (lf 5570650179) (lf 5570650179)) (node (lf 129207851638955) (lf 8191246163922941165590) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1188963496839159814) (lf 3408255) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11208532105) (lf 8855473077860397006892) (lf 11208532105) (lf 11208532105)) (node (lf 129207314768067) (lf 1103478676869480486) (lf 129207314768067) (lf 129207314768067)) (lf 679987)) (node (node (lf 10805715081) (lf 1053941275965161483) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 8855419040162426601526) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068439) (lf 7305604282303086018568) (lf 135804653068439) (lf 135804653068439)) (lf 17249067257)) (node (node (lf 48930482233353) (lf 1026940568519524363) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107859607) (lf 131955757547606) (lf 101717107859607) (lf 101717107859607)) (node (lf 17181687968) (lf 8191102043237306908684) (lf 17181687968) (lf 17181687968)) (lf 3244321))) (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 125354795368476) (lf 6644097059) (lf 6644097059)) (node (lf 13490495683) (lf 134699570151436) (lf 13490495683) (lf 13490495683)) (node (lf 1957999) (lf 1071957877122252832) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 196619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10994736874783047434250) (lf 9150449850652492824628) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 1103512762401538096) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 14161207443) (lf 1080963973643681803) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 117660629778496) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043081) (lf 8781397851398063046664) (lf 136903762043081) (lf 136903762043081)) (lf 3318163)) (node (node (lf 14698143899) (lf 1117021359777448042) (lf 14698143899) (lf 14698143899)) (node (lf 16711622837) (lf 136354877866086) (lf 16711622837) (lf 16711622837)) (node (lf 15772442787) (lf 828747003763834900) (lf 15772442787) (lf 15772442787)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 8412526040109193527340) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007083520195) (lf 1103466581167652886) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192090831) (lf 101166210482214) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647215) (lf 10469212171) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 8855401024664405458996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728595) (lf 134703731048522) (lf 1728595) (lf 1728595)) (lf 17114783959)) (node (node (lf 810733704834072708) (lf 119860190339162) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282405043) (lf 9371972915721065496640) (lf 12282405043) (lf 12282405043)) (node (lf 999919527894007962) (lf 7453376393276635529224) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260685)) (node (node (lf 86322065875085) (lf 1080969471201902616) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 8855464095949909688410) (lf 12953559197) (lf 12953559197)) (node (lf 56631493189671) (lf 8191102047635353419796) (lf 56631493189671) (lf 56631493189671)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1144024268058640428) (lf 1368103) (lf 1368103)) (node (lf 118760746303684) (lf 1103478676466827296) (lf 118760746303684) (lf 118760746303684)) (node (lf 9372026984762365821102) (lf 118759604551742) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7600842271574581133446) (lf 1026915279751708683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641470487) (lf 666607515802435592) (lf 52232641470487) (lf 52232641470487)) (lf 2007277)) (node (node (lf 118209782145171) (lf 15435874315) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447573) (lf 1080983770759037018) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038111) (lf 7453151215494289850380) (lf 14967038111) (lf 14967038111)) (lf 3211543)) (node (node (lf 2080595991) (lf 1053967664244621336) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 9372026978707803340900) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121016421) (lf 7305631311597431685142) (lf 8121016421) (lf 8121016421)) (lf 3178821)))) (node (node (node (node (lf 286727) (lf 3342673) (lf 286727) (lf 286727)) (node (lf 10805829789) (lf 100066027552796) (lf 10805829789) (lf 10805829789)) (node (lf 15235326147) (lf 1103490769484300296) (lf 15235326147) (lf 15235326147)) (node (lf 1062978719843958954) (lf 7305631313796454940698) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 12416589989) (lf 7084369478396991160372) (lf 12416589989) (lf 12416589989)) (node (lf 15906463885) (lf 1103492970520854566) (lf 15906463885) (lf 15906463885)) (lf 2007251)) (node (node (lf 1204243) (lf 1116991672963498036) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 9150611981338590085174) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571222) (lf 7969714090555602108424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249018097)) (node (node (lf 10404098780955983101962) (lf 1117012563684425818) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1107986675685277846) (lf 126458467762266) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6778806307) (lf 5903633724897170210836) (lf 6778806307) (lf 6778806307)) (lf 3227941))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 139648446742556) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 1103469879568367636) (lf 13490495621) (lf 13490495621)) (node (lf 62129856897071) (lf 828753601907441700) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10537279629) (lf 125351036649483) (lf 10537279629) (lf 10537279629)) (node (lf 15772000427) (lf 1026930678283665460) (lf 15772000427) (lf 15772000427)) (node (lf 7449862223) (lf 134703731900490) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 1220629) (lf 109964048203787) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 128655746220096) (lf 16174686381) (lf 16174686381)) (node (lf 6376087635) (lf 7453250292487068925960) (lf 6376087635) (lf 6376087635)) (lf 3514795)) (node (node (lf 18143888236565) (lf 10469212184) (lf 18143888236565) (lf 18143888236565)) (node (lf 12013887643) (lf 139653681234026) (lf 12013887643) (lf 12013887643)) (node (lf 130307497435301) (lf 7969687075554907602964) (lf 130307497435301) (lf 130307497435301)) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3441003) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 8412535047308448284716) (lf 12148056227) (lf 12148056227)) (node (lf 127007486173379) (lf 1103478675795738646) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507192058031) (lf 891803991053746214) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302673) (lf 1116978478555529244) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 8855419039062914973748) (lf 95119232770189) (lf 95119232770189)) (node (lf 12470404365078690807826) (lf 1103512765085892696) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16577650871)) (node (node (lf 47830433718291) (lf 131954818211952) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499315) (lf 9150666030031676768320) (lf 1499315) (lf 1499315)) (node (lf 52232909938767) (lf 1071931485487497224) (lf 52232909938767) (lf 52232909938767)) (lf 3211535)) (node (node (lf 103914654638221) (lf 139651399532568) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356211759) (lf 9371981937213971415130) (lf 35738356211759) (lf 35738356211759)) (node (lf 127008828350631) (lf 8781442893991406600212) (lf 127008828350631) (lf 127008828350631)) (lf 3244351))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 10847144912192639614982) (lf 126455380754476) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118760746303624) (lf 1103490771094913056) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584211025) (lf 999917876880851032) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1035937877672640566) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 8781316786604770230280) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2089087)) (node (node (lf 963870385950048390) (lf 16107233392) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002839869819446395028) (lf 1080989268317175908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245099679) (lf 8781316788803793485836) (lf 122610245099679) (lf 122610245099679)) (lf 3326231)) (node (node (lf 6375596055) (lf 1080990361923141656) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 9372026979807314968678) (lf 141300197695665) (lf 141300197695665)) (node (lf 197920146980966) (lf 828753600967917590) (lf 197920146980966) (lf 197920146980966)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3408215) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 105563585773596) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 1103512759717183496) (lf 14161633475) (lf 14161633475)) (node (lf 1941739) (lf 7305658338692754096160) (lf 1941739) (lf 1941739))) (node (node (lf 614411) (lf 98965106622488) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 8043600170231632674868) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15839346828) (lf 134702523875376) (lf 15839346828) (lf 15839346828)) (lf 2023603)) (node (node (lf 1812127763) (lf 109963377033227) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 9371981917422762115126) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777753) (lf 828753600028393480) (lf 1777753) (lf 1777753)) (lf 17248952513)) (node (node (lf 87421711769747) (lf 1117018060974129252) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288719541) (lf 139652607492186) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504023779) (lf 6493929535256949604372) (lf 15504023779) (lf 15504023779)) (lf 3260711))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 8855419025868775440412) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 134702523645972) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 891813892295540772) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11611119757) (lf 136348502523928) (lf 11611119757) (lf 11611119757)) (node (lf 8633859947400709554314) (lf 117659824472116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 134706147819630) (lf 14966972615) (lf 14966972615)) (lf 7986798679)) (node (node (lf 29138736029701) (lf 12886040640) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174817457) (lf 8412697187890150195264) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 101164197068808) (lf 52232909840411) (lf 52232909840411)) (lf 3211529)) (node (node (lf 18143888187405) (lf 1144008871808172056) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366039781530) (lf 8412697199984778100822) (lf 103366039781530) (lf 103366039781530)) (node (lf 9003074083391570215076) (lf 720657308400746516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 105564659515436) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 1103492969447112726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411994831) (lf 972878685991010346) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433739) (lf 819749693805658123) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 9150611980239078457396) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 7305541231908302716936) (lf 14698569923) (lf 14698569923)) (lf 1153058410315284696)) (node (node (lf 47832447049751) (lf 14362402902) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466515) (lf 15436677222) (lf 1466515) (lf 1466515)) (node (lf 12913288357382309134366) (lf 6051198665889813790732) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3326223)) (node (node (lf 846764701413228684) (lf 15435874328) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11732417495893667069982) (lf 9150666044325327929434) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805189808295) (lf 972878684514615316) (lf 135805189808295) (lf 135805189808295)) (lf 3350935))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 139649520484396) (lf 12282355879) (lf 12282355879)) (node (lf 12175328513094792527882) (lf 1103473179177041956) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792661942320) (lf 1071978764487606334) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957257) (lf 109963242799115) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 6272568599774962565128) (lf 122610110881943) (lf 122610110881943)) (lf 1720444884563509310)) (node (node (lf 13745439023113) (lf 16643981323) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 1080990367828803686) (lf 34638307581975) (lf 34638307581975)) (node (lf 9371950412022486253726) (lf 7305604284502109274124) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195163)) (node (node (lf 14966595743) (lf 1144050653250650136) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620096901280) (lf 9372063014101892137072) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1630363545429098538) (lf 891813891356016662) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1026930676673052700) (lf 2617548835) (lf 2617548835)) (node (lf 178125514752004) (lf 1103473177566429196) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175177901) (lf 8781442900588476366880) (lf 16175177901) (lf 16175177901))) (node (node (lf 1663115) (lf 105562444922904) (lf 1663115) (lf 1663115)) (node (lf 101166882275464) (lf 900825490670485556) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465223) (lf 1103492971191943216) (lf 5436465223) (lf 5436465223)) (lf 1108019663920054450)) (node (node (lf 12013707411) (lf 981884783653765174) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333661712) (lf 981894682815184960) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1549304248486510616) (lf 7453232278088559411208) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3195139)) (node (node (lf 120407060603027) (lf 1080990363735162982) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 136354743648356) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772475619) (lf 7969669061156398088212) (lf 15772475619) (lf 15772475619)) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 9150666010240467468316) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736550504384708614) (lf 134700107169812) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110621361578709332299202606) (lf 101166210334758) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647185) (lf 819740897712504843) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 128654940913716) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271052884099088) (lf 134703462613062) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16712130791)) (node (node (lf 810733704834072708) (lf 1116998270033264704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466419) (lf 9371927879724791709760) (lf 1466419) (lf 1466419)) (node (lf 122060489244874) (lf 999900281473581064) (lf 122060489244874) (lf 122060489244874)) (lf 3326217)) (node (node (lf 10477894764999764770828) (lf 12214255640) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1548461) (lf 8855464093750886432854) (lf 1548461) (lf 1548461)) (node (lf 7449927751) (lf 8781370836397368541204) (lf 7449927751) (lf 7449927751)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 13423181868) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125765) (lf 1103469879971020826) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773452463) (lf 972874282441506864) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695879) (lf 109962705862667) (lf 1695879) (lf 1695879)) (node (lf 6936768500368374268044) (lf 9371981916323250487348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775721043) (lf 5903624711100845686792) (lf 52232775721043) (lf 52232775721043)) (lf 1153058410180837560)) (node (node (lf 84023517546408279848181766) (lf 15301927012) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347742228) (lf 17047289982) (lf 169328347742228) (lf 169328347742228)) (node (lf 17114587355) (lf 828743704692031500) (lf 17114587355) (lf 17114587355)) (lf 3227925)) (node (node (lf 2214846491) (lf 17046683672) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 9150621013826612281444) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 81369229672468) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473729))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 9150566939844758159404) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772278987) (lf 1103490771363348516) (lf 15772278987) (lf 15772278987)) (node (lf 1153054011731837104) (lf 8781650087062056714310) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 82209907429036952849055752) (lf 12080734260) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631447) (lf 7453160220494521352200) (lf 122609976631447) (lf 122609976631447)) (lf 140754603131118)) (node (node (lf 48929945346057) (lf 1035945571368353878) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512780695877238806) (lf 1117024662405972080) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17248755873) (lf 7453205258689818394636) (lf 17248755873) (lf 17248755873)) (lf 3326235)) (node (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1103469878763061256) (lf 1597507) (lf 1597507)) (node (lf 130307900137643) (lf 1071957876451164182) (lf 130307900137643) (lf 130307900137643)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 10625612834976808796176) (lf 8412526031313100505116) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 134702523547656) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458690250) (lf 6272613645666841002010) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 13490004101) (lf 3441023) (lf 13490004101) (lf 13490004101)) (node (lf 12416589991) (lf 9371981911925203976236) (lf 12416589991) (lf 12416589991)) (node (lf 8634058124478159274122) (lf 134702523793446) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1666396739890462770)) (node (node (lf 11879456905) (lf 1080962874132037643) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 9150566945342316298294) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 7453178234893030866952) (lf 135804116066455) (lf 135804116066455)) (lf 17249067249)) (node (node (lf 10330573015638421454868) (lf 1035947770391609434) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135802102669479) (lf 136353804124246) (lf 135802102669479) (lf 135802102669479)) (node (lf 17181638816) (lf 765688906628022284) (lf 17181638816) (lf 17181638816)) (lf 3277089))) (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 128653330300956) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 134699570298892) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929895) (lf 87966299439136) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9887652997286160605194) (lf 1138712) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11745468587) (lf 13423247412) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 16443179070) (lf 7449731147) (lf 7449731147)) (lf 8523817079)) (node (node (lf 12013756563) (lf 1080963975456096310) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 119859653066816) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711885001) (lf 6494019600652427411464) (lf 16711885001) (lf 16711885001)) (lf 3350935)) (node (node (lf 14698111123) (lf 1117024658312331376) (lf 14698111123) (lf 14698111123)) (node (lf 16711688377) (lf 139653412798566) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 693635710636474388) (lf 1876069) (lf 1876069)) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 8486313016404165951532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118211393167559) (lf 1103469879702585366) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507192090799) (lf 972878685722574886) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81605370723245044590002182) (lf 10470121500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 9371909858729212428340) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107619411) (lf 134704670638160) (lf 6107619411) (lf 6107619411)) (lf 17114783927)) (node (node (lf 98966516703364) (lf 125357748445284) (lf 98966516703364) (lf 98966516703364)) (node (lf 1482931) (lf 9150620994035402981440) (lf 1482931) (lf 1482931)) (node (lf 745501) (lf 891787498379329544) (lf 745501) (lf 745501)) (lf 3293453)) (node (node (lf 103914386186381) (lf 1638424) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058221) (lf 9150612001129799385178) (lf 12685058221) (lf 12685058221)) (node (lf 61029808136231) (lf 8781397857995132813332) (lf 61029808136231) (lf 61029808136231)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 117659287601196) (lf 56628540137507) (lf 56628540137507)) (node (lf 972888033719779464) (lf 134702523744288) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9372026984762097385646) (lf 1071965575314260038) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187857) (lf 1035922481624170540) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 13423263798) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 7305577260705321746440) (lf 52232641372183) (lf 52232641372183)) (lf 2007229)) (node (node (lf 118209782210711) (lf 15704580202) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973625493) (lf 1117012567778066522) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114587343) (lf 666609716033650700) (lf 17114587343) (lf 17114587343)) (lf 3227927)) (node (node (lf 4228112411) (lf 1080989262411497496) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 9372063007504822370404) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121098343) (lf 7969714098252183502870) (lf 8121098343) (lf 8121098343)) (lf 3195205)))) (node (node (node (node (lf 548871) (lf 3195219) (lf 548871) (lf 548871)) (node (lf 12953329823) (lf 8043600157037493141532) (lf 12953329823) (lf 12953329823)) (node (lf 13624729795) (lf 1103492968507588616) (lf 13624729795) (lf 13624729795)) (node (lf 1071985919098699946) (lf 828753601236353050) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 106507) (lf 1105931) (lf 106507) (lf 106507)) (node (lf 11879620745) (lf 900819993112264756) (lf 11879620745) (lf 11879620745)) (node (lf 15906414733) (lf 134701315129382) (lf 15906414733) (lf 15906414733)) (lf 2007219)) (node (node (lf 1543675923) (lf 1144013269854748683) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 9371972910223507357750) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076770979996205891734) (lf 6493992579054663139336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105593)) (node (node (lf 85232590831888008332066826) (lf 1035953267949748324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 128657491050586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 6051207677487115059220) (lf 7181492323) (lf 7181492323)) (lf 3162407))) (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 8043744272225569259548) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 1103472078591655956) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574767) (lf 765702100767555620) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11611021453) (lf 126452897726488) (lf 11611021453) (lf 11611021453)) (node (lf 11745452195) (lf 1035937877538422836) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 16443179088) (lf 13893198023) (lf 13893198023)) (lf 8523800679)) (node (node (lf 29138736029715) (lf 109964048818240) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607917) (lf 131954281152576) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087627) (lf 7305703361494888349704) (lf 6376087627) (lf 6376087627)) (lf 3547567)) (node (node (lf 18143888236557) (lf 11543085080) (lf 18143888236557) (lf 18143888236557)) (node (lf 12617924778) (lf 136355548954736) (lf 12617924778) (lf 12617924778)) (node (lf 1099008066820260036) (lf 6125039689778361270292) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3457387) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 9150404810258172526636) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 134702523662358) (lf 127008023044291) (lf 127008023044291)) (node (lf 140203907735759) (lf 8191246172719034187814) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433745) (lf 1116978478823964700) (lf 1433745) (lf 1433745)) (node (lf 103915460059277) (lf 9150566944242804670516) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698602707) (lf 5460866824533992112136) (lf 14698602707) (lf 14698602707)) (lf 9372063017957162926262)) (node (node (lf 30238650343447) (lf 136352864723064) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 14362935382) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451415) (lf 5534689831825006821388) (lf 69825364451415) (lf 69825364451415)) (lf 3244303)) (node (node (lf 103914386137229) (lf 14362001432) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356211743) (lf 8855491117547673960538) (lf 35738356211743) (lf 35738356211743)) (node (lf 135805726941383) (lf 101165002375188) (lf 135805726941383) (lf 135805726941383)) (lf 3277119))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 128654404042796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118760746287240) (lf 134700912476192) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584210993) (lf 1071975470918910040) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957261) (lf 1144008871808172043) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748167) (lf 5682272789415183171592) (lf 119311441748167) (lf 119311441748167)) (lf 69826438225983)) (node (node (lf 963870386419851398) (lf 16107044875) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9002857884217955877012) (lf 1117018065336205412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202699612319) (lf 6272586616372495335436) (lf 140202699612319) (lf 140202699612319)) (lf 3408153)) (node (node (lf 6375858207) (lf 1117021358502264856) (lf 6375858207) (lf 6375858207)) (node (lf 141300197630113) (lf 9372063008604333998182) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925227) (lf 7305658333195195957270) (lf 1925227) (lf 1925227)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 12953329809) (lf 8043645193033766928412) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 1103463281961631756) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 747685504442744864) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155211) (lf 100064618266648) (lf 1155211) (lf 1155211)) (node (lf 101166882275492) (lf 8412535051706494795828) (lf 101166882275492) (lf 101166882275492)) (node (lf 15839297676) (lf 134701986070576) (lf 15839297676) (lf 15839297676)) (lf 1859795)) (node (node (lf 5570224147) (lf 12214919222) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 9150666024534118629430) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882073) (lf 747672309095251976) (lf 66526426882073) (lf 66526426882073)) (lf 2105537)) (node (node (lf 10671595675) (lf 1117018061242564708) (lf 10671595675) (lf 10671595675)) (node (lf 12416639157) (lf 126459138850916) (lf 12416639157) (lf 12416639157)) (node (lf 15772459235) (lf 828744804740546580) (lf 15772459235) (lf 15772459235)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 8855464061865049227292) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 134700107022356) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438291503) (lf 972878685588357156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6346382602072256233604) (lf 136348770959384) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 119858847760436) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 134703462531134) (lf 16040714439) (lf 16040714439)) (lf 7986798647)) (node (node (lf 10182728842672787832836) (lf 1026926274868150283) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174686353) (lf 8486484164185122619456) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066955) (lf 891813890416492552) (lf 122610245066955) (lf 122610245066955)) (lf 3227913)) (node (node (lf 2214830101) (lf 109963242799128) (lf 2214830101) (lf 2214830101)) (node (lf 11946770586) (lf 8855419057754612645974) (lf 11946770586) (lf 11946770586)) (node (lf 1099008066820014244) (lf 7305631310497920057364) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3326257))) (node (node (node (lf 10000343173) (lf 3260783) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 8412580083304722071596) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 134700241387542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407411994799) (lf 101166881570864) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695883) (lf 819749699509993516) (lf 1695883) (lf 1695883)) (node (lf 130304007577741) (lf 9371972909123995729972) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 7453115184498247565320) (lf 14698569875) (lf 14698569875)) (lf 1153058410315284664)) (node (node (lf 84022336846697872777953286) (lf 14362435670) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 15705112682) (lf 1482805) (lf 1482805)) (node (lf 105785658223678075989245982) (lf 6124985642184786214924) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490065)) (node (node (lf 846763051944411276) (lf 15704342552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732696719620923834398) (lf 9372026973210245202010) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1108016365720846534) (lf 999900282278887444) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375425))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 9371909854331165917228) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 1103475378200330276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303419363505) (lf 999907975236288582) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 109963243511860) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 128655075131446) (lf 7449468971) (lf 7449468971)) (node (lf 119311441649815) (lf 6493929528659879837704) (lf 119311441649815) (lf 119311441649815)) (lf 141304358887647)) (node (node (lf 48929945346069) (lf 17046757502) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437260579116744491030) (lf 1117019164847833190) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 17248805081) (lf 6272613637970259607564) (lf 17248805081) (lf 17248805081)) (lf 3244315)) (node (node (lf 10671579287) (lf 900814493943431196) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620096835744) (lf 1103458883646619656) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1630363545428901930) (lf 101165136740374) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 1144024266984898588) (lf 2885984291) (lf 2885984291)) (node (lf 1459221259480481796) (lf 1103475376589717516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941733) (lf 101165807681568) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 13422878744) (lf 1155085) (lf 1155085)) (node (lf 101166882259080) (lf 105565196386356) (lf 101166882259080) (lf 101166882259080)) (node (lf 6376005711) (lf 134701986218032) (lf 6376005711) (lf 6376005711)) (lf 2040053)) (node (node (lf 14161191059) (lf 1026920777309929483) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 1026930679088971840) (lf 11879702701) (lf 11879702701)) (node (lf 189124053770264) (lf 747672310303211528) (lf 189124053770264) (lf 189124053770264)) (lf 3227907)) (node (node (lf 14698127515) (lf 1117019160754192486) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 139653278580836) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 8781325800401094754324) (lf 15504007363) (lf 15504007363)) (lf 3244331))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 9372026939125384740892) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504854511622) (lf 1103500665894404116) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 110621361574202983892762670) (lf 882806693175001126) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385035) (lf 819740903416971292) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 131953475846196) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884099088) (lf 1103500669249847366) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16712130775)) (node (node (lf 85771907383428) (lf 1638535) (lf 85771907383428) (lf 85771907383428)) (node (lf 3691421747) (lf 8634103152771341254720) (lf 3691421747) (lf 3691421747)) (node (lf 122060489244826) (lf 1071957875511640072) (lf 122060489244826) (lf 122060489244826)) (lf 3178765)) (node (node (lf 88521223397525) (lf 1026920777309929496) (lf 88521223397525) (lf 88521223397525)) (node (lf 1548445) (lf 8855473100950141190230) (lf 1548445) (lf 1548445)) (node (lf 7449927719) (lf 828752501322055700) (lf 7449927719) (lf 7449927719)) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 981894681473007660) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 1103478676064174106) (lf 110514274869385) (lf 110514274869385)) (node (lf 9372026984762366017742) (lf 999895880608383024) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1433759) (lf 11543830572) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 9150666023434607001652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775721031) (lf 6124985639985762959368) (lf 52232775721031) (lf 52232775721031)) (lf 2105589)) (node (node (lf 84023517546408279781031942) (lf 15301640203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740197) (lf 1144031966519083094) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967070879) (lf 666609714825691148) (lf 14967070879) (lf 14967070879)) (lf 3277077)) (node (node (lf 2214846487) (lf 1117010363385823256) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 9371981942711529554020) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720617126) (lf 1071938082557116436) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506497))) (node (node (node (lf 9739988966106397196292) (lf 3416479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 9371927868729675431980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 134701180911652) (lf 14698504387) (lf 14698504387)) (node (lf 140753663525040) (lf 8781623067663315697738) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 9731940489) (lf 963869285364187188) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 9371909859828724056118) (lf 11879702699) (lf 11879702699)) (node (lf 118211661586583) (lf 7969669054559328321544) (lf 118211661586583) (lf 118211661586583)) (lf 140754603131102)) (node (node (lf 18143619751945) (lf 1080981567373705302) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503480342) (lf 125358687682646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17181688024) (lf 738667308863750156) (lf 17181688024) (lf 17181688024)) (lf 3440925)) (node (node (lf 35736342732825) (lf 8855211860285916020764) (lf 35736342732825) (lf 35736342732825)) (node (lf 4765294659) (lf 1103472077786349576) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962059) (lf 972859988790198294) (lf 131407411962059) (lf 131407411962059)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p32881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4640a1407d840601f2674cce90366335a7e4c1f31e4701d47914fc7812204440d6818c9f8b168c01e4fc3858a3f063df87a990c21ea26dcc7130cfd1e7603a81f302d11b5629286bf0da909ae037879f04d61e726becd7d035e06b46b24d7d9afa06cc6dc4fbf85de03dc1ef83169f7b048c1db4f3b9e761e727b5c62309213c4601c814488b701e422d47d183ea15d23e6c3bd07651e5e38387008f2720b43e843f99ed61e5a1edc2f903ce3c441ed879310d61f321f8c3f90dc60fc2400c7d510011dce43d877284d721ac43e878d0f261ebc123826b0bc60c627ddc07703e60e140b44fb983e603927dbc40708653ed6225850e9eab3d541524b0396062c142f18b009f6301bc135475180e63ec2063c751018d3ece33984bc9f6314840454faf80de0dd47994fad864603927d5c32501c91d7e42c875e9f531fbc3994fa78fc61f841f24fa5812e3e8e04e84949ec33d841044f8588063e12799cf33018d3e861798f108ffb21f43fe4f9b81360bfc072474b80d6031c3a5887b0e6602040038f129e730cc407247f3818e3ce40ac474f818e1d2c3a7887b10d61ccc3f98f9b0871121e04e84869f3f200c25d4f5180ee0c040724085810a3d441044f9983ce02447cc4f9d8ce212f27cdc0090101284e1ef8a129e430dd47904f99822a0dd47a74f97808202927cac7370f3d3e4e07984a30e413e4624d806b080610ea7c7c06b08753e36081867e8eab1d540634f8b8dde0f6a7c4c0c70e9621ec39980809f0f01ac0bc81589f0b17c423b4f838e6e201a390c06b0e413e063a580c69eff0cd41fb4f139e2609aa432c87f10ca1a1a7bbc06b1eed3df639b87b09ef703c47bcc06b01093dde022807c9eeb05e407882ed1e413dce0358f309ee30f7c18d4f2180d63cfc416879704d2005c0038f209e7f01ac39d876b1e7d3cce799826e8f9f21643e74f25818e3c941044f29803a031c794871c8f4320b43d04f6f860619a27b6c07503f613d40b547e990d61fa23fcc7d50ff13dae416877a8e9b1d340634f2b818e3cac0c64ea1818e3a8425d4f69818e1304750cea10e953d9e18186789ecb3d741f242039ea2080a7b1c7370e850a8e04982a29ec31d9c3c24f5f901a1f543a447478f4220b43a34f41812e040c1698f409ebb21c43ed4f5b93ae04cc513487190e621c23a9c753018d3d6640b883111153d5e0b9835a9e073c0c1ac485f8202217a440c88311023c1a393c0ff0e4d3d560638f290f391e6e43d879a9ea721ac3c94f518f0a1cde43587369e9f01b40638f3902bd3d3620484969e97023c15f80a49e93015c762474190fa1d02786cf0d06313d0602f80b69e6f21f43ce4f339e6e1e4a3c7c06f1e811c9e04b8055016d1c963fc80c70e4e1d5238dc78f0f2e1c6c39287330fee3cca7a3c74f018d1c86063874b0e9e1c6c39087330fe63cce79980809e8b21ac3f94f438f2e20b43fb4f41844209aa79fc07d000a055a79ec0a1062e1d0479dc87d0f5d3cd679a80c68ecf21ac3b34f398ece3cde435874e9e6b1d4475f81568f6b1c943da4f33801210ea42fc0970392217a3b1c87b0ec53cc603e8f0b818e3c2c399477990b21de278ecf1d0f1d3cbe0f281569e5b21ec3c7477590fa1dd23f7c87b0fdd3cae3ba8f2990fa1d32793c78104093c9678587809e4704640b447698ed221643ca4f2182ae01f478fc7631e3b21ec3994f1b8f061d6e43e875a9d6f027475b4f198e4a1e5a78bc2150b093c56442884b90fe212a789c797018e1c943a94f11844209a2787c3171e1b031c3d68f0b90f61d2a42fc05d016d1cae395885e8f97152c2c2472f8e0e192437e42338e5e1f2a118c23104661a72398c73111013c2605684969e0f1a9c37a4f058da60d6c781c86f0f7721fc3dd4eff8d463bfa398c73110da1b4a780c3c90dd53bfe1a2836a9dfb1a7c38686d69df71a7c38686d49df31a9c3694ef7845600f277ac6b30de91f163eb87bd91061f12394c7bd07c61ca43ed4ef39102220c3dc4ef1867e0d6a777c15306f5219e43386868ee31aec37e472d8e5a1dc2776c69f0da93bae10a85869dd31ca43e4837a9027220c4094ee787620ecc1a982b49dcb21cc3de432786720c9c0724ee3846e0c1c15a4ee182a613aa76fc68b1d313b7618a820107c93b6e18282b49db3185424184909daf1c1436b4ed58d660f441bc4ed38a0613ec0954ea3893a19cc7514ed1813a12bc20784869d9f1a8c1d083c106d11b7638786dc9d9b001c00082ed04d60c643c7887b0f593b2e1de83b49d930f0c3754ec780f2115436484529d8b01cc082808a9d8700240028001093a138c21c81591d831fd475fc8590ed13af61dd834706d13aee04d83b4845b035c06e803c845708ac116869c9d7301e425784529d6f12c42434eb5820a07cc10c4eb38cf219fc18184b901c93ac608f84d89d5f1a4434b850c9d47002400084391d4612f2756c7110db912fe24d84be9d57041403984630115209643d88249d53046409f4ea78a4e1b72752c4bb1d471fbc750c87b1005144618186668a171444349850a9d3f1a8c12d85b69d3b1c5c3754e9b8c461a341e586ea9d330f14375483990fe20e274bc68d0c461baa74ac5d31d093a4e3798e9190da3a3e44188809d1b1aac28b86d29d1704a40d44e898d5a1b4a743c6d30d020d62742c22f060a09fa741c3130581) (ReplayFast.packedGroup 6 0x120c29e50b988fe14f285bc59b007942d637486e30cf10fee38a833507f542ce2158496a1631f9c40250af90de1b4a7e6c6a11f9942ae855835aa15b166c2cc803ca1571a043694f39812a024c2fb432186423ce2854c3bd0dd5429e0cf853ea14b194432790a3a13e1612850c65101c93d767ae83e2a13f084c10680e4a13b0c4c161509ba12e14f284cc7ab0589425e34986fea12b0ab43045093855a0eba848c2290569423e04a80930bf1423619483f28bf3162c2fc508b80de1fdc7a28f191e8e004c7d85089812a129c4185087812e040407250858dd21242841c40708ba114a7a6cf4d090d42063a087f0a0ff100c83ec43b20f73ea404043d585de0f7c1ea5079808e41de0798080a0eb1674303507385de0f7c3a9879307a941c67d4807e9d1702642b3855d01ca00ac0d445398a723a2a837c59d0cc941b633685bd0c7141ae34e822b007a1664131506987be078403e506783d60dd40ab5065899e156429e5009880e140c804506381de0134052500f8c26403a830c733010140c68188eb4a0bf13840af505d816a075282dc04501013f162d28fc4a0b317242e7869c8f3f088417982a50f3e3d4c1ba8fa0a0af158c2bf44138826104434e50558ff210e2795c09305ea3caa829c13f20a30f241b44f5581260bd47aa504f9e3a3ec21f4c3ef07d21baa826c64f0df5412e10e8f7720933c741345047868a0da2822c4610115410e25a845aa083127c41843e787ce1baa81fc6c50e12158c37f50078082401a81ec73d101a130281dc1fb02d140e6181833b0cef186c33b86eaa06f185430650358f8a0f82793c7631e4d40ce2cb85aea0630ca43934fb980ea3ee2817c5890b5540b62958192a0571c2c37e502985ea1dcc3cd9027002e0a92813c1e70319409630d86eaa047199c33290218b3a183280fc3ff0871407632280e4a03720cc3cc501982d600e42295017840a405605187410f05404e7d8801b0875404617685bf0cde18e2807c5970c194036308860ca0173e0c25d5009896a114a803cea700fd401630f849485b70d643dd87d907c100760ac8ebf00390b6616d82d90dd5400e273815ea00320c47934fff8eea06327fec03704c53fee09c824d00793fe61df81d29fef04dc3af801c9feb18342cb85a504c53fce203845a9fe30ffc7944fef8e661dcc0c642e185c208627f6c5791dd93fae26d85b908b53fa611582629fcf1cdc0404fe5896e101c22a4fe381e63dc27f0c6a30d3e0ea27efc80f0f713f762e08fdb87fe10ea7ecc6151b713f5e25b80e485c30efc0eb42dd85c21ba416e4fd5839a02da7e9c6150dd53e6601b812306d6098a7cbc42b0c3e3b7c2d74f938e6e3de27c7c61705c53e1e0d587269f0b1f841f1440b881a102c34e4f8183d220c27bac07f1e3e3cba7b8c671094212f279ec7090d8a158c37d4f338f7a1ee243ec0ed00960afc43e4f13872205aa788c3671d77018c0a14ea78e6a3a8e3a080a287231b341c5438987121a541c848838ce6130a042c06b010921fe0138f1090fb023c79e487b80de3c4a439c06f1e6521ae04a8f928e3701c438d43db80de0f6a434c0f50975219e1778f7090c702547c2486185f23e6242ec0fb1d45216e04c8eba90b3077c7c3485383be3dd2427c49d1f1d21260478f96908f1a7c753408180d60202041c06b010501fe035807e831b02440c6426980de09a2052c08f014902a604780a8831f02440c741938122064a21ec071087910ee038843a8143023c0504475812a11d221cc071087111060388440887f01c421f419181220642136c06f04d909c6037827084df01bc137415f80da057a0acc06d02b1056e036815a82bb01b40ae415780da055a239c09508e5028e04780a2814f023c05342a581260a9223bc09508ed1b5634f86d4908b21cc43347c990e61f2241dc87310751e9643f87a4899b21ac266471f90d61c7a421c86b10852076435881c8f1b21ac3c6475d90d61d72418c87b1f011c6643d87188ff721ec42947e390f61fea3f0c7e30fc11f0e3f187c28f571f8c3d540fd906203f240bc831102d20f6430884e906b218441e480f9106203a3eac8831091164e3ea859290671f5442e482f8faa211a416c7d5105d20863ea8820901b1f5440647ed8faa1fb2415c82d10b5208e4168844903f2164415481190b2207a3c3c8590f0d1d5e43e87568e4721f4391471d90fa1c723f3c87d0fcd1e2e43e878a8d0f21a4343480f90c61a1a2c9c8350b251d5e41985928a93208c2a444cd90221332391c80f099903f63ab80fc803b1c8c00e471f8e3e007238ec71d00391c6638c801c80fb03c4035807c9f4301bc7d04f2f822a01b47974fc783ba3f1a771c09b1dc53b6e04d8eda9daf1a7c76b46dd8d3e1b72756c69f1d5916c635085b086db1a8c1b6436f8d460dba74ac0771d2909fe03b827e856b026c15a445580f211520b4c07502d105be03a816e82e301d40b8408b80e6022a05bc097016d05b603a816c82d701d40b545af8d4216ba2dbc6a10b6d16ce35085b28b6b1a842da436b8d460daa1b8c6a306e10da635183688daf1a7c36b46db8d3e1b6a36cc69f0db13a2e04c8e8a835302640d4445780f2115a22cc07908b1114e03c84529fa31af477d4ebd8d463af275cc40f1d713aae02d8eaa9d0b01dc7424fcf8e121baa7e6c61f0dd53f2e0c282048407)) (q (ReplayFast.packedGroup 6 0x48fe0da80eb014548f609b875d0eed405e0da9016a47701e403b86c90bb948e6039802b003e1a8c0a18bf890a70dd442952378c32460291ac553105a1db2919c37310e50f9e1f683e6a4630874134522f8c560f448a5522d8d361a54289522b8d561b4a914c22110f54436179910c8f1f0bcc3c752278f161eba912c61d0dd5488e1a683b0a3bf1b348ef522190de1eec778521f844a088c407521d8fea3d1475f8f470022056290dc5950b61486634b86910a1d485e17c8f209c1b1c548c845df8f760d722edc5df0d22176a6bdc015088135d66ba8e0d036635ea6bac1b5035a35d290ac6a70de1484e2418606a423188c05a8496a41f08748ea520d8c3619e28f1c6c323c52656201847291d723ac4848243132941f600d800720f9482e30c85aea413011c03f841f0fce1cd28fac07500e647d2903c7330fde10e2840d08101454816360839d22d9480e31086eaa40301e4039846c85b70cfc16d51ff9fbe0d628fecf7d063147ee35d91faa0df177483785dea3f71c1477651f99a7605ec67c51f5a3e247d4671807500e647de0b98cf8a3eb01d48f880731a1547ce015801f027e0f240a151f1a3e205e40bf8d96a3e336cc0ba8de2a3df09c43b4815e9c4705e471151ed80ee01d4360834d071d47ae1e88ef523d30f848f3c7e11119479600f802d0c3e188c13150f3879643ca673c5c119cd478e03c80770c92177a8f0c3bb0dd546568ca88a2a3bf0d341c951dd80ee01d41a2838ea3b701e403b91d98b2a177276bc6bb1dad475e39c87f50872002403f43d583c20f528eac2ed10f51c6e38d8fb0a3a71a5c34d8238a3a30ad41a691cf877a0ec28e6c1f709ee05aa8e5c21d23930bec7d851c789763f9e7f38806a38b015407f808aa387126c239841d0fd21ffa8e0c4b708a94136383904ca37f19542ce85d6a25b1b1c37e477b85761dec0c68005002e44b23bdc77b0ef21e843a282a3000e02828dec0b723770efc37551b98a6a064a7c5c1ef05fa3e2a896c2eb225946de0f2811502bd46d603681ed0ea546ce08081c1016d46c626891af882e1a728d6c2f304e146ae09284ff02e146a60f5815ea34f40fc8d2c6ab1709468e7a68494a3430e6c1fa519f82d60e4a8cec3b921ed466e10b8584a3332ae451291978266274a8cac8c3026623e28c9c07502d600c4072519187721baa8c7c649231b1b0c37d518b8d9a1a72764c7171d911b66360839f0db146263638da2a30f133c29e90e30a2546162f98f150de1460e1d3916ca30316542d7517f8dc211f424a517d906e1f542f9517b8796188c05a82e2a2f3109c217803ca2ef0f441f15021813a026c81051758d7a45b2827d04f010145ce06b80d5013a026c34886bd0d764592397c6c30e5d45c604e80990a8145be35e86d6a2db1c4436b515d8a4645728b5c09d012e185424a51698c321baa8b3c3350cfd4596306860f0c22199a8b1c6410cf5458612d85b0a2bf186c7d25157906a1efa83fc33f02660d6a7dac0970132075a777c6c91f6938ce31e882b0ea5362615e82b91b1135fe6bf82bb1c6535de04e80990aba15026b7c09b1ade35dc0d781b31b6135de6b78097013635640d68d7691fb231c453813311f9362e6c58d4f035e3632703c6b91ddd233e46785471319368e38586fe9adf025c04d80991ade381c0da8da29dd3128c83f4e0b812e02646b9cd791ae53826356915e9af3455c6da81b31af1369677488869ae735cc7054d71812e02647048d71036a36928afc37b0da608cc43c51118082444403f4f018d463c028aec6bf0db1456e4228886a2b3190c33e4d739b4e06d46b95157835a06bc6af51559e3e055a11bc235046e1a728a9c09305d61d4a38cc06f043a1c628a8c147090d453e04a84a51061453617c81ef1e8d452e35786f2a29312243755147821245160fa80e4a28721c4743514180b2022a89fc7130c3619ea5bac5e916e92db62f385e516d92206440886ca27b2d5489dc5e716b144e6384857ea26f14842bf5135899e429a899c58b0b553d767ae8e88a2131afc8845071a0e210e2898cd6902fa353a340c1011acd0dfe24e907b087d0dde1bb868106fd44be29a8472a25b0aec0508747054544ae2e9827ea253101c24951278e8a028a884c5232211449625084baa247010405151219ec6028288fc61f0b5d44760288136a23717c431d51199da2445e30a8608a22b043c08a8d50a2270d5401e51118e6a1d0442447f380da1fca7cacf950545443e033803ca21b087c15e82a2a2171c2437d51098e1e3bb2883c59f0d961a7279dc2eb062e3cec1515105895616f421d51038ce20c6a880c1f7024205c287fc4b508b1438e25790e2a1fb0d141e4836a87331b041cc86d8a1f717d487cc2a1075d43de1a683aea1eb154431986f0a1e702d40ec4ead874e3ab2878c25306d143be38886ea828f133c29f4141828e008c0a050ed8c521bca875c3a307e943a638786eaa1cf1a7c3869024a1cb184437550e3881e1152870c83b1099437e38686eaa1bb186433f50db90a21eac74150d98906419286bc34707694356366838ca1a70cd433d50d18e2e15fa867c1090afe07d475950cd8e261baa865c7130b0d432619f83d106f5431e127803c86db0d141b650c587820daa3d1c7d50f45430e24185428bef18a42fb50c1815e125285fc5970c0d42f610a83f4a177) (ReplayFast.packedGroup 6 0x2ecc12187a3107e20d43e188751d0d45f62c587a322fa42d29b4d34715ed4d8e19a83f2a2af455c1ae532d899e4d22967d06b0d423834389857f25be4d8c99692cf0a513d9e7b3867ea6cf47a49804fd18e1a3f4499d8f6f9ede19fa9b2c3bf033e14fc34d83b0a0d710ac83585af077e067c34c83b0a59f1c4c967867f0a7e1a4c34b9245a48a1b5a996d32d028d4d8e084867ea6c31afc77650c784ba431a835c42b092e16bc39386991bb201e4350842b092e16bc2db86970d22017c835535f8e2611c49abc58b26ad4d7606f821890a3162c428535b84864c6698c8e88a6af4d5c3d14f03867e3c0c36953598d4e1b4c43c87e107ca0c2c33f5331877e067c998485183fa19e433f8625061621423d1c58b2266106c24b86790cfe027c312830b0be61e8c1635357906e1f542f986250cf14d561df9353833e0ec29a8c70d268d4d3e76d8906a3370ee4706919b0d1e083c19380e5269649e29a6c1fd07c94d2e18383ae9f570cdc7d553498d92112c28453478d820e7c36b517d8c4a45f29a2c5271df5214642885f2a6870c2c89f53418c4a4c0299fc243267b0cfc1ac52a1877e4a828d7c415235d4cee3868678a673486c2ed8281227d4cde11d921aa66b0ee48775333834a14fa998c53f0d1a1baa997c4b301c94c5e1dc92229d371b2c4834e97896619e2198d31706620cbe38a832e866302741de932908fe0aac1988e9b0e264b7c74b853f265b069410c531d865a4c7297ac3d125e921467d38850a65712cc33e532989ae069c29f53278d8e1bfa992c6c90bad4c8e1a69106a643119402d846ca63f12cc3344f859f0a223298ec25705bd4a6e94d86fea6372bc41e88b94a6330cfc7815317877a1c4c85493158d1e0eba989c6c50d394b661e192d88bbf177c369531187360e22987c3c321dd4c3638292c09ebb0f447ae530b8072009c0a150e98d3e43a2984c6970bad4c1e268803ca60b0c2c1f24f659eca1b4a981c7130afd4c0635983d10de54636384918ca5ff065c07245e18d86178220bc417081216ba97ec6970d22142297dc42b23014be61c692f783ee04840d452f58e523bc2979c5150afd4bbe2ca92eea58b0ca496252eda5da2ea2978c29d05920a6a977c6bd0bad4bb63158ba0a5d73b941ae52e98c5218c45d152e7865a19f22efc5df10dd4b9601e835525c7134c34e52e181f63da286fc69f21bd4b7e3898584a5bb1a2437552c38e164b0a877c69f21dd3a6e0cf853f0e263a6a96dc627174d220644086d2a5b30ca417352d78a4e15fa96ac42d092d48869108e88911320f444486f2a5a73a447444dd9885611a26e7cdcf1bb21bbc6eb4331819602bc198803c865f0cbc95c52d18c56452a967c58503e20862966c1f101c94b2e218849686630cc424b806705cd4b2612b85b6a58f095c2d852c584ae0b9a961c7010dfe1b0c94152c18d761bfa95fc11b0289475e1838664a38f03d48e3477b85de1dea7fdc2591ff53cae0f38f2a9eab079c7aa408581ea02127ccc1191f31405e0759016a38703d48eb4d898802470a6bfcd891afd440e07d9102a29b01bc8a64fcb81e23f2a95ec49f0aa90dfe07a837ea0db12ac8364e8b83f23a2a94ac699252949be30b926e9e97012c7a551b983d246e282fc1ed20bd2dd62f28b74a57703bc05152b98c3619fa95bc0ef200d4ad617a82a290cf03dc43348638946218a93bc49b24ed4ace0fc9250a4d3040c934523f809248fa958c1f302d5473609091cca2570c2489552af87a23bd2424c0e910914ab61dc83b0908f1c3c42352ab8e1644b294bc347252d42fe30990bea2bb1c3c8ae518f8e0e463a29cc1f90a713b8e3008ee28ee31c143b852a980be098a953c293227d4a962e3871aa547067c2a052a1833e14fc34d83b4a53f12e418380e4a53b12d42799082a5371a541d7509984860b12485d08f048642644284907869a0e2a482c8f50dc2241430d89070c46234c18988f32536242c30f85e912014a6e1d38846920b023c049929b120e1874308861911a62414480908f10a21eac161529ba536187c480529b8dc2178c2f488f512ca242c35e92998a4e3bb294bc3bb075d4a561d883b7077a3b8a7eac1011fa94a4e4188015087141f683e826ca5231a642ee528f8b2e184c2d8528d82f2485a945c0f30e354a2678f807ea0d305fc0219068a50f0d1c1dd83b0a50b0ae47df528389660c1c30186628e3741f438d51ad844246b2940c56b028d2dee38486fe96f3018c0a246b58d6a1aac3588bee93a327442a389ac96ef1b34365845696df2dbc5bc862716f52dbe315862916e52db62f185e916ed2dae5b78b6d16d549fe3b4815ca4fb087417c8268a4f7168401e52798e2a19f293bc40108e53b6e1178edaa4eb014c2d4841ea4e718542d184810c0d48961e58713244949c61a281428cc3089c13f465f8cbe038c330526f855a0b7a936c2ef01f649ae3398f68a4d30b2c933c061016d498624e83ff24c14996752901ea4c7201c25d5261809a03bc92fc41d216342c425d525d9d9208628e4c5c72391496e0ee818ca4b31d0c3c68246a4af1a343448512a4ab14fc24347318e621bc280bc049202d494e0db8204a4a314ec0d4524f83be03dc3f9524d85461e848a9524b89b21a72924c1ed09ce0562923c31307c9491614685b0a4870734375524183d6485a03ec1df00f9))) (q (q (ReplayFast.packedGroup 6 0x4e3a7efc243067e3f7aa02c6c728094ebe19f93aea85b093412c803ca8571b2c13c859f088a1772a14c3b1037e0daa969ca5514964b4c957542788921772a12c33f0d662112a11c44b08c9508630d8496a83f1e943ec539d868e50041df919d072a3b6ca0286cd27395076121933f067e1acc9f987b9101e152c26290a6a8373d7c25d54198e0e192433c54178fc61cfaa0ac1c50925504e09d825906dd50462f48af8a81f17a44ec524d85d6493253bc6ad14ed0b069118afb267a1efc1d987a905420b02a06c7072817186c8dd54098bd22cba812c70720494d9e1e8862926cd4b0e1ad92c309d5501e063881f0aa550161a692cf120d500e19f91fea3d30c4c8f45401877e4e329fac58b110a20e43d2884b22660b1c9fa85f2a2db1ac4263854f22d94ffe121833f098e3f7e35c8fdf26794ff657b933f14dd459e1219166a7f30cfc35c8844a2db0cfc9fc43a3874645b29fdc35507614fe68ad93ca9ffb018c7fe5175874e45d277dc6bf0a4a3bea7d3cfa70de14fde20d85aaa7eb027c20d847109254fce9578ef326792a4e35886b315254ebe12193ae911322249f8c58b0be94bae12192eb05894fbe0cf9286a7db0e9c1fa53eb9da2124a3b7c7bb0edd4b06382877109724b027ebc0791fad259e4b383b4a7d30e9476b53e7851e11a29f2c41308b54f8e0e981d527c301740a14e939d261b4a9efced109294f76092816ca7b71b0c37e531389a24c4a9ecc4d10d394f5e0e2836ea72f0efc1a3885b272e4a5a835cbb120d62e8a9eac06103ad4c6e5c88a69164e18a498d53d38c524c029e8c39f0db54f3e188830d018d3e9e7d3888ca79b0bfc1d753cb8c521acc37853c98c9e19e29dbc6c9276d4f1e225846ca78b09cc2ee53c384524e1a9e0c5950b654c962259324a77f0cfc1bd53bd8d964eda9ddc61924354ee630c85b6a76f112c2ee53b58d8a368a9d9c05b05314ec612e85b6a75f3f0c1ac53ad885616ba9d5ced10a114b2e30f80b125954ea619f86ad06f14e9e039807705394da60699368a74b02640149392a747444c1d753a1805a08e415780e4a72f4e5c9c7539f88a6176a9ced317032e05ac1c4539b8b1e189c2fa53998bba175c13b8664a72f036c15a539587ea0a341fb539387620ecc04d9112a723026404d83b2a71f0efc889803d271b066c1d85381877e488c0cd83bf24464e040cb816aa2270d4c889538b8b3608e29c2c3b30762026c34a9384a7130c4c1f0538785fe0ad29c2c70b1dce0ecc9c1c3070df94e061a686c7259e0e4a9bfc3af1dc61a729bec1371e3608129bdc6a71e094de63149214a6ef1a841a9859b0d394dd614186d6a1f7163c31890fa842308441fb53738d9609e42ca85d8a6e347a4379536f8a9e48529b6c5dd0bb24dae25b8452a6d3037c773531b95e20c4c98d9366a5f7187c97d53658d42187c8dd535fa6020f448f453598d820d348cfc3bf075e0ec476d81970336467a161c3bf0f4e1f6c1f281fd075e0764150809f05854bae97587a6a6af1c9c234534fa69e4672961c7bb10294a6e1dc92c30e164a6a99dc31304860b6a998c1690a254c7e30e90a8a5eb04cc0ff92f4a6130a242ed5305960e2cec1e88bd8a5e71b2c2d0869ca59f3b6c1d751bd867e3c128cdc699075d465e2cd824f0b6145f6364869ca2cf3b9499e51578e2a459a8a1c6950bb943862638a66a18f0d341db50b7848642be1e882da9d2f4c2428443318c3642bc389833125be3a5c2438f4d004e04047ea91bd23661a3c1d850af865a36e2835c6310d5e1bc274dcee5228529de19f8865215d294613c8e9a936b294453b815313693f4608080b69eb71a2434585d69c1b3d9c98f43318c360cc24b3c2a10bf1214641187f68f470a848ce439d869a4674360839d1db60e2a3cbc6e125ad0cc604e833126522144383879720d63d6c38392c10a5215fa3cbc8510e0e425c7e887970ca211ec198809d0f46259c70647a38e0e1e5c3129327231e4b0423890b50f4642da84bc1a5212e14fa3d1c7a3172e431c5ce47a38b16090c2f990e10f45431e2c785f3109a21c49798e88a16f29ac53985e514d942d657d8af30bca2bd27e8c851265211fc04e88f91fa22ae486388749fa31c1c8c78abb0bca4b045604f5b8d8a1bfa743c33f0d6e203a706c0e5066e19fa428d32910a23a1c35093651c1a28b450a8f5b14561c4c2bf92df0a2a07f49ac4f5b918611ec23f809d1fa221d438686a1267619fc7b38f410cd2125c2ca86bd086200f4113822b0bba133c8414e8790a20cc42388713266227e45138a03144a090c9ab4851a6520cc404e81ab259e214243ac5b70b6210c485b485188f60cc404e84710e264b7c428869f21be38347ad88751d0e4c148be8b2c9eb7437c0fe81ab216a455c8cd919722fa3d6c97a9368a2fb090c8be5197a32e4bd49a38af2a33707f44d7813325ea4d1c5255157975a29d45cf89dd048604cc8ab87a2a16b2af45618ab90b164d1c85a8a910c4a17cc78a930090a31c4c2bf851525be0274238885110ea3a1c982824326be259c8cd8b2ca60b4b7c389895d23362ca2743d2df0e26237c8cd8a5490eb4b7c38988f923362a7a428c1fd10ea3a1c4289359175521460fe885126b22e74121858b0f4620dc41f87d50fc217cc31293050cf921464288a6a9d0f2af44288ab890eb2b0c5d68a75173e) (ReplayFast.packedGroup 6 0x4e024b3d0e114ee4e0452545f98bd20e72208c39d26aa1042297d42d06d111e61e883e088231e8ca0083bf10b611e435183bf0a5e17a45d8896d0d4e1b4c437839710960da487d942d17464c8c2cf86cb04f210442ee452f877e50242f48b9117622be4744886f10da212c74792af0a5e43e42fc4479a07e44d47f89401077e216c36885e9234e2e4457c8b8512da3a24263886f10da212c40989d902a613ac2a5852f08f2259a770c4c71dc147fe2f48a70a26b40fc9c047a38bd22ea21cec39d0d1e1e8c549c71328151e8e1ce8a93069a0d1c3d18bcf207e44d28c2c5210b0d44d65d58ac115f62ebc5c98bb30b161acc31491350a6214b48c251358c52509442688870be614bc9e54fed94e62eac5608afb16622e4c2c58bcd207e2eca3d1c347226a2b0410a834d068e0cf434d8b8714e62eac57d82430b161ae47f68bb323fe2e4ca1a854f0f4547fe1a38355077e067c9f14fed9fda2e4ca1a91fea26b0d341a3869b226a4c165608a7317562bec5988fdf1766162ca0e51359fda2b047efcb8714e62eac57d8b93098e3f7a5e4c02102863ed2549c70f0d2a2f245499134a2bb2cb45d48bad14de2af457b8313216d44d634a929916ad2a4e38783bf152608549f64fed8aba429a549c58b0d1e1c3ca05834d068e1a5419e8fed226a2ee4549915d21c229c452a8a6714ea292c9fc8629110e4c028aec58b17722a4c3878eed0a4e4572549cabf156a2a7c5488ac3152618a4263915b260144d638791351dda149c52e51358e1e44d4776852723632a9c8aec58b169e4ffc5735135a3f6149c5a84fed8e1e0efc87486950d36067c8538543091a3fb40ea50eb8e12158c89b50578e12415a5e7c55922690e761ce9109179d2a26544824315bd2f3e8758717042a2f3c2c350eba07e39fa86dc3bf0761434e20d84649cff4d545d98b3117260efc5e78e7f175e3c06389861b0b0e3c0440a81c1076139fe5398bab0b1625cc1df885b16b639fc5608bcd15f61b342f18ba51eb3112ca159321278a4e3a73fca73175625cca0083bf10b61a8c5e98afb0d9a0e5c1b58369076250b40e291b1084a124a5e9c6b311170f444454bcf8a422d6a5e6c2430d664cfc9f9833f0f8614b43434bc98a463bb25dcd31b17292e0e1d2915c967b149c86548178d824d121ced40d073a205c10a9355167a4b7c5b1857509722d9638b861b21a52d8e1df819726d12cf65d5881717664e0ca1a8b870a9e2cf43d1c6b10b162ebc56086290de22214443884b27f24fc43d18afa967b153c9ce8baf13b62bec31481530d623d64378481797560efc42d88170e26186c7809355102a186c0568713077e25cc1d8819703823acc96f4817902e2eca53fc3bf167629f45ea862914fe2b3c12183af0542436c9f84a7f97721ac453e8b3b28020efc445930507620ebc0cb8edb02d60e5c1c4488b8c520c4c9b84817877e2e1c5398b31175e1ac49aa8b93286a153c9fa823b04862b041b489db072e50bc57d48158c36125419883a389623d321cec3bf0e1e29fc10a839d26aa51141d18bad16c62e0c57b89d70d62153c263815309d620543dd93fd21d62af21d1c215288a0efc873858b16ba2cf45b28b8515f22764358854f098e054c2758815102e2194445833f20d62afc35e83a296cb2b9c5a789c70d66153c26381531eb24f2a59ec215288a2d4253fc3bf21ce4d5453f8b6517522eb45ab8b3d0c5651245d04b65877e4d548738b6517922cbc1df90e7170a131c2a789d9285e4d6457c4bc98c520efc8738b3d16362d3c52e86b10a9e4fd411d8243288e2a9a59ec70f0a4e4b5ca228b3d03ea15d425c86731d012d961df935521ce2d745d88b3314ea0c4c59e862728922e9a53fc3bf26aa439c53f8b6516c62f3c5e6862b28922f225b2ca7f077e4d548738bd316ca0efc8738bd30c522c7452f831326be4d645744e7b87a23e149804bd3979a18c4314944917952f3638792d7288a07d42ba84b5097212c424c8527167a39fc7408e7b01f6100c25d847316d31ff44024b3d8e1e149c96b944503ea084c2ba80e309720cec7304a7f877e4d548738bd316d22f5c53f8b3d06261c3c29392d7288a07d4109857501c612e419d8e610c4e2f34a24c6bd25331c3c94c5447874a0da2a22c70f0a4e161aa1cc0d10ae95036a1c9383286a00bc34486c3281a510e5d2943d8bc62eba017d3550e1250041df885b287a00bc56054418bc62e929c1d355172500be35183b1005e4e0aa1cd35528020efc42d869f076200bc1df87090d3e1aec9c14fdf8b163f7a7f8c3bf032e0ec223cc709077e50e42c2857f037e427c294836f285a109423c8ff0a87f42942b380e5015a468a328c6510df950f65c38a7317564e042c58fdf15f550ee29391faa14b1c2485286faa8730ebc1838700a86f0e841fa5435898e2e1a9c1d37f0df900be0cb8709077e1a4c26c802f081610547f890f5a7060eba7f8c7090926070405685850ace0392783c6731e190d062a784c704861a9c2c586d30bbe21bc4368871025a20e44328e8f10260b0c8998341068643d478384e9061a0c4402883d300e23fc2a19c6c90d3a49ee2cf927aa7eb18a418993f50de14f162d093c4a863204c263854f09d605241c9542f8d62054c9578f599eb213aa440c6a711014bce1cd92f2a6c7186c8ab52f38e2a4d8a883d10725e6)) (q (ReplayFast.packedGroup 6 0x7cc0954f138d664322736cf13071139967328e6d0dde39ba799d33d1e6643220ccc1990a7d3e9e3658bd90d393dfe021807e9cab049434e4e379cb238dc15c8e549eb31b349714f558b621a641b44f018b621a642cc859b06de3bae09c803c9dc30d241a5803c97b30d3c5ec4e9387061a7273fc0cf01a219a25ecc35100792f3e3538e928e631a9c398483f907e2cc25e0c6cd09a60d4434e4bb9816a12525c1c7c9110d2d5e08e811f0d392a4e35e85dc94df0d441c54a6d8b2e185c9634a6784423d52525c4d70a7d20562b281670a251e8e3548bc08a170efca14402f858600bc28a83998e2e3baa017c2c30a2a0efc017834d14963c0401783990586142c28a86cd077e0d3442d85e912da17945d18f5916b1142e161802f07321b3428a850b069a4f4473f4399873220543d18baa87330b0c1608398873b12d42364399858600bc1cc8a730a2a1b621ccc02f0586205428a850b07320d341ce4a4b869a4d521ccc2c10731290e28b89d8907f2c9428b89c0873b20fc9aa839c907f2ecc5608b31175e2e1c12186b10a9e4fd240ac2c30a2a1b6401743998a2a0e64539851507322eac28a839916b614542858399069a39fc28a93ef102a142c1cc86a3069a50041ce8baf107e07f42c385810dc22d8c2ba80dd0962125424880b1084a13645369440907f18a45988b8706261ac42a78fa6902b14542858bb307331c3c1cc450b877e0d3442d870921ee44b41838814805f0b0c28a83bf005e1c4c30d940b0b0e15fc3479355076207041d1c3a3092900be01791ff148600bc161883f05822f3c8ae850b17722a9c2c58b1b15ce2f345ae450b8a2a0b045e78a4b107e142a525c3bf0d361a541aa8b2d179201e47688443222602c4770450ba8022f3c5dc858b0a1616042a58a4b14dd142e5e783bf041a0ec40b481c10a16152c5338a6f95ca2be45488afd04861a9c9fa4a678b16292ea0485e917622f3455f450b8afe142c37093de9487290c8ff802e948700bc161883f14862e0c5ab4a43858600bc41f8bd9068e500428a8a930b022d8c2b081690a2a17942f48ba308961b2490c9398907f40fc160483780622f223eaca670a2e26ba160c2c10f5717a45c242c18a2e503a017c02f05821eac9828bcf1fd91eae3d582c3005e0b04537870f0a2a4d842c587d5148629d45388a67149645b453447d5a6aa1a5494c8a5c8f571c3c161851526c20b0401782c30e1e14543d586951dd91eae3d5915d26aa46c45dc47aba2ba1c3c1df9299288a4b5c34a86bd03fa08342a590db26aa07042ba84b109260ebc20d82a11efe090c8998837107e3a3c3ea87ab20d64fc474192e916653dfe55f8ac3153e2a443148e7a85830b0453982c128762972160c02f1efe0efc5608b31175e090c18982c1033e40fc7ef4f7f858614548fd4e9b8d9217625ecc5151d352e0e58d8b5915ce2f4c5ae402f868e0b0c28a802f1d362e0c73f4a939d360d1c1df8a9306d60dbc1488bd9252e0abca099397088611b2770c42d09253a6e1a383bf1d36161c2c086e116c60ec40cf857501c612c45ec93d709293a6e1a383bf041a2a4c1d8836f033e07045ec80e30aea15fc37091a297b3424494b402f8586145482b82c3068e4d5428a91fb172650d45d785e3005e1b0c5d24b2d8a1e40ec2844af78d4e1ab458c4ad98bca17a456c4aa5833e150a549c3bf14ff06fc1d846d98e1e1b62536c3bf10b6441a52dcaa50486296a40ac8150e1215fc2c38567213d259e2c585f292330a748a082968bf31ac4a18439d94fe2f621a0c54f1dc10b0e16187170bf21a3ca0585f9069a0d1c1a0839c8bf30b0c9b185f890731c5c10a83bf1efd205601682b48bf30b0c2fc839d06821c5c10a83bf23410fee1d083fa8bf30b0c38b8215077e4e5476744118e2e08541df943685870b0c1ce868f15260d1c1a683418bd229c41a08243263250421a0c5e9157d0b0e2fc8411073a0d043898bad165a29bc3538839157a090c16146518896148423543418bf21044389839d077e20e49aa83410ca224645348a750d4e1b4c437886d1096502c30d881521f61a2434580b114da09e4a1885dd12ce299a48cc39d12321c4c30d8815013e2bdc121867f06160b1c74d87a695ef2054058871328161a2c344839d077e2b0c35386d30c3621bc436884b21f62aec13c94310bba2ad44b3ced10896113c219849092331c4c55b8b9504861a9c161c6d30bbe21c409682c311bf0c2c95c465190724d541df885b126217945958713077e186c40a86791ece02b432592ff07610d0641c93550b1619441a08a6914ea290c52592d30a5a29da1a0c8df0e260efc40a896715222bf448c834107622bbc0e0918515cd259e744886f10da1eec747933f15863d7495787cb83fa1f2a46fcab726b62bc2328ca9f14aa4d6c57245f988223fc41ce88390bf22af4537935b15ed17e69aa84111fe20e7441c83bf10b6162c3288a6911be290c2fc89669fe31b1c81f919e8ca30e741df885b08224d547f888390da2194412193190e5e42d2328c71311f2502c30d86890ca250fa41cc7130d46502a2fcc5630d8a4292208c39d08224d5487085f9165e2e445d88ba914e225bc55f86a70682162c12186d3170a17944378ba316b220e4225852121a616aa89ad0f927e14386208839d0bf2469c5388abf04863c0c57c8b5921d6) (q (ReplayFast.packedGroup 6 0x539602d8fb6a9c7038436f86e51d655386a70869f16b5538635094df96a653462f48b58a85314544ab943d29a23ed4a699429299f1a8434f9442a853533ca1454dd87360e2aa14c51529a250a2a6dc087085a11baa6cc6890d1a07d40f9850ca8533ed428a943d0dbe433ca1494d7213e44de2b09136a9af1b7c2c354d58bce279aa69c515219e532a4ddc9bb048627a2a14c6a10d464664a6594289f6b04b437386a31f6a23f2a21d44317395346a1e868b0d121a3422585d70bba143c284830903f612e4a6280e5011211b2a67c6df0dca3d9aa65c6a1299653362f385e9172d532e35094c99736531e2f28ba2a98b1a3c373885aa87b1a24346807500f2143aa14c69f287a1a7c5d24fa38dca3e8a4abc69f170e14543508b7f12ae25542f48b85219f1b7c37290cea7034da433c50cf9b72433c865537f80a250a29afc6cb07254b06960930d0ee20ee4385935e8a730eb429c937ea6bf4e049af54c38d464782718c3131c6153062798eb8882b105429b8486a97f09e4a5ec6530b3a1b0c2ec4237846e0ad2a5dc6530bad52e612b86210b614b4e969803ca6d312e49b454b78d8a15cc37f54b58c3219e2a59c3a9052d52c625c84b120e952be0fc83b0a487123c92154ad80d603cc17580c6a9571ba40ea54a99efa3dda9bec10f03be4df22fac6290be9529e30b82ad07660ebc34c812725661832729c59d1ca552962508f9ca947187c2db5047872e411aa50c6e703a5398e73185c11c79527e17c826ea8eb0bb42e094749e873d0c3c7549d8d924f14a30803ca937180c15a52a589564a92a4cc0e90101525e0f080f90ea9525632f866309721bfaa2cc39b28b1524e8f391769b77524c6b14dad9ad236b40d78dbaa92736dc0d78da8a4b3265c4768243121947e602582bf24b23d2a3d9c2070f0e1eca6fcd1f9030a05e46fc5491822a05626a4cd490a6a3512a47c789291b203425d4f7d9efa0c5aa45c2ef1e4952262e0871aa90f100c251843a9b2b010403f4cf783f605ba670cd9519ee3382a42c7b510cd3cee10f82b91e751e7e6af8d4f1aae1e7c6ac4f6183be3d840ab548382e63572787c09305d60ae4787548185d60c6aa3fc7ed0e9151f607c8204a1930484864547b80ae050aa3cc4af081e116aa3bc5bf23961e6441785eaa8eb422c21d9473802a51c600d887a9e07184c781546f895a18faa36c06d00de0df2a35c6e90cfd1c7e3b3871f09923432a34c55d0a7d519e08c816ca3fb03cc8fe8080a42b48545c1837ca8cb0eec1b7436984b616541b494638dd216c2a30c59f089e17728add15b0de91f563ea8a72a8bf154c0c78775104d43be30a90eea8bb16742ec54578782515aa2dc4850a79516613c8296872b0e5477f5457872a411a9d5ceb7275551560338cea9e671acc799528b85da4a2a6d2c6b31b4a3bd2a29c3bf07621a3c1d9809b237618543118ee6a8a30fa410c4f9d81f63e727c4c06b1f11513e07d8319097a513640687b6a897010c08881ad01e2468e0c791a300fd511e0f684e11a1950fe254901ea8731274271901ea86f026c18280e4a86b128c2018438a863078c7e5542f82424aca801c1ed200550a61ff841ca3af180c8eb4d9582fe05e46ca4f038b2e18226fdc6ad1bf63c0aa12c73900fd50763f4841ea12b167484a4e238d2a4d526fdc23b053134f66fd8e231a79504e06e80db0bf6198a94dc61b253550463128730a81b05cc1f153ad8b2e184c9d6540b80ee01d434c8691071d418602291c68e33011438c9060a81312748e34dd980f201cc6ec540180f201dc03a86cb233e1a641c953ff877a424a549c59500f201dc54953fda12a0ab48cd50958c2e4252962c3c32589470e24e91c2a2070bc488153f582e64fd29afc70b26bd394e3088e5287f70f041fd4f178e2e3c5a937c3bd24dd3d2e0768f4a9b3b0eec6ce53f982324ac2135c2ed04d53cd60368f34a0e70784839521d80da48729fac1df1a194fb6023807ea0e305e48e18ebf10b200640029070a7bf016477b53618e124d829ecc057011543c61e390f0a7af1b0c32e86fca7a309dc2ec53a58c3250629cfc5af232e45e29cec3c70dd54e5e2b48584a72b188c854538382663c12850c64f21414e061f993698606451a9b0c55d0b094d7e1dc83f49edf3dbc33c51618b2a458269dcdd51a7605d46fc535981be0384332531b8c321a848835305813202742a152ff82ca4862971c165071d4b5e1c6828307254b4e5ec8f58864b0c94326913ea58f1a4c34a812aa577186421893b0a52f0c94323913ea3ff0efc9d251f78d9609e49b64cf782fe05cc67b51b187120a042d886990d220e328d1c7750e6917462e8869ca3430f1410a81d88b07152c2c1519f8d9617728c5c1d903aa046c75d516d80ca050a3d1c6cd27b11ad635a87a29cff39fc33e515d8ab2051a899d1f11a1647dc6715107877e4332729c6410c1138be36492e29b0f35fc7298d87057e38ba675c09d19d543de5ec90f69497067452550f7899e462a870ce9b273d434e17f83030c1143260fb816aa16b019c2d7506b809a4aea6cec34706d533fe0fb812102d133ae204803c8fa733fc6dd8ceb02f2367231dc63b10661f4a6f3c159002220c2686c10f02b133fe6868cff02fe379a686c17302ea3432394c72906b13fc606694389fdb059c1c74fdf896a11520cac19503a6) (ReplayFast.packedGroup 6 0x248c2ca85dd0506233a491c7710e0a403c06b80d5121b4374331490381da00a480780d701aa23b4334855712061c3430c867a8aaf0354076900f01ae19a4019827f0aae5412481c0d501ae19a44ce89a11246266c31483d11a8523b680780d701aa4bbc33286190e1a239a2abc5c10aad239e2ca86bd0bba4dd490d48cf81aa00cc14c827f1163187c90d40298052026c04c83b707661a5434c86e90dc61b5c14885b08a4b0a2c2ee402981aa00a401a802100660264292827f050a486c3e6c6e927251496807892b0a4a22c44cf45258136026429283b707661a64a314525a01e26942c7809b013208ec12d890d267a1ee474384c507660b761df9305119d03b606a8021006603b40c6852505ba09fc47388bb0dee1f3448148e78a4a265c16e899f0bc6269c06a803304fe0a3c19682930dee496471a85c11c590b7604d809905ba0a2446b83b685bb149416e89a70f9a23b401080330dee22ec1d4826311cd240e13194b291cf4964718893c85bb026c729892b012e22ec397893d13560f444588289050a0b746c388ec91af1a5494848b18bb6026c04c83b7252a450a449c1531b1d209e15c8d5a8ef735542d48d608a4b335c29280c90042022c231809d012e124a292c029006a008404c877b1dd90f5e3879346831b026c04c90c681db03b404d80990dee46741a6885b1d961b8c076934722be235a076c0ed0a4a06342ab85c1131e248c4d0882707ae266c2c589270d361bdc48187cd1176239c49c9305179a261a1ebc09d01360f5a413c0d501ae026c04c88268aaf035406b809b0132155c413c66919aa1a641db455781aa00cc13f809d1a3a026c6698d250b7a266c1ebc6150c1506360c685c1133e1c141eb897d0daa252a1ebc5c11246034c04e80310136136c0b888b102a633d467e84a308063d0c21d418d81aa00cc13f80d3006206340b48cf2831b0354019827f013a3474251809719a20264680809b1a261bb403881150aae348c68b818d09c634842bc8d1f1a1203bc0d78f2a831b026c68980991a02345c17a81e5022a027468e84a3012e3344376807101a6032404694350fe21fd47a287750f9e3d1c0c683d701d606ac1ee82191a11155e04c8d0103ca027468e84030946139c29a85571126209a66bc695124d335606b80d5013a026c8b24cd39a2617c469248e3835e0812076c8e301d923de3fc949691c7027404b803500425124219849291271ff4239477b8dc64e4a076c09b0132431c07688bb0dee0ea2076c0ed13561dec36588f68ef724ac3bd88bb12791dee1e88d3481db149404d80990e5e224c076877b11c524861e1908c91c70d5c47148f784f2177434c838a91c7235c3e6c09b01321f3246bc93d134e0354064802100660cec476826324b20c4c68748bb813602643bd40ed81360264076877b87720eca076ced706ae1cbc2dc80d501a6032404b80310042026c0198099073e05a41d983bf077a086409e833b04c603b4471877b1afe382c45d477b81da238c04e809905ea1dec6838cef03d6235a3bdc0ed11c60bd404e809703ce235c66b8d3119d21dea46bc0ed00e20234251840311ad238e038809d011a026c04c8d031a5a34a469384a30806079c17788d79e8e3d1421d489391263b5c1d2944911ed224e04c928712191bde04d80990776435a076c09701da334c07d8cd881db03b40778d328c931b0c2ce94ba8a4b14944498d37181a0354064892111ae1b0c47186f70c924e444d386e9232242a449e833b11da0c4c69748d79242335498280d701a615d436480970136235c34c83470bba0a0c1438d1105ba496246bcc0d0136026434e83b50b3a1ba446b89a499ab1a6c493c09901360eda490c0991a0a02746a448e3813634ac04e8d451a96175c2f8859d1349235e04d8d2b013a35142f88d4b01ae03548af902291271af4a8386bd013634ac04b83a511c60a1c14188d71a5e0b7468882b91125238e2dc8099013634ac01080331a3617743c786990f223cdc4718d111d96098a471c09b1a56025c8868cd491af034c018839f02d233ec04d8d2b012e0a1c1418d2f05ba344415c88d702a6442447145258a4a542c8af917301aa034c0188033124e0e7c0b4827f1a822482493d17301aa034c01880330bc60e7c0b4827f124e350667d8d1b06ea3502a85c9970bc6457c4d355098c3612526a4c5411a9226328b9ced722e6541e38786d6a2e7035c06a803322e61b04334827f2a0b352c2df8d1a8a4b267c29286dd0a4a47ec4d083a7073e24e449183d11a8114964a580d300621494458816b12fa33ec0a98923073e34da43ac61f10e9540e8718494aa0311ec2ad853ca01f026c04e900e86870f1c12982de82630d0c098835aa9ff0b2c39354fd88fa1242a7dc47112cd53e634f8baea9ef04148a054f58dbe1b9433f4ad98bca27b2569cad915a2179c56954f3821e07b40ac54f181ea03cc64f54ef9ea21762111c21d04460d62a6cc32d2571535ea6b94d9042644de36f913701c953b610e94eb85da3ec2a74cf4b184d539e24e84baa9c31fbc3f2543d9d4a50d2a14c49f238d4206077908128694fb60f58d0c9f4703d49f645098dbe1b9433c8f67287a1a243468eb301ca12dc284495792ae50a4a708515287a1b7c372857f1ece161ca7385610aca421c7d154e7a87a1b7c372857f1ece161c33f8561228d))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc082807301360c1c6af80e51f720be40fa81f11a9e35ac6a88375222a39543b58f192462369a72ad1b720be136c6b484611d8a009c9b54e53860a356404983011ab60c246b6806d05d2038c06f80fb094219c43aa874d10661dd431c863d0be21bb43778d651ad615d4295853b1aa244540c948579ada19c425080fb0b720ba407184db0896215c6a7806d03d638d46ab83050b9a35648a9882b0c7218f42f886ef1aca35ac2ac91189c6b07ac03683751c623d1c7a78f53002e09c2718c011002647ba42bc44f10ad38861388769236d387e33892e09c1736ec1044df3824639526f3cf1d0101378e60b849b093a127c6b28d631ad6267ca3c4dbb82f236d60b48d4e9a93136c2738d489b67127c6944db18a0635aa6d6c1851ef136ae0bd924e9b5335741418d549b4f33f46aa4da18032006c0ac87691f6136660ac80171f61364e40388030ece379a6c6c5c120f9362e039810701c9361e0f082ef106135fe04982f51e8d14de05e80c3093a126c24f84a11ac635946b58d6d013a51e49b485371ab535f678e826e9af3102c8874d759aba0e146a74d7383f605aa6b7c0451a81352e0228ee89a9305c46a74d45894235b26a0c0f5010134c61778d5e9a27344c21d4d2f80520414039849d00e234c400a801b080635946a08d2f096635142e08d57061203940ed8d5f24da34b26a2c10500e6127421f84db09c6137c6a78d6b03e643248c993691aa20c246ad8d5f03ce355c07d91d49a6334c46a0cd6d135634b2698c105093a34bc21d84390b82136c27184df1aae353c6b5830903e612e48c94d2f9e8a201c24e8d291a5b356c695c2931ab934a607d8fb29a4f17047d84d2185720c6268bc3851ab9344e42885ea9a234f946b14d0f89621052685c1f11aa511de037875510f6200400d84769a0f024c9144d058b8e12ac7a28f530876006c8e44d038a763b42680c4a11acd23f62df8ce911f933f61488d5c99df20ac4054cd79ace16e41768ce9182e1d2c24e84a1093e358c6b68d6b0a6e354c6af88531a9e07ec2818cd71d7133a60018013209d14de2dc81f5096a01e42e98d5705da00a467480e51ace04146678cf51aca14dc6774cf5812a126c3a54537820a333c2e98d570b7207d460b8d5f19ae353c29b83751ac2527c78e907899af111422580290b9216e403c8cd706e6527c7968733010200fc0b581251f4d33be25a81f500f200a467480e5020a333c2e98d5705da530475c850319aa357a674c5d31aae16e41838d590f1e1e6440688831acd14de6a785d31aae01e401493691ab60bb46b380fb1abe07ac6af85d31aae4a740fa8c170a6e3354667805b020a336622f808a8a6f40242e4807908120274216844b19ae3e9c092853709b1335e0b891ab0246416266acd4f22623c82669c63920363ec24d5c5bd093a26ac21d8f4519a526ae24e89ab19a7201c7ce49ab8036002433882f101f626ac18c82b70b7a127439b8f5301023ec46678d57050a355415c8d591db617bc83687fb10063e724d5c49d13561eda5e4cd5b05e203ec9528d57179233461418d5c9793356c24e80fb1aaa0114040873d135720347ce49a7893a359a4d2c1211aa2079c6af485785fa1284229845509b6140c2dc8d6b0dde07bc31e92bd103e215a4d0c66d1acd1ece1ef81e10f650d0e30e832d0685267e27d850104612676330829e93373884685817d1bc5265e0be8183030a36324c7c3bd075d261e283869c92fb1b3428649718e0e52da4a5d03d010124f607a8fe7097d24e61ff9104925f077c271815c9257127426049278ace4132491c4f702ea313a486c0e92221240e032814491fb0bec3a548ed9f0601fa473c8e70b7e170466148e7992216f464548d19ebe12f217bc2f72235233e320945c918f1fcc90e88c1803210e245fcf5707c522e6032820291431ab4a014029a2be228401448b784f20a72450c09d012e401244ec09d0136403244cc61f22c100a601489710bd225823b8c62125890b76a4992ae805300a406b803505ba4424229944908b5155e1dc885a873f01047d4949880531bdc014418d8d2a1a642eb4029831a00a41cf807b116e155c45d8021006204f4069816901920ea410c91328d77387c0bc8df2873f22ec1cf86bb0aae034c0648219004200c409e80d302d223f404e8097011a02643b88d511b56369c6d48da101d2010417a81e109463e221cfc557073d22462638e868aaf00c41df8bc8873f22ec06980c9043223f40108031027a034c2ab91fb1122239c1cf88d111821b640b488bf07a2233a1cfc0d3012e00c404c8dad02fa06146c58db3073e05a2448d1fb012e026444888b90db23ab444c889d07a235ca2abc021006204f404e80970132231c2ab8d7d11da149c45048ed91ce23b4293892e91db035404b803303fe354c6d980e900820e7c77485b90b8209fc6d746bb8d764d1a473c0d3006248141d3816923e11dc604d8d6f1b621dc46c948cf812e35e46da8d990ee305e444846bb8dc603b61a6885a8053063407680c901aa1aec01488bb0676186404d809905ba0edc38686950d32491235dc0ed01360264a5c86991d95155e6ba8dba805300a416ec09b01320edc1d9869b05b900a607680291176403c06b80d50d76233c49c85570e0a24343b848cf81360264476870511ce1ba41d946bb81da00a448186bb1dae) (ReplayFast.packedGroup 6 0x40268dc8d649d83057c7609434a00b0cdc3314d319a62356a2e8c5cb0ba13f9e25985ff22a13f760f78d5e9f531cf4406886884631684312803b006e014c60b8fa91a9e05c48d584510d92112c11890e09f5316e47d482731aad3ea67d3854d043600cc016805305f63ea404980951ab2359417f8229095e35546c580e5199e04246a98fb102f23cb43998f769f530bec250854d043621ea7d3c1eb1abd3d862dc85d3109e358a6c9c2811aa9342e25082fd1e8d25c62a68882925f12dc02983030052362a430c0f1030a01fa0d8d21d087102fe05f840f225102fe25a83db1aa63f7c22984db0a06353c05f8d570ba635b401481b11ace0c5e25083168363014c17482f103610c5e0ef806d0a9a19b46c984c08363362c6ad40bf87b6354c25a84530a06353c0ef84db1fbe16e46af837524fe527a029cd670a9a014c24f8d6b017e342c66740bf9ace014c24d8d65093e35ac4308d63017e35a423094c0817f0c5c6ab8d6700a6127c6b58d5f03f6353c1ba81f51aa607e488a854d02f63ea47b040539abe359c2a6892f12e2333c05f80531aa621846b183171aae01bc0ed80e1019a0be406387871f4e353c7d482090362118427b8fb388a63ebe013808a9f530f7c6964fa7862e355c6b3854d017e076c17c8fae9c6b05ec6b440bf9ace15344308d63062e355c0708095012202fc6b28d51081e07dc0fc8d4f1abe35ac71a84db09c2114c2308d6892e3014c6a98d670a9a0c5c6ab89710122000c0088d5103ee353c6af81792512419a4b8cd670a9a24bc18b8d5703b63cbc3a540539ace153449783171aae076c02981f1199e35446af809105f21d2a2a6c0f501f21532497c5b910c2358c18b8d5701c2037c2df8d6d12e224bc6b34f759aae3cbe17c8d5e92e3024c04a8d591aca51e4941860312e219a2430cd6710c2353c0f98d5301f212740fb8d51012224be0ed83171aae01bc6af82f91d4121866b3849d062e355c03781db125e35a44308d5301f23dd42738d6b03f2357c6a8911505f20dd40488f471e6a3d147a98179199e3cbc2318fdd1ac13cbe18b8d57019a45047974f759abe359c4308d53093a03e418b8d5705f2170471a48619ace127418b8d5700a607c40fa8ccf1aa235ac6af80f509ce2182497cd67093a0c5c6ab84e3125e354c02981f1199e35446af80f510c124be6b3849d01f224bca46876c925f05ec18b8d5705e624ba797d27d1aa93c8678f8f789d2b45346af48fd85f623f2685c3171aae076c0fd81f51a9e342c6af4e218c0640b42434d0ba51a354a18bc1db062e354c1ed81f103ea333c6a88d6b1abe02446ae82870506356c6aa80f305de01147a18d66862f3a1c18b81db02f2353c6ae81f703f60a1c6af8d511ad6356c0488d6700d6127c93643179caa0c5c3fbc0f701e615366a983db199d0c5e7d381db01be35741458283199e35540358f751e421cec6b587b51abe0bbc8a78d65062e353c0f98d5307be4a147df8d2b1ab20adc6b6822f29350c5e6ae828b1abe0bbc6678f750e761ed47908d6b0e6e01ac68582831aaa3e9c3b987630fee38846b68d5303e2153488a831724920ae46b18e951ab115360ed81f303e23cbc6a78d51222a357c1e681590122064c2a68f469f4f1ccc7ba8e869a570bc46954f759caa03cc7bc4d0b99a235546858e549e5f07cc0f88d4f1e5e3542685c26d199e01141b980f31aba0e146a78f751c42342c6a84f9d81ea3d0e24f8f889e7f1db43fc843e9e4307ec0fa8d4f1c42354a0d8cd691e42333c0ed83db1aa605ec6a78d5d03ee0a2c1498d511aae356c048806f07be03dc6c387810362081a790cd69226206140f98d529e3b139c21f4ec582f23a1e1368cce8fef09b466787f7012235440f88d5302f238823fbcccf1abe0bf40ed87f702f235746a98287050607d46ad8d551ad603cc02284ad1f111fde6678d5f05fa38846a981f103ea35446b584ad1d0e01146aa82810fee03cc6ad4e8783ea35ac25682fd00da076c79880f31cab34bc6ad4e219a5e38846b68ccf01e2357c0ed80df1ab639541b98f3f07ab1e4c1ea4e55999e357c1ef82ef01e233446aa804529520adc15c8d59045e3a5474282b51ac616e43018ee91ac9388666780f11abe34bc6ad866f10ce1ec466887371eee3552697c2871ab934ae337831a8fef02440ed87f71ee5348607a8f8899fb15e40854827896e116a3fbc0451b511e7e24d840108e91dee14489ab1ab50f6e029826d85163572029c1051aae3a1c0298d691d5609b46b184611caa3b148a08d59004e00fc6aa877b0442209a136c0531ad215e46b58eab1ac23a1c6ab8029020a17041ff84a908761fdc7a28f19100e1e3c6ac830704da353c7dc84b31ace35946958d5b01f619cc25f426d9aae17040298d691d5635841ff85791ad612a421d87f71e321fd475f826d05e70dd46af426d84da005c80140539ace3c747438d57005204140398d2f1ac612dc72a8d5905e6088402980e51f7207d40f88d4f1ad6357c6a8879f09c20dd471083db0bde16e4376866880a73a1c6ab83031ab603ec3398cfd04420bcc6b08d550ef6014c15c8d21244e091a413d1c10b721e3c3c8878b1aba091c14988269d0f3a1c78eceab1ad2016c082808b08be359c6978d629d0f355c6b68f1d19fa3a1a78ec66f1a593a1e6aa877b28ed214642885ec9cab)) (q (ReplayFast.packedGroup 6 0x2f41b9826d1a9e00dc071827f017f0bcc6ab40bd817a12d46b5826d1a9e12640f68d670a9a3d642578d65012a01b43aa880d096e35b433684c0817b359c01c80bd08aa16e4229826d1a9e3d642a687cd1ad613cc6b480bf199e349c0ad91311ab61dac75f815f1e321ce46ab807f000e09c205fc3db017e05ec6a94d27807202f422987cd1ad613cc136815b1d7e44c439c85fe8f9b153401c80bd08aa16e422984d309b609b46a78f59021a305c0f6849f1e9e02447188d511aae049c6a540bd84da349c75f87391a8a333c05e8d5702be356c2ff913108ba41e46b045ff8fee3de220ac26d006e305c250849f1ada35ac89585ff06a2340c20a812a82bf00c40298c1702be0c047a88d010f9a359a05ecd45199e349c75f87390ed63c647ac8e351b4e356c05e815e9a8b349c3b6880d1ace25c46ad815f125e35126d3cf591b4e020271ad0771b4f001c1344d279a4e357a0adc26d1a9e043426d84f32262056a693c26d1a9e3d640868039005607ac8d4815709b6116c2dc89a5199e44c40bc90831aa635846b38537008e15340af8a671ab6355c33985d31f1244fc13c892494cf33a443949a587b6118471a8d5282bf09b46a7806d1eb2043401c89a506020bfc6ab8d5f1ab207ac049815f209e3d1a4d2c26d1a9e3d64086802b0062014c0728d8b01ce04246678d5302f2077c0ab8f35130f3afc001942491fb34bc6ab47cd893635b46b285d30bfe40120afc7671ea6057c7f591ac8c0312d42578d6b0a6a359223bc27f08b60dcc26d91b687f30dd4134426d9eb2043401c8c170242048c0928d51012209b44d286011ada0c0c1848d5b1aae1fdc03783f90f9a358c8338d6b130e11da3e6c26d0c0235b41848d57060e35641108f591a4e09b43008d6d0612355c03781211aa20c1c6ac82210606356c3fb89a501c602447ac810d00721e447a98f370eea3d1c1528193094617bc3e643f984da18046b683091aae0c1c6ac82210606356c3fb8d5f01c604846a8812502463d6460b85b920b2358c53383f91f61180613686011ab6048417f8fbc8f9b14ac2438d648c033cec6b186011aae1f34667806b024235441368d5f060a35643fb89a501c6033c0488f59021a00e402982771da6116c3a98f471e5613dc3da8737035635a47bc88fd030a0f746d34f3b8c02355c3e68ccf00d604846a8826d1abe0c146ac87f7134a033c0488f59021a014c25587531e561ed40d588fd07ba0f7c6d3c2191aa523f63fb8d2a8f9b09b43008d57060a35646af83db1aa60f7c3fb8f3b050a3552300c7f7134a04846a880910c0235ac25687cd199e16fc3fb88fc9a0b1fdc2e388fda41e369a3e6c9a511f91806680806f0fee26940908d5101223d643a987b51abe180466783db1aa619bc4334601934a01bc0908d5101223d647a3826d01c600e43008d051ac51806281845b0b721d2a299c3db254a333a23bcd65094a031c3bc91b884db357c0908d51021a1f3482f877904da12e4259901a84db417c3bc87cd209e04846a881e704da355c048812502463d6401b8053182e14cc2dc90591ac6299c6ac904d0c0217bc3018d6b1aca12a429a847694cf079c7ac810d00720884683878f0326128c3c8852b1aca3cdc24385ef0549180682686010c061a742a1907c8a67417c3bc87cd209e04846a881e704da355c0928123021a00e47f390090a663594533902d1d6d14ce0908d5103ce417c3bc810d0a66064a83ec6f90a0a15d2804c7cd209e04846a8826d1aae00e409181251fce417c3bc810d1ad640246a8925514cf01bc2f7860314ce35627f3cc1720fa35ac25484a51ac635944c3c8271fce261a83ed06720db269c6b150678a06209a82fc7cd209e04846a881e704da355c0378091024a048c7ac8c17018e417c6b58d67093a126c6b18d650a064164a3c505f893e359a3e6d04f1ada04846a881e704da355c03780911eb21f3476980c71e8e207c7a2905f09b6419c6b185c728e21102833c4db024235440f385031ad61bbc95e8d66a0bf04846a880911eb2079c1368d5700de3b4c3a9882b20ce35ac2df86ef1eb251bc2f7905ea0cf3b4c01c90431ac633dc1368d570b8e04846a880911eb2079c9194ed38246048425684ab094e35ac6b18d651da651e23e6cd6d04da355c03781210b72419c36486c320be34042f785b91ada35440f380911eb200e4011802b0ea6031c41587790c7e1bbc6b5906d0f9a52c2836c1e7021a014c8168574a0bf04846a881e704da355c0918f59006e417a833c5b91ada04846a881e704da355c09281231eb200dc60b869d0b3a417e8268d591a02341a826d1cf056909b668b826c9eeb333c2de872084db04940918037182e09fc1368d631a9717342ea869c84db305c0928123006e09fc2e88d6d024235447ac84351eea09b4667904f209a07a46b584b11aca359c6a58bc8a09f15346b3504d982e17441368ccf1ada12ac2dc80910e413dd660b8125024600dc13f85d11ada3dd4667877b1acd3dd6018802b00a603940738c17024a048c01b827f0ba235b425585b9024235440488f590e4200c4015805301ca07a40ee8d6b1aa61a048a38bc89d8b400c0ab815f1ad6138c6b485791d8a354a7accf751a5e34c26a5cd6304fe0a042dc93091aaa352c66745ff807200dc89585d30bfe0d447ac8826a047185483a501b9ad6) (q (ReplayFast.packedGroup 6 0x103c1c28d648aab4a742798d6128f2011c6b28d2f1ab60e16339893c84e305e46ba415d8aaa145405e80531ab635740ae9131070a05a20aec2831aaa1cec3da80bd1abe05746a783851f7609c40f08d5282bb1ccc6af82831aaa1cec3da876301a2305c0f5827106e60e1c1c0815d09b6138c688427181ce033c138827f1d0a378c6ac8681250a354a2aacda90a67011427cc0e70101129e17687f7017a014c39b8f531ef238d4898837302d1110617687f70b7233d466b8d6487b3353c0f58cd487a7165c2da42f782d605a427884f91d250bce05e805302d605a428183731f1635aa138c06b1d0a19846ac8d5501260bd40228f3084df014c03b94371ab21cec3da87330ff601ac01480e51ea20c246ad8d6d1abe1fdc33784a7211234ac1e982f684db1bbc2aa415fa42e355a0a8c7871c1502f605e8d63134e413c13781511aae02f46b1826d1a9e3d640af8d5303be1f320afc0bd1ac605446ab8031005609c46b6815f1ad64da46ad83db199e17049454271817a358c0a88d570b8e413c137826d1a9e3d6417981df0a66354a137d04f017a358c1368d4f09c635a40af8d6b130e357c05e8d6304da353c26d81511aae0dd41378d6d0e4217047ac815110e6355a137c26f02a2355c05e8d631eb2171c43980bd1ac605446ab85c70c4a057c6b582711aa200e4015803100a6024c04a89651ab23594258853b090e03947f886050bc109be0a88d5702be35ac1388d51017a358c01c805301c609bc04980951ab23594183853b090e35b42ba86050b8e17844b2426f82a2355c1368d4f00da3d647a38f5304de35b41838fa11ab109be05e8d631eb2171c137415182be35ac0a883051ab20c246b680931eb20c046ad87f704da353c0368d5f03d61d5440085d110621e043a987931e8e1d9c071810d00a611046a983df07b21fcc42c94830516333a1ecc1eb09b615d4376820902a60f622e8c2711aa202f46b1852b0a76218c6b2444184da353c0af8d6b017a358c22084e30af235a2220c3db199e05441808d5b0fee09b46a78d5f03d60c146ac809302be35ac7ac810d0fe615e4898415184e23544094812704da353c7ac810d006e305c8278151088235b42e8872104fe0dcc7d38f4e8883359c3bd8ccf017a358c6978bc882a3359c0af8d6b017a358c1368d4f09c635a422081511ada1dec66781790c0105461368d4f088205440a9904f017a358c0368f59021a1c840638ebf1d8911066b3904f04e23544094812704da353c7ac810d006e305c2208ccf07b6354c0ef877b1ada1744390827f06e63cd23bdc0bd0ef6358a220c0bd1ac609b46a784e31ad2359c0af8d6b209e3d640868037130611044c3c1df0c01260e001892fa01601fa220c06d1e6a1d547b983730ff2002413f85b9109d057e8278d5f130e02f46b1810d04da353c0af90030eda1fe43b3892f1aae07b427382711aa2049c0368f59006e3d3c6bf80151ab2110418285b90e4209fc6b6838d21aa1b1c3778982930f057c05e8d63021a09b46a790030eda1fe44978d5703da139c7ac82871ab610e43fb80151e9d057e4978d5704da353c0f680bd1ac6139c7ac83731a5e356c6ae87f705160a0c6678d55008a020439e815f1f121fe42dc8d7a925f413c497472184e2354401c8093012a35643908d64925f09b46a781ed017a358c2738f590f9b170417947218966180c0d3848685e7422ca39844084e3357c1798d5b04e2355c1368d4f06ea1c82179c7cd1ada09c46ab826d1a9e079404880bd1ac63d64086802b0062014c181904f125e03946c58109199e354c6b38179093a0bcc79a492f8f9a35b41368d4f03ca024405e8d6300da3d6424c84b309721d546b28d6b0ff2100c27384388e9b180c24347218fee1d3439047cda09e02f46b184ab04e2355c2e3826d1a9e0794048806d1eb21d4c3aa8f190ff21f344978d5b1a0a4724667801b000e11040a98f30925f09b46a782711aae357405e8d63095607947ac809100da1d4c78c85c7051a472c6aa47cd817a358c255826d1a9e07947ac809104e2355c2e3887284e3413c3a6826d1a9e079404880bd1ac63d641388d6d1aba0a2c7ba4271812209b46a781e51eb201b4138874d018e3afc05e8d63021a00dc184827f06e63b123a6c0bd20d91c8605e8d6304da353c04881e5021a3d647a784e31ad2139c6b5806d20e618062bc8d5284e302f46b189a7209e16e41368d4f03ca024405e8d631eb235741458721199d02fe1e8863c817b09b46a7806d04e2305c05f80bd1aae1f346a881e51eb20244827875310561d343ba85d31ada17542e685b9021a00e4011802b006200dc02989a122264b946a584d7032618f431c86010bde3b44376857520351f3609381291a951d2e674874a882b359c24f8d6a84e312646b3849b1aca10546ab80bd817a09b41798d4e817f359c1368d4f1f4e02fa0adc673207902fe01c815b08b602fc6b584f304da09c466791310a9a136c6a7810d062f3c840ac42718072056c22d845509b609b46a78f59021a0f6c4d28d5303be0c5c0ac8d6d0eda24bc40689711ab502fe2a6803902b611541368d4f0a9607b424f80bf199e0f6c2308580817f00e40ad845b09b609b46a78f59021a02fc0ac89870fe502fe01c815b08aa02f41b9826d1a9e44c422e8d61008e02fc0afcf591d0a35640498f8882b7) (ReplayFast.packedGroup 6 0x5e40ab83d50ed508ae00280e702b60f6c2068cce8443086c6a781eb000a039c1ed8ccf00d620c43998d67044210346b042218436353c0f583db199e001407380cb019202f460b8d5d07020e1c1108d55008a3e22110c2271af105c610d8d4f1abe07ac00280e707b6333c90b83730436353c6af81eb000a039c06883db199e44c40bc8d530d0204246ad8221045635848418d6302e2000c009904920ed08ae023840d1f121ccc0098f2d04d1088610d826523bd086e00280e707b6333c03580bd00a6088426d821b0212354c11587ef04de08c46dd818504e235a46ab84f71abe358c0f082f9252508c6137822b1e5a001410d822101ce0f6c6678c1704620dcc366826d1aae0cac7d08d59069a0c1417d8d6d1dc61a746c684ff1ac50c161368d5704620dcc002821b04421b3407383db199e412c6aa828d120d09be6b38221093a127c6d88d6284db345c118c053017a05a2115c21b11fa1ccc002821b0212354c6b3822109b6039c1ed8ccf1b5a35a427b84f51ac635ac24e81e31e5e08c210dc2210456358c2818d6b09ee0f6c6678d5b0436355c00280e7094e201c6b3849f097508ae6ad821b1aae0bb411084db04561ccc3f78f2d0b823ec400d843c845702f4029816907b6333c6ad821b1aae088426d800501ce032c06480bd182e0dcc366826d1ad613f429980811aaa011c182822b1af23582136c2ed07b6333c00284a90462078c6a986811a8238d400490550f3108c600280e70f99086e00283db017a35747dd810a800b001410d8fa71a9d086e10d8221817a014c0b5421b9abe001410d8d6303d607bc30040059ace09bc11880051aae0bb41ed8ccf0fee02f402982211ac2011c2068f890e66004c796826906e60e0c6af42218442356404d826f0436358c03c8231000a355c17683db199e1fdc0358053080e09b47a380951aca12bc07283071ada0f642dc8ce887b300146ab85bf12c909b61108d590136359c10d8d6300f208c4029841504da115407284531abe0c1c42b426d882a086c6b184af1aca025413684570b720f646af426d89b6357c11880051aae0bb43fb83db199e01ac137821b1ac612bc6b280950eaa20b425a8d6b096e09b46b642219ace09bc10d8d63046200146ab82ed07b6333c3fb806b0126088468391531e8e16e43d08737081a3584203841521c647046b28d6d0be20a9220ac3db199e08c40028d571ace1cdc2068d610436358c22e84a6881b011c6a043d984de08c40028d5705da1fdc05e805310e60dcc1c1c3751b690c1605e805302d20e0c6ae426f846200146ab82ed0fee0f6c667826f060a0e161ec8d5e860b105410d8d6309e6359c1ed8ccf0186086c6b18231000a355c24d8d65088251e2137c21b1ac602f4029816b0a06105210dcd67046200146ab82ed07b6333c3fb849d291105c603588311e8e3e243a787331ea6001c7bc815304d10016118830b07b6333c00283091ada359c0b88bc91ac505c60b8800504620c146ac82e90fee0f6c667826f04ee3554871821a82e300141848d6d0462359c33884a1060a35640498d5f05d2035403b87f707b6333c05e805304de355411389ab1ac60e146b5815d0b72112c13e81711a9e07ac729438587b6333c03580bd03de3d0c418803f100617fa137c0450572087c7ca80808437089c11883db199e00141828d59061235b417480e301aa01dc05e8d650be209bc83c8d6100ce00f4203840d1ac6183c2de827716e500166b3807704620c2c1ed8ccf00a600a4072838508ee358c4d58d6d043612e4259827f1ad635941b98fdd1aea139c7609435000a1fe439e8d40870b0f6c6678231017a014c3028d630ba612d425784511ada35ac6b2827902e215341c246058b7212641ed8ccf046226ac6b684b31aca3e447a288071a5115360f68d4e846308c46ad444d9b76354a118c8fd046200a402985bf0b8235b46b182f386063f5a13dc0451bcd08c611883db199e01dc6ab80791ac6413c6af82f9134e1c6a118c6051ada0f6c66780530e4208c46ab85db05f619847cd8d59209e1e3c6af87950f9e0bcc6a781eb06ea340453342318e4218146b6802900a63d441188d631ace15343bd8d928463126405e844d1ace1e4c01f822d04f608c23c9c3db199e359c336854d12951c8639088fc8ef70f6c6678045093202f40298ee90102359439984b10fde35ac21f8f1d1aea3522390c6051ada0f6c667805305f619847cd8d59209e1e3c6af87951e5a1f3c39987211ac612ac38d472187b6333c7bc8081008e0bcc6b09131080e117422a466185f60f6c6678499209e1c6c6b184b5095e359c6b58d651fba33d2302c02907b6333c02983031ace03942a68499096e12cc25c8d631aca35ac7c880951e8a3ba40228d5505023a546ab46019b62353a2ffc03d081e12fc6b245e185e23d1a1edcd2d07b6359a2e8c2ed093a170469488071e8a3d4c80943db87b6354c33989711abe521440545c789660c0c6c54555893a3f6a10dcd6d097235ac10d80710a9a1264113822f1aaa356415c8fdd249911de6ad84af1aca12d46b584b71ada3f74743838580d6025417884991c3d057669785551ad212d403b806b00a6305c6ad838508b6140c4cf8d4f226217fc39987370ec6171c23b8d510132057407245c78a9a0c141848d5f1ab235b40f580931a150e162038d61008e)))) (q (q (ReplayFast.packedGroup 6 0x7744a543f985f20fe26dac3bd294d08461e282109b63024ca564dad8c32455a6d4c61f21650b0e2d382c2932b128c4ca4d078c46341a6d3c49d203d18063838600889f1b2422745c7813a171a6cac61b0921364ea6594ce9b1b03a46ca4d7b808252626bac6c928c135b625991d69ad7186ca094d6982ee511a6aec4df287d00d601a8d5c8d6b1b4435a46fb8e121bea392c1bf0e49359e30990329acb01cc9ef4d6387923c026b0c3532741142e1a3850a86831ac41a04085830a02126afc0231f31357601091fe8d6b1a9c35a48158d9a205260bcc1716b5356e1dc93849ab31c1c9e4456f8ade425a6abc6212639355691a8d0c9aa70ee49c9499d933a0a726a8c0631ded238e07588e29a9f0794a48426984d2161a6a4c53b1d6d35161838603212134fe0f786ef1c6534ee30c864b08924ce269cc61f0856124269ac1c7092934c63e483789a5f0e6c42b4d2d8d4245a2695c6bd24360a0c8ec4d2788de3fcc2364d1789721992688c44b1d2d00be2d3802e9a0f10ac9644d0584f24c42680c6bd1dd933d6350920299d30c2414e4cd782060e8a3d9c0f70f65335674283ae97e72fcc5f5863117e12fce314862b17d1189e5f78bf50c4e2fca35dc6bb1a6933467128dfd02f234fa667ce6d02d115b62b681988c1b183430383070ccd305e4e38517169d2f269c0867e886701942194bb98a1e04645964b7d82a60df25bac1530e412db61328ed496d70acc11c4a678d82541a52fce131bda05e468a49ab8a8e297a3e2c7c506f1269e30a91ba90af215c6d143d38c260f4a4d2c04d083a51fc051426d84da1a5c861461780e2185a4d0c22f0bb1267e7e2900c90cf13d486447b38f66219a4cdd16d092d261e24e90709307077c102407d82f201f24b8c1812239252e0bf944a927b13d467b49398d320d441a79179241523f60998a1490e71c34973486b8212514237dc6c30ace196c37d48638856528a42bc70b07ea0fcc9b486fc905b104c2294801804a00dc09f47fb819e4d723fbc13b027249ea3e7d4ab092d1f3638b91908f431b0c37f4793830251f478d911c8f1f0be4690477d894a44ba3bdcd41093a481a3bcd07b28691dbe08f93068ed7046c0d44725823607c40d447218266061c3b78ef08e371c4c87246818d463b8434e42ff86060bfc88b46618abe0662323c615242516962d2826c8c2f24e425587248c1f185c15683bd05c9181630d90cc8c03190c37e45ffa73e465c8569179276117c699e8ef32601178632090948a9b191c80e4537889609e42ed45338e5a21da227c59f089e175a1c0c623070113e61e38253208d129e34e935f024a05aa23bca2902662afa226c09d00ee0c249974441813a12c48a2443d8dc21ba41f944159bee374c0ba8d38881b19b43378e5e87b71c5c1dc828907e50f6669d83d91b2e060c67c43d982fa05dc67143d58e2e0e561e290bc870f37e44cd4385867e4e0a1c1cfc106b10e06351939c860b1d7409b427f86f6138477a42719df20f4443c8bcf0fc218949a183e084df185c156860c84db120c81b42698dc21242118c623177108be34c8691071508ae31082572435089e24f81ef106108860a09132843703dc2f04171878a0fda0afc0572089057630f90e882af127c0778535031e1df43bc88010e8a11cc00480a282a303e482040bf87820e5205ecb6b16ea2db45be405380c233aa009c65f0cce12cc30640058026355c69783db000a02fa009cd5d0026359c1ed8ccf018a014c8308d5480a7004c176828d1ab500160098005021234c2009c21b000a039c06583db199e004c4d38d63017a1a0429b849f00a635ac6ab84f3070902f61ed80bd017f042c00240bd8026030c10d8d4f000a039c1ed8ccf0212359c6a9805302f2355c90b8d5e80a7269c6b183db199e127c2508d6b1ada174c0ae403f868e5192009c21b1a9e001407383db199e357c0f580131ab604246a9817902be3954009c00501ce0f6c667806b0436353c6af81eb00263d1c7a988310e6600fc6ab83751c6900fe0b8821b1a9e357c0f583db199e01ac00280e7002620c439980531ac202fc01f80451aaa089c00280cf019603241ed8ccf017a09fc2dc803d19d6101c6b2886b1ac502fe10d8d4f1abe07ac1ed8ccf00d60014073801310621ccc118405387b6333c0238052802705c46af821b1a9e001406580bd0126025400180131ab2359405f8d55045251546b080530e663cb41fc8cd11aad014e00280e707b6333c05e8053081a01fc340844c817f0c2c1ed823b053200146af817102a2354c34083db199e024c6ac801500060c2c10d8d4f01ce3a142dc80bf02fa19cc04087330e761fbc3fd87b510463d8418d85ed1ada44fc31e8f5d124902fe2dc83db199e0054008821b1a9e07ac00280e71eee055c399873b0fde1fec3da8f611ada19bc05f910282a30f6c667821b1a9e07ac00280e7017a014c0bc83df1eee054439c41719abe05c46ab82210456358405e80931ab208bc04a8d65000a032ca2a8d550022000c1b9821b1a9e07ac07380d107b6333c697810b02ae44c411887330ec646a426d90831ac6400c2bc8d6a84630f6c66784f90009055e0ab8f1f1eed08ae110801100060dcc10d8d4f03d6001407383db199e08ac6ad81091aa605e48aa807e8457088400883730436353c0f5800507b6333c11586811aa6) (ReplayFast.packedGroup 6 0x24fa451c0cb00ee01cc1d0829c911f22d445985e7115d13a603c8075245910de0bc817317f1088e0a9833f258503ce4cb8cdb1299036e923941f1d05036611d928e8197228c49f89470a42255407980d902f205cc065895901b601e4039802b003e054c4b18917072e050c673414d80f201cc23440d981b6251c28a895901b224fc290895d10ee1cb443787bb01e625dc0a98917072e23e40a68135031601141ae414d819624c406d89470a2a256406c893f0a42257443c87e101e625dc0a98917072e23e41f1886f0f76088c1fc8f2d0e661e64406879107ca223c4b1814d0d5621b4409807900e601a483b871d099210dc2748db31a8d25de4a3893f0a4225524aec6d324561aa44bd4189893a10e2065c94701e624fc29080d912b201e403b8073019607f40bc8d1b0312152c27392df12f6179c4bf418980e601dc07980cb02f2036c015894702e6337c00f814323e6347c91c8931040206244ae807700e625644a38d230aee1bac68e8d6b1a4a01e468d84bb100e3d144bb8555229234624bbc07700f201cc2de8d1a92bb01dc03c80731a3612ec4038f45286a054c1cb89168197251c07981890196036c03b802b12ba25dc549817519ba385c6d78f1120c2384266ec0770af239446e281c90e323612549c07700e634242bc8d2292ef251c079893f0a42139c4aa495d80f201dc0398e4d1a3638540ba8dc30392360c38cc041238d062603c807700e6062424e849f1a36393c0bc85791c29062603c807700e6347c72681790952385c2bc8e5081e701e403b807501e637bc0c4849d1be1062603b807500e603cc67980db12621c64100802b02fe36447888de9008a020439e880d01b206246f885e709811c6606c89470a2a062435486d310ee1cb403b807500e603cc67980791bde37c40c3849d0086471a079c0f3031325644b140f380f201d403980f30b8233ea079c93101e6080406d807900ea00ac0bf8189008a17046cd8f111bd5062604087350f16036406d807900ea00ac00f85e50b82366c0a183571e2237ac10e824881e703644a385150d521b4c43b872d00f201d40c38189008617046f285791c0650a470240d992ba24fa065c93f128e148446188a3127e251c06c80cb0432149c498895900f201dc03a81ff12c625cc4aa80f31bc217046f240f392623a3443b872d12b2258c354888f0056007c09f80d9019608644a3851501b601e403b807302a6053448b839711f246542ef80f319ba36bc6db84370e31256649f895912bb251c293897292b3256436191db23c625724b6c8ab116525764ae85e912d9256603b80790bb618944a38515126250044bb8e91122d22ae2f488aa9227256448988a892b3145c451495184b64a3a4a6c07500e6265c678817719b9251e900893e8f1f1c4c86e46bb879602d4285c62305cd105638493da81b7036c45140dd80f201d490c835700f201dc015801f028637446e0923b0b8222ba06dc0dd127e24c403c807700ea01cc015801f01b623e40a1888f07b244cc0fe8521082a2554746886f10f21eec3f083e30712245c7788153079e04d46fa8cf91bda12743c740dd927e24c403a80730a16036c4a389770d76037448b4947928e3e3c48b4947928e01d403983870a2a3a2443688130d5a34f429089550aba054c4ac8949898e13aa4a3c54b0e12161206dc0db12e5142e06c80cb0a160862489c51712a91aee03b8075071103761e886ba81b747b4423893101b63b5c03c8077122625444a383d11526037206dced700f201dc06d891312a225341e8870d0dae1af406ece631291036e76b866b01b6178c4a440db81ba036c03c80770d7a41ba7c7c6c723b93e06323869721751b5638786d49eef01949ea4f75875a1a727b9c3b92722215a48dc6ab0d5a246a079c2011eca03cc0c54f718856447a7b5c1531e653d86350937725c93b0601c802b1d823fec8234f5f8dca1b7c33c4e618cda19cc7304f3f9ed61c9a463c099259906c636f857e802b231c00a81b099df3cfc0ac463d9ee233bc31e44ab895610fa31ec4a105e219c431e4aff8d562bfa7acc49b09763d7c0524f4f8c3a36e23d1c7a325a510863f887e708413d0e0d592b29e771c249eb4f358d3a135e26b84d500793cbe31184969c3b161c0fa857e96f33874306490396f2240c2da4d338cda19bc699431782fa0c5a790ce850c113c7e1de82ad1f1d3c760d384d702553abe7578e9a9e37026c94f4f1981223e02781c2ed01e63b348fe4f0187720eba748ce891d224c0277bc4cf0a193a0626b813e9c3f128470f4e5d9d0219bc72e4bef97de2fd42f18be69deb444c1d84ef38dfa4da437f4bf381260bac7a3462797e6189a773c70b02e13b8e3898ed38cfe12540818e929d8b0ab47814ec1872e43f274bcf8525a13a5634a86990bb13a4e24a926709213a1e2ae87a08f8b1f141f14e55865a395272fc5471599395637190dc9ca7194c83a4e358dc638c62bf85870a9638c2719c32d21b938c60fe82dc99b705ec66d4e2b8dc651aa712c9dd145a04cc561414580ae051270ec65720e9386e2a38b269c17092c12a803c8b0707f42c14dfd8a8e2e4a6fcc3e30fb21f6c3dd8871215537de4ed8a2b02662b026f3cde71c3619bc7154de78ce619b470e42f585f20bd471c4de38942471a57fc6ad0d4e2bfa6ddd3911dcd238e0ee88e29297)) (q (ReplayFast.packedGroup 6 0xe4a6f9c2790715196e32e865b01c90f661cb83d89be305249af4d5f8cde0f82673c39b14a10f6675e825909f20eec351834d00521b2c13c838f1abe0f646738413233d37bea1582790d96021c6f2c959071502fe1a280bf1bca37ae08c838e9bd309e49de4de592aa515a6f0c3bd27f9337e3b7917c89a3134466f43a1868e0ee476783a104b20ec46ce8dd9823604fa6e2c717134d26ae4d589f69b8708ec1724db782e64df26d9c625047617c26d7c5591ded366e0fe8d829b0b0f2c82e4d838a964b7a6bcc3291ad71c5c10a81708caf2d745ac8b1b14ba0c4c23c46558caa195c0724d638caa46fc25790748e4307fc3904339867219f26a9d4950df93546015838895d3282c2a38ae89a8f0c7c19580e49a7b033c184808b053134be07a8ee89a4b07cc0b74cf381a2038410c45718ae20392558c2eb1c7126de55889b70a2e2aa2111c6b904450b961e582e491770a6c45d829699d3174c14c48bb820e022a382c30319d1180638288bb0c020e9c6794bd990020dba4a0c8bb112b0ccc5ec421f8aba087a382c8950e0a14544a0870716eb186c44fd3031792161a44ac6010d3e2c6c5a98705112a286c9f48aa726a22b9c88489c7169e07fc5ba46018e0a2d4c4a086011436227c0a6c7070299007e00f8f1a918f007c4634d23803e3cd226bc01f09ad347e00f8f728f47007c3d14d1d803e3d8268dc01f1aa1346600f8ef29a13007c7054cfb803e354a67cc01f1de933ce00f92c090af007c42b4bc9803e2f22678c01f1f55267e00f899e9273007c49c4441803e11023b7c01f0edd33ae00f90a299cf007c93d4cdf803e50ca3fbc01f0fed1a0600f86808a9b007c2a64053803e014a66ec01f1af1336e00f913698d3007c8564c63803e535a62ac01f25c9314600f94e297b3007c7d64b51803e5272549c01f2745265e00f90ce9303007ca69497f803e42824bdc01f26d117fe00f85fe92ef007c9c74973803e358a4b6c01f19d5258e00f90f692bb007c7704959803e2f624aac01f2859253e00f9112929b007c9c94875803e21d249fc01f22f124c600f8f9a9253007c8a34321803e0c8248dc01f210d245e00f909e864f007c19348ff803e3aca072c01f01c900f600f803c912b0efc912871b058505362ae857f231e4c9c0a6460191fe0efc30288950d12180401748ff803e157471190a4919b0eec35186048e0b2d645a9870511fe286c2a388cd16a1244e2ae93268e0b24243828b5292132d645a988ff8bd22d6a47cc7090d4622d2475c6231f9d1c16382869f116923362ae930c9193168c98948c38aba42ea45ad395134e00ba459c529260522be185917a911f1b1c44748ab8c4a53ea454c4c50a79228e50d889f8a8e2d4244bc0b7004e3ada44ac61b0e0e02d4118832d265645647a648938c464c3a447c01f1a5d21ce0308fd485cb188c05a82e48fa71874439474781561252362c2ad233609ba297d0d302060cea274c01f09ae516c01e445b803e3f121f6c55d22710fa6329909487cf157488543d9803e14ba1e0c01f049a50b42d18f34843f368c3448693077214f494d8fce829b14a4362814719fe461a079c01f2542429c15584d681bb187c24b40cb83e206fc10c407d8392050203cc04b057a087c0508747256901de28386cb08b501d600f813b1dd501ce389867880d304640b5402b9be605aa00fc0cb003e0e9c015402d8a4e3ab2015c93f003e149c36e801f803e032c015802d02860e841ea80dc805b01cc016806901e6032c06e83c51146076424783e680e700b406588a3066a47d445a88b3115e22aa016c0cb11460fac6ce80f3127e10ac06588a307d60ca403b8073003e00b449840699146032c194807700e6007c01686a30d42098c03483eb053501a645180cb01e603741e281d909161a8419a807700ea01cc988806900f201f421b896d116901f66348375122d01e600f86a31146032c194802d0d42098c06e81ab07ba01dc0398c63180231d4022807c80d301e403b807500e601a462a8c471856314c5fd8c51012a128c078804302fe078479882f9189503ce0a6893e81bb032c015801f07d203741d083c101e622d21e0c0cb01ba0f64451833511660f0412d88aa8783032c06e83a1078200ac00f813f06e10f661f4802b003e037406583a101e704fc065807500e643141ec91f50af213a206ec0f3113e228c065889507d2465444780dd07da0fac8c240f39146032c00f802b027a0fa403a8073232a223c1ec87d307d603ca447c521127d0fa64618077003e00ac4a6813d111e01cc1f4829a911f230c449894d112e502c065807711460cd403c919f111d225e45486ab112d230e449894d01960e6c48d88c3112f225c4898895067e465478248c39126032c1cd891b11460fac00f802b129a04f448b807500e6230c46488ff070a04cc07948c39186145c1c288f89127007c015894d027a228c065832900ea22d44668981121204cc1f489550736253c431892911d6224a4aac8b500ee01d403983d923ea14540fe838916ea24a21f4c8a301960ca400f802d051a098c8f291f50d420fa24a6c0cb074225341a390c4929b00ac00f813e8fa7032c03a807307b20fac3e9493184c60a6a12fc25f0c423d52451c8a311f224c406593a70736245a498c93f126225ca4a3c23b0d7524c603b8073240214546fd48af9bb2) (q (ReplayFast.packedGroup 6 0x1aa428a8b5902cb1b34014861f094e17fc0b28dae8d53058405f866511fa2e8c354896304760d5c4ec86d30bbe21bc23b87bb10962ec45d48359067a0efc87d4963817e05844318b5891fb1b3435080290c264a3c6b388fd232e24fe1a68cdc8ccb1b3435080290b2a09e49b98de923b235d42288bc1127e25f430989630cc925f612e824f0079258e18193c1031634f249fc0291273486c8cb825d0079129e2158d391ace3b44232411f823e45b21c7c6cb26b2129a0b0c0bf0c320e3c6dc8073005217fc01c89390e263d9c0b0893f104e10ac9f393b8927f1c4c30c852109a623f40b2897d0ac23dba0b0c3370c3217fc36593bb1a7609e4146816101c9198629093c68baf157c2c2438f817e1c4c71980bf2636175c330416182c20e3a330c619232e1c4c01487ab25724aec45983370cc24a3c2a6828d02c246c22ebc6cb246e165413c842926da4eec30c87130cfe3d04397923700ce1b342ca85d70d4200a44b18f4d1dc523f63508597178122ae014893f18d216ba3e5c32707ed1986014803d18d210a4905446b8a96504205fc02908d61c4c05f86c7124e198437fc6c70ad21bfa05fc7cb08d622ac05f88fd136d27067118b7e936f1ad438987ab07b24ae4312851506162ca44e08b9e919f25ec2bf45179702145c4ea47cb88d602fc3e588cf136e0f6428a86b50bca2e9c38992b906161eac31289c19eca366c39849b7817e17944558b2a91fb11ac3e588cf8a420f623e5c8cf16e222ac58f846b0f96237e28a83d88f973be44368e8f0d4e1c4c3d592b90c4a0c2c37887cb1ec9235e29483d8919f02fc2f28b5491671c4c3d5861b1c1a3b8a1fdc71307f522ae235889787724bca43bcb8b0a8e28922b6c4cf0ad9175e32584510bad193638a864b0c9a0c9c10880e490d7186c44b8ee28e5f1844320867884fb1b2c1c5838d04fa05848c946ab85560b7a342d0c9250d17e630d8ee289d7101c9b540ab892a14f405584d687f7186c66b92b8817f11ac05f827900520fec325834d046e4d7c0b38cf087f71eac23543d980521c4c5ba42378e264ae20c5c067276502fe23586d1017e062c27583d9153a26dc235872f09d6062c1ec8aa9245621b44098ab307f61a9c3898279046e44fc185858503fa3d9211bc6a7155211ac36588cf0c9a38441a68e1526be43246dd83b70dce08da275c18b08d602fc2758b1a87f709e42a587310c4a176c25a83fa8a6714f458e44eb83161b4460b818b08d61cbc05f827909d614cc2fc86250bb60fec25a8cf325bd17e623587310a961b444594533939a287c5af86ab245614cc6f844eb88d61c4c275864b241913ae235818b00520fec312864d122e13ac6c1873089d711ac397818b16b90fee13c86cb1d2a17642ed868b1059062e23580bf07b2062c27583fb153d13ae4dc851715690fee0c5846b0e5e0f6438983fb15861a9c4dc8a0303fe237c7b243fb88d61b2c13c88cf0e5e0f64243818b11ae0b0c56b418b88d602fc368818b107e062c235872f017e121c1fd8b330d4e2ca452a89c1048623f42ef43fb831611ac39780bf11ae2cca0c5c3fb0315121e1968f4e87f711ac13c83fb00520c9428a8487132e1c4c30d92b921963874435418b83161a9c23582790d96233c77c886f10ee212c39688d709d622ac6f88a2089d711ac36582790316235c77c88770e5a21bc42586a7119e22ac6f88a251df221b440986a71c2221bc3dd86cb069a38549af85f913f205248648a23048614fc1ac854b0d0a13aa455c71313a6275c30d94d9241a22ac77148d784f20fec1928713005233ac2a58731116f18943d5c61b00e5062e235872f03162e2428b89dc890f245c865418b88d609e41fd872f064a50ac3898029031633ac24380870112256407281fb26bd062e3358b89245621dc39686ab173e277451681ff02663d946fc818b1d66177a243c46b0e5e121c5c4466199e24ae2243c46b00520c9413c83fb122e1b2c1ec86ab245621b44098e11090e3d3c6dc94f505321ba47f4805f2315121e014832504f20fec48b90cb0e2633aca1586cb119e33c40fd86610726186c243868f11ae433494e908487f7192c22485da817f09e4365802907360cd41979459116e016405f87ab29ee0fec13140bf80b20e6c13c86cb285602fc3d582629be304cc9c181ff030e0cf46f847ab869e0e2a29bc7b1063111ae29b8ce70f5614dc2f4846b16b1339e2f494c68f5714dc2f494c70f5614dc2f483d9157d1eae67385370f5614dc2f48a430a6e37ec2f491a5165e48ac4ec887710f204cc0ff872d0fc2177c7b283e303163ace122824305de47f2731cf850de537ee29b8dfb0bd228a2728d18909724aaa702c34d25f24c5a29bcb9b1c06537c702846b8a4240fc22586cd005209e4a158de90a6e4f142ce92ff25fa00f468b8087060611ac03382989c0b2e6c7028e029c9f085c1cd833307e1381670294bf0d963cec13c8e4d8e120d3499383930ad243240b583b7006e4742702cce71c09388e28b89d29c0b38145bf4e15869a0e4c86491ce9c231b2c26286970d36467c1c98435029213b24d0c6cb1341381613c86cb1c0a0f6455c8b2913a646645128b9f03fe145c746937b10ee0cf439683930292061a4d0c3031341382e2ae8b7a9c0b37ec5cd8e038bce2e5a489c709122537ee13c86cb069a0efc6fad2232192) (ReplayFast.packedGroup 6 0x2c125a2cbbd0bca2efa56ccad913cd2c5658a83a10ac12c56227814d162a2d145878a2913b22e6c2a381ff0bca2e447ae8ba3127e2ec25a2c0bf0a2a290c57c90eb145227645cd8bb103fe151c2f282dd17222e8c2a5932c962b113c59745618ac22d1458a85e715752d160a692fb0ac22c542f48ab8962b15842278abe92e70aac11c4561829a02fc2b08b150bce17a45cb8af50856218c68380dd04761c9c4b99318962b113c0a680bf0d6a28a45d185e5173610ac68380dd162a1c9c4b945618ac2198697d814c8ac3113c5a285e9233215849108b0e8ac32d142f4844f029a00a428a89c128461984364844b084a016c04493c5007a43ac26993490a1e15842ac856525ee4e640728277252a176a5a2c44f029a02fc35a8a290a8e2c545c8851514862cce2678b2d8ab24d2258acaf9070a2762521ca4317092c4605f8b0b0bca2c42587c0bf15f217a45794afd8b5251da525c44b16a1289e0cd803c889f121c22748df834a237c2a0869b295d237e0d2854284bf0f1c12f48b3877a00e40118a93129a0a9c0d080e48c9f208c2f5444f889e22cc383861b1ece193a459c44f0e0e00a430d8ee3257223346ac8afd0661113e22786a111661864883444f889e289c46f88b3107202fc1618b29058609c45794a27974e17945cf48b3889e22ca4aec0bf161e179458a486b892e51e49ab464b834e4fea26ec3551e39113e26e871300521eac95c864b16c633c21b5c44f04b209341b5476f81624b522b6c56d099e292c998436f87920d2c1b7813b0ede2ee21a5c69b06962cb2227c3c920a20dc409d895c831b1b2422593c510d6176c14183c90052113c0c6807506dd0dae1e4807512ba0daa435c3c90052113c0c6807506d513760a692fb144e13740a680bf0052186ca0c87ab1dc60f642908db90c4a192c238851515fe0c2c19b8cf10da621e43f08b3307ca07f496f855f10d63d32599c6d310de212c5998b4512ce2d2a599c7310a964b7c0f892868baf083c2eb463d81f618f258fc4ad1a7d2c761a383bb1d7a29d684883ae944f0e8426e434986922f6226ec14d25f613724fcc54b05b92286674846889bb02fc30d9363283213745488ac3153e18ce3d583d90c4a145474844dd817e186ca0c936314ea23145068a2d144a289c4fc8a15067e0f442c5824326b64fcc39482db114217c4799830d09ba18cc08b8daa94eb02fc30d941926c6151c58e8a7511be4c6253acb1f11be1ab48de81b71eba2e7c9ad8a74963f29541218b28963b186c0148af11dc636e423d8cf10abe0cc24b9c51508dd062e014861f294610c44b9414d831644f4243818b227a237c0c5913d029a0efc16187131a5a2d4a0a6c18b0da2228c0a688b28c9f1c4c01487ab2572193c6758afd8ad233c249fc7091d0d1ad68d38af68caf1a9c379418b831608ac0c588990d6a2d6452e80bf15ce062c553893f04764cf43df87bb0f521f6457e8b1b0cae0c4c92382c70372286c1df8a0295fb062c554c6a11443187c3e64a038d42187c7e749dd87a211e48f390ec92c71a8430f86a8927f22c40c546b5831608ac35a48d78f721ef476a46b591be062c9dd825b03164eec9d2823b2636186405f88d70e2619e431286b491af2b0c98c8afc8d6b1cc42a583311dc50fb629483ec8317062ca6f45cb87a222220c5c18b0da2235a1a1c7090701062e30086b50d46062c1de802929be18741a38253065a0d0c01f82e7055601748e28cdf0532172c89f46b596ba1ad40c594df1df221bc43687bb0f7a24fc55389c7065e2c6c7788f1302e63d7249fc0bf15cd1da6312864d8e2619ea0c5c18b119a537a0c5cb5d29be237ca6f85b90ed22ab4326818a8ed302fc77c886f0f762a9c573933f14b9062e05f86a715e60cfc7828b2903163d741e881731c11193655380bf15e60cfc38a83350d4e00a4782919902e2082c3268b648d6b237ca6f422f867e090c99f85f127e63ccc3dc86250a9605243de8b6d1d5d062e77c886d0f7a3a3c43787bb09b60cfc98c835b16524c049578f131daa07b468687692395059608c8d7282c316644b140bf82c21b1c05f86a1005205942cb8613251e359c8cb818b06a21a7409292d683171a8449f416582c21b1c11786b5017e05940c587090dfa354c183834d218e0e3e86492d6831702fc43180bf02c2059435a822f0e121b1c5bd86fd1aa60c0c13a8d3d0046062c6b9838e93af034419d49cd86060a5a493ce551aad059638486ff0d8e00a4493816492fb0c0c14e49638852447a35ac161017e1b1c13c822f0d6a4bec2d946b5817e165488f45b796ae04fa2d9c59523b2101c9b6438f8b6616dc34c86e10d8e0e4c13a8d52845f40fc0b0416599e243720b0c0bf02c2179c0b28d6712c602fc117816582c2179c0b280bf00520e3c35a85170da621b47478ba1174e2e045aa862926f24dbc2a58b8d2652187c2ff496388562d52117c5971ace0594365827923b2101c97d91f682c3058405f822f1ace10ac5ac422f82c20e3c0b280bf16b2218c69c842b28f2447c2348285052208ba354c7171d31199626b853c871f05940b080bf0d42165413c9373069a0e3a0b2c0bf02c21994354897d02ca179c05f8963155d26de12d904692fb02fc0b086a9157e258e1cb825b1d791aa635485e7017e05843328b5502cb14840b248fd8c423b22354c0bf02c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1946484865108d10b0616089c09393290c5d746519212111432889f51db20da41b2836106ce0e843518eb11a960a6469e89c896db12e42ba4b6b96862c3458ec3d117cd2ace1398b6a93eb0d1c9ff490986d20e9448449ef97be2f8a4e5c9ef139622244f449cb93de27c431489f493931dac1d847058a9a2db21b4c3bb06d113a670e82190b0d0e1e869833a86e304bc5d04369919a358435183690dee0d1c6ce836b06e2211c1c386cf235e102c221d41507610e1e6b083710dee0dac22185211a210dc61b483471d7a36746b08d3b14fe096c87886a3070e2c740678371017a1c3c45a89c90cbe2e5c6684387868e358437b836b21e20e1c93944d18ab213a21c3c36907421c121b4cd6109a22dfc37b83471d7a36741b590f106d2519c53f89cb025e2c7406782772696176c2228c170a524504161838713d1272e2688b7f1ac20d1c1b48d9d14fe1bdc1b58d9b1b56519c29489cb070e2acc1b84daf811219526d5c4250c2a12042484b7f8e1e2dfa268cd610d461bdc1a38ebd1b3a0dac12c813909a1366e0cf84d5090a150a6c3cb9717de34be2f494408e0b199c1b88704975b2eb497492ec972f2e5c5cf862b1735275e0228d2e8ccf033c06886668833167c20c499d86060cea382c7050cce275c4ce4d318d661bcc6988886975b2ec496d8bac8c8319040394befa9922eba0c6c18d17dd360e30a84969aeb178c4f84d61868e36746abcebd04b234fe09f811b076134f606f80cd067534ee67f83b09a47386471486711c4d3446212846499ef151c53d4bdf97ce18a45f0418d831a179c2f48bde99d319542ed45a38b46120481b4411811211ba1b8d1410116015c1b843a188220e8266fc6110cfd335e71784d10079318e98b8c51a1920e224efc9df13c2153c4fa4bed9c8e05f46f649cba9be272a5eccbd90b7e17047334bd99c8216f47254013802618225e0c0eb1e492eae0978baa977f00e4013813e977b1a8c37b83471a450b2616493c29773010c020800495db03c41044aeb95da178c5754ba98c4649725d0cdfd14552e6604e849296ff1af41d286d694532e442a38a2895673fc42c04a159c36285237fc601156515be38486ff0d861bec87a856f01c92dd61dd8a0296e303d403f4a099cbe28220aac3cf02aa0dea5b6ccf10cf92d9606480d506752d463898e328d570344693461d80760cb4684861d077a1aaa1fdc3fb11fd2cce5af81d48a2741642894b2d8d262dea58ad21112da08c23bdc3ff0ef511de23b89d895273d5c7894573877a18843508fce8ae315cc2b84a778ff6246a523c60116b906560b6816f024606524eec1b7248d26866bb8b74916700c445943398c360ce2180c301134103ce8b880f287930f24760498781f2539a330c0f90cc12606078898690eb058443a46ff8d2a382a362c3bd0d89035e06880d68d631c2437f427f8d6209fa3a7c0710e9d1c7e08b871e92e70bc470f496b83d2517a4a4c0331ac109ae10e826a870b1ab41c2494781ee361a0a8c1e302a1055e0f4815691171484631471d8a2e2e9235ac029130119860f1820681af035c6284591a7222a4a20cc4190d26177211cc273047115b648b81d28ac3186c8af889e8a4b167c98944d38a2a161a227cf790936402a1bec52508d10dbe12b8329053d0d2e7308e5c829b09cc4b94135970643b2097c1350bce04bc05f8af50cc204bc2278b0e825f0d2c09a85e917320dbc55c8561025e1ab40a689c1174243ac5948b9f13ba18a418583130be2251c535412f86de15841a586ad026a179c2f4814d0da621b44af8ab913a6256c5cc833f26324884027812f06fa2dfc5d090eb16521ad45cf437d8f7a054c703837d043a0be47d887910e3a1644264880e86df15b4445851506961ab409a85e9029a02fc01489c108961b2487584d317322e7c9e2841106de2ca412989dd062629aa269c9c10d92112c28a802928464c845128425278a151c01e8b8b09a62cb2445c56d026a0d2c2f4888b17321ab42f48029029a1044369886d10260f2459489d30d6a2e7c38486fb0d8643ac5bf8153068e43d46758b750a9625245c548f98a422cca445c34b026a17a41d08b29144a151c5c5888b03fe274a445cf5d127e2e7a35ac6291d2115b61a594cd02690d2e0a692fb029a2d442b080290856341c69c861f223e17fc34b86910b320d2c2908b7127550d2e5a885610d42187c0a686a910c608ec35681350bce02fc0148b650a2e4c6455e8a471546222c56e43418dc21b8c16f418d97ca17945f6413596da2c54227814d017e1ad45878b9b0bca2e8c09a852121d61b242258ba117622cbc1e8818d157e08bc538856d0c4602d411883a31e9a12cc688418d8d92112c5d88ba907920d2c0c64135889e2db45cd85e51752162c4ec8b0f12d625bc05f86b514862e140a98341157e0cfc746922114ee4c64704886d026a04bc264823f0f7a1c741be879105f23ec21a0c44f170a290c5b68b9b13b22c3c58a8e8d10da204c47c8bb106824fbc5c84ba18a420e621a5c34b0c4a43e4444456d8ab215b25bac55d0df61c248c6865d19d5268e4d1908f13252dc60ce915c96db2c540a680290856447c965859b0b3225da5b2c7090856447c50192cb1b521a5c34c8c69039a071c0e7858519ee04aa5b1c1531e252d7e08d8142962b2c542b08b51829a096c4314b4b8a8e) (ReplayFast.packedGroup 6 0x354a12cc6c710ad094e217842712ed09362b593b48473085c2a6418b890609ba09cc4830c8e199c74940db8c221902043c1ed1aa901d66b3812e807f062c1a3803f072e1b2c6f9403f810e4fa4351818b068e021c06d85250dee04e4242824d007e1fdc03a8239055e158c37d870919d5093637b834707764e344aa4139810e036c940808701b61a8c1a384cf031633fc3618f3d0ac6144a06dc34701b64d54351818b010e1b0c1a3824d0dee036c3fb869d02720e3c26c86a3068e062c36191af0776110a06dc087049a036c0c586c310022efc1dd86f707ce15741f693290ade00f44aa808926c2019408488a081b70d1c1dd824d1002062c35180870d862efc758869d0b3a0d0c06d424d8316021c361834707761bdc3518d9d007e1a1412682830762094c242819b12aa337420991af0831094e01f8259049a1bdc0c58bbd0b3e0f1a0c5c18b04a60e94533425383160e9476b80868317094c35186f707760d1c0c584f9136e411c126825906c21e8c20683c908b6135a1b0c8cd0776062c8238259072e3bfc4db84f9068e1bdc12986a3081a0f241b5836109ae18544d3845b24e612046d5860d097214a48bf81c90b0110361dd818b072e3bfc1a38d5683170eec3518087204a062c26e84d1010d062e04383bb0d4623ac20684dd04a6062c26bc02f1739103604383bb0d4623ac04387090742062c1a383bb09ae10341d8855d1bb2019402e849326c211ec3fd86630e01135e12980870d0a2e8401f8259049a1bdc1e384d70aba42e226ecb75010d13468758600890b094c5d0446d804a02da1cec39d1a4d1116064808a881b200406d43c7807e13744aa43c1a51e04ba1c7c40b24950dc6358897e86d331441d8434b869622721b2c03d090a267a1b1c6c704ea0e2a1b0c6c7280a488c464838e84a702fc129435f897218321a5c69726090d265a58a1085872c2c2f38b0884b7190c3d54253831604ba0d0c55d165a230a0c5c6a3010e0eec09fc6151f9d04a60bd83e28217167499240db8762036c3b54087919a021a06dc0df056a0eba055c61100e5021e04380ab04b6062a055c08704b600fc1a383bb0156019469f40ab81b60d1c1dd8cd50776021c12d8349007e0d1c0558e9f0c420ec46ec80570215036e44c808681572544043c0870742036c0978369074a189c09f82c3054202ac5f88beb17c62d3458b8bf50d5e172a055c369074a021c0c683a106d20e94484808701b604fc16182ab0542094c01f86f7025e189c0d0834b06be02ac09483d115f504a63578889139604a474b435f96262fa435985ca86972f845ee8b0d0b1e4f4c78a85f485870d1c4c741a1825e2d1c2f18b42827f04bc31381a1027e27c45a68b1717ea39ec0ff802f147904fe0d0812f288104ee2a586251f01036e484813f01b604ea09fc13b068e0eec37b8909027e36ac03a413f85660eba09dc369010e0e9409d82c3027e2e82161c03f04b209341b483bb068e34ec37b83a50d4613741e084d10d9d04fe43b85e917dd04ee1a383bb1a7e019402e8d82825307fc51d40878252094c48486f7068e00fc09d8087015701d405a84251e5d021e0948253007e0d1c1e3890901560ec46ec808700ca11a209dc5a1029902ae0948253007e0da41e386a301560a1c2ea85cd0b6e017428540ab921211240948253007e02ac0438089116604fa055c369074a2424055812904a60f1c1a3803f0dee263c09782991a8e0b2ca578ba11e5e10b4740933282530da4094835f06c60a0c1b380ab12120e9437b83b119fe29d49a585db088a255426e819b06e104a61d08369074a02ac0d08909025204ec28a82c2834304bc4f78b6b17c62a0c5868be7168647a4980413b87760d1c01f8a7f259e04ec04481a10bb64d2c68b858083431bdc01f87f7068e0eec222844900ea1604a57894882770e841dd8347007e29fc09c86f70276292c14c8d3d08da16049f784490ae904a605583bb068e4b3c01f890910020ec46ec808702170a649c383ae815724241b080ab01b71bdc01f824d04b236ac4bb40ab93ea0da4351834706c200fc37b824d07760e9430a80db1fa615dc08583af1ada3a4c0558ba110ee17a4514410b81b60da41d286a30b3a0d1c1b0803f04b21bdc1268cd707763f4c2bb857d0a2a1a14141828d052208ec2f789090b720e842ed85d90c8e445c22e86a50542360c04f80b701ce042c5d086d310de1e9409481a113a20d2c1628a708697379c670817f0ce635320d0ca2905fa103469986ef095a010c31f80810e6e2152094c12919da37346e38dbd10a6367a094c86f0f4a28a417e840d1a6607bc37784ad0e960b144da8d908217042c1a581a1175e103409489de869739c46a18e751ce60144a1441a18da621e43f0886f0f4a28544e882c507c607fc4ff81299a4605fc699410b99ca37746ef8ddb008e378a06dc3690d4616741a38361007e096437b824d19ae1a14141828d052208ec1dd8909074a0e841a587d5107e11b423784450892255409485d92046445c963848b05420ac40d080e5021607f406d89c886970da4351859d068e0d8401f82590dee093466b8685051a0a441dd890908da11144aa84dd02520d2c5144129a0b204a41d8436186ca0da41b083670b3a242430a90211b562acc03a436586d22424328808706c91946328806506d20d961b283611a7d)) (q (ReplayFast.packedGroup 6 0xd0c48344458c2646421bcd109169d04d6359813506f10986010844484a30984128803c8ac72ee403f455b929e0eda137c26f22d914e627b816c8a5f02fc03945258e260efc696818b00ce017ca104263a38219e20c5c229007e098a09cc615031604e2289c3bf1f9d115e121845688b3090c8174457807e2a6a21ec3db16d249da1edc49b10d10e663b187ef09ce12a44609248872b011c03f8fa301e2385a1b7c45908ae03447d742598d821b6a110c06b00e234da09ec87f027a25646f5418d8736318c0c68221050a218c142928f051248141cd91c50ee23b6c2948c171c6e02fc5394221831a08844b18140844306341cd822106de1c5c7cb84d8844348141cd8529182e375405f92050a520e646fb418d8736318c38b839b031a0e540a0418d87360f6c05f8717073624841ea827904b248146fb8ce3087a0cd41408dbf031a144c29280e1041e144411081fb1b9d149602288951ba612648e3443d873630d421e87cc8a2726ec4d9438b8d260e2a285c0370046098a27cce41095239221a8c6cd06a107660ec921089bb1c2469c861f0856136450181611b521dbc6b38fd526c23adc2c244d9a5f634e430f842b10d5135e02f8fd089a316540b091f688fb16bc2d880670f4511ae308854d0cf1109e3008b22855f4d3c36682ae86a30d44971438b8d360e2a209cadf0bc62b6a1f6c66713390f661a693fe86e30fb401e436d8c2a42ec241835e84df0d14829836c84b309643738717207e4aac72886b11c9e0dc413780e48787018c13143498c3602b41d142d581be0384334419d8e2e2482039c1a300e602d40ce812f065a3c7a039c19d025e18540d185a70e26457c2f283d90f564a5c039872f0a2a18943228ceb0a961cc44ae8a8726b6109a154c20d04260aa2160cf831ef10aa630a86e3039a125404e847d0e09076605a83cb21e60d240ea419da9a204bc8b5819d0346169c0ec820d04260b04673859d0caa4c920ecc12f22d6067428a85a70b020b042b28ce70b3a4c946d793c6833b068c0ce80b5079600fc097916b03b2462c30741d9841a08c423e89171a8e0aa48bd419da9a204bc30a81a303b2120c76c8495085a025c16a89a1033a4a8a1c3c26304523fd20ecc3270da200fc1d4812f0c2a068c8b582d50b7216740ec8e6929b60f0c10682130caa0e1c08590231cde396423e863d071e15d473243c3834604bc6d585870dc609c20ecc12f05aa16748b581a303b2083410986552046445c23e82b1122d07660d183bf05aa0c9c097916b034636ac368803f075218542d381d9092e02c413841d9807e1854216846307862ccc0ec43c38b3a00fc29783c3053d0b5601f82d4833b1854241855b0abe125405680e516f21a5c22d819d21850d7e1af86068787167429792a904e60a72193c03f04e90b562d3841284eb068c19381a3107217a455f81a30b4e537c78b854b078a04bc30a8717042a461416085e905aa4b7476f841304ea1cc431283d51ad60a1c2ec4349823645b2197c11927c50b560d18f170ace15a44a082d4864f02d43118215078a462c96c42d5842a3b9a138c32f12ed08e667f816906aa436a117c35527c5068e01f81a2842f152c45441a3825e068c10b81a1071e08e210bc1a30bd200a40978af7042e09c416a8349045e0ef415682cf0b4634241aa9092845f17a411c822f064e28fa117c5e50bd20f0c67b83d1067e4cfc9ad87b90a2a151c217822f176d0f0e1e8833f119628d44ff933f04862f343dc90af1e6617c49f987290b1a1ef418881df095a47541bc434984e217a40d18a0885ab09c40d185e9069109c610b81a30bd204bc241848504e22afc5d885e919ce408c31285f1048629c2138c5a703462c3a10bc1a30bd2085c59741a3825e096c09780db0bca085c0d182d504e218cc56e42d585aa04ba0d1c5e5025e28640d18547166d0c9e2a38bd684e30f6428a922104e238920d1c1a309a10b5606d8af4859f0ef4156860f0b4602cc2c8413ba60204ec95741a3a2be1c4c30a8483064e3b6424a8061015e0b54167867d04da267c0d1854c865f0acc2c84217807e085a11cc5e90bca11aa10bc5e9025e085c19783c3056e18541ee87170dd6050423b8c3d065230cc07d831d289a130a10bc239042e04ba235cbcb0a8e28e211cc5e904724d8c5d84239825e17a411c8a290e2e04bc19a8cde847318543e6868b0d1a08e486c90bb0c8e290c23543278c46120c7e9868d0d1614f42a1864703f243042a642178e2e0ee47e986890d1e18549568f0121ea368c37e8e8b0c06085c24a849124d20fda11cc3b90c0a1a348af8715064e0f9ca8082390f95134624185f886731f8c7cf432787ce457c30d833924f23a4c23d8326890b120c3624239841e08e2221c039035110be74787bd04fd109e308803f15ba01ce3218072883318448b144138bca17a45698b1126b62a12161c0bf058509d6545935b163109be363918908264aac1cd865904ea09bc6a84413873609e46828a6f1ae51036384939687db00cc30e414d8b4205321f3c7170bad0ce638a833884fb0d4413e43c9a07e39321e3c3ab0a710eee01f94b2874b01b438f4397807e3fa21a9c2fd163d05361a9814c871f194c20a436b91ee10e21b4c96d0cc90d8e1a68df486c303bc7ac43438d9a0da2157c34d0772467476d836884df0e6c348869906c6) (q (ReplayFast.packedGroup 6 0x391c6f683391a2a2fb418b4339880e000c064805b129d0c5e00186990d2a1a6c72280e701a2033406780c9190e345419c8e13123624a46c08e3b008219cc18b91fd022a0aec70785059eea38e219ccd1502b61ccc39c87630f0e21646a78fcb021a3d0c707415b9ef634520a1c065068e050a042c00301a2033c0648e3d010a36040ad8e13020a24a471d82ef0672079c0f58e0f1bda102e1a68cfe86733454020808f01ce3e220adce3d09b6000c07381fd03c2056c68a810700b638ec1f882ef0672391c27984f51c8237b400a81731b820dae01f811d22d90ce60ad8d15020e38ec1ef82ef03c202146c0808f09b6000c72280cd01920ce40c0817b1b8237b42818f231c82256403883fd06d50ce6047889b1781056e0f080851b02023c0018e4501ce01ac020815b1c8e061443087330e7220c43c382f511c60eb470740859c8a03fc08181011a2a38ec70983df03c2056c0428e4682b713cc31d8e40801f203469440038a820ce468a815b1c8e000c72280cd001e38fc2058bed030649846e08e410a0601a2205c00f1c7e03240688003019e175470989291c760ce468a8e451b1a2434399873d056e0afc15d87e3101a38b471c8fe32122392c2f786030f3e390a007c0c901a2000c06785d51c2624a471d83391a2a39142058d8d121a1cf415b82bf057620347168e391fc642447258603001e13f624d8e42881703240688003019e17547098929067234540ad8e471c8a03346438bed0306370403481190a0a13f42058d1b0c79175619c8d150082056c723800310c21cd439e8741101a391407380cd247e028c25d8dc10936176a27dc5d51b810ce60018e4501ce033407f81051b02384c27d8e3f0c8206ac0da81af1b82383c2ea876b1c8614ac24d833924ed190607f8d811c8a13ec71f81071c76039c8358749101a220a27dc6411c82041c71d80031c8a0344643840708be3f7c22984fb20b219cc32246419c8a12740828e1301fe36040ad8e47000603344c38807100a3d143fe8741247e37042fe80090872136c27180691bd917f607f8d81020a384c91f8dc101ce033405185fd035606bc29586278ed6383a0adce4502b63904038849d0c4e360432086431c79191689f8b588c87041470981071c76023c72280e705de078493546418c4e36040ad8e411a2a391424e80e7201635ea31fc4db1b4d18f671d8e2d0c3a3d8c7a5426f9b023454722849d04dd17f607380cd247e028c4ca85fc8c4f000c07f81011a2a384c0b28f7b1c8a056c720849d01ce1cf44068627097918ee26d84f5130237b2313c1031c7619cc722460d8916390a2e7c3df128e0fc449641659c26059468a415b82b615063138d808a23040c14e415b990e0344001929d09e63914073815b1c7604240838d150a82449472585cf28f24f9472186f9097e19ac28845cf813e000c64390590b9e124a2a0ce13100e201439b87410c1a15022e7cd831a1d056e0018e45013e321c06884f3061619cc0ad846119f9056e87f882d16b2173c89f400f9c8a039c0ad8d7a800739240018e410c4e36040078e1308eb041423a400f811e01c4722849f01ce18ec2788d15020e003c71d44f19c8a127c137c0e724c6010403d81fd1c8a03340648c871e8a1cdc6c6886114be05fc1b68e471b82046403484db0d9a13c46d381891c7e0ff40328d1b04dd18ee0a88f9e8c67089c71e4627820603fc14e461d9a2a35bc71640039c92187400146218e6e35ea306ce13008201ec066860d1b191876722849f019a181c40388050e6e1d040078e3b020604240838d811c26345491f80411b1a3704306c86114be391c27b8068801f0bbc71e40039c8a392424f800f1b0203fc08086071a2a01ac7098e45093e039c40180031e32061452f8e0f239a391a303ce4501ce12ea001c06b100e200c39b8151000601fa007ce451c92127c073808f001e37b403681ed1d41003e7228e49093e003c70981050e32345223acd15008250a4722400f811e3914724849f019e181c26d860d0fc605440358001001e34540838e3b0c3a390c1b08475056e0afc15d85ef1c5a424471c461d80d634540448eb88c1b39140738f9e8c0f39240f1808f1c8a127c0738ea103fa01ac68a8089128613dc2c045fd9b82176e2ea8e428baf06d479393f48bab06ac0d78e0f023649420b2ca5f02fe13d40b28dc08a8348fc6e0436d9c26345452f817f1e4637021afc4830c2a0db41af868d0a8234d47e945cd8d6e0f4431593708b9700fc55c45a184760f021c8c313215d09466788e2a825733cc3fd88c71f7204aa116c3bd19e903ce4ac839080770f2c01d905d013243cc08d825710e900ee53680f3007600e40138b1481e703cc31092cb1f4a253c0cd91ce81e702d4310849525963e940798251045a0aac17240f3879618843508f4d0dd615ec079459f8c461dbc58a4365834e0d922c7d19900e637da2c6d0210ca9004e32f83091d0a004a2b7c4010efa505c05143798f920ddc0a983788ad72abc2f18aac8827104c56a45698e1244b22b3c6110c99155e36880bf064e0ea21fac5ef08e909d658b827516150fce1a68557007e0e6c1f983d5031a1b348328e0487e71c5c8ce83b9069a155c44788971ada17f41cd82b10bde0fd41f9833308820e6c1b99191196a32cc6578ca70cda0bf42568f8b0dde18ea1a1c3b9069a) (ReplayFast.packedGroup 6 0x5b4070838b24aa0f4c50e40c980a2136c27b8e4109f20ffc210901e818b118c02d88bb051e2462053c00f0143345403dc119005700fca3d400f80f607f40bf8dc114be003c0158053807e0502015c03f023207f48b693e10f9d003e03d81fd001e05fc6e08a5f023207dc667400f869a003c6c0807b03fa0614723816502fe370452f811928ce14e426d8e4109f200ac0a18e3e80570ffc1cf8438801f1a6434a807b03fa061472381651c92078c0bf8dc114be0464078806b190e017400781f71c1e00aca3385390b6e13e472084db012238f402e80970006321c0d581cf00a608d401e83fd08723d147a382ef05fa38ec72582cb07aa40e2029ce411c723cac6bf80191e8a10e2015c05d023249c2007c05d14be0464938836c8007032406680030d2a028470980531b0203fc68a800f035600ac0bf836d1b820d1402e813c8057014c6c080ff1a2a040c71d802b1c9202847098e4501ce03140538e38818b01ac0f1849f17e6030e39b8f7a814f014c6c080ff1a2a01ac0818e3b005639240508e1303c6391424f80030d321a5434d80e7190e3dd47078e3d01220f7ca45400f80a636040818e3b00563924722849f014e003c3c440a780a636040818e3b005639240508e131c8a19841ef8e3c80a700ac72480a11c26391424f80e7011e12ec402880310121d043c380530cc2028c000804b008205447168d15051e38ec18680a680a7030c6e080a11c26014c06681ab035e189a061ce45005639240508e13093e039c02481b5015b506c05140a1819a033c068891b0159014e01580030d3614ac29f8e450056392424f8003019a38f41d6834d03de38e40298d8101fe040c0808d151c76384c6d883df0f0e0db457640538006014c0d583ad1c72024c71e82f5005639240f780c31a2a04140508e12818739140158e49093e01046904063824613dc958405380c6384c02980ad9b0200ac23a8e4880c7018c71e4085a83641aa031c02b1c92078c72281fd00a6360400180e7019a018c102866107be38ec0838d1514be50c4091816b1c8e13dc2788e4080c700ac7248e45093e039ca4740539c8a00ac724849f01ce03fc08181011a2a38ec709806b03c6014c71e83df05de19843c088251e32154c70784db2191014e0808e1301fe039c6f68a5f13061e1439b815a8057039c0318e13023a00ac71f80531a2a03141ca87390f0e08142a0802b1c7e018c02980c51a2a0e5439987e3010a384c0018e45019a06bc1e38e0f1c86049c0d4852b24ed014e04280631c26000c07f8d8100a602860d781b51c1e37040938347028902160d58e45010a345406292b7015a3602042c1ab00a700ac71f80631c26047472280e7020e03fc71d8d8120d61d143c38e3d07be081a015c00300c6384c72280e700a6345408380ff00b638ec6c0802b1c8e4a742318e4100e21274042826f06d637040e880490186028439f85cf1c7909be0318e1300a6345402d80ff1b0200ac723808508c6041c71d8e131c7a0fc45094085800606ac0d781b51c1e0ce46e0402b80a6345407f8d81020e38ec00180631c26047472280e7019a00ac0d783c71c1e390c061849b06c20eb40008007249a38e2015c02b00a634540318e13023a3914a3e8789101a09bc0428407130e3902137ce450056018c709811d28fa1e0c3a080531a2a03fc6c080e7014504760f08e3c810b03fc6c080030d2a1a6c0648c87009601247168dc1023a3592015c0631c26021400186990d2a0334643817b005637b2029c0631c26033403d80c5062e37b40ef80531c8e056c39c873d0f0e20347e5826f1c860f1c2888d80878f06d427d426f9c8a126c303405380c6384c18b8ded03be01ec062806b00063914073929d1c82127413781031c763dec39b8bf31c7208d41e380950122390c707812700a50f1e71e807b00c6384c94e8e4104de040c71d8e45093a031403589470e66056a18bc0850006048c6b940c580c6021400186990d2a0334643802b14bd018e04280030d321a540668c87020a345418b80631c7e032406880cf125238ec066891b1b02041468a8d8d0e6a1d04020800301ce03244868f4b0146030c71681ab1c1e019c0d9894f068e21fc6e040638192034406789291c76033448d8d81020a345400186950d3639140738c87018a383c1e392b7121a06cc15b82bf1b8238b408e80631a360e5c1fe85a724110f1e06681051a2a021400186990d2a321c18bc02b0af22fb2062c0cd019e034448d8d81019224a471d81051a2a000c061890d0af2102c5f640c380061a6434a869b190e0aec28240858006391426d80851c7e030c0628d151f461ccc39c873d0fde1d8c3f18787101a369c72084f30a06391c6f68d4f1c7a383c9f681eb024e370418b8e130e4a14ac29d92771c850c5e7e583db03564acc72140c58186021471f84db00063914073810701fe04140628e3b1b02384c720808f0a0637b403681df0bae25cc6e08e4b00ae0c5c3a187450ece1e1c6a789831c1e06ac19cc347257d0c5e00186951c8a321c8359063035606bc15b82bb1c1e0f1c71c40c38186041470980c51c8213cc2818e4702f637b2062c0851c7e03fc6c0804d1c8a136c6d387f10ffa1d042fe40c389b6021471f8e451a2a030c72080470ef5030e279850317d9021626d8e45010a0314061849d09363904721929d0a06)))) (q (q (ReplayFast.packedGroup 6 0x15e01091c5001e384c42381f3039a011c720849d1c8e015c26d905708ca01e43fa8f451022201c6948e3b051e018c28c40799c8250d43064063812e000c643812f078233a438d8d87016a0fb47254057801e384c0f9816f0042003c70991c51c8e211c0238e41190e119405f92430af6392426f8b86808f008404b800f1c26000c02391c500aa117c230803f1c8e01f46e081771bda07cc02b81c10dba018c0b7816b071602fc01c8b8700f237bc82140799c9214fc2bf8b930e12153c5d940638dba000c643942320ae141c22384ff0a06051c7dc857f0e2648442538d87072e2734725405780aa02dc0ce8eb4808f00840078e1300c6370402e81c91d5200840078e1300c6370442f8623056e072468a80571c7e011c07a806b0006321c6f68bed0af2392424f81ed24ba07c47078e3d012201e471d82ef1e0d01e616582f51f39018e68a80571c7e03d40078e1302ea060c6f68e4709ee4ac486480391c1e018c8219479104e39247218e4b0a6a49dc5b4912480c7003c7098d1502ea37b40f981831c8e13dc0b780571c7e4ac40318003089209f2031d0c91c1e3ae480c8e43096a392429a843c80af00840078e130006321c20380571b8205d40c18ded1c8e07cc27b845d253a05bc864838b26d63ae45bb8e491c1e15147258e430a6a02fc3368b671dfa2d6202bc4070392217c247925d03e62fb422e843304be0502010cc87004238fc0318ded0196034c07080791a2a2fb40ba8dc100ca015c203845d210610cc763845509de16543408b5722d9015e6c0800f1c26032c0f88e0f03ea392403c80631bda34540ba8dc1022a38f402b80d3028601b4077808f190e03fc08f81ab0396082c79586771a7a4bc471c411fa50e050203cc00f1c26032c71e81f51c92018c6f6806d00ae008471f8d8101de023c0018eab00b60a3c0458e47007e38b422f817709c2390407f8dc1023e050402580e101de06ac0cc908100f2390c71c84090e99032e0318ded00ae008471f8d81001e384c0658e4717da05dc68a8dc11e92117c71e8e4109c600a40a1806d01de023c0f581451c9225ec7258bd91a163d1425541459c8203bc04780ff0b8e50f472140ff9c962f6433683528197008471f80631bda36040078e130006031468a81751b82019407f8219019606ac0e585791c1e392408a81571c8610244a640ff8006008471f80631bda031468a81751b820f54029406380c6003c70981f302d600c40b790c927f2000c01f818d05c103ce66c8d1480c7018c0078e1303e633fc0b480390046000c11c8cfb0431018e0148d81004238fc02b80ff028a06ac6e0804906a2136c0078e1303e6333c1a7816d080e018c0798e4700b6060c68a416d8052000c72090811c8625b402d8d1506fe2f640b2c30309663ee20a2c00f1c2607cc0018343043103fe0108e3f007e22e202bce3b004238fc0078e13000600fc14e8eab1c8e246402b8ded02ee37040a0800f1c26008471f8eab1c8e117c72084e3093a19cc6c081ab10ba016202bc0211c7e0a74001891908be390424e8e3b0ce60a5c02d803f1b02015c6e0804901fe16b412788ab0242383c0d9805881ff003c70981f3004238fc14e80031232117c720849d1c7619cc14b805b1b0203bc07f821907ba34a440587b529020c7471c82b7031503fe6c080211c7e00fc14e80031232015c6e0804908be390424e8e3b0ce606ac02cc0ef11a2028a02bc05b040500866c0841b0042015c5cc8d15009a003c7098143238d015e0108d151c76360431087430ffe201c4248f4b294a0adc15d8e2d1c9638e41148d45060e0ad472185ef0f3d00866c0804d00ae008402c8e2d0b5203fc71d8f4b23f21d0c00d941c81ff01340078e13028603fa09ed2b11bd9015e0078e130052015c0a18d81051e04f471641438942127c725897b1c9104f62d4804d01ff03bc25d88070fd2108a02bc03f1b02013420d80ef001e384c0018e3b052e19cc02b8e0f03e203fc25e88050e8241ac05281ab056e0aec10c8e390e2e062c95f90dd08ee370207fc4a1093a126c24f8e4b1c82390c7248d030bf6125a02bc67301de130c402874120d606ac0d9802b82823702007c003001e34540158ded02f605cc7238dc102be031402b8e411c7e39141ff803f01f22d7c70780ff1b0206bc4d240ff805637b40b98dc1001e345402b800302f6391c722815f1c8200fc07c8b5f1c1e0454048849d03be01b409e80a701fe3e1a09ec02b1bda05cc6e0800f1a2a000c0bd8e47018a38fc722815f1c820ffc07c849d051e38b4858927481ff38ec14b867325c20b3455840a79c7619cc25e8fff100900ae053800f1a2a00ac07f8e448057029c090800f1a2a391c0c0802b1b8103fe07c90c909b6000c8e680c510ce390471f84f924c9029e0078d15014e37040c080c91c8d03367208e4b17b2441433688508193000c06480230116118472080711c8a127407c8039006200dc0628e3f1c1e370408881ad03ba02146c08e3d012249b47958e3b1c7225dca7f40c98006031471f8e0f1b8204440d681dd012207f47b680c908c2391472084f901f200a403880851b02015401f875102d605b40c68e3d24da3cac71d8e3905964b7c69e40c99eda39246e08003018a38fc0288e0f035a07f48a091c5011636040e8802701d615bc7218e2d1eda38fc2d480c902d6) (ReplayFast.packedGroup 6 0x1620c8c4f31c9206347518764831f117475c418d802a370400784db09ee53cc6f6415f89b602740078003011e057c22e84631c8234541108e4501ea363424e87330fde10fc5ec818d096637b427a8e490332384c0c88fb882bf136c00a8dc1001e063ca6084f71c9237b40f68d0d0eca3afc3a087391b1a3454755815e831f39140c780c51a29066600a8dc1036a03020c8c2e90c65063e720849d0e31063600791c31d7e00546e08181a7da38f20b6c08f002a37040078003021e07b43f98d0d05d21d94463874102bf48fc709415b89b6139c8648dec818b016c001808a80bb000c02e80c5023f016c66c40c580ba101c72280151b82003c68a804301ea031422980e1093223b408f40c59c8a345407a80151b82010c007800308ba01fc39987390e7a00a43b18787101a031408f8499094203944be8e4a823f00a400184c11a5219b471d82f31c95031672380151b82027c72485811ad207cc6f6409f802a370400781fb03ea07e46f68e131c1e06b44c1405d9c8a00546e0800f1c7e031404f81db023e34547d180f50e721e1c02e849f1c9215e40fc8e131c1e06b4102405d801e391402e8d14823f038400184611f65027e0628e3f1c8a047c2bc857d1c92127c04f8d1508c214a48b7836e82af0c0414e411f9c8a384c06280151b8238fc007811f1c92127c0f1809f1a2a118480b8147a38a36020a2c1ab1e7d047e0628e3f1c8a003c25a811f1bda051468a813f1c86530429389db017e24f20a2c461203104fe7d18f8307b5047e25a8e451c2603e400a8dc11c7e0144001806d03be36dc0d68e0f1ae2039417480ff0196390a07fc4b528f2340c29d94bd0ae9032e04a849b1d41031600a8dc11c7e01447228e47018a37b408780ff1c2616040ef84b50f2606b470781f90b0e1c2406540ff818a37b4723800f01fe07d472484e1139d03fe0628ded1c8e003c00189cf114e138436e8e4913b615ec0978d6708d6503c4e940c5818a03ce0f9800f02de096405f89da818b38fc72280151b8201442c084b503f603142c386e30e12074c065c5750a5614ec6c48e42818b384c00a8dc1001e43244d681ad1c1d030e7d18e448143003c22f8d1501ea032a00ac01500a5027e007805d9f523e8a00ac00f00ba391400a8d810392384c0e28e0f03ba06ac07c82050f1220343c187750f02073c6438605013e161c13489870e1212ec72084a11c9635b471e8e39205217bc0c8852b1da1027e007805d1c7e391400a8d810392384c0e28e0f03ba06ac07c82050f0a1cdc7d18d150f122034001815f29ce390202ec0151b02072470981c51c1e07740d5800f1c8a03e410287850e6e056c722805d1c82127400a8d810392384c00781ab01f2000c06280ff1c8d017600a8d8100ba000c07980151b02072470981c51c1e077400781ab1c8a03e410280c30f0901e6245806389fa12ea00ac01501410136020811e802b013471f81ab001e000c0628e47010a39140318e13037e3d24707845f1c8200a424e807b1bda138c0f28115002a3b0c67782e921022f6403c891680c739140268e3f010a000c0628e47013e06ac00781fd0b0e1b8c0ea80631c82127407fc0cd00f637b2066c1df1306138c066878080c7117c031404d809a02160778e44809b06ac001804d1c8e02840af8e451c82127404240a18356003c68a92b71c8901360d580ff1bda0284026811f801e03a207fc04d0356003c08f84db09c613847208e49027e06fc07f413f896a013420d809f0356003c6438e0f03ca0454051873f0e8a1dcc3c3818f130614ac70987d1039604fc9f5411f809a06ac89381ab001e3afc3c38d4f1306383c0df8e1281ff384c80a898281d336340748ea681a70ba407240839a2a003c04140cd8fde1d8c21c801902b1032e245844f1c85030607c800f200d02ee07c800f0581026668a800f1f25019619f88d71de1018e0328fb70132046c63484070c3e018c0e289392a05018e0328fb70c3e00fc481405787fe1fc47a287e7100e49d4716828f1c7603ec339892a808f00aca6a89e8805717946ba400f801e3912010c03f031a05ba007c057008e390424e8021001e384c0018c870056086406580631a2a02ec066800300ae003c709802b0432018c05d80c10e2e0f74643802101960adc92e82d905ae38ec7be861c8057015c010800f1c2607cc1c480d3238a1c9c4238d07007e163c01540d3801e384c0f98ded00ae008468a8bed02ea15f46e0885f07020502031c057008e390424e8021001e384c0018c87041e032c68a80f500c6033642f8fd11b82008c0308175097638fc6f6880707fe05ac7a284db0871018e6438003001e384c0108057041e032c68a80f50e2e0f740238e41093a01c416c925d1c5a0b4416b806281972ea439340798966390a031ce3b1e1e38e202bc021001e384c0e48dc100ae345402180472812390202bc021001e384c0e48dc10382383c08881cd0356011c720849d190e018c02b8ded02ee391c2bc857d1c921bac273896b0a6a123472140638042003c70981c1008e018c1f7832328a5018e7098e41093a01c471d81c11c1e02443398e3d03ce0bbc9704057801e384c0f9802100aa07246e081c11c1e04440e681ab008e390424e8003190e015c06287510af215f471f816f1c921bac1ff80bf03d203340318e3b01f6029a031c2d72071)) (q (ReplayFast.packedGroup 6 0x546e094c109e6020c2308e0f1a2a252c295805a810713cc0fc80fe80bf01247098e45002a3704007805f1c1e02440ee81ad0106028c00182e91c7a0bf417a82ef1c9638ec30182cb08da0ad2051c0150092017c7fc4083893a01c407c900080bf017c2468011190e020c0e385770dd5020e041800300be4acc01188b3016d017e722804d1c7e12740248e1301f200546e0800f1c92017c0f18205097606b44038e0f1e8a056c6d340839c8a12740248e1301f200546e0800f096211ec724805f03c6081425d81ab035a200c707839925ee37b202fc04d1c7e004400787850f021cdc0428fa31a2a017c72084611d71017e3c0800f009a38fc3c287371f4634547a28e490092384c00880151b4e056c1cc8057819237b2024c04d1c7e027400780031c8a020c02b8d1500d603d47d187330ee601640248e41095e103c02f80e50882231c0ed8e491c1e38f424f8f1905fa0bd47108e4a80bf000c007809d1c8a020c02b80491c8212bca3c805f1bda013471f8d151f461cdc06f8e451a2a03d403580031c7a07ac14e8143126235fc71c405f83e605bc0ab8fb88093003c0268e3f00ae34547d1873d101a1ccc3f7873701ea01ac04180110aaa017c6f6803903e6383c04880a303d20122051c49d013a000c7a382e901ca12cc725862d1255017e008808300b2003c0268e3f00ae34547d187330ec649240244059802a3704086810f0279015e02f8d81009a38fc008800300aa022c2308e4107fe127402b805908762f640518e3d0ec602b471d80fb0ce60bbca2782b723661c9c70781ab03ce029a056c09d001e000c0b2897b1bda492472440a387fe00546e080510fca200c93a841f1c5a178c147892b01f638ea03bc0771c7d020e0268e3f001e02143998fa301063452042c4db009a38fc00887ef0ec6369c72084f3031a3922041c4db00be36040268e3f002247142308e4100ef015c6d3405f809a38fc02f84db00ee390472280ef1b4e12747524077810a004402f84f71bda13cc72484af09b600546e080770366383c722849f02d901de02f80151b82013471f80510322004202fc0151b82017c70781b30031017e00880391bda15e472481ed002a3704087806d011e013471f8051001e000c72280ef00be127c72084af1d72231c23082e91e16020a02fc49d2492139c3b687f9203d013600880151b82003c2458d8102be063c7208e45003203bc0da81b31c26383c7558d150ac61ccc01c8ded073201262bc8e48807304849584011815a3604024804d0356004470780391c9207a400a8dc10222391c007911d0eb21d843b188211ad237b472287930a36384c26d80f2809b017c0568d81009a00e472480111c1e391c007848b1c8a38fc03b851b09b6017203bc49f002a3704088800f1036206440e875b0ec6201c88e8d69097606b46f680fb1c2640c471d405f815a360401c8e491c8e00546e08e4109be122c7228e3f1b4e53849bf404d807239240268e44807300e40568d81002a37040288048807300546e080111c1e02b46c0800f00ee384c02f87770e6e1d740248003088200e400a8dc10022383c08880ad1b02003c88e81ab0146030c68a40a3813a015439382a708fe253c765405f807214ac00a8dc10022383c088819303ce38f201cc0111c1e02b46c08e47002a37040078003091638fc02880771c2611040fa805f1d6e3b4401c8e411c8a4dfc3f287ef2872369c6f684db02d501de08881ad247a3f1a02fc011015a360404e848100ee1a644a782ff00aa017c14a407785620eda008c0ad1b02000c0088e4900ee06ac95980230072049c05b93ff1a9101de7228e47015a36040088e490962122c71f80151b8201440fc8003013a039400780771bda043c88e87590ec21e6c3f787ed28723904681841d003617bc17482b1054a38e203bc0111c9207e4090903b069a39b2008ce45015a360472380151b82003c03b80a30382384c0f180f9040a1e143b38d691bda07dc0088049891638fa008c0f9001e078c1028785103a1d743c0809d08e200546e0800312e2002c008804901a60542051c077001e26b203bc0ad1b02391402680551c8e127c04e80151b82003c0d5848b1c7e014405184bb100e3d143b387e9103a35746b4841d0846147c7208ded07fa068c25780771bc9028e7228e470356013400a8dc1093e003c07c8e13014637b42708547010d013668a80f5009903060da8018815b00546e081bb0031028ea1790d11d69016e25a840f013a00546e080032086016c04f81f903ea1e0c7078e130eea3f1a02dc0e51e7615d2026c0151b823454021800f1c8a127c49740499c86003c2578e4109be146a00cc0151b820124007801901d2345200cce450032028c026805b015a117c8718b5909123edc90d828f0ce638ea056ce451c82127407780151b82012405640a3802a37040248e451c8603bc0518749101a126c25d40199c8a38fc00780150032370202cc0151b82043c0888ded1c1e4734864863f1c81006683587430eba03bc88e80191349013672280ef002a3704024800f009a38fc83589a50e860064182404d8cd6391400a8dc100920134721849b00b101363358e45002a3704024804d1c92127c02c404d83323914001804d1c26030408f8d14809b06640018441009a345422f832521c506663358e45002a37040248e41093a) (q (ReplayFast.packedGroup 6 0x13630d8ed2806300c430d8039009a01442fc404d833e01348834057820639fa02ac4571619014630d803929860cc429d804d0dd611ec04e855f04a10136373868f076900e601c84830c3601341d5853b0dd61a8c198404d8c3600e4241847b013601342af8cf1046d013629f83310d1a478201cc61b092a00c430d803923763a4c30d80390dd6040c71540398c3612543468aa50062186c7c68e928063186c1de80310072237c389832d009a0b9c16f80af003e19f2026c0390c360ef438986eb009a0b3424a404d8d1e263a01cc031077a186c29d804d00721baa026c68f239d00e6196803908fe027430d8d0900930ef4173834101660aac01e4039806211ec04e83bd06aa52bc1908236806300c499491710a7a1354a8480b306e100c6242803f066100aea3393dd032900860998a9080331a8447e40158b2a16bc8418d2a80232b4c209400f87a24dc2005c0cf060653ba001c00f0006345400a8dc10086391407a807f0e7a203400880628007000c005845f0189002e0058e471c8a004472180151b82003c71f8051080210743f287eb0fc620443cf85ef025e147a005c0030016384c00884611d5647142494003800639040088e43002a37040078e45286a1fe439e80191a2a010c5b840198022390c0018e41286a1fd440887f10ffa100c251800f0032391c28e83f5025d00660058e13000639047228eab00ed000e00c84db0016384c01581f3002a000c9588031024a048c010812a8033136c0058e130056004472180151b82003c0d580491a2a010c00c80590072383c2bc8e491c8a07a429a80f52345006672384db0016384c01581f3003205bc12c8c168033390472384df1c9201240d5800b1c26321c2bd8019009a119a024c1ab09b6002c709802b03e639040088003190e05bc864816b0716383c011808b108e150c0248e4709be39242bd8465003201369218d808093002c70980111c86003c2bc8e490a6a02fc4f0402b9c82002c7098ded0092139c01540499bda00447218e41286a00546e0800f0fea3afc0c0402b9c92138c2bc8e46801701746c08049001601ac8e28d148017002c72280f90022390c25281e3012a00546e0800f005606dc800402b80ba36040268e3f00c2012404b8c8700aa37b402d802b00be015c725402b9c82004472184030e6e3d1472280f9002a3704007818900563dfc68a405f880e3f949b586c90b9213fc4a7869c80b701746c0804d1c7e018404b800b1c8a03e40f1854b0022390c00a8dc1001e000c3c28807040a082425f81ab035a0c3c05b8e0f1c760b2c169812125ee0da48e9853c80ab002c72280f903c600546e0800f00ae392c02a87670f0a494a02ac0151b82043c0268e3f0092002c007805480af0bf471e4055a7ea492426d84eb1c81013602e8d81001639140088e43094a078c007813f1a2a106c07c84bb10121e1c0a282048093002c72280f90022390c25280151b82012471f80510802497a024c0491c8201746c080a11c89012602e8d810016391407c80111c86100c02a8e3f009a391c26f81891e8a012202ac0111c86100c0058e4501f21294007813f09763454403802b1e8a0622026c05d1b02391407c84630132012640380788057002c00a84df02b6139c02b8e4680170044721800b09363912005c0491c9638f40f0802b1c8e39240088e43012a00546e080030016345402180f110c2013439c82f50f0e027c00f400b802a370472480491c96000c71e805b0016015417a801f03f2383c0d6811103f637b40f0802b1c8e003c722805d0f2636040668e3f01063902005c06d001601c46f68e4100ba3604041805f1c7d015672480491c9612e471e81e10022390c04a80151b82000c3a987b500ba360404b8055010a06ac0d680b71c1e0adc0fc80e506063efc71d408583c200447218095001e4002024c04900ba3602026c06b0099012671e82fd03c200ac72380111c86025400a8dc100923454035804301e2013678588608093013471f8e3d05fa020c72080711c8a0044721809501f20124a4b408388be4712026c04d00da002c6f6805f8022390c20080151b820144007841d0fca1fac3f1875f08e604dc29581ab035a4bdc707404d9c7a013402dc0f91c8901360088e43012a078417e8401002a37040288f470fd21072024c80d00f100ae00780151b8239240158d15008603c403f873d101a1ccc3b980491c82391402e8d8100be37b40ef804d00b5017e724805d1b0239140248e41001e00546e0802b1a2a010c078807f0e661cf440681fb023a016e04b80111c86128c20187ef087601c404a800310620ba407284b91c9618b425e402b80b600ac062405d802a03046e0405b9c7e00ac0088e430092390425180151b82003c72280f9027e12ec68a88050e8248fc0a3402b802a370402d8e3f00a2004472180491c82100c251800f0a4e391407c84bb100e3d143f48555083e3654015405b8022390c0248e410806128c03880151b82003c00184631c8a345407c804300fe026439987770fde10ec5ec8e3d03c235fc71c801f009b07e47e38e0e809313cc02e4011802a37040248e13002203046c040119c8a013471f8011001e000c02d80850e663e8c68a80550ea1016e72280491c26016c724849f00be390407c80111d7212ec23080bb1a29016e02f8e410092384c72280f90022) (ReplayFast.packedGroup 6 0x24400c808d007e23c4099891f0c2629b446a83c100ea465c11d89150286094c45e407780ee042c03b804d124901de04a888510de1f6404880191d12145403b92af0a9645dc0fe858080ef024402f811d12ca179408f807704b6266203bc05f14da017c093807704b623ba093c05f04b604e203bc09100ee0f0208fc091023a25942f2805f007e264c55f8a6d251e23a403bc23b00ed047602f811d071e26a208ec05f0c221784a0c88ef0272047c026899882170244039891e812b017c04a810b14da257a085c52f0121025604a87a50032023c04988e1213a01344b740958f4a023c049895f11c2426409e405f825e024200cc1270032053402f401980320244093814d132602fc19340578d8e0e6c68f40198122049c05f8327003204bc02b8137130901de0478093027d015e0938091017e0c9c2f38965007e015c097808f01264a3c11d822b012a021403b88dc812b02442f392fb12c9015e04a890080330244093811d064e015c1dc8019028e264a00cc0910032179c4b2401981220514093811d064e015c00c808d02a2093426786c9021622c42ca825d02c23472085c091123e2664356833f0da604bc28a859d29be3bbc9a4810b276e05242a5862504ca48520a8c091024e04741938019029a25e474688ac829b049c1dc814781221a8474e8613025d051609383b901220474193803f120224143508e9c812b024403a842b11e901de06287a70589015e9b181268033049c437884b00322aa402b805f8122257c44b832680af02444c9805713450066093811d01220c9c4af801901220c9c437884b012a024c02f85f727363ce44b28625028a01dc4cc41459096024c9cd89650c3e0e8499b87bb0f4a051c0a288d4828f023c04982c480bf25a402f88e0828b4cf4469405f81220c9c09b814510de1e94049808f058a08ec048832712be19ac2cb88b100bd05165548984826f151c30a895f0d421aa4462405f8e2e00c402f4127812202fc09389110122023c049813711b2047c49b80c50f4e16841624137812204bc0998a6d126d04ce0398090823b02fc048c0910239048e01f88d28123024409b88e081230244452411f811e024c9d74091827a048c4ba8091011e024c0ff8133023e4bac0de877f1dca41fc0a29351009a247a0a2c3d71249050e189808f012642743d487dd07ca1e9c77281b706b904fe7e1933c8247048c462411d823a24ca09ec03f11f504e601f890e826f0ef44ba862321d1048e091897482570c4c2e6411f811e024c08f4127807e23ca092c5270e1e227a091c3bf0e1e1a7c0ae88b512bd047e84e941f248d04764ba811d1126238208ec3a1011e024c47d88a5023a231409992eb1552257a08ec3a111f61c5c1e290e90c2a3f344b4895f011e024c4854101987a30cc3388c4281ff050407cc58f01d103ce2c88443076503be105817081d330d437540e7816a0502010c9bd0042283206ec03f1569034e06e85e901a62c4206ec0dd0586054c5dd40dd8bca179c16180d382a62d12030c06117de510c0398e02808f011c4f689e30bd22e92067ca4d064e293a038c071038233ca066cdb9108e51242938293073a4c0a064c03f0751031677285a12679030e4d780c18d3e1c3c9ca40bba12a36cc93740b78c520f449e9833f0d66221444687bb109621943f08ef10be6101408983e3036e3fda057c5e316b102b635693be80e307c403840a78bde04ba051d2fb09a102861f982ae813f092c0a6409d8d8e0f2204dc6b902a9026604486aa812f0efc45a8fcd16a5022e1df885b144e0ec2042cae707ae020e05f8b5a80ff1c3c9b240158d7a184c6b1801480f3194c03bc6c32055018e1e2870b04220fdc0fa865a80a7014c1218313058e018c0dd835c80c71eec3ec81b9248d014e12187a70f523b943ee89dd06b900c649f93610062014c0df94690d26382a029c0530061018605f94428063244c384803100c215745bd8693043e51a40f8819f0431018681f855d16f61a4ca3491010e121c0429e928328f24c3401f806100c6087c0738213020a04041d4858f000a374c6e48dcb19c6365c6eb8dd1011e127c17581ed09ce1d3a031c1090aba1c245bd87010d260c0c29e84b300c501862ae87092136157403087090e0101c60e08a7680c3013425980610342198a031c55d118e2cb4a3440618e1208b4705869328d21a4434a8309009a4a0c2ae8a030c3e070c994806109ae21cc2da40619aee157406e843106d2093c9c5405580aa293a02fc35f0271016e1df90e880af0fcc1934051a16a16c2026c05100ae4d8420692df22be013430c871307f5015e98d805b2776013430c871300be015c5a892bb016d017e02d80510e264b7c0268619277612542588f6e80b7014496f804d0c32016c01c83a280b718643898f410cfd0146389861900be19fc0848051009a0b242bc803f124e4c6c02d405f8c321c4c981915f1791017614185b280b70cc474940518e2652d43c78dad02124eec026805105aa4c6c10c40518c3216c4348871322be3462026c71321ba0cb402d81090d42165c3898fd3201e482c95d94b5055210a4235804d03e2014202dc5970e26403c96f878f065a482c95d94b5066e10a4235931b03f20134028c6030ab500e63898031807201440184059a62a1baa028c61b09060d2c13685a50c160d940d287470a99))))) (q (q (q (ReplayFast.packedGroup 6 0x5a467f80e10ad9017614382890d3e301c1408c7b008a0cdc02e84db017e2e9403a816709ee32ac2de8cb5089a32bc65680f50ef101d634790d480bb00a44cb4019807e01d45aa815f00ba0064041805b143501760ab80830e1e4d1c046808501062a9c38780190d3e01745a990a9012e4bd44e3409783562ba4524805302c902360428a4700bb020c35e870f0dae442400c921b00ba4602042cb5500eb021403a8b5c810b05840ad4075810a01d401f809714810216042833f00ea00640418097266a02345298b5907a248bc74b88850f760d6c0db805b13ed025e00c81250105023600c80830d3e1c3498f90df077e00e44d54075810a025c0468b53015e00fc1b982b7138e4d8c03a8a9c812f02345a9803f0032020c34f85e316b2271c0b593011cf622140ff87bb267e025a0b5c083011a2d4c2f18b59138e1c341e880190c4a16fc33d830b07c20de43ed4097a20e2802046c6af009a2d64315808d0626003a046cb1b01064cd400cc08300322d6437490e6803300fc0c48019012e05ac00c8a8f011a006454e85a70dfe4d9c18986231481025e30a8abc803305ac31185a70c020064532808d084e1b84041869f02e22d640298097143d05c637490e70105006604686e1003206040b88ae28303023400c861b16b2185459086290b16188c529833f0d664cfc3df87b9107a3a3c40785f32796131429884710a9614ca00cc0830dd200648738b588033188c0c088db0c2a298c2c586290312292419f801883131b840b841818dc2020c34f824300a60e440b88097141505c69a3808282db090c7b540758106297403a8ae7048644247998153169d00669e983d10be205b4442888d048a08fc3dd87e1117e00620b6d3d317063c4a046c6e926c62d640419175011a187c5a990ef0bc62dca0b5c61f16a5057e8ba8082811b17bc0b583a10dd2020c8ba83a726c6460c76b8b590d2a2dbc046861f16a62bac2b580af14c2459c0af416ba40a020e5ad8083025d059601c8b58810705945a98b5b010601ca0b2cb5b017e01340b28b5902d60c4c5ad803f15ce0f0411d816d05b62a9a0b6cb5b013a0f445ae416b96b600fc0b28ae716b202741e0823b04ae290453285f10cde42ba0b2c1570c261a843e64161877e280c300415f909a44d20aec09d173a50ec300409d825e05740af812f0da202741c7806082bf1a84309851282bb02fc0d1803110ee04bc9d6815b8062228a002d2a907860012099d301255e12b41e8833f0fc21f0c11983e107c64cf476a80f703c604ca03ac3d700e9055e03a815707ae2cc20abc0bf00e904961de90e880eb01d458d40b7877e09c203ac075166202dc94c80db8d223dc203ac075016f02dc5988073165102de05b9449165502de05b8b2f0bc62ca205bc487009a2ca452a803f153e055c59880db16561624389893526a22b94884933f164a1efc3dc8891106a2c9c22c841b163604949a285270dd21a549a980b682af2ca406d85e51655036e0ab8b3101b604ba0abc6bd268a2c6a05bc41109d1006600c80b6803b006400e415580324b820a8c0192001053600c86168293006410d41478032089a0a2c019280d050e00c8f9c827f00644b9413d80320e9209cc0191e5104de00c93ce826700649074127803246d2091c0192299048600c87f2821700647b440eb80321d52063c019018d032e00c887a80ef00647864057821632c2011cb950046015c03b8bd528762d6203bcb9504b6186c5ca802300ae0134300943b131a35643838f671742245c6758349081a23fa02bc05700ee027612d812e80ef14bc5e240578d42187c02685131451008e5ca80230ae6015c2f48b8a80af2e540908b9280472e54090802300ae2d9c03b903f09b901e61c18e8280ef048453e8b3b0626262c0918bc7048601dc583933f2676178c3df87bb079e0f345d287a9107a1cac3ec82c7248e03ac20a86250ca619d45e8858b019617ca03bc5690bc62e9413c86530cba027202bcb9500ae01dc03a85e9025e194c2f38bc280ef17a403a85e7082a2f0a031d0352751015e33589450c021a84097913b0782184c2cb8b61049e097436186531ca61924381841700ee3ae2011cb95024604845ca8023172604bc350870b0889008e5ca8b8b00ae0c9c5838a7d131a1c2c99f85e30f7e2e9441e86c300f22f441dc8da31ab61bf425c81f90c4a25049f880630542008a091c03f02422b3c555803f0bd2179c56492fb15950486a1d86010c3e43a41df88a280eb10ac03a411f823e12b424f8e78823f39dc2508e7c823b047415e82bf1925047663b82bb18f1042e4ab8c3481e71b7c37383f71fc103169f18140812b3c441b38ffc812704840fb82f7219213dc64d40919bee02fc2c7408f811e396c3398e6a811f19b43378e56811b1c4449040778a02315202fc0df032e514a011c1a9004603ca00cc091017e017c04880770bce2594047809300320fa497d88dc80330064049808f00be29b4477401981220064046809501260f0411d808f00ee221402f83d1260218943378ec505b6048a049c08f00ee024400c808d012a179c4b285e9110a017c47283e9212a4d044cc408f80ee024400c808d012a179c4b285e90fb2017c1898479011e0e3c4cc408f8122006404a87d9011a01dc1898479011e024c84e87a70bce259402f80c5071e04e2046c07700be) (ReplayFast.packedGroup 6 0x2ca7886a10106021404b829f004e210c41787b10e7a0c646a08d7b056e010c0024027805216e434486df0dca17ac2f6809d025e02340d18d630356245c6758c67004e134c2a587b3110227ca04bc00b29e21a7c04b80c58bda17ac057c6a30aad025e42187b106360f74064408598fe0a0c6574083808a41dc8fe873b0486193a034c01904f21a8c6088673157e03ec2dc82650d42020c034809d15ee02142f58b0b17ca210c36987b110da21e474787bd02664ea4177831a810b0c9c7f08c0680d3304c608867300161a84373869f0dca1a8c2f68be310821fbc603828317fe01a4544845d05ce30342459487181d020e34f8515278e2722009c68b0dca027405f812f00263c8203ac5a918c101a65ff85a91815017e005811d1842306c15c8c1e80bb002c14c404b98761704618402b85da35f483b400b803253140054027809601a2005c6a10dbe1a7c351805d00160a1c14682930056009c0a08091185e30c46168bf9008a03c40bc8185010202bc61f87331e5a30dc93e8373127a1612013c05d00160a4c01580270dca1a8c03a8bfd00be43245fd8083086d017e0058293050e01d4600805d17fa0a345ff802b004e1a8434586890d1e1b7c35194a12616017c5fd817b1826161404285dd08ba302c1c98c090b520dd457940858d421a7c3519043181a17045d28b81017e155c0a98b0880eb06ac02e800b00560a34013807518c2021402f8c47012e317406280f518dd031608a81e51fde416a04bc6a30dca020a042c6e7185a074c0ba90c9188d01d602e800b0056009c373817902fe01d40e990c9185501d602e800b005605e4078828d004e1b94351805f1892416c399877300ea020e08d81c5133501d60d586e70d464f8c622810d24b5017e37386a321920cba015c69f13b61a8c350855713a5002e02e869f18ce002c0ed802b180e03c402589db1ef602fc39c80550f0e06ac102404b980e319c37386df0dca1a8c02f817f03ee03a408c80c48057009c345868905120a3c0018c7b009632ac2e085dd13aa1a84373869f174a2e0428b80bf196201540158463189e32a40a985a91611012e36f846109a632c2005c69f00ba009c005807500d2041c144800300962e9404b80828097009c02e800b00ea01a4350868b0dbe1b9405f812f02de434c6278d8b0096034a03ac6a10dbe1a7c4ed8047025e0cdc235400b80ba1a7c63380270016301c03480f113b63de405f873902de01543c38c4f0356260a005c00b0d161a2414494271b1501a663386e70dbe1b94603805f02fe01a4074405d8d161a24084805d010a020c03a85b9089232ac2ee8f5b05020a242598c7b180e32bc4eb8cac80eb042402e869f010a01d4097808309322e9404b800305020a2463d8c0720c232ba04bc5c10b7e32ac25b8cb48107020c07240858d121a3c0f9838d041a015203ac68b0dca434c34f81090d421a2436f80e50096358c030405d850e1a7c1f580c9004e1a24373836280970384068846a804f012c344868f00ba537402e8279004d017e03a8c4e80bb02140258333050e00a4013805d180e0a0463d8045012e3d4436f805e812f16e426d845119560dfc6574085804e1a2c344809700961a3c373808510b62252042c04b0dbe083c2b2858480bf017c02a405d80960ccc013868b05120a4c9db93d900aa47148d040558d421b9c36f869f0dca1a8c07f404b810a3f84013804b0dbe0154397812e80ab009c042804b065a1b94a0c80d718f60c2c350869f00aa017406a8ca680bb1a7c351805d14b5035e013868b05024edc00c405d80ba1a7c5398bb3216e2bea02ec69f0d462a6c57086b3116e003a025c05d1a7a2d9401385b909b61a2c005833b020e040c00c844b276e0a1c1408caf180e308c63d8cab00960dfa005c68b0d12002a02ec31f0656009c36f805d0f4200a42b8405d8dce1a3c849885b00ba006206ac6a10d3e2c745a1405d804e1a2c992935900b902160428167004e1a3c13c935e815f1a8434f86a3012230aa042c0270d161a2404280d50017038c0054085804e1a2c34486e70d4602140848279043220dc072809788a21772042c6df0b0e161401382790d161a2427985dc81071a3c37393cc80eb301c0bc8c6680bb0cac18f8cda804f364c014802700ba33c406b814324ad01760138083020e017436f869f0526049465580030b822e94235812e804f037c041810700ba1a8437386df0d3e1b943518293010a009c03d816300ea03e2013c6890dbe1b94346856524ae14343a88461004e098a046c1a311160062042c6890d1e3fb2041c33500ba1a7c0418029174a276c042823b05363f8404b8c01008a02bc0468cf1028712dc7af408d8d121a3c04640af89b61a3464588e7191e03d43bc8c8d096620546784097866a017434f808300522e944ed808504760a6c7f083370b8216fc04b816719e2035c0578045024a32dc66082f903de050c65e412589ee1422057cc0d096e305204bc69f01062e9402e83350052276c042823b05363f84344868f0725021619686890d1e02147f0828d18ea17042df8c7d190612dc678808d82ce0e4a042c4db0d421b9c36f86e50d460a6c60380030a16170475d8cab00ae248c074408380ba0cd434f832d0d421b9c36f86e50d4602fc064829b0a163aec074858f0a4a016202ec68f0dce017466a40758dce)) (q (ReplayFast.packedGroup 6 0x1c65f850f1eb616f45d280d315b1001e0038013004e31c40fa8005020a1a7c01486a1005712d4072806100061a2c34493d0804f000c0098ccd0016328462c806d03be04fc6634013800e000c002800b0d421b7c34f86e5002619ec7ad802708c614842bc80470086012c337802b008231aa025c00b0d421a7c6268c9b01a601162de8ba48057010c002802b189e314c62b828b0ba2312a015c69f0d42011c069802b174a16f465c4043800600140058ca51992316c65a8c73198603ec24e81df051651d46484041800a31bc6368c67093a0ffc2de829100ea344a015c06d0cde0bc407b81df029a32f42508154804f000c7ad800b0dca1b7c33d86a10d3e02f2009c007000a1b94230929d29821242003c0270362000c002868b0d121b7c015801324ae001c2ec845104c2161413c82770516245c02a4007800e1b9487184908057000c005800508c2326c6618c53198232f408f866f05e201b40f68154804f000c21a92571eb6009c6668c591996139c2de8b80804f001421a92570026118c36f85850082000c0058cb5189e32cc6578ca9192a0bc40f680fb0299004e34f85288007001400182910026000c00586a10d161a2436f869f0dca19fc01385dd00c1009e145800480270064009800508be00ac00586df0dca19fc34f8027175e31e43398c7e8057002c36f86e50cfe004c64c8cbb0ce653e2013c6a10d3e16a45ce401f8392125a009c003003e006400180270c4a2f3c00280130522041400586a10dbe1a7c37286a3005204bc05f85571fc200ac020804300fa30fc04880ef0a9a1634030404380161b9c37282e7008501060028eab0081010e1ee800b0d421a7c3518ca118520bbc15f887d019e26c41c28a448083001400586a10d161a2436f869f0dca118433f837d00c100ae002829100161a2c34486df0dca320475584610cfe0df46c94027804e000c28a80bf21a23f82013c0050026041431286e50a9607d40138731025e163435a40278006007e04e86a10d46155c5cf40138006002c05f80f2800f001435094e4800700640058c95195e03ec00380050d421a7c339801f08c2118c6558ca9093a17442608003100e0a147a28c7b0aaa16a42dc801317c5007e00286e70dbe1b942c38e1d0afe041400f8058800b0014003c00b29e90016033800700be011400280270ce61a8436f869f0d4631bc0bf866f0122276c0d5809d015e134c8348bcf13d5009e0028067000e011435086a300ba19cc61e814103b20252002cd93000a010c647806700be01142dc8027008200ac61e4041801653c435086a3028202540d581c9056e01046134043800e19cc022402b8d421a7c351804300560dcc06482150b1d001e0058005053a001c00586e70dbe0fdc03440078016017ca788045000a1a8434f86a300ce02141ee839b04ea012c15b800719120bbc18d87b10e6e35ec04080430119001e35086a305da0c6c3d887371ea6416c6bd8081000e010c0498c2f186e142c1ba879d1855012e00594f100d60c743d887ad0e6e3d4c6bd8081000e010c04682ed1e06024c61e8c3706ea051c6158c410096140c69240938d4605047e481c918320fe4612408d8d46307403e8c30810b019c034cfe1017e53e2020c041224235ea033c00b000a0a7202fc067008a001460082ed00de304407d805f0a2a53e404e8bb100d2127c0428bcf03de042a042c0050d421a2c344869f0c4a020e2ec806080d31a7c350806100ce53e404e805f0a2a001400586a10d161a2435185d9053a1894398855717c9017e02f846f0031019e02286731821017e60880450ce61b9c00586e500be304402280fb00ba2fdc0338069000a300417683190f5e1d043db880d14e20b8ca2780a5294a126c7668c15181e16e494140698d420adc15d818b1805017e02f8c110916303c24d8045000a30041768673289d017e245805d00ce1a8437286a3056e0e1c60880450ce604bca7c405d800a0172022c00b193e3014a788005190a006402f8045025a0a6434f89db013a1a8c4dc800b192a1a84345823b008e155c05f93b715fe27042ef40458016327c6028005190a53c40058c3300be1a8434f86a30122002c02287330e6e01a46269241192d01a60058c951866020c864806909b6255c65040838356002c619877318be04448138c9680bf011439a87410e6601ac005805f1866060c0bf8ca118ca325c17c81470af2328a034c00b0d16024c4338c97093a048c651405f80161a8c0a081ab00be448c610405f8d46050400593e10392046463281791899011600586a10d46416c6bd808118f230840218c33192a039c04a4027800a002c6088c8f193e31fca78827b29d900166c98027001600141418c94804f009c0058005180a327c2dc8c791ade1cec14f88230189009e0058005180a327c00c80f50b721b9c372866d194a174c64d8469004e0a0c63c8d6f008a1cd47748741193a122c61082e700d2017c05240698c063b6a013c00b192a00162dc8069000a19bc3398cc90ba632f400c8469001653c4042804520b63ba439a8cc50e82122ca74400580d216e400282f1004e0a0c062800b29e216e4420882f0fde1cf4040905b00120214641884f0ba631f2013c00505e216e4034827904ee32bc0138cb5108220bc2e987ef0e7a32ac6a08009109d00162dc806904e609e413b86a3157e) (q (ReplayFast.packedGroup 6 0x253c9ff4067a8922e02001c00308f9018600186a880bf000c45a405d8006269a02cc0030f99015e001871a809f000c7e7404b80063152021c003220d00b600193228057000c85440298d722df2011c33f07a221bc43688790f763a3c3de87e102664c0495780ad08f20f8c31a86371eae07b41888150802b000c38b91910c2a04ba009c7170081002e00c800b0daa002c025800b108e002c2938ead28921c3c01480230dda004c70e80150f2e033200ac0150739004e0098b370bc62ce2014c013001600b459a4013807e004c005802b159201fc014402b808600a402b802e802b2db495340138056004c0268b8a8027002c387802b0026013c02e4013802600ac02c802300161c3c5c58b911a0245bc1899367221200545c74013802601640118b91171a04ac578402b80b2008c005870f00c2019c00c852700561b6402f40678016512400c406180160184031c52700310186011805900161c3c0158019102e2cf448e87ab119e4ae2015c02b267d017e2d38b0280bb004c5804059808629a202bc00b0052185402d405581ee0512025c527094d010e060800a80270f5c005c0030096010c0978055008600fc023800b16722f144c48acd002629ec12180bf160a008c9ad90af0be23ccc9f9830d062207b427084ad0289004e1ec800b008e2f1403980428017010c023803f00aa02fc2f485e7166a2c04564802317861ab419f83d10b3a002c53c83132712018c00787db0fae099431288710f923a3c74d86d304fe2ed2005c043002608ec023803f008602745ca805700861a9c05f85e916022b241e8800b2679015e021804700aa17a459a4055808604bc0018dc50051013e9b280288087000c0218bd50097186c8838028808726340148043178e187c965804b0852253c8cb808a809700a40218bc72596012c34c85990b36022a025c043223e2f1a023d3ad003101161df834d075e436c158819701c9010e00c8043005226340228d83016236ac05b4045808600a44c6842d084a02da021c0290086212c0228bd1005e162c31485f308e208c2021c047003200a401780430dc226340148dab0ede02da023c03f159e34bc0228029079602d4311804705c60b941858329051a08ec59d90af14a22c1a023c623005202d400c8d2f0fb2011415082ad013e2f442c585f5109a20ec24b8623005202d44c6841b085a10942d5803d0476066c35d92d91b0a0c2c9a68b3a808b2e543848043800600a445a9365178d00ae1e887b90f763a3c3ec92af0b060f8a014c9d11446010c022802900464bd402340298052055c0158af107ae2e4a015c04f009607fc00c8b932892008c01f92f507a200aa027c04b03fe2e4c02780190a4e008c01f8acd102e2a544fc9302809f008c0258b930e1e4bd49a38af08097012c5c98023003200a401f8a05142e27ec0278a35009a205c77d8a31141e05b4517404f80460064a248a330d5e00a450b862b0626003c50786c12531012e0608b92808f02fc578404580522852021c03f156d00ae74b8aca805300a401580bf17410106001939480574814014c029004e2e82014c0031442068c5c54027805a0062008c37303462ca40088373034602745cf401186e604bc36880270c2200a41858011005609942b386250be208ec1dd402b867e0c2c1e887691a6100461b9812f0346004401f802700520c2c5688713083100a6356800f0c4a02aa013c373034600fc00883d1025e1ab401391eb001e11e43ec87db0fae1eec43887c91d1e3a24015862f008202b40f680288083281c2a3813b159100a61e886ad067e42bc77893a9015a51b4217821d02ee013c087802880570dcc0d1803f004e11e43ed88711d121f243ec87bb0fae1ab4007862523d600441e8812f146e26445ed8abf212a0cfc97a90af02624ea40568a81085e090411e82fb03da00a66d0801c804f00441e8812f0bde009c7448e9111023d74436866f05e2078c25680f70f7a007c31c402786e6068c01f83d10d5a14540138029001619bc189865713fa29144468ef10fc206dc1f1402986e6068c5cd4027861600fc0088373025e068c0138bdb01762afa013c12f07a219bc32b888d0fc20f8c0fe8db50b01007e419882b01d6049c0378376802316e41e8812f0d5a1b4401f801f001e11e431287db0f9216fc9d480ab0021007e185803f0bce0dcc0d18fd9146e2afc19f83d10d5a007c2df8065036e1f1200fc3d10bce1ab48a59371111a0c2c3f083e303fe3f644f34013859e04ba005c7b90f763a3c3ec8d5f0de5001e07b81e300ed001623882168007001c28a800300261a8c0a086df0dca007c2c34003800a0064001800b0d3e1b7c372867d000e009c26d89c902023ed428a81b11c3a022400986a100561192013c0050026001c28a80030016255c02b8c4318720404148828b185e2bf46184013800a0064001845f1eb6001c28a86890d3e1a3400984db0a1e255c03d8c4318761ad40224013800a0064001845f1eb6002c37286df0cf6001c34f89c90e3a239c145808e800f000c00586df0dca19ec00180050d421a2c344869f000e004c658828b0105004e001800508c23d6c6c94007800e000c350869f002614a427b8f5b0179004e00180050d421a2c344869f017a17641458cb0800f000c00586df0dca19ec0098c59001632840018ccd0d421a2434f868d0cde) (ReplayFast.packedGroup 6 0xd416e854b03da1394296812100124bd489f8a36806b077c7ab813d029100c635786370c6a000403785c304ce003478983d10fb6221c1f183e1255e0c440f1833f00623bc43dc880f09ca14b40a2403182e606dc0a8400d87a20cfc3e382330f921eec432888d0fb64cf47788113255e0f8c1f0824103c60c4409b8139103e13242658552800f0f4419f8ed50f921f6c1f0830b227e2e6a000c6310c5618940008007009201e401a4007809a00ec536803080030cfc31586370d5e0f44003806d0002003405c946d1e661f2412387db0f1a14dc1f040078c560f4419f86350c6e1abc00385bf1da9001e11987c9111a1f6c37a83e3000e0f82031c33f110a221c44687bb0f921f841ad940d1e25010602c8075003100de03480408067162401b823f048a03dc019824307a20cfc359806300de51b469887c70c56219418c87b50a5a1522031c0f7006e078c19f8077018e48bc3c38885110e08143dd87c9152500ce0f1833f0d6612b49808885110e1eec43287c91de23c4c0b98032806f16241e8833f0d664fcc9578da522b60b7411f8245110a077c07b87bb1de23d5c019c13d0f0a0812005c00b14590086712802107a2014a00bcbb10bc6005a012c0370066009422d82b30c11000e031800280b7016c001407b8186000a03cc7d3000501d694c800280e751140014071a892000a035ceed000501a6387800280cf1b0400140618d7e000a02cc6bd000500460088b3e80af004459240538022055a027c011127501260088b40808f00444e1404580222712021c011154500f60088aa0807700445a4403980222a3201ac01114ad00c60088a58805f000c8848066805b149c001402b80162832013c00b1359008e001870f1c61007e8848002803b00440ab83d11521002e00584db0032000c008852728921c3c04c84e8802b0f5c001400b8006151c387800b268e004400180631712055c57789cf25ea0372005c0030a461c3c005857e8023009c001400f8036436a004c01b0021001619f86b30f89000e00280030dc2007430a80148007008c00e83bf008e011401f80690086007c030815700060024121839100ae0d341d782a11d0601e43d38683107600bc9fb800e800700ac03a806102ae010c00f803f00d2008c022801d008e00d42ca921b0476093c1c88057069a000c051402b803a011c021801f0046011401a83bf00c2055c18985cd0bc6015c004834d0762066c2ff8018803b0efc03e801c80470efc027401d8046263c155801d0336167c00c4023803a006c6bc834d075a008c022815700ae14b445791ea804700ec1a38069003a0eb41a6833d1af20024011888700562eac6f08625008a055c98080568057162c172823b06b21ee440780450d66015a011c34700d200741d6833d1dca370c1ac401d806a0efc31180b5007e075c98584971eee33e2005c5590015006e0cf800a802f05745cf401380da0072002c073000a004c2428baa802701cc00280130036055c3118fa50012005c00f82b700fe00c4314802b004600b402b86b3067e17c49b383d1026a091411f82ed062a222413582a2805b027c1de834d005a00e41d8402d89aa00b201cc1a5034e188c024803d08f602cc24a40238036002400b8d2f003d005e243800580fe006c004804700e600e400f8005002e055c0298022800b01cc01c801f00fe006c0048047048600c4002861500ae01641c88156800b2eac002803100e600e400f8629003601fc02b85f102ae0ee4325801900ae002401f807307ce01ec038814102d2178c6c7807502a623e40354005806201cc01c801f0c52006c004858b00fe00fc11d80570d660cfc038835d0f7e1ee441e8e8f101e259c00286f080ff00fc034403180e600c4022401b80e6187c00c842b092e006c431825709b101f6311804e8093188c6848d47009100260048b9c80f700244ed407580122e92039c009174101c60048df680d700245c3406980122b0202bc00915f5011e0048a72808b00245d94023801228aa00fc009175d0056004802f26ca2e72008c53f00150026004804500220024297896100d204ba008c0150a5e004405f8af2801304bc023801f013a14bc5358b9f12b6005459480bf15e604bc008833f07a206ac0118ef90a2a015c5cd83132712179c8f580090fb5015e71a8056808b341c00c401f807e007c023852f0b95007e0538abc803715648ae85210b024344038401787360282007c615077e03b478494fd0089002635688711df21f2477283d1025e17bc76a837b03da138400783e30fb21f5c3ef87a51d1e195c256801702ee05f40a58ef10012006c90f852d099a20a42a94009895a0bec0658fb10f221e543cc8f370e821e2c40f8833054a154c31c90110a8e14b42f4866d108a03f42c98009015209247414017895a0bec27081ed00e9003e4388ef90d5a0f443e4837b09c207b4a368ed506e604bc2f7817b003e003c07b82ed00d636842a8801729d61e443ca8ebf02b201cc08b87571089005e0bd84e103da005c1128159108a1c8c3b2401f90e23be435683d10f920dec0bd84e103da3b5409785ef05f612b400f84790fae01d603a855310521d9c7a98d9880eb12b417d84e103da14b4422921f19a617a46d08fb10b261e62035c1450a8e054200fc4ad05f603dc00f901080c7018c8fd4069816a0ab430785a304aa)))) (q (q (ReplayFast.packedGroup 4 0xcfc001800900d2007c005806b000a016434a8029174e003c2dd889080133c4c1e88128800f3bc43e0872d0f721ef41ab8003003e00140a98f130e42061c51681fd077e001c263801b045e003a003cef10f821cb40a9818704020cfc3dc87bd1c0e0f3404d80290d72204c3e1921f0d0e088c27684a90b8a032a002cef10f761f643dc87bd1d1e2e245c289531e26019435992af26020f4476e92d1000a053c2a8852d05f6487c06540059de21eec3ec87b90f7a3a3c7898065255e4c041e8814f095a0bec1f0805507c5000631287ab000200543158af88003000401f862b0c4a1eac55f40018b7e000419f863700a60f4476a8065000a1f1c3e487bb0fb64cf41f081b70065000600380010c4a18ac024863101560042003c0010c5618c4026803b0c4a184c00387b9004a1ef42cb90bf009e0cfc20b8051008a002402b8061009500262df8028800f036499e40018b721bb40008007067e1ee477287bd00623b52003c04d267a08ec9478bac8003000419f86350c5618dc3578625000e01bc2e18267001a3c4c0188ee5108a4cf47788241006a47ac00484e503da045c00984cb010d00268f5854b098a4bd4512852d001100d600086250d5e18dc3158635000e00c4772933d048201bc2e18267001a3c4c19f8845022e1314778830b0622) (ReplayFast.packedGroup 3 0x140348009002a008402f9365152d0026001800b06e60022005c003000a003400c800f03fa007c03a86a500162b0c02980110c4a398a008cac302ee0dcc692804115760004700400b803200b4007800d06e6007c69281fd000637fc0a9800b158e2b1474b802e801f01cc00c400d802a2a42002c0370009002600e8ac2800b0024002803f157d002601f801900120014001800f007a291456b831300ea003403385cd152d003e2f1800d80ea00b4038806715ba010c0118a98801700fc00a803902a6015a004c01901b601d2002c005002a001e015806900b6187c02f8af2800b014c00385151de21eec3ec87b90f7a)) (q (ReplayFast.packedGroup 2 0x1e00089d8800b009c000c03f002a001400180011c4a01a400c8071174e4d9400b40018016001c57c800900a6018c980800100822e8a003c00b00120014029800d02e6001c03193011e261f243ed8d5e801b0024029800b003e0f8c74b87db0f9201040298af516c62e02005c05307a2001a004c00b0006) (q (ReplayFast.packedGroup 1 0x40348009000e017c4f5400980d2017c0234007800200fc4dc8005000e0024034805f000200544df400980d20f4401b807b267601744d88bd313c9) (ReplayFast.packedGroup 0 0x1900021c4c016856080030004001802700d24d92001c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32881 : (runProg 6 (evenMask 217) (s32881,get4 s32881 0) p32881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h42 h46 h52 h64 h76 h84 h93 h95 h102 h104 h106 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z775,(R Z4940 u36 36),Z775,Z775⟩,⟨(R u1 Z1666 1),Z5978,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2758,(R Z7264 u95 95),Z2758,Z2758⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3880,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z997 84),Z5300,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1903 102),Z6386,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2941 57),(R Z7845 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4291,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),Z5482,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2232,Z6766,Z2232,Z2232⟩,(R (R Z3261 u95 95) u125 125)⟩,⟨⟨Z559,Z4614,Z559,Z559⟩,⟨Z1369,(R (R Z5756 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),(R Z6961 u28 28),(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z5012 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6058,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u126 Z2816 126),(R Z7449 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z268,(R (R Z4004 u36 36) u76 76),Z268,Z268⟩,⟨Z1023,Z5346,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6518,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z424 65),Z4348,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5594 u36 36),Z1212,Z1212⟩,⟨(R u112 Z2273 112),Z6814,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3322⟩,⟨⟨(R u93 Z637 93),Z4708,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1431 84),(R (R Z5779 u42 42) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2548 121),Z7053,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z881,(R Z5196 u36 36),Z881,Z881⟩,⟨Z1791,Z6158,Z1791,Z1791⟩,⟨Z2852,(R Z7590 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z314 7),Z4072,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5380 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6642,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R (R Z4476 u36 36) u42 42) u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u57 Z1244 57),Z5640,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6849 u95 95),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3373⟩,⟨⟨Z680,(R (R (R Z4828 u42 42) u76 76) u106 106),Z680,Z680⟩,⟨(R u126 Z1539 126),Z5810,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2623 52),(R Z7097 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z5253 u36 36),Z909,Z909⟩,⟨Z1853,Z6294,Z1853,Z1853⟩,⟨Z2873,Z7729,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4215 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1125,Z5417,Z1125,Z1125⟩,⟨Z2196,Z6737,Z2196,Z2196⟩,(R u126 Z3201 126)⟩,⟨⟨Z531,(R (R Z4568 u42 42) u106 106),Z531,Z531⟩,⟨Z1317,(R Z5682 u36 36),Z1317,Z1317⟩,⟨(R u112 Z2432 112),Z6893,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3420⟩,⟨⟨(R u7 Z713 7),(R Z4881 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5858,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z7189,Z2665,Z2665⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u48 48),Z4949,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1692 65),(R Z5994 u95 95),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2767 u125 125),(R Z7297 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u84 Z186 84),Z3884,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1002 84),Z5310,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1956 102),(R Z6414 u95 95),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z368 71),Z4306,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5494,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2236,Z6780,Z2236,Z2236⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨(R Z571 u28 28),Z4637,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1388 u95 95),(R (R Z5760 u42 42) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u57 Z2509 57),(R Z6983 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3753,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R (R Z5018 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1744 102),Z6086,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2827,(R Z7460 u95 95),Z2827,Z2827⟩⟩,⟨⟨(R Z272 u38 38),(R Z4014 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1053,(R Z5354 u36 36),Z1053,Z1053⟩,⟨(R u7 Z1995 7),(R Z6538 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z431 65),Z4362,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),(R (R Z5611 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6820 u95 95),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3333⟩,⟨⟨Z647,Z4727,Z647,Z647⟩,⟨(R Z1443 u76 76),(R (R Z5783 u42 42) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u52 Z2576 52),Z7061,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z888 u20 20),(R Z5210 u36 36),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1797,Z6178,Z1797,Z1797⟩,⟨Z2856,(R Z7594 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z318 71),Z4086,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z5391,Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R Z6686 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z493,(R Z4494 u36 36),Z493,Z493⟩,⟨(R u121 Z1270 121),Z5647,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z6866,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,Z3380⟩,⟨⟨Z689,(R (R Z4843 u36 36) u76 76),Z689,Z689⟩,⟨(R u126 Z1545 126),Z5828,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2651,(R Z7108 u28 28),Z2651,Z2651⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R Z938 u20 20),(R (R Z5269 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6314 u95 95),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2877,(R (R Z7759 u28 28) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z335 7),Z4243,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5446 u36 36),Z1129,Z1129⟩,⟨Z2210,Z6742,Z2210,Z2210⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z540 u76 76),(R (R Z4575 u42 42) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1336,(R Z5686 u36 36),Z1336,Z1336⟩,⟨(R u112 Z2437 112),Z6897,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3427⟩,⟨⟨(R u7 Z720 7),(R Z4892 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1646,Z5864,Z1646,Z1646⟩,⟨(R u52 Z2677 52),Z7202,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z798,Z4963,Z798,Z798⟩,⟨(R u65 Z1700 65),(R Z6010 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2800 126),Z7398,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3976 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5317 u42 42) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6446,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z392 1),Z4319,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,Z5500,Z1196,Z1196⟩,⟨Z2240,Z6799,Z2240,Z2240⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z623 u29 29),Z4681,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1392 u95 95),(R (R Z5765 u42 42) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u57 Z2524 57),Z7040,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z5030,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1757 102),Z6118,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2836,(R Z7512 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u102 Z291 102),(R Z4032 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1064 93),(R Z5361 u36 36),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2018 71),(R Z6554 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3030 57)⟩,⟨⟨Z446,(R (R Z4430 u42 42) u106 106),Z446,Z446⟩,⟨Z1224,(R (R Z5615 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u46 Z2300 46),Z6833,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3341⟩,⟨⟨(R u46 Z656 46),(R Z4778 u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R Z5787 u42 42) u106 106),(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R (R u93 Z1496 93) u95 95) u125 125)⟩,⟨(R Z2608 u116 116),Z7070,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3809,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,Z5221,Z897,Z897⟩,⟨Z1808,(R Z6198 u95 95),Z1808,Z1808⟩,⟨Z2860,(R Z7624 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z322 71),Z4120,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,Z5403,Z1112,Z1112⟩,⟨(R u121 Z2123 121),Z6718,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3071⟩,⟨⟨Z500,(R Z4510 u36 36),Z500,Z500⟩,⟨(R u121 Z1277 121),(R (R (R Z5664 u36 36) u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2415,Z6885,Z2415,Z2415⟩,Z3386⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4860 u42 42) u76 76) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1560,Z5833,Z1560,Z1560⟩,⟨Z2657,(R Z7130 u28 28),Z2657,Z2657⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R (R Z5274 u42 42) u106 106),Z943,Z943⟩,⟨Z1871,Z6334,Z1871,Z1871⟩,⟨Z2888,(R Z7775 u95 95),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),Z4255,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R (R Z5465 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2219,Z6749,Z2219,Z2219⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z545,(R (R Z4580 u42 42) u106 106),Z545,Z545⟩,⟨Z1340,(R Z5697 u36 36),Z1340,Z1340⟩,⟨Z2444,(R Z6922 u28 28),Z2444,Z2444⟩,Z3437⟩,⟨⟨(R u71 Z733 71),(R Z4901 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1653 u95 95),Z5869,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2735,(R Z7222 u104 104),Z2735,Z2735⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z805 u76 76),Z4986,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1706,Z6034,Z1706,Z1706⟩,⟨(R u126 Z2809 126),(R Z7435 u95 95),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3992 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5322,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,Z6502,Z1977,Z1977⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4331 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z5507,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),Z6810,(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,Z3317⟩,⟨⟨Z629,Z4691,Z629,Z629⟩,⟨Z1424,(R (R Z5775 u42 42) u106 106),Z1424,Z1424⟩,⟨(R u121 Z2541 121),(R Z7044 u95 95),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z5048,Z859,Z859⟩,⟨(R Z1787 u36 36),Z6138,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2848,(R Z7568 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z303 7),(R Z4048 u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1077,(R (R Z5376 u42 42) u106 106),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6602,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z472,Z4452,Z472,Z472⟩,⟨Z1228,Z5629,Z1228,Z1228⟩,⟨Z2334,(R (R Z6843 u28 28) u104 104),Z2334,Z2334⟩,Z3355⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4789 u42 42) u76 76) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5794,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2613,Z7076,Z2613,Z2613⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z5244,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1816,Z6218,Z1816,Z1816⟩,⟨Z2866,(R Z7693 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z327 71),Z4203,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1119,Z5409,Z1119,Z1119⟩,⟨(R Z2131 u106 106),(R Z6726 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3120⟩,⟨⟨Z515,(R (R Z4558 u42 42) u106 106),Z515,Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5669 u36 36) u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2428 112),Z6889,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3412⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4865 u42 42) u76 76) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1578,Z5837,Z1578,Z1578⟩,⟨(R Z2661 u116 116),(R Z7136 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z5286,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1898 102),Z6358,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7826 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4274 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R Z5470 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2225,(R Z6754 u28 28),Z2225,Z2225⟩,Z3254⟩,⟨⟨Z551,Z4599,Z551,Z551⟩,⟨(R Z1363 u28 28),(R Z5701 u36 36),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 Z2487 112),(R Z6937 u95 95),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3446⟩,⟨⟨(R u71 Z746 71),(R (R Z4927 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1657 u95 95),Z5958,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7253 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z779,(R (R Z4942 u42 42) u106 106),Z779,Z779⟩,⟨(R u1 Z1672 1),Z5982,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2761,(R Z7273 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3881,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z998 84),Z5301,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1905 102),Z6398,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),Z4296,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5483,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,Z6767,Z2233,Z2233⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨Z561,Z4619,Z561,Z561⟩,⟨Z1370,(R (R Z5757 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6964,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R (R Z5013 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1738 u36 36) u38 38) u42 42),(R Z6062 u28 28),(R (R (R Z1738 u36 36) u38 38) u42 42),(R (R (R Z1738 u36 36) u38 38) u42 42)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7450 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4010 u42 42) u76 76) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1044 u29 29),Z5347,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1990 7),Z6522,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z427 65),Z4352,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R Z5597 u36 36),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u112 Z2274 112),Z6815,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3323⟩,⟨⟨Z638,Z4711,Z638,Z638⟩,⟨Z1433,(R (R Z5780 u42 42) u106 106),Z1433,Z1433⟩,⟨(R u121 Z2550 121),Z7056,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R (R Z5198 u42 42) u106 106),Z882,Z882⟩,⟨Z1793,Z6166,Z1793,Z1793⟩,⟨Z2853,(R Z7591 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4082 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5381 u42 42) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6650,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,(R u121 Z3055 121)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4477 u36 36),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u57 Z1245 57),Z5641,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6855 u95 95),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3375⟩,⟨⟨Z681,(R Z4832 u76 76),Z681,Z681⟩,⟨(R u126 Z1541 126),Z5823,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2626,Z7100,Z2626,Z2626⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,(R Z5254 u36 36),Z915,Z915⟩,⟨Z1859,Z6298,Z1859,Z1859⟩,⟨Z2874,(R (R Z7734 u28 28) u95 95),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z332 71),Z4220,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1126,(R Z5431 u36 36),Z1126,Z1126⟩,⟨Z2198,(R Z6738 u28 28),Z2198,Z2198⟩,(R u126 Z3203 126)⟩,⟨⟨Z532,(R (R Z4570 u42 42) u106 106),Z532,Z532⟩,⟨Z1325,(R Z5683 u36 36),Z1325,Z1325⟩,⟨(R u112 Z2433 112),Z6894,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3422⟩,⟨⟨(R u7 Z714 7),(R Z4889 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5860,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2667 52),(R Z7192 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z787,(R Z4954 u36 36),Z787,Z787⟩,⟨(R u65 Z1694 65),Z5998,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2769 u125 125),(R Z7298 u95 95),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z189 u76 76),Z3885,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1004 84),Z5311,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1957 102),Z6422,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z386 u104 104),Z4307,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1182,Z5496,Z1182,Z1182⟩,⟨Z2237,(R Z6783 u28 28),Z2237,Z2237⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z572 u28 28),Z4641,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1389 u95 95),(R (R Z5762 u42 42) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 Z2512 57),Z7037,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z5019 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),Z6102,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2830,(R Z7482 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u102 Z286 102),(R Z4026 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1054 93),(R Z5355 u36 36),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1996 7),(R Z6542 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z436,Z4364,Z436,Z436⟩,⟨(R u84 Z1220 84),(R (R Z5612 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2295,Z6822,Z2295,Z2295⟩,Z3335⟩,⟨⟨Z652,Z4732,Z652,Z652⟩,⟨(R u93 Z1481 93),(R (R Z5784 u42 42) u106 106),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7062,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R (R Z5212 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1799,Z6182,Z1799,Z1799⟩,⟨Z2857,(R Z7596 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z319 71),Z4111,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5392,Z1105,Z1105⟩,⟨(R u57 Z2100 57),Z6690,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z496,(R Z4496 u36 36),Z496,Z496⟩,⟨(R u121 Z1271 121),Z5649,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z6868,Z2401,Z2401⟩,Z3382⟩,⟨⟨Z690,(R (R Z4847 u36 36) u76 76),Z690,Z690⟩,⟨(R u126 Z1546 126),Z5829,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2652,(R Z7118 u28 28),Z2652,Z2652⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5271 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1868 u116 116),Z6318,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2878,(R (R Z7762 u28 28) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),Z4246,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5448 u36 36),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,Z6744,Z2212,Z2212⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R Z541 u76 76),(R (R Z4577 u42 42) u106 106),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1337,(R Z5693 u36 36),Z1337,Z1337⟩,⟨Z2439,Z6898,Z2439,Z2439⟩,Z3428⟩,⟨⟨(R u7 Z722 7),(R Z4893 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5866,Z1649,Z1649⟩,⟨(R u52 (R (R Z2689 u20 20) u36 36) 52),Z7208,(R u52 (R (R Z2689 u20 20) u36 36) 52),(R u52 (R (R Z2689 u20 20) u36 36) 52)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 Z799 112),(R Z4979 u36 36),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1701 65),Z6014,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2803 126),(R Z7413 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3984 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),Z5318,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6450,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z396 1),(R Z4322 u36 36),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,Z5501,Z1197,Z1197⟩,⟨Z2241,Z6806,Z2241,Z2241⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨(R Z625 u29 29),Z4683,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1393 u95 95),(R (R Z5766 u42 42) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2530,Z7041,Z2530,Z2530⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z5031,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u106 106),Z6126,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2839,(R Z7513 u95 95),Z2839,Z2839⟩⟩,⟨⟨(R u102 Z292 102),(R Z4038 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1067 93),(R Z5362 u36 36),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2019 71),(R Z6558 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z452,(R (R Z4431 u42 42) u106 106),Z452,Z452⟩,⟨(R u84 Z1225 84),(R (R Z5616 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2304 46),(R Z6834 u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3351⟩,⟨⟨Z657,(R Z4782 u76 76),Z657,Z657⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R Z5788 u42 42) u106 106),(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R (R u93 Z1497 93) u95 95) u125 125)⟩,⟨(R Z2610 u116 116),(R Z7072 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R Z5235 u36 36),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1813,Z6206,Z1813,Z1813⟩,⟨Z2862,(R Z7634 u95 95),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z324 71),Z4191,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,Z5405,Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6720,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z503,(R (R Z4553 u42 42) u106 106),Z503,Z503⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5666 u36 36) u42 42) u106 106),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2423 u48 48),Z6886,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3388⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4862 u42 42) u76 76) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1563,Z5834,Z1563,Z1563⟩,⟨Z2658,(R (R Z7132 u28 28) u104 104),Z2658,Z2658⟩,Z3612⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5275 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1893 u38 38),Z6346,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u52 Z2897 52),(R (R Z7790 u95 95) u104 104),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4263,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R (R Z5467 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,Z6751,Z2220,Z2220⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z547,(R (R Z4582 u42 42) u106 106),Z547,Z547⟩,⟨Z1341,(R Z5698 u36 36),Z1341,Z1341⟩,⟨Z2446,(R Z6923 u95 95),Z2446,Z2446⟩,Z3441⟩,⟨⟨(R u71 Z736 71),(R Z4902 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1654 u95 95),Z5871,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7248 u28 28) u95 95),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R (R Z4992 u36 36) u42 42) u106 106),Z811,Z811⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7439 u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3997 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5325,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6506,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z418 65),Z4334,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R (R (R Z5588 u36 36) u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z6811,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,Z3318⟩,⟨⟨(R u93 Z631 93),Z4696,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1425 84),(R (R Z5776 u42 42) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2542 121),Z7046,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z5052,Z864,Z864⟩,⟨(R Z1788 u36 36),Z6142,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2849,(R Z7578 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z304 7),Z4056,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R (R Z5377 u42 42) u106 106),Z1079,Z1079⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z6610 u104 104),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,(R u121 Z3045 121)⟩,⟨⟨Z483,Z4460,Z483,Z483⟩,⟨Z1232,Z5630,Z1232,Z1232⟩,⟨Z2336,(R Z6844 u28 28),Z2336,Z2336⟩,Z3357⟩,⟨⟨(R u46 Z670 46),(R Z4797 u76 76),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5802,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u52 Z2617 52),Z7078,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z5245,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1817,Z6230,Z1817,Z1817⟩,⟨Z2868,(R Z7696 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z328 71),(R Z4205 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1121,Z5410,Z1121,Z1121⟩,⟨Z2189,Z6731,Z2189,Z2189⟩,(R Z3121 u116 116)⟩,⟨⟨Z517,(R (R Z4565 u42 42) u106 106),Z517,Z517⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5670 u36 36) u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2429 112),Z6890,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3413⟩,⟨⟨Z705,(R (R (R Z4866 u42 42) u76 76) u106 106),Z705,Z705⟩,⟨(R Z1579 u29 29),Z5854,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2662 u116 116),(R Z7137 u95 95),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z958,Z5289,Z958,Z958⟩,⟨(R u102 Z1899 102),(R Z6362 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2926 u116 116),Z7829,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4275 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R (R Z5471 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2226,Z6757,Z2226,Z2226⟩,(R Z3258 u125 125)⟩,⟨⟨Z553,Z4602,Z553,Z553⟩,⟨(R Z1364 u28 28),(R Z5704 u36 36),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 Z2490 112),Z6939,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3447⟩,⟨⟨(R u71 Z749 71),Z4929,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1658,Z5962,Z1658,Z1658⟩,⟨Z2748,(R Z7254 u28 28),Z2748,Z2748⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u48 48),Z4944,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u1 Z1677 1),Z5986,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2764,Z7275,Z2764,Z2764⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3882,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z999 84),Z5304,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1914,Z6406,Z1914,Z1914⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z365 71),Z4299,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z5485,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2234,Z6772,Z2234,Z2234⟩,(R u126 Z3291 126)⟩,⟨⟨Z564,Z4627,Z564,Z564⟩,⟨Z1375,(R (R Z5758 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),Z6968,(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R (R Z5015 u42 42) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1739 102),(R Z6066 u95 95),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2825,(R Z7452 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4011 u42 42) u76 76) u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1049 u29 29),Z5350,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1992 7),Z6530,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨(R u65 Z428 65),Z4359,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),(R (R Z5608 u42 42) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2276,Z6817,Z2276,Z2276⟩,Z3326⟩,⟨⟨(R u93 Z641 93),Z4716,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1435 84),(R (R Z5781 u42 42) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2551 121),(R Z7058 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,Z5202,Z884,Z884⟩,⟨Z1794,Z6170,Z1794,Z1794⟩,⟨Z2854,(R (R Z7592 u28 28) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4083 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5387,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2083,(R Z6654 u104 104),Z2083,Z2083⟩,(R u121 Z3056 121)⟩,⟨⟨(R Z491 u106 106),(R Z4484 u36 36),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1265 121),Z5642,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2347 u125 125),Z6863,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3376⟩,⟨⟨Z683,(R Z4835 u76 76),Z683,Z683⟩,⟨(R u126 Z1542 126),Z5825,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2629,Z7104,Z2629,Z2629⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z5257 u36 36),Z917,Z917⟩,⟨(R (R Z1865 u104 104) u116 116),Z6306,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2875,(R (R Z7737 u28 28) u95 95),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z333 71),Z4231,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1127,(R (R Z5433 u42 42) u106 106),Z1127,Z1127⟩,⟨Z2202,(R Z6739 u95 95),Z2202,Z2202⟩,(R u126 Z3204 126)⟩,⟨⟨Z535,(R (R Z4571 u42 42) u106 106),Z535,Z535⟩,⟨Z1326,(R Z5684 u36 36),Z1326,Z1326⟩,⟨(R u112 Z2434 112),Z6895,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3424⟩,⟨⟨(R u7 Z716 7),(R Z4890 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5861,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2668 52),Z7195,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u112 Z788 112),(R (R Z4956 u42 42) u106 106),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u65 Z1695 65),Z6002,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2770 u125 125),Z7300,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R u84 Z1007 84),Z5314,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1960 102),Z6426,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u121 Z2952 121)⟩,⟨⟨Z387,Z4308,Z387,Z387⟩,⟨Z1184,Z5497,Z1184,Z1184⟩,⟨Z2238,Z6789,Z2238,Z2238⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z620 u29 29),Z4644,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1390 u95 95),(R (R Z5763 u42 42) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u57 Z2516 57),Z7038,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R (R Z5020 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),Z6110,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2832,(R Z7491 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u102 Z288 102),(R Z4027 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1058 93),(R Z5357 u36 36),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1997 7),(R Z6546 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z440,(R Z4423 u36 36),Z440,Z440⟩,⟨(R u84 Z1221 84),(R (R Z5613 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2296 46),Z6823,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3337⟩,⟨⟨Z653,(R (R (R Z4741 u42 42) u76 76) u106 106),Z653,Z653⟩,⟨(R u93 Z1490 93),(R (R Z5785 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2605,Z7064,Z2605,Z2605⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),Z5216,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1803,Z6190,Z1803,Z1803⟩,⟨Z2858,(R Z7613 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z320 71),Z4114,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z5394,Z1108,Z1108⟩,⟨(R Z2105 u42 42),Z6698,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u121 Z3060 121)⟩,⟨⟨Z497,(R Z4502 u36 36),Z497,Z497⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5650,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2412,(R Z6877 u104 104),Z2412,Z2412⟩,Z3384⟩,⟨⟨Z692,(R (R Z4848 u36 36) u76 76),Z692,Z692⟩,⟨Z1558,Z5831,Z1558,Z1558⟩,⟨Z2655,Z7127,Z2655,Z2655⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5272 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6322,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u52 Z2884 52),(R Z7763 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5449 u36 36),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,Z6747,Z2213,Z2213⟩,Z3211⟩,⟨⟨(R Z543 u76 76),(R (R Z4578 u42 42) u106 106),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1338,(R Z5695 u36 36),Z1338,Z1338⟩,⟨Z2440,Z6900,Z2440,Z2440⟩,Z3430⟩,⟨⟨(R u7 Z723 7),(R Z4895 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,Z5867,Z1650,Z1650⟩,⟨(R u52 (R (R Z2691 u20 20) u36 36) 52),(R Z7217 u28 28),(R u52 (R (R Z2691 u20 20) u36 36) 52),(R u52 (R (R Z2691 u20 20) u36 36) 52)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u112 Z800 112),(R (R Z4981 u42 42) u106 106),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1703 65),Z6026,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7416,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3986 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),Z5319,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6494 u28 28),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z398 1),(R Z4323 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,Z5502,Z1202,Z1202⟩,⟨Z2242,(R Z6808 u28 28),Z2242,Z2242⟩,(R u126 Z3305 126)⟩,⟨⟨Z626,Z4686,Z626,Z626⟩,⟨Z1421,(R (R Z5767 u42 42) u106 106),Z1421,Z1421⟩,⟨(R u121 Z2535 121),Z7042,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z5033,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z6130 u28 28),Z1765,Z1765⟩,⟨Z2842,(R Z7524 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u102 Z293 102),(R Z4042 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1072,(R (R Z5373 u42 42) u106 106),Z1072,Z1072⟩,⟨(R u71 Z2021 71),(R Z6566 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z454,(R (R Z4432 u42 42) u106 106),Z454,Z454⟩,⟨(R u84 Z1226 84),Z5626,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,(R (R Z6839 u28 28) u95 95),Z2310,Z2310⟩,Z3352⟩,⟨⟨Z663,(R Z4783 u76 76),Z663,Z663⟩,⟨(R (R u93 Z1498 93) u125 125),Z5790,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2611,(R Z7073 u95 95),Z2611,Z2611⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),(R (R Z5237 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1814,Z6210,Z1814,Z1814⟩,⟨Z2863,(R Z7648 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z325 71),Z4195,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,Z5406,Z1116,Z1116⟩,⟨(R u121 Z2126 121),Z6724,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3118 u116 116)⟩,⟨⟨Z512,(R (R Z4554 u42 42) u106 106),Z512,Z512⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5667 u36 36) u42 42) u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2426 u48 48),Z6887,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3390⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4863 u42 42) u76 76) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1574 u29 29),Z5835,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2659,(R Z7133 u28 28),Z2659,Z2659⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5276 u42 42) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1894 u38 38),Z6350,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7795 u95 95),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4267 u36 36),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R (R Z5468 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,Z6752,Z2222,Z2222⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z548,(R (R Z4583 u42 42) u106 106),Z548,Z548⟩,⟨Z1358,(R Z5699 u36 36),Z1358,Z1358⟩,⟨Z2453,Z6925,Z2453,Z2453⟩,Z3443⟩,⟨⟨(R u71 Z740 71),(R Z4903 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1655 u95 95),Z5872,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7250 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4996 u36 36),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6050,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u126 Z2813 126),Z7443,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4000 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5340 u36 36),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6510,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z421 65),Z4340,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1208 u20 20),(R Z5590 u36 36),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2267 u36 36) u48 48),Z6812,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,Z3319⟩,⟨⟨Z632,Z4700,Z632,Z632⟩,⟨Z1427,(R (R Z5777 u42 42) u106 106),Z1427,Z1427⟩,⟨(R u121 Z2544 121),Z7049,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z869,Z5054,Z869,Z869⟩,⟨(R Z1789 u36 36),(R Z6150 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2850,(R (R Z7588 u28 28) u95 95),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z306 7),Z4063,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R (R Z5378 u42 42) u106 106),Z1082,Z1082⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6634 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z487 u76 76),Z4464,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1235,Z5631,Z1235,Z1235⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6845 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3359⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4803 u42 42) u76 76) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5804,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u52 Z2619 52),Z7081,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5248 u36 36) u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1846,Z6234,Z1846,Z1846⟩,⟨Z2869,(R Z7723 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z329 71),(R Z4207 u36 36),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1123,Z5411,Z1123,Z1123⟩,⟨Z2190,Z6733,Z2190,Z2190⟩,(R Z3123 u116 116)⟩,⟨⟨Z518,(R (R Z4566 u42 42) u106 106),Z518,Z518⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5671 u36 36) u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2430 112),(R Z6891 u28 28),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3415⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4867 u42 42) u76 76) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5855,Z1606,Z1606⟩,⟨(R Z2663 u116 116),(R (R Z7140 u95 95) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3617⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z961,Z5290,Z961,Z961⟩,⟨(R u102 Z1900 102),Z6374,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2928 u104 104),Z7831,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z360,(R (R Z4276 u42 42) u106 106),Z360,Z360⟩,⟨(R u7 Z1149 7),(R (R Z5472 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2228,Z6758,Z2228,Z2228⟩,(R (R Z3259 u95 95) u125 125)⟩,⟨⟨Z555,Z4604,Z555,Z555⟩,⟨(R Z1365 u28 28),(R Z5705 u36 36),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 Z2499 112),Z6940,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3449⟩,⟨⟨Z758,Z4931,Z758,Z758⟩,⟨Z1659,Z5970,Z1659,Z1659⟩,⟨Z2755,(R Z7256 u28 28),Z2755,Z2755⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z782 u48 48),Z4946,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1689 65),(R Z5990 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2766 u125 125),Z7295,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u84 Z183 84),Z3883,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1001 84),Z5306,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1923,(R Z6410 u28 28),Z1923,Z1923⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z366 71),Z4303,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5486,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2235,Z6773,Z2235,Z2235⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z569 u28 28),Z4632,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1376,(R (R Z5759 u42 42) u106 106),Z1376,Z1376⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),(R Z6973 u95 95),(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z5017 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R Z6082 u104 104),Z1741,Z1741⟩,⟨Z2826,(R (R Z7456 u95 95) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4012 u42 42) u76 76) u106 106),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u93 Z1051 93),(R (R (R Z5353 u36 36) u42 42) u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1993 7),(R (R Z6534 u28 28) u95 95),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z430 65),Z4360,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,(R (R Z5609 u42 42) u106 106),Z1217,Z1217⟩,⟨(R u112 Z2285 112),Z6818,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3328⟩,⟨⟨(R u93 Z644 93),Z4724,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1438 84),(R (R Z5782 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2560,(R Z7059 u95 95),Z2560,Z2560⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z5203,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1796,Z6174,Z1796,Z1796⟩,⟨Z2855,(R Z7593 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4084 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5389,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z6674 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4490 u36 36),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5645,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6864 u104 104),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3378⟩,⟨⟨Z686,(R (R (R (R Z4839 u36 36) u42 42) u76 76) u106 106),Z686,Z686⟩,⟨(R u126 Z1544 126),Z5826,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2632,Z7106,Z2632,Z2632⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R (R Z5268 u42 42) u106 106),Z932,Z932⟩,⟨(R Z1866 u104 104),(R Z6310 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2876,(R Z7753 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z334,Z4236,Z334,Z334⟩,⟨Z1128,(R (R (R Z5444 u36 36) u42 42) u106 106),Z1128,Z1128⟩,⟨Z2207,Z6741,Z2207,Z2207⟩,(R u126 Z3206 126)⟩,⟨⟨Z538,(R (R Z4574 u42 42) u106 106),Z538,Z538⟩,⟨Z1328,(R Z5685 u36 36),Z1328,Z1328⟩,⟨(R u112 Z2435 112),(R Z6896 u104 104),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3425⟩,⟨⟨(R u7 Z719 7),(R Z4891 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,Z5862,Z1643,Z1643⟩,⟨(R u52 Z2671 52),Z7198,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3699,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u112 Z794 112),Z4958,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2771 u125 125),(R Z7322 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3935 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5315 u36 36),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1969 102),(R Z6430 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,Z5498,Z1191,Z1191⟩,⟨Z2239,Z6795,Z2239,Z2239⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨Z621,Z4676,Z621,Z621⟩,⟨Z1391,(R (R Z5764 u42 42) u106 106),Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z7039,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5021,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,Z6114,Z1754,Z1754⟩,⟨Z2834,(R Z7503 u95 95),Z2834,Z2834⟩⟩,⟨⟨(R u102 Z289 102),(R Z4030 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1060 93),(R Z5358 u36 36),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2016 71),(R (R Z6550 u28 28) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z443,(R Z4424 u36 36),Z443,Z443⟩,⟨Z1223,(R (R Z5614 u42 42) u106 106),Z1223,Z1223⟩,⟨(R u46 Z2297 46),Z6832,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3339⟩,⟨⟨Z654,(R (R (R Z4774 u42 42) u76 76) u106 106),Z654,Z654⟩,⟨(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z5786 u42 42) u106 106),(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R (R u93 Z1495 93) u95 95) u125 125)⟩,⟨(R Z2607 u116 116),Z7069,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),Z5220,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1805,(R Z6194 u28 28),Z1805,Z1805⟩,⟨Z2859,Z7615,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z321 71),Z4116,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1110,Z5395,Z1110,Z1110⟩,⟨(R u121 Z2121 121),Z6713,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3069⟩,⟨⟨Z499,(R Z4506 u36 36),Z499,Z499⟩,⟨(R u121 Z1276 121),(R (R (R Z5663 u36 36) u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2413,Z6884,Z2413,Z2413⟩,Z3385⟩,⟨⟨Z695,(R (R (R Z4859 u42 42) u76 76) u106 106),Z695,Z695⟩,⟨Z1559,Z5832,Z1559,Z1559⟩,⟨Z2656,(R (R Z7128 u28 28) u95 95),Z2656,Z2656⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5273 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6330 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u52 Z2885 52),(R Z7765 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4251,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R (R Z5464 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2217,Z6748,Z2217,Z2217⟩,Z3231⟩,⟨⟨(R Z544 u76 76),(R (R Z4579 u42 42) u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1339,(R Z5696 u36 36),Z1339,Z1339⟩,⟨Z2443,Z6920,Z2443,Z2443⟩,Z3433⟩,⟨⟨(R u7 Z725 7),(R Z4899 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1652,Z5868,Z1652,Z1652⟩,⟨Z2719,Z7220,Z2719,Z2719⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 Z804 112),Z4983,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1704 65),Z6030,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),(R Z7418 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3990 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5321,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6498 u95 95),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z402 1),(R (R Z4330 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),Z5506,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2252,(R Z6809 u95 95),Z2252,Z2252⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u93 Z628 93),Z4688,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1422 84),(R (R Z5774 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2538 121),(R Z7043 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z5044,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,(R Z6134 u95 95),Z1779,Z1779⟩,⟨Z2843,(R Z7527 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z294,(R Z4044 u76 76),Z294,Z294⟩,⟨Z1076,(R (R Z5374 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z6574 u95 95),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z462 u42 42),Z4447,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1227 84),Z5627,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2332,(R Z6841 u28 28),Z2332,Z2332⟩,Z3353⟩,⟨⟨(R u46 Z665 46),(R (R Z4787 u36 36) u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z5793,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R Z2612 u116 116),Z7075,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3822,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z903 84),Z5241,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1815,(R Z6214 u104 104),Z1815,Z1815⟩,⟨Z2864,(R (R Z7692 u28 28) u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z326 71),Z4196,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1118,Z5407,Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z6725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3119 u116 116)⟩,⟨⟨Z514,(R (R Z4556 u42 42) u106 106),Z514,Z514⟩,⟨Z1288,(R (R (R Z5668 u36 36) u42 42) u106 106),Z1288,Z1288⟩,⟨Z2427,Z6888,Z2427,Z2427⟩,Z3397⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4864 u42 42) u76 76) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1577 u29 29),Z5836,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2660 u116 116),(R Z7134 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),Z5284,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,Z6354,Z1897,Z1897⟩,⟨Z2913,(R Z7824 u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z342 7),(R Z4268 u36 36),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R (R Z5469 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2224,Z6753,Z2224,Z2224⟩,Z3245⟩,⟨⟨Z550,(R (R Z4586 u42 42) u106 106),Z550,Z550⟩,⟨(R Z1362 u28 28),(R Z5700 u36 36),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u112 Z2486 112),Z6934,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3445⟩,⟨⟨(R u71 Z742 71),(R Z4925 u36 36),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1656 u95 95),Z5954,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7252 u28 28) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z5001 u36 36),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6054,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7444 u28 28) u95 95),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z247,(R (R Z4002 u36 36) u76 76),Z247,Z247⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5342 u42 42) u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z6514 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z422 65),Z4347,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),(R Z5592 u36 36),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R Z6813 u104 104),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,Z3321⟩,⟨⟨(R u93 Z635 93),Z4704,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1429 84),(R (R Z5778 u42 42) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2547 121),Z7052,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3521⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨Z873,Z5055,Z873,Z873⟩,⟨(R Z1790 u36 36),Z6154,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2851,(R Z7589 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z309 7),Z4064,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R (R Z5379 u42 42) u106 106),Z1088,Z1088⟩,⟨(R (R Z2054 u38 38) u48 48),Z6638,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4474 u36 36) u42 42) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u57 Z1239 57),Z5639,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6847 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3372⟩,⟨⟨Z679,(R Z4807 u76 76),Z679,Z679⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5808,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u52 Z2620 52),(R Z7085 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R Z5250 u36 36),Z908,Z908⟩,⟨Z1848,Z6250,Z1848,Z1848⟩,⟨Z2872,(R Z7724 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4214 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1124,Z5415,Z1124,Z1124⟩,⟨Z2194,Z6735,Z2194,Z2194⟩,(R u126 Z3200 126)⟩,⟨⟨Z519,(R (R Z4567 u42 42) u106 106),Z519,Z519⟩,⟨Z1316,(R Z5679 u36 36),Z1316,Z1316⟩,⟨(R u112 Z2431 112),(R Z6892 u95 95),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3417⟩,⟨⟨(R u7 Z710 7),(R Z4874 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5856,Z1614,Z1614⟩,⟨(R Z2664 u116 116),(R Z7144 u95 95),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3618⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3875,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z969,Z5291,Z969,Z969⟩,⟨(R u102 Z1902 102),(R Z6382 u104 104),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7839,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4278,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5480,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2230,Z6760,Z2230,Z2230⟩,(R (R Z3260 u95 95) u125 125)⟩,⟨⟨Z557,Z4610,Z557,Z557⟩,⟨(R Z1366 u28 28),(R (R Z5755 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),(R Z6950 u95 95),(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,Z3454⟩,⟨⟨Z770,Z4934,Z770,Z770⟩,⟨(R u1 Z1663 1),Z5974,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2757,(R Z7261 u95 95),Z2757,Z2757⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32881 ok32881)
