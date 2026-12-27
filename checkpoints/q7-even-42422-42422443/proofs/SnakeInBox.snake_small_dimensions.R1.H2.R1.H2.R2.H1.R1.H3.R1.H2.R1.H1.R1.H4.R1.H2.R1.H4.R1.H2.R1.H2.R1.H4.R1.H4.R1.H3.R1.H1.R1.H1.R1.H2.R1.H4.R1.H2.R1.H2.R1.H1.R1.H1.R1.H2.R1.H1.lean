import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s31911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 999907975236288582) (lf 57349)) (node (lf 15503532199) (lf 1008911878976176192) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 9371720695450234617886) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363565) (lf 74770817613832) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 110512261111943) (lf 95667176431662) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189365801) (lf 1135030260728823904) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711852185) (lf 1080969475362652206) (lf 16711852185) (lf 16711852185)) (node (lf 8523833403) (lf 891789696731414540) (lf 8523833403) (lf 8523833403))) (node (node (lf 5838659603) (lf 1035935127148740636) (lf 5838659603) (lf 5838659603)) (node (lf 16711622825) (lf 109962706681900) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862863) (lf 74774777298952) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889590849) (lf 8781541976481743814682) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6375596059) (lf 878307491996762156) (lf 6375596059) (lf 6375596059)) (node (lf 70922862534705) (lf 1080950782456741916) (lf 70922862534705) (lf 70922862534705)) (node (lf 6913040425) (lf 135804450734140) (lf 6913040425) (lf 6913040425)) (node (lf 3293467) (lf 990900775847247920) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1138823) (lf 3342687) (lf 1071978764487606352) (lf 1138823)) (node (lf 101166412513444) (lf 117661167083606) (lf 101166412513444) (lf 101166412513444)) (node (lf 5704933395) (lf 8264925063722461151272) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 990866690986770440) (lf 1859795) (lf 1859795))) (node (node (lf 147336437276676) (lf 125353990381668) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466531) (lf 136355549110392) (lf 1466531) (lf 1466531)) (node (lf 8255168603) (lf 131954818629690) (lf 8255168603) (lf 8255168603)) (node (lf 70926889361469) (lf 8707754992490189996044) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1253527) (lf 109964250300446) (lf 1253527) (lf 1253527)) (node (lf 33539064504365) (lf 1135006071808557108) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838175) (lf 1062947927746248716) (lf 8657838175) (lf 8657838175)) (node (lf 141304224751841) (lf 1071946878650023972) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6509797401) (lf 1035923581135798318) (lf 6509797401) (lf 6509797401)) (node (lf 1459221260487139394) (lf 8486276978811053899804) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943843) (lf 130849266237491) (lf 16040943843) (lf 16040943843)) (node (lf 3178801) (lf 1153043558988234800) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (node (lf 4094009381) (lf 139651400097918) (lf 4094009381) (lf 4094009381)) (node (lf 1745107) (lf 8264925065921484406828) (lf 1745107) (lf 1745107)) (node (lf 16712114389) (lf 9445723832432693313544) (lf 16712114389) (lf 16712114389))) (node (node (lf 148439304618014) (lf 109961364463640) (lf 148439304618014) (lf 148439304618014)) (node (lf 1515687) (lf 810733704497758236) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 1144031966519083094) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975724) (lf 738675005310926874) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 102815008792731) (lf 878296496611885096) (lf 102815008792731) (lf 102815008792731)) (node (lf 95509714830349899919622172) (lf 125357748519012) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8634112179769926238370) (lf 98417297195044) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195139) (lf 8117459195324550135844) (lf 3195139) (lf 3195139))) (node (node (lf 55528894341157) (lf 1008913530995081268) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490503816) (lf 1008916278163537948) (lf 13490503816) (lf 13490503816)) (node (lf 139104396091565) (lf 135805524607056) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178813) (lf 122052099571772) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 15839109260) (lf 131955757768790) (lf 15839109260) (lf 15839109260)) (node (lf 9076798001593970114710) (lf 1008916279237279788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 7305649320498383061004) (lf 2023639) (lf 2023639))) (node (node (lf 12147957907) (lf 1143997877564981272) (lf 12147957907) (lf 12147957907)) (node (lf 3825639449) (lf 131951999713310) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811278492) (lf 1144046261780856928) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140204578824415) (lf 84666959233050) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6241361933) (lf 1026913083346157608) (lf 6241361933) (lf 6241361933)) (node (lf 17114341567) (lf 131956831551590) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260004) (lf 122057803939888) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293453) (lf 4563894320) (lf 3293453) (lf 3293453))) (node (node (lf 99517413499013) (lf 963877535123947578) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695883) (lf 9371954881531346681884) (lf 1695883) (lf 1695883)) (node (lf 13503516619794991923246) (lf 6051225685288554807304) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3227975) (lf 1071965570347876420) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3539287) (lf 8191345269503022563398) (lf 155655)) (node (lf 15503581351) (lf 1035933476740448320) (lf 15503581351) (lf 15503581351)) (node (lf 778319) (lf 900825489194090526) (lf 778319) (lf 778319)) (node (lf 1007733) (lf 999873890375565320) (lf 1007733) (lf 1007733))) (node (node (lf 110511187435657) (lf 107214464483380) (lf 110511187435657) (lf 110511187435657)) (node (lf 11215908654132681343016) (lf 1035953271707844708) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711753881) (lf 7084387492795500675124) (lf 16711753881) (lf 16711753881)) (node (lf 16980599003) (lf 1062926485121630220) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893319) (lf 1135014318951071772) (lf 10268893319) (lf 10268893319)) (node (lf 4094124059) (lf 1135001673762045996) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918371161194702) (lf 76969840893964) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14167680482238421270592) (lf 1071941381092147226) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 122056462254230) (lf 963877534184423468) (lf 122056462254230) (lf 122056462254230)) (node (lf 12953567416) (lf 6862945485923151052828) (lf 12953567416) (lf 12953567416)) (node (lf 197920146882600) (lf 108856349327411) (lf 197920146882600) (lf 197920146882600)) (node (lf 3277089) (lf 1153030364848504880) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3178861) (lf 8707863122861712195676) (lf 1204363)) (node (lf 3959808045) (lf 125357748478052) (lf 3959808045) (lf 3959808045)) (node (lf 14698602707) (lf 1080966176425066536) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 1152996279988027400) (lf 8389599349) (lf 8389599349))) (node (node (lf 95118293082253) (lf 16107724944) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593337380) (lf 139654083993726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 1008916280579457088) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 999876089399083020) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1515673) (lf 1008913529518686238) (lf 1515673) (lf 1515673)) (node (lf 68723570860077) (lf 131953878761530) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838161) (lf 806234503587856410) (lf 8657838161) (lf 8657838161)) (node (lf 141304224555201) (lf 90165322678308) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1297089471254331416) (lf 1116999921649516590) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1630279) (lf 8264952078723155656732) (lf 1630279) (lf 1630279)) (node (lf 68726792429613) (lf 108863664291910) (lf 68726792429613) (lf 68726792429613)) (node (lf 3326257) (lf 5369266236) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 7315365933) (lf 1035944471856726100) (lf 7315365933) (lf 7315365933)) (node (lf 16443482325) (lf 8264952087519248678956) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 6051225687487578062860) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731932296) (lf 963877532842246168) (lf 9731932296) (lf 9731932296)) (node (lf 1466535) (lf 1026906486611935260) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 131956697792612) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609204256988) (lf 8117306067439661121562) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8043492070650799079562) (lf 878300894658461736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592303) (lf 138551888052348) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 4026949680) (lf 7315693637) (lf 7315693637)) (node (lf 3416479) (lf 9445624768634053771300) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044026257412) (lf 1035935128759353396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 745539) (lf 1117002669220626460) (lf 745539) (lf 745539)) (node (lf 130307497500845) (lf 1112518865231642718) (lf 130307497500845) (lf 130307497500845)) (node (lf 3350935) (lf 999920069864292412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 891803995751907463) (lf 3506559) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 401455) (lf 1135024763170685014) (lf 401455) (lf 401455)) (node (lf 14430150809) (lf 1080987067414741036) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515448) (lf 8781388846397831544844) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12147957893) (lf 878294296783290396) (lf 12147957893) (lf 12147957893)) (node (lf 8120705081) (lf 810740301567524904) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 1080990369707769956) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106302) (lf 1062934181703024666) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14832345243) (lf 131952670761000) (lf 14832345243) (lf 14832345243)) (node (lf 12819226783) (lf 1135043455203901560) (lf 12819226783) (lf 12819226783)) (node (lf 6913024071) (lf 130849266098224) (lf 6913024071) (lf 6913024071)) (node (lf 3244303) (lf 122052099407920) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113757855906) (lf 1035935129162006586) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794187) (lf 9298185919634883772444) (lf 1794187) (lf 1794187)) (node (lf 140203907735787) (lf 7305604282303086018568) (lf 140203907735787) (lf 140203907735787)) (node (lf 3260747) (lf 129749620490308) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3178845) (lf 8707863110767084290118) (lf 548883)) (node (lf 2751782921) (lf 1116998270033264704) (lf 2751782921) (lf 2751782921)) (node (lf 16040845519) (lf 1080987066475216926) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 74771354583048) (lf 2056437) (lf 2056437))) (node (node (lf 7379382255801213173892) (lf 107215269789760) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369129474381414440) (lf 1144039659006836836) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117010369560772760) (lf 8265006135112823734324) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816699) (lf 76971183210508) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546503) (lf 878296495940796446) (lf 10671546503) (lf 10671546503)) (node (lf 137451705688242) (lf 1008901983707070510) (lf 137451705688242) (lf 137451705688242)) (node (lf 9371954918370892693662) (lf 1112497969007476748) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002337) (lf 8707863086577828479002) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 999903581552459926) (lf 1116999921515298860) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 8264898035527627112476) (lf 140750441922744) (lf 140750441922744)) (node (lf 8255283307) (lf 7986610244) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 130849266335792) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 1342130966965370924) (lf 16107765899) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1744981) (lf 131954818482216) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 8781541966586139164680) (lf 8389566565) (lf 8389566565))) (node (node (lf 7526974222789667537028) (lf 138551552508028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025317) (lf 1144050654123114616) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846151899) (lf 9150593972437638709312) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768237) (lf 8191345237617185357836) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 32437539397651) (lf 131951999672350) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723839311925) (lf 1026926277821235264) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821469) (lf 98416626008090) (lf 17248821469) (lf 17248821469)) (node (lf 141303419248833) (lf 1153011673150750756) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 303139) (lf 864790093830291508) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 8486340029205837201436) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788191944845590572) (lf 1112511167039520838) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522869) (lf 130849266237500) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 1117009268907638868) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104422856248672278) (lf 9297996777246626889772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 7305604284502109274124) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1204243) (lf 1035911486507892760) (lf 1204243) (lf 1204243)) (node (lf 2023615) (lf 1134992877669023772) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441811996) (lf 136355549610104) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138711704186634747966) (lf 84666959134746) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1286173) (lf 109962438205480) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 1008923973939626070) (lf 4228341791) (lf 4228341791)) (node (lf 64328745918533) (lf 108856349188144) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178761) (lf 1071946878650286116) (lf 3178761) (lf 3178761))) (node (node (lf 125905424130211) (lf 1116999922052169780) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695949) (lf 9150539909450900865052) (lf 1695949) (lf 1695949)) (node (lf 8855504637150434525356) (lf 630578718649188360) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3547567) (lf 1062971565098647612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972292462395396) (lf 85771571781660) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 516143) (lf 1026943869671735392) (lf 516143) (lf 516143)) (node (lf 16711868617) (lf 9298276000423524368428) (lf 16711868617) (lf 16711868617)) (node (lf 1153058410315284664) (lf 891789696731316236) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954848893111255172) (lf 864776899690758172) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12953526453) (lf 1008898685172187176) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 1144050660901109880) (lf 69825364418591) (lf 69825364418591)) (node (lf 2105473) (lf 84667764604954) (lf 2105473) (lf 2105473))) (node (node (lf 1302559) (lf 1134999474403246120) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1080987066072563736) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 140754065293360) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391763) (lf 108856349327408) (lf 3391763) (lf 3391763))) (node (node (lf 8412526040113757855876) (lf 1116999922454822970) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832738445) (lf 1117024659453181980) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735727) (lf 738665109706276872) (lf 140203907735727) (lf 140203907735727)) (node (lf 3211601) (lf 1062970465587003460) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3162463) (lf 1062970465587003472) (lf 1138821)) (node (lf 3288670217) (lf 1144019867797536832) (lf 3288670217) (lf 3288670217)) (node (lf 184724396580942) (lf 900814494748737576) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 1071931485487333384) (lf 2056439) (lf 2056439))) (node (node (lf 7379454317793767399556) (lf 117657408987222) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 417827) (lf 1135033559263707238) (lf 417827) (lf 417827)) (node (lf 6376104027) (lf 9298167918430513791028) (lf 6376104027) (lf 6376104027)) (node (lf 2072701) (lf 1071933684510654476) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 837756401438113822) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 864790094165835828) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329693) (lf 135799081926668) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358904033) (lf 891802890870849572) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 4362330137) (lf 878307492130979886) (lf 4362330137) (lf 4362330137)) (node (lf 581699) (lf 9150341751067296202780) (lf 581699) (lf 581699)) (node (lf 1007723) (lf 122057803939908) (lf 1007723) (lf 1007723)) (node (lf 3195179) (lf 1071977664975962160) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 3288703013) (lf 138551888011388) (lf 3288703013) (lf 3288703013)) (node (lf 1531287651155091538) (lf 1117024660258488360) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7852564533) (lf 1062924286098538504) (lf 7852564533) (lf 7852564533))) (node (node (lf 3154370567) (lf 756688309610414104) (lf 3154370567) (lf 3154370567)) (node (lf 516119) (lf 711654512695427100) (lf 516119) (lf 516119)) (node (lf 9224371956933029675162) (lf 1117024661869101120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 8707863078881247084556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10404369013426501156891) (lf 1134993976845107230) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570810925) (lf 1135012668878323776) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 1071941381091909658) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506746634698944) (lf 999889283538518052) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1351717) (lf 954862086377865268) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1080969474154692636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091621) (lf 120954265763920) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506487) (lf 1062958370958917692) (lf 3506487) (lf 3506487)))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 59927477723149) (lf 1026938372113596502) (lf 59927477723149) (lf 59927477723149)) (node (lf 14967038151) (lf 1080969475228434476) (lf 14967038151) (lf 14967038151)) (node (lf 974935) (lf 8707556834106585333772) (lf 974935) (lf 974935))) (node (node (lf 1237139) (lf 1116976279800709144) (lf 1237139) (lf 1237139)) (node (lf 9076653869361316282518) (lf 864777999537930270) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 1080987070233313366) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358985951) (lf 999883785980215322) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 33537051025421) (lf 963862688562855976) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341855) (lf 1117015862554853472) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079461) (lf 7986610224) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178765) (lf 9445723847825856102436) (lf 3178765) (lf 3178765))) (node (node (lf 95119098552453) (lf 1144021519816441908) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679499) (lf 9371909845535072895004) (lf 1679499) (lf 1679499)) (node (lf 1957999) (lf 8117197971152999383048) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 108857020432452) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92918464454791) (lf 92368641548328) (lf 92918464454791) (lf 92918464454791)) (node (lf 130854635823270) (lf 131956428857440) (lf 130854635823270) (lf 130854635823270)) (node (lf 16711950549) (lf 7084387489496965791790) (lf 16711950549) (lf 16711950549)) (node (lf 8389615707) (lf 1062926485121531916) (lf 8389615707) (lf 8389615707))) (node (node (lf 954862087519273092) (lf 963877533110681628) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12953526441) (lf 783720902826508332) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424395685918) (lf 98415417884680) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023808609) (lf 1153006175592677402) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 516127) (lf 878297596391964716) (lf 516127) (lf 516127)) (node (lf 4362575929) (lf 7084261378811794538524) (lf 4362575929) (lf 4362575929)) (node (lf 1108016365720846502) (lf 5369200691) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490073) (lf 129749620391984) (lf 3490073) (lf 3490073))) (node (node (lf 6912598055) (lf 109964250579008) (lf 6912598055) (lf 6912598055)) (node (lf 5436465223) (lf 7895981169550786134046) (lf 5436465223) (lf 5436465223)) (node (lf 8855513644349823500462) (lf 8117306057544056471560) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342673) (lf 1071978764487606340) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 1062958370958999622) (lf 155653)) (node (lf 11745419427) (lf 1008913531800387648) (lf 11745419427) (lf 11745419427)) (node (lf 7449731143) (lf 6862972508620426952734) (lf 7449731143) (lf 7449731143)) (node (lf 16175186156) (lf 74771354484744) (lf 16175186156) (lf 16175186156))) (node (node (lf 110510650499205) (lf 95667175841838) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416622125) (lf 1135030264486920288) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950537) (lf 1008916279371497518) (lf 16711950537) (lf 16711950537)) (node (lf 8255266875) (lf 76971183144972) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838725143) (lf 131954482839580) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 1008900884195442732) (lf 16711622809) (lf 16711622809)) (node (lf 123710025097375) (lf 1062947927477813256) (lf 123710025097375) (lf 123710025097375)) (node (lf 70926889394241) (lf 990876586591518746) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606218076311) (lf 109962706640940) (lf 122606218076311) (lf 122606218076311)) (node (lf 8657575993) (lf 9150296715071022415900) (lf 8657575993) (lf 8657575993)) (node (lf 8121016361) (lf 130849266171955) (lf 8121016361) (lf 8121016361)) (node (lf 3326235) (lf 999907975236206640) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204359) (lf 3514795) (lf 1153043558988234832) (lf 1204359)) (node (lf 92919873962120) (lf 117661167542358) (lf 92919873962120) (lf 92919873962120)) (node (lf 6107619411) (lf 1080962877890134056) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 999873890375729160) (lf 1859763) (lf 1859763))) (node (node (lf 147337511018500) (lf 125357412974692) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466515) (lf 136355549569144) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 1144024268998164538) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 8781541968785162420236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893321) (lf 963857191004717086) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504349) (lf 864793392700719162) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313297) (lf 1071933684510515212) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751809) (lf 1153011673150652452) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 6510092317) (lf 1035935128356700206) (lf 6510092317) (lf 6510092317)) (node (lf 1459212463387459588) (lf 9150359765465805717532) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846282987) (lf 130853897093188) (lf 16846282987) (lf 16846282987)) (node (lf 3211569) (lf 1153051255569743920) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 963886881576763476) (lf 3020201997) (lf 3020201997)) (node (lf 16443482325) (lf 1080959579623637036) (lf 16443482325) (lf 16443482325)) (node (lf 16712114357) (lf 8707863076682223829000) (lf 16712114357) (lf 16712114357))) (node (node (lf 1216014783430770694) (lf 109964250251288) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1515671) (lf 837755302262030364) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 131956429357152) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 738675005847797786) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120407194837147) (lf 783718703467708456) (lf 120407194837147) (lf 120407194837147)) (node (lf 95509714830349899516968988) (lf 126457260146790) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1876069) (lf 135800692539428) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8191246171619522560036) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044227608610) (lf 1026919680415924276) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 647235) (lf 1026930676673052700) (lf 647235) (lf 647235)) (node (lf 132507057627309) (lf 130849266335795) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195197) (lf 129749620490300) (lf 3195197) (lf 3195197)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 129753983254668) (lf 131955758227542) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101255893) (lf 131954818514988) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 738667310071709708) (lf 2039929) (lf 2039929))) (node (node (lf 12147990675) (lf 1144021517937393688) (lf 12147990675) (lf 12147990675)) (node (lf 8120639541) (lf 1144001176435408926) (lf 8120639541) (lf 8120639541)) (node (lf 9298154428528259072156) (lf 9298276029010826690656) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140204578824383) (lf 84667764539418) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6241624093) (lf 1026927928699289640) (lf 6241624093) (lf 6241624093)) (node (lf 12819325103) (lf 136355549151352) (lf 12819325103) (lf 12819325103)) (node (lf 134156258156708) (lf 122053777408048) (lf 134156258156708) (lf 134156258156708)) (node (lf 3326221) (lf 108856349261872) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 1008913531397734458) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794243) (lf 8486529180390187106332) (lf 1794243) (lf 1794243)) (node (lf 13503584176538449985582) (lf 693629112627183624) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3293511) (lf 1153030364848504900) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286727) (lf 3391835) (lf 8707854103567829532742) (lf 286727)) (node (lf 15503515783) (lf 1035935129564659776) (lf 15503515783) (lf 15503515783)) (node (lf 909391) (lf 1080969474288910366) (lf 909391) (lf 909391)) (node (lf 1007699) (lf 1062924286098276360) (lf 1007699) (lf 1007699))) (node (node (lf 110512261177481) (lf 102264246198330) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369121227842879528) (lf 131956697751652) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1117015867253227720) (lf 8264979113515059462196) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980598971) (lf 1071933684510588940) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429659287) (lf 1144021518205829148) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 1144008873016803372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 98415686418444) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 14167680481138641207360) (lf 1153006175592775706) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 999903581552459926) (lf 1026927928967725100) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 900812294920142876) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925227) (lf 108863664209988) (lf 1925227) (lf 1925227)) (node (lf 3293473) (lf 120952453726256) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335435) (lf 3195245) (lf 8781650099156684619868) (lf 1335435)) (node (lf 7181033517) (lf 125357748936804) (lf 7181033517) (lf 7181033517)) (node (lf 14430134419) (lf 9297996775047603634216) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 891787498379329544) (lf 8121131109) (lf 8121131109))) (node (node (lf 112710479126669) (lf 136349106659448) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136882) (lf 139654084452478) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846135515) (lf 131954818678848) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672121417788) (lf 1062926485121794060) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416393353) (lf 1026927928028200990) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 1135009370343440442) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321437) (lf 84665818284058) (lf 15101321437) (lf 15101321437)) (node (lf 141303956250849) (lf 990882084149493796) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1297089473536049180) (lf 1135014320159031342) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12027664488512300269574) (lf 7084387479601361141788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517284) (lf 135802974240838) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3375413) (lf 120952453627964) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3408249) (lf 1155205) (lf 1155205)) (node (lf 7315234829) (lf 1035944475614822484) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 9297969755648862617644) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 693631311650439180) (lf 16443547861) (lf 16443547861))) (node (node (lf 1187980) (lf 1008889888743620632) (lf 1187980) (lf 1187980)) (node (lf 1466519) (lf 1035913685866692636) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 1144039663100477540) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089087) (lf 8191093043734633545754) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539944263818) (lf 837761898996252712) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592287) (lf 139651399680126) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 12012978224) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 990882084149657636) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044227608580) (lf 131953476067380) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 876611) (lf 1135017067730141212) (lf 876611) (lf 876611)) (node (lf 139104127393965) (lf 1071986461069115443) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375425) (lf 1062970465587003452) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3309953) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 1135024766928781398) (lf 7449485359) (lf 7449485359)) (node (lf 15101255881) (lf 9371954890327439704108) (lf 15101255881) (lf 15101255881)) (node (lf 17249018101) (lf 9445471633052583362572) (lf 17249018101) (lf 17249018101))) (node (node (lf 14295670937) (lf 878296495806578716) (lf 14295670937) (lf 14295670937)) (node (lf 3825541145) (lf 837761899331797032) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 1117024664285020260) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099733975230) (lf 1071941381091983386) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 121506572230797) (lf 131954482937896) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 1144050654458658936) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 140746078707760) (lf 7449927751) (lf 7449927751)) (node (lf 3260687) (lf 129749620326448) (lf 3260687) (lf 3260687))) (node (node (lf 8412490009117514285188) (lf 131953878720570) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925259) (lf 1080990364875931676) (lf 1925259) (lf 1925259)) (node (lf 140203907735783) (lf 693629114774667272) (lf 140203907735783) (lf 140203907735783)) (node (lf 3293515) (lf 130849266335812) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3195229) (lf 8781650087062056714310) (lf 548899)) (node (lf 26940786647049) (lf 1116999922857476160) (lf 26940786647049) (lf 26940786647049)) (node (lf 184724396580942) (lf 1144046257351671838) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007267) (lf 891787497708158984) (lf 2007267) (lf 2007267))) (node (node (lf 7379454313395251101828) (lf 13422952587) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466419) (lf 1144039662764933220) (lf 1466419) (lf 1466419)) (node (lf 1117015867253129368) (lf 1080969475765305396) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846250171) (lf 990868890010025996) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429708439) (lf 783713205909569566) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 131953073455150) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371950412022486253726) (lf 76971183071244) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304359002305) (lf 8781650062872800903194) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 2080612377) (lf 1135014320024813612) (lf 2080612377) (lf 2080612377)) (node (lf 17181450424) (lf 8412471988117571960860) (lf 17181450424) (lf 17181450424)) (node (lf 893035) (lf 16576544836) (lf 893035) (lf 893035)) (node (lf 3227941) (lf 140746078945328) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 1342130966965354530) (lf 16107765955) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 51132995625029) (lf 1080987067146305576) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 9445624753240890982408) (lf 8389566549) (lf 8389566549))) (node (node (lf 7527046280383705464964) (lf 139647641542782) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16443154597) (lf 1144050657881211000) (lf 16443154597) (lf 16443154597)) (node (lf 14967070875) (lf 9298167925027583557696) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768221) (lf 8707854071681992327180) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 50031738724379) (lf 131954482855966) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221912093) (lf 1035933477075992640) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752589668572) (lf 891811142845382682) (lf 140752589668572) (lf 140752589668572)) (node (lf 9482770506747171700960) (lf 891802890871013412) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 11208532131) (lf 878307492533633076) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520135) (lf 9150422815860589019164) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639378441399468076) (lf 1062958375723958342) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3359031) (lf 140746078847036) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (node (lf 33538393350157) (lf 1135023667417153620) (lf 33538393350157) (lf 33538393350157)) (node (lf 12618104419007622332438) (lf 900825490133614636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 693631313797922828) (lf 991351) (lf 991351))) (node (node (lf 1812127763) (lf 1035935126880305176) (lf 1812127763) (lf 1812127763)) (node (lf 1368215) (lf 756691608480841758) (lf 1368215) (lf 1368215)) (node (lf 139103322218709) (lf 1144050658216755320) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138711704186634616894) (lf 891797393312710682) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1946378253) (lf 109964250382376) (lf 1946378253) (lf 1946378253)) (node (lf 8523341883) (lf 1144031962760986710) (lf 8523341883) (lf 8523341883)) (node (lf 59930162274341) (lf 108863664209968) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211529) (lf 1153011673150914596) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499043) (lf 1135006071473012788) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679555) (lf 8265105201110486532124) (lf 1679555) (lf 1679555)) (node (lf 9298240007368015970476) (lf 630578719186059272) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3178821) (lf 1153043558988234812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188972293469052934) (lf 107212853870620) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 909359) (lf 1026943873429831776) (lf 909359) (lf 909359)) (node (lf 14430052505) (lf 9372062976718496792620) (lf 14430052505) (lf 14430052505)) (node (lf 2056315) (lf 76971183046668) (lf 2056315) (lf 2056315))) (node (node (lf 954862087519273106) (lf 878307490923020316) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622761) (lf 1026913083681701928) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 1144052859924365436) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841401) (lf 990876586591420442) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 253979) (lf 1135014319756378152) (lf 253979) (lf 253979)) (node (lf 35738356260913) (lf 6198817663272125448220) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407143526599) (lf 12013043772) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490067) (lf 5369266224) (lf 3490067) (lf 3490067))) (node (node (lf 1368103) (lf 1135014320964337722) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 9298275991627431346204) (lf 15906480269) (lf 15906480269)) (node (lf 132507191861423) (lf 738665110243147784) (lf 132507191861423) (lf 132507191861423)) (node (lf 3244369) (lf 1071977664975962180) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 1071977664975962192) (lf 1204357)) (node (lf 92919941079177) (lf 1144021520621748288) (lf 92919941079177) (lf 92919941079177)) (node (lf 22549364817) (lf 8264916056523206393896) (lf 22549364817) (lf 22549364817)) (node (lf 2056419) (lf 1152996279987961864) (lf 2056419) (lf 2056419))) (node (node (lf 1155211) (lf 117660831580246) (lf 1155211) (lf 1155211)) (node (lf 417811) (lf 1135033563021803622) (lf 417811) (lf 417811)) (node (lf 8255152219) (lf 8265006138411358617658) (lf 8255152219) (lf 8255152219)) (node (lf 70926889558125) (lf 891789697402585100) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910025) (lf 864777999202385950) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026797) (lf 109963243552820) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338141) (lf 990868890009886732) (lf 6510338141) (lf 6510338141)) (node (lf 141304358904001) (lf 90165322580004) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6509813785) (lf 109964250431534) (lf 6509813785) (lf 6509813785)) (node (lf 1630403) (lf 9297915703657241051164) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 135804584968260) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 1153042459476590640) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 4094042157) (lf 138551888470140) (lf 4094042157) (lf 4094042157)) (node (lf 1531287650685304900) (lf 1135039058768003112) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7852433461) (lf 1071931485487497224) (lf 7852433461) (lf 7852433461))) (node (node (lf 148437157003270) (lf 878294296514854936) (lf 148437157003270) (lf 148437157003270)) (node (lf 93696104730989123072213014) (lf 756690508969213980) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810525) (lf 1135039060378615872) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 8781650055176219508748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10404369013426366930962) (lf 1144001176099864606) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570810909) (lf 1144019868133081152) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772459235) (lf 98417296932900) (lf 15772459235) (lf 15772459235)) (node (lf 9482770504547611443392) (lf 1062939679261229092) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 29140078370853) (lf 954870335466537012) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 9298023790048298139676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823949) (lf 122057803939920) (lf 132507057823949) (lf 132507057823949)) (node (lf 3522871) (lf 1071965570347876412) (lf 3522871) (lf 3522871)))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 1026938375871692886) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038103) (lf 9150449846254446313516) (lf 14967038103) (lf 14967038103)) (node (lf 2040055) (lf 8781343810401557757964) (lf 2040055) (lf 2040055))) (node (node (lf 1269907) (lf 1116999920173121560) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 963857191340261406) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344076) (lf 9150621006130030886998) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304358887647) (lf 1062934181702926362) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51129237069837) (lf 963877533915988008) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575611) (lf 1135030261064368224) (lf 12953575611) (lf 12953575611)) (node (lf 134156258156770) (lf 120952453488688) (lf 134156258156770) (lf 134156258156770)) (node (lf 3195149) (lf 8707863092075386617892) (lf 3195149) (lf 3195149))) (node (node (lf 125905692598437) (lf 864793392365174842) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695939) (lf 8412724189696705167388) (lf 1695939) (lf 1695939)) (node (lf 69826438324271) (lf 8190984947447971807240) (lf 69826438324271) (lf 69826438324271)) (node (lf 3342661) (lf 990900775847247940) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110510650499207) (lf 107213659177000) (lf 110510650499207) (lf 110510650499207)) (node (lf 15973343398) (lf 131956429316192) (lf 15973343398) (lf 15973343398)) (node (lf 15101239449) (lf 900825490267832366) (lf 15101239449) (lf 15101239449)) (node (lf 8389615675) (lf 1071933684510490636) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 810742500590780460) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 98415417982984) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023808577) (lf 891797393983979546) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 778271) (lf 878300894926897196) (lf 778271) (lf 778271)) (node (lf 4362575921) (lf 7895918118056491204636) (lf 4362575921) (lf 4362575921)) (node (lf 1108012517094375590) (lf 12013142076) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162395) (lf 130849266237488) (lf 3162395) (lf 3162395))) (node (node (lf 11342766243) (lf 954870336271843392) (lf 11342766243) (lf 11342766243)) (node (lf 6376005711) (lf 8264916051025648255006) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762365821102) (lf 8191093033839028895752) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3375445) (lf 1153043558988234820) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 1071965570347958342) (lf 286725)) (node (lf 15503515811) (lf 1026926277485690944) (lf 15503515811) (lf 15503515811)) (node (lf 647239) (lf 900818892124225566) (lf 647239) (lf 647239)) (node (lf 17181843694) (lf 74772159791112) (lf 17181843694) (lf 17181843694))) (node (node (lf 92919001325701) (lf 107214061830190) (lf 92919001325701) (lf 92919001325701)) (node (lf 35737416622121) (lf 1144037459983581280) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101141145) (lf 1144024268192858158) (lf 15101141145) (lf 15101141145)) (node (lf 17114833147) (lf 990868890009960460) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893331) (lf 1116978478823964700) (lf 10268893331) (lf 10268893331)) (node (lf 9150449853405299277976) (lf 131952939237420) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 1153057303420731400) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926620958785) (lf 999883785980477466) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122608365592731) (lf 109964250415148) (lf 122608365592731) (lf 122608365592731)) (node (lf 8657575985) (lf 9371657643955939688476) (lf 8657575985) (lf 8657575985)) (node (lf 8120999977) (lf 140746078781491) (lf 8120999977) (lf 8120999977)) (node (lf 3178785) (lf 1062958370958917680) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3539301) (lf 1071986461069115472) (lf 1335431)) (node (lf 101166412513416) (lf 123158725222496) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430150867) (lf 7084387486198430908456) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 1062924286098440200) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 147337511141389) (lf 126456924602470) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482805) (lf 138554572365948) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 1080987068354265146) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 9445624755439914237964) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416393353) (lf 963877533244899358) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 109963646206010) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321745) (lf 1071933685114978316) (lf 6510321745) (lf 6510321745)) (node (lf 141304224686305) (lf 90164517371940) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6510092313) (lf 131953073414190) (lf 6510092313) (lf 6510092313)) (node (lf 1459221259480481796) (lf 7084333436405832597532) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 135805658841156) (lf 1941613) (lf 1941613)) (node (lf 3244337) (lf 1153052355081388080) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (node (lf 7315234853) (lf 1008922877850550356) (lf 7315234853) (lf 7315234853)) (node (lf 1810645) (lf 6862999537914772619308) (lf 1810645) (lf 1810645)) (node (lf 16980549861) (lf 9445732839631948070920) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731932296) (lf 954870333587488792) (lf 9731932296) (lf 9731932296)) (node (lf 2023609) (lf 864776900026302492) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 1117015866312949856) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606910172) (lf 7305649328194964455450) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 120409073885339) (lf 878297596123529256) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 16107765904) (lf 1564735) (lf 1564735)) (node (lf 6778806341) (lf 1112510065246175268) (lf 6778806341) (lf 6778806341)) (node (lf 3252619) (lf 8707755005684329529380) (lf 3252619) (lf 3252619))) (node (node (lf 88255274378863047984037892) (lf 1026927929504596020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 745551) (lf 1035937875927810076) (lf 745551) (lf 745551)) (node (lf 139104127590605) (lf 140754065293392) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309885) (lf 130849266335804) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 129753983254668) (lf 1117010364661170262) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430150857) (lf 8265105209906579554348) (lf 14430150857) (lf 14430150857)) (node (lf 8658034805) (lf 8117306059743079727116) (lf 8658034805) (lf 8658034805))) (node (node (lf 12147990681) (lf 878288799225069596) (lf 12147990681) (lf 12147990681)) (node (lf 4362543145) (lf 774711504548495400) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976408625308) (lf 9372063005305799114848) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140203773386943) (lf 990876586591354906) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 51131384569869) (lf 1035920282600914984) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 138554572406908) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 135804584968240) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 5369200688) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436549) (lf 1026927929907249210) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925315) (lf 1080989265364287516) (lf 1925315) (lf 1925315)) (node (lf 110621361574202983892762670) (lf 693629113432489992) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3162443) (lf 120952453726276) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 8781641079862801956934) (lf 548871)) (node (lf 8486285992611741450374) (lf 131954281373760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972615) (lf 131954818400286) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 1071931485487235080) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 110512261243017) (lf 107214867136570) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369129474381430828) (lf 1117018065000661092) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1008923978503880856) (lf 9297996781644673400884) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114816747) (lf 1152998479011217420) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546515) (lf 756691608145297438) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610971) (lf 864786795630952494) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918371161194654) (lf 76973800390668) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002361) (lf 8191345245313766752282) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122058542669978) (lf 1035935128222482476) (lf 122058542669978) (lf 122058542669978)) (node (lf 140750441922744) (lf 7822176177757792567324) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449976939) (lf 135802974158916) (lf 7449976939) (lf 7449976939)) (node (lf 3326241) (lf 122052099571760) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597579) (lf 3244397) (lf 9445732885811436437596) (lf 1597579)) (node (lf 1342104577880981538) (lf 126457260105830) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14698569875) (lf 8265006128515753967656) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 8117459179931387346952) (lf 8121131093) (lf 8121131093))) (node (node (lf 112711552868493) (lf 136352529252472) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716797751741530148) (lf 1135043454868357240) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853147) (lf 1144024269400817728) (lf 14832853147) (lf 14832853147)) (node (lf 114852565098911132447113276) (lf 1071933684510752780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 1035914785042776094) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 109964048859200) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490653) (lf 98416625844250) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956250817) (lf 999889283538452516) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1297089473536032792) (lf 1144021519413788718) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12027736546106338197510) (lf 900822190524940316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639370194860933164) (lf 990900781685899334) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391797) (lf 122052099473468) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 131955624009812) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232641470535) (lf 7084387488397454164012) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547829) (lf 693631312455745548) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187976) (lf 1008913529116033048) (lf 1187976) (lf 1187976)) (node (lf 1564839) (lf 131951865495580) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 131956832010342) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023726687) (lf 8781388854094412939290) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8043618171440365453450) (lf 864783496760524840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523358271) (lf 1008922874427998292) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 7986446384) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 999889283538616356) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552483) (lf 131954483036212) (lf 95119098552483) (lf 95119098552483)) (node (lf 876635) (lf 1144024266984898588) (lf 876635) (lf 876635)) (node (lf 9298240007368016167116) (lf 6051162634893771505672) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3440961) (lf 1071977664975962172) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061028098481635332) (lf 83572548526104) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449485359) (lf 1144031962425442390) (lf 7449485359) (lf 7449485359)) (node (lf 16711950551) (lf 8486529189186280128556) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 76969840869388) (lf 16712114361) (lf 16712114361))) (node (node (lf 14295670941) (lf 878300893853155356) (lf 14295670941) (lf 14295670941)) (node (lf 8120639529) (lf 864783497096069160) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 1117024664419237990) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881518900173848766) (lf 1153006175592611866) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14832345229) (lf 1116985075893731368) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 1144052853481914492) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 140749501890608) (lf 7449927719) (lf 7449927719)) (node (lf 3293455) (lf 130849266171952) (lf 3293455) (lf 3293455))) (node (node (lf 8412526037914533249156) (lf 131954483085370) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8634058124478226382986) (lf 9150620974244193681436) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507192058031) (lf 8707556831907562078216) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342667) (lf 140746078945348) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9445732873716808532038) (lf 9518817198302440767492)) (node (lf 3288670245) (lf 1135012668542779456) (lf 3288670245) (lf 3288670245)) (node (lf 184724396580942) (lf 6862963506918730334248) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007251) (lf 74772159889416) (lf 2007251) (lf 2007251))) (node (node (lf 7379454317793297612932) (lf 13423370384) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 434227) (lf 131956831969382) (lf 434227) (lf 434227)) (node (lf 1117015867118911640) (lf 9298023803242437673012) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16846119099) (lf 999876089398984716) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 878297595452440606) (lf 14429642887) (lf 14429642887)) (node (lf 137451504287898) (lf 1135002773273673774) (lf 137451504287898) (lf 137451504287898)) (node (lf 1843297) (lf 98415686582284) (lf 1843297) (lf 1843297)) (node (lf 141304358969585) (lf 90163980402724) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 4362330141) (lf 1144021519279570988) (lf 4362330141) (lf 4362330141)) (node (lf 1597507) (lf 8486258964412544385052) (lf 1597507) (lf 1597507)) (node (lf 909419) (lf 120952453627955) (lf 909419) (lf 909419)) (node (lf 3309861) (lf 999920069864292400) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966965370914) (lf 136352864755832) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 64327672045637) (lf 1080989266169593896) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566517) (lf 990866690986868744) (lf 8389566517) (lf 8389566517))) (node (node (lf 7527046286980976582794) (lf 139651064135806) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1098979476296319140) (lf 1144052853146370172) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569883) (lf 9371954901322555981888) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180253) (lf 8781641047976964751372) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10404224882845128286226) (lf 1116979578335592478) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311917) (lf 131954281414720) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 1112497969947000858) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171700928) (lf 90165322743844) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 15235063971) (lf 109963243511860) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093634) (lf 8265006121918684200988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091627) (lf 1153057307581481030) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408183) (lf 108857020432444) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 1008923973604081750) (lf 59927477755949) (lf 59927477755949)) (node (lf 14967038163) (lf 8265006130714777223212) (lf 14967038163) (lf 14967038163)) (node (lf 1040503) (lf 8117261023746805940236) (lf 1040503) (lf 1040503))) (node (node (lf 5570256915) (lf 131951597019160) (lf 5570256915) (lf 5570256915)) (node (lf 2023591) (lf 783713206245113886) (lf 2023591) (lf 2023591)) (node (lf 123709890928797) (lf 1144052857240010876) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138711701987074490430) (lf 84667764441114) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 4093878299) (lf 954855489308098600) (lf 4093878299) (lf 4093878299)) (node (lf 4228243487) (lf 1026943870007279712) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076771388835266596) (lf 5369126960) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227913) (lf 8191345250811324891172) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436579) (lf 1135014320561684532) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794253) (lf 8412679153700431380508) (lf 1794253) (lf 1794253)) (node (lf 9298226494919463764140) (lf 7305541231908302716936) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3195205) (lf 1153051255569743932) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188972293469052932) (lf 86871083409438) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7449600047) (lf 1035951068926492768) (lf 7449600047) (lf 7449600047)) (node (lf 16711868569) (lf 9372080991117006307372) (lf 16711868569) (lf 16711868569)) (node (lf 8523849851) (lf 990868890009862156) (lf 8523849851) (lf 8523849851))) (node (node (lf 954862087250788484) (lf 109961632899100) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416622745) (lf 131952670801960) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 129754385539180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841377) (lf 999883785980379162) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6375596059) (lf 1144006673658003496) (lf 6375596059) (lf 6375596059)) (node (lf 8657575999) (lf 6346391615862070296604) (lf 8657575999) (lf 8657575999)) (node (lf 131407143297191) (lf 16576446524) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375385) (lf 120952453627952) (lf 3375385) (lf 3375385))) (node (node (lf 3154452519) (lf 1144021520219095098) (lf 3154452519) (lf 3154452519)) (node (lf 129757137707148) (lf 6420241643651337650206) (lf 129757137707148) (lf 129757137707148)) (node (lf 9372026984762366017742) (lf 7305649318299359805448) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3260753) (lf 1153042459476590660) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1153042459476590672) (lf 1335429)) (node (lf 101716168319113) (lf 116561655455828) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839167571) (lf 8412490009113151242280) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 891787497708224520) (lf 2056403) (lf 2056403))) (node (node (lf 1269899) (lf 123154967126112) (lf 1269899) (lf 1269899)) (node (lf 1482931) (lf 1144040758518464614) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 1080969476167958586) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492573) (lf 8117459182130410602508) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1261038683667218440) (lf 878307491057238046) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35738222026781) (lf 1008905282241953844) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329681) (lf 990868891822161932) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358772929) (lf 990882084149395492) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6510092319) (lf 1008913530592428078) (lf 6510092319) (lf 6510092319)) (node (lf 1728707) (lf 7084324429206577840156) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 129754385449028) (lf 15906726115) (lf 15906726115)) (node (lf 3309867) (lf 1062971565098647600) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 3288702989) (lf 139651399639166) (lf 3288702989) (lf 3288702989)) (node (lf 1531287651155091524) (lf 7084333445201925619756) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16980582645) (lf 8191345235418162102280) (lf 16980582645) (lf 16980582645))) (node (node (lf 148439304486918) (lf 864774700667502616) (lf 148439304486918) (lf 148439304486918)) (node (lf 1515699) (lf 774704907478728732) (lf 1515699) (lf 1515699)) (node (lf 68725718605909) (lf 1144046259633373248) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527069) (lf 9445804899425009385484) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10404369013426501148690) (lf 1144021518340046878) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570745373) (lf 116561655496788) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772475619) (lf 98417297031204) (lf 15772475619) (lf 15772475619)) (node (lf 9482761497348356702400) (lf 1071946878650187812) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 55528357437477) (lf 963877534721294388) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 9371810766343270563868) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057823917) (lf 129749620490291) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359035) (lf 1153030364848504892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 11611177100) (lf 1035945571368353878) (lf 11611177100) (lf 11611177100)) (node (lf 14430036119) (lf 9298023798844391161900) (lf 14430036119) (lf 14430036119)) (node (lf 2089207) (lf 738667307924226060) (lf 2089207) (lf 2089207))) (node (node (lf 1728659) (lf 1134990678310223896) (lf 1728659) (lf 1728659)) (node (lf 4362543157) (lf 1008893187614048286) (lf 4362543157) (lf 4362543157)) (node (lf 8265136760400524181660) (lf 1117024664016584800) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304358887615) (lf 1071941381091885082) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 51131384569883) (lf 1008898684836642856) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575599) (lf 1144037460319125600) (lf 12953575599) (lf 12953575599)) (node (lf 129757741858980) (lf 120958292295728) (lf 129757741858980) (lf 129757741858980)) (node (lf 3244301) (lf 8781650068370359042084) (lf 3244301) (lf 3244301))) (node (node (lf 125906229469349) (lf 878307492936286266) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794255) (lf 1080987066340999196) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 8707493781512778776584) (lf 69826438291503) (lf 69826438291503)) (node (lf 3162439) (lf 999907975236206660) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92919001325703) (lf 94567664803884) (lf 92919001325703) (lf 92919001325703)) (node (lf 15973466287) (lf 1117015862219309152) (lf 15973466287) (lf 15973466287)) (node (lf 16711852233) (lf 8265006131814288850990) (lf 16711852233) (lf 16711852233)) (node (lf 8523833451) (lf 1152998479011119116) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080579607) (lf 1026927927893983260) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 837764098355052588) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 74772159815688) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023611969) (lf 8191246166121964421146) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 2080595991) (lf 878304193461829676) (lf 2080595991) (lf 2080595991)) (node (lf 70922862567473) (lf 8264852999531353325596) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870067985174806694) (lf 7986610236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195163) (lf 140746078847024) (lf 3195163) (lf 3195163))) (node (node (lf 11745435815) (lf 963875882702389312) (lf 11745435815) (lf 11745435815)) (node (lf 7449747535) (lf 8412490003615593103390) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762097385646) (lf 8781388844198808289288) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3391829) (lf 1071986461069115460) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 1153030364848586822) (lf 548869)) (node (lf 11745419399) (lf 1026927930309902400) (lf 11745419399) (lf 11745419399)) (node (lf 7449862223) (lf 900822190659158046) (lf 7449862223) (lf 7449862223)) (node (lf 17181843692) (lf 990866690986606600) (lf 17181843692) (lf 17181843692))) (node (node (lf 92919001391241) (lf 98965711314996) (lf 92919001391241) (lf 92919001391241)) (node (lf 35737416605737) (lf 1144037463741677664) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950489) (lf 1144046258425413678) (lf 16711950489) (lf 16711950489)) (node (lf 16980599019) (lf 999876089398919180) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671562903) (lf 1116999920441557020) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 1116987275252531244) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 98415686320140) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680482238421467232) (lf 1062934181703188506) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 104464276209814) (lf 954870334929666092) (lf 104464276209814) (lf 104464276209814)) (node (lf 96718788228421268288241712) (lf 6346436651858344083484) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 197920146898984) (lf 140746079264828) (lf 197920146898984) (lf 197920146898984)) (node (lf 3211553) (lf 1071965570347876400) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3309929) (lf 1153052355081388112) (lf 1597575)) (node (lf 101166412497032) (lf 123158725681248) (lf 101166412497032) (lf 101166412497032)) (node (lf 14698586323) (lf 8264979106917989695528) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 1071931485487398920) (lf 2007157) (lf 2007157))) (node (node (lf 1206988891270258692) (lf 16107307147) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11363464596172608782372) (lf 138554572824700) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14967087323) (lf 9298167921729048674362) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419772) (lf 990868890010124300) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253513) (lf 1008893187278503966) (lf 1253513) (lf 1253513)) (node (lf 33539064438813) (lf 1008908580776837178) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838173) (lf 1153057303689166860) (lf 8657838173) (lf 8657838173)) (node (lf 141304224686273) (lf 891802890870947876) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1297071879068287000) (lf 131954482987054) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 11953940565910645915652) (lf 900815593455075356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792478821) (lf 108857020432435) (lf 68726792478821) (lf 68726792478821)) (node (lf 3309873) (lf 108856349327420) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 4094009357) (lf 1026937276360065108) (lf 4094009357) (lf 4094009357)) (node (lf 2007253) (lf 7084360466799689891884) (lf 2007253) (lf 2007253)) (node (lf 16980549845) (lf 8781713103371979554824) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731932296) (lf 963853892469833752) (lf 9731932296) (lf 9731932296)) (node (lf 1564851) (lf 1008892088102420508) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 1144037464077221984) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703836) (lf 738675006653104154) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6862900449933387776138) (lf 810740301231980584) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 136352864796792) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520133) (lf 1112511164757819428) (lf 59930162520133) (lf 59930162520133)) (node (lf 3318163) (lf 8781541981979301953572) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414891845003001860) (lf 1035926879670681652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 876623) (lf 131954818383900) (lf 876623) (lf 876623)) (node (lf 139104127590573) (lf 1071977664975962163) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326269) (lf 140746078945340) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 16711868629) (lf 9371909854331165917228) (lf 16711868629) (lf 16711868629)) (node (lf 8658034745) (lf 8191093036038052151308) (lf 8658034745) (lf 8658034745))) (node (node (lf 14295474329) (lf 756690508633669660) (lf 14295474329) (lf 14295474329)) (node (lf 4362543129) (lf 783718703803252776) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 9372081019704308629600) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 999883785980313626) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10537361549) (lf 1035935127954047016) (lf 10537361549) (lf 10537361549)) (node (lf 17114325179) (lf 139654084034686) (lf 17114325179) (lf 17114325179)) (node (lf 7449927779) (lf 129754385449008) (lf 7449927779) (lf 7449927779)) (node (lf 3211535) (lf 120952453562416) (lf 3211535) (lf 3211535))) (node (node (lf 6641602578041397330052) (lf 1035930178205564986) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925339) (lf 9150611967044938924060) (lf 1925339) (lf 1925339)) (node (lf 132507192090855) (lf 693629113969360904) (lf 132507192090855) (lf 132507192090855)) (node (lf 3195211) (lf 122052099571780) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 9445723866517553774662) (lf 286739)) (node (lf 1384489) (lf 131954483134528) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 1144024267119116318) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 1152996279987863560) (lf 2023669) (lf 2023669))) (node (node (lf 6198790635083801870468) (lf 105562781081664) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1369129474381430824) (lf 1135032463510175844) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1117015867253227672) (lf 900825490670485556) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816731) (lf 891789696731480076) (lf 17114816731) (lf 17114816731))) (node (node (lf 14429642899) (lf 878294296917508126) (lf 14429642899) (lf 14429642899)) (node (lf 104466155454618) (lf 109962840899630) (lf 104466155454618) (lf 104466155454618)) (node (lf 9371954918371161129118) (lf 135799081762828) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304359002353) (lf 8707854079378573721626) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 122058542669974) (lf 131954482970668) (lf 122058542669974) (lf 122058542669974)) (node (lf 17181450430) (lf 7895963154052764991516) (lf 17181450430) (lf 17181450430)) (node (lf 7315742819) (lf 12013142084) (lf 7315742819) (lf 7315742819)) (node (lf 3178789) (lf 129749620490288) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3309933) (lf 9445795937305731367006) (lf 1335443)) (node (lf 1342130966160048162) (lf 126457260564582) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8043744303020015894674) (lf 1080969474959999016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 8707754990291166740488) (lf 8121131061) (lf 8121131061))) (node (node (lf 6346382602072256233604) (lf 138548129915004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416622757) (lf 1135043458626453624) (lf 12416622757) (lf 12416622757)) (node (lf 14967070931) (lf 1080987068756918336) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792886373586534460) (lf 1152998479011381260) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 32437673631771) (lf 1035935127282958366) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221977629) (lf 1008911879311720512) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821471) (lf 98416625942554) (lf 17248821471) (lf 17248821471)) (node (lf 141303956119745) (lf 1071946878650122276) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1335331) (lf 878304193998700596) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 8264979100320919928860) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399517228) (lf 1112510067527876678) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3506485) (lf 129749620391996) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 1117009265149542484) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 8264979109117012951084) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443416757) (lf 693631312992616460) (lf 16443416757) (lf 16443416757))) (node (node (lf 9731932296) (lf 1026927927625547800) (lf 9731932296) (lf 9731932296)) (node (lf 1564823) (lf 1116978479159509020) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 1144040762612105318) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138711704186634747998) (lf 84666422263834) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8043618172539877081226) (lf 878307491728326696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 1135023663994601556) (lf 4228341807) (lf 4228341807)) (node (lf 6778560549) (lf 12013043760) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 1062939679261327396) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063587) (lf 1116991672963498036) (lf 99517145063587) (lf 99517145063587)) (node (lf 1486246157188972610) (lf 8412670146501176623132) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9298240007368016167084) (lf 630578717843881992) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522881) (lf 1153042459476590652) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188963496369373188) (lf 107212585435160) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 385063) (lf 1144031966183538774) (lf 385063) (lf 385063)) (node (lf 15101255833) (lf 9150611975841031946284) (lf 15101255833) (lf 15101255833)) (node (lf 17249018041) (lf 76970377740300) (lf 17249018041) (lf 17249018041))) (node (node (lf 810733705035399300) (lf 878304192388087836) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8120639513) (lf 109962438246440) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451359) (lf 1135043461646352504) (lf 69825364451359) (lf 69825364451359)) (node (lf 9408965512754617893054) (lf 891797393312874522) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 120956816408716) (lf 1116999921246863400) (lf 120956816408716) (lf 120956816408716)) (node (lf 9371810785588751483038) (lf 1144024266716463128) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6912794663) (lf 140746079264816) (lf 6912794663) (lf 6912794663)) (node (lf 3326223) (lf 140746078781488) (lf 3326223) (lf 3326223))) (node (node (lf 8412526040113556504708) (lf 1116994971498381370) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906611405) (lf 9298194926834138529820) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735759) (lf 738665108900970504) (lf 140203907735759) (lf 140203907735759)) (node (lf 3178833) (lf 999920069864292420) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 999920069864292432) (lf 1106053)) (node (lf 2751766537) (lf 1135014321366990912) (lf 2751766537) (lf 2751766537)) (node (lf 22549241934) (lf 7084324435803647606824) (lf 22549241934) (lf 22549241934)) (node (lf 2007219) (lf 1062924286098374664) (lf 2007219) (lf 2007219))) (node (node (lf 7379454317793767399558) (lf 116561319952468) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 483379) (lf 1117019164512288870) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 1144024268595511348) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 1062926485121695756) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7895918115861830975622) (lf 878300893987373086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078618) (lf 837768496401563700) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051153) (lf 76973800554508) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358969537) (lf 90164517273636) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6509813789) (lf 837765197531136046) (lf 6509813789) (lf 6509813789)) (node (lf 565315) (lf 1080956280014962716) (lf 565315) (lf 565315)) (node (lf 876643) (lf 120958292295748) (lf 876643) (lf 876643)) (node (lf 3162411) (lf 1062970465587003440) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 136352865214584) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879364) (lf 1080990365681238056) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852564565) (lf 999873890375827464) (lf 7852564565) (lf 7852564565))) (node (node (lf 7527046286980775231620) (lf 878287699444989976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 466967) (lf 1144052856904466556) (lf 466967) (lf 466967)) (node (lf 16846119067) (lf 9298185939426093072448) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719085) (lf 9445723834631716569100) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10404368998033204142098) (lf 1116999920575774750) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311901) (lf 1116998270368809024) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181475939) (lf 98416626106394) (lf 7181475939) (lf 7181475939)) (node (lf 9482770506747171569856) (lf 990882084149559332) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1017911383462019235) (lf 109964250480692) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7896134315035445444742) (lf 8412580074508629049372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127639781) (lf 120952453726259) (lf 139104127639781) (lf 139104127639781)) (node (lf 3424567) (lf 990900775847247932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 59926672416781) (lf 1008923977362178134) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134471) (lf 8486367059599694495788) (lf 14430134471) (lf 14430134471)) (node (lf 974951) (lf 8191048000041778364428) (lf 974951) (lf 974951))) (node (node (lf 10109185075051814371347) (lf 131954482806808) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 2023575) (lf 810734804009386014) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 1080987070099095636) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358985967) (lf 990876586591256602) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6241361947) (lf 954870334661230632) (lf 6241361947) (lf 6241361947)) (node (lf 8523341871) (lf 131956428898400) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 12013142064) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326217) (lf 8781641061171104284708) (lf 3326217) (lf 3326217))) (node (node (lf 99517413531813) (lf 1144013270727770164) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925325) (lf 9150548916650155622428) (lf 1925325) (lf 1925325)) (node (lf 9298240007367613317292) (lf 630578719991365640) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3227973) (lf 1153052355081388092) (lf 3227973) (lf 3227973)))) (node (node (node (lf 84122371432583) (lf 107212988088350) (lf 84122371432583) (lf 84122371432583)) (node (lf 12752117926) (lf 1035951072684589152) (lf 12752117926) (lf 12752117926)) (node (lf 15101239497) (lf 7084360467899201519662) (lf 15101239497) (lf 15101239497)) (node (lf 8389615723) (lf 999876089398820876) (lf 8389615723) (lf 8389615723))) (node (node (lf 954862087519223940) (lf 109964250284060) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711622837) (lf 1134999474738790440) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 806234502379896840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841345) (lf 1062934181703090202) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 253975) (lf 1144021519011135528) (lf 253975) (lf 253975)) (node (lf 35738222010417) (lf 6420178592157042720796) (lf 35738222010417) (lf 35738222010417)) (node (lf 1108016365720846534) (lf 108863664209980) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408153) (lf 122052099473456) (lf 3408153) (lf 3408153))) (node (node (lf 6912548903) (lf 109964048818240) (lf 6912548903) (lf 6912548903)) (node (lf 1695823) (lf 7084324430306089467934) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017710) (lf 738665111048454152) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3293521) (lf 1062971565098647620) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1062971565098647632) (lf 1597573)) (node (lf 828755251310133384) (lf 116561655914580) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6107603027) (lf 1080958479843557416) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 74772159954952) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 123158389719136) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 1144040762276560998) (lf 1532083) (lf 1532083)) (node (lf 6376087635) (lf 9298023806540972556346) (lf 6376087635) (lf 6376087635)) (node (lf 70926889492541) (lf 8191246158425383026700) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10268893321) (lf 109961767116830) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 131953476108340) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338129) (lf 1112510063635562508) (lf 6510338129) (lf 6510338129)) (node (lf 141304224751857) (lf 999889283538354212) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 4362313753) (lf 1026927929101942830) (lf 4362313753) (lf 4362313753)) (node (lf 1859779) (lf 900814493943431196) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 135805524607044) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 1071978764487606320) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 7315267629) (lf 139651399532611) (lf 7315267629) (lf 7315267629)) (node (lf 14832804051) (lf 900815594528817196) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 8707854069482969071624) (lf 16712114405) (lf 16712114405))) (node (node (lf 148439304617990) (lf 878307490654584856) (lf 148439304617990) (lf 148439304617990)) (node (lf 1564857) (lf 783712106733486108) (lf 1564857) (lf 1564857)) (node (lf 51133398294557) (lf 1144030867007455316) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 738675004505620506) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87421711769747) (lf 774711504212951080) (lf 87421711769747) (lf 87421711769747)) (node (lf 95507501207548606221221916) (lf 123158725263456) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15504007331) (lf 90165322604580) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 891802891542118436) (lf 3162371) (lf 3162371))) (node (node (lf 55528894308389) (lf 1008905281906409524) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512009) (lf 954873082634993692) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091597) (lf 129754385449040) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440955) (lf 120952453726268) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 15839109284) (lf 1035945575126450262) (lf 15839109284) (lf 15839109284)) (node (lf 122609976631495) (lf 9371810775139363586092) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 738667309266403340) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 1135014318682636312) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 1026907586123563038) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811344028) (lf 1135039062526099552) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304358756543) (lf 1153006175592513562) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4093878285) (lf 1008913530189774888) (lf 4093878285) (lf 4093878285)) (node (lf 12953575583) (lf 131956697333860) (lf 12953575583) (lf 12953575583)) (node (lf 134155788370084) (lf 122052099334192) (lf 134155788370084) (lf 134155788370084)) (node (lf 3260685) (lf 9445732855025110859812) (lf 3260685) (lf 3260685))) (node (node (lf 125905424130181) (lf 109964250529850) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925327) (lf 9150593952646429409308) (lf 1925327) (lf 1925327)) (node (lf 13503584176538450182222) (lf 8781280757807751200776) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3211591) (lf 1062958370958917700) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110511187370119) (lf 107213927612460) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635823270) (lf 1117015865977405536) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295834777) (lf 8412580084404233699374) (lf 14295834777) (lf 14295834777)) (node (lf 8523833435) (lf 76970377838604) (lf 8523833435) (lf 8523833435))) (node (node (lf 5838675991) (lf 1035913685531148316) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 864785696119324716) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 98415418146824) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889590881) (lf 8707755000186771390490) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 4228112411) (lf 864785695783780396) (lf 4228112411) (lf 4228112411)) (node (lf 8657575997) (lf 8412426952121298173980) (lf 8657575997) (lf 8657575997)) (node (lf 8121016421) (lf 16576544828) (lf 8121016421) (lf 8121016421)) (node (lf 3277083) (lf 108857020432432) (lf 3277083) (lf 3277083))) (node (node (lf 11342766215) (lf 963877535526600768) (lf 11342766215) (lf 11342766215)) (node (lf 663631) (lf 1080958479172468766) (lf 663631) (lf 663631)) (node (lf 9372022478413690945710) (lf 9445471630853560107016) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3490133) (lf 990900775847329862) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p31911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249a428c705117a2864463819b12351de63bc8850a14b1be437d8a00955b17c413d4a658452250a4ebc09d053e275a52cc5bd03d926c6853884a9183230454087011401230637f8705142903ee07d89b11182111452c48c19182026c09390bc949f041c1b68186942300a400c844501ed06361af818683130624167818c936342c446080fb142200a400c89b101dd28d632e90c6942303ec04e809b02de00a400c80f693a71d6c4e1c8570f0d236632285b90ab6186c35f48c786da270a07dc8c1214a241451a88c7149e03ec04d80e511b20bac86784bb13a611ac26b8a65155a107407f863308721ff43a48777023a01ac85e49d394fa274c0d28a1093a729f4178838d06be274a867c8c1214a42c448250c58c921b0a85dc6850d8542c604e809b02dd1f3e3a687cea14b230451a88c7149e0fa41ec809d013600a400c815101e2121453e84dd0986429472a815f1dc942960a981551d092a861b0839094ab14e42ad48c79182231c23b8a3493af0d6c18749d3833624d24e1c09d022642c24dfc2f10c9e0a7401580191385231e4608aa1118229f4327829d0056006446382f1137e2ac437a8aad13870ad422286c50b7217040f549bf86c241f2463ca11118e23644d8c47f1469231e0d28a7c9183230451288c708fa26d2463ca251182231c225865b01f60fa41f0809d214a26fc4e1863f0ce20afc16182fd1362295437e90bb13ad270e51289bf089600b401483e9085e196c1f5802b1386274c33882bd057e0bf44d88a550dfa272c4eb86850c4a1ba42f5854093a7196c308863d14aa274c37a89cb13ae0d8437485eb0b02271a852ca25090626d251cc65b0c7e43341608670944b196c32182f70ce1230632d802900320a9446086710c82258407d88c70cb6230433886270c7e18f43208a25214a1844225865b219e122451c86f5147a0d8486250cf854a2962512c019054a00a48678a24a14b0b7c14a865921a243545388a81037e0cc415487ad0e921ddc5128489214a03fc08e8375042143568688703034a42942448a38a1a721743bb50d180320a9401489f7219f122407a48c1854a00a400c83031182432e23e80f4907b1d3c41e860ca1771a1485d86eaa16f429c3bb48c186060bf485b847921962302866c5390af5432e4fb81a5144942de00c8303054a00a407a50a790ba1eb2829c2c3057e02740c34a6d8d221baa108c2df052a085c1089055055929a63a787b3057525b623c80f4918f196c4b688c70ce12966014801901e929564e98703136125b632180190c8200a44b6847501e927f601580210dd21bac2f885eb08b642da4b6c63f0c7a184432d80fb14b229a44b68a550e061bd44fe8a6114da0d842c086e90bd629724b6c6410c8600640148961890e03d2463c2fd06062584233847913fa231c0d28a5492c300a400c82f7060603d207dc96d0cb6432c4ae80fb129a429c31e86710606069445c43178576414c3ba40fba19625744b4865b013a00ac01082fd0ce2184430b86270c7e18f4320864312c225c44aa89470dea0a544ba83610dd61ba418b84e70be217ac4a58965041a19ec32b853505b203ec22d8959083a416e82d903ca197008400c8487090621e404a90c0a19318f433850c786c21a14862d0bf0dd5430e3428624a183026c06350bf87d20f8404e802d0056008400c850b2116061a85ec0c7115542ee0c3850aa173045c16c50b7841a0b6285ac09d013600a400c90b382de03c23bcc74b0ef142c62838190a0730a7c81c50af853e19743488624a15b0a7415a50ab813600ac00c90a984c207aa853c971129a1c0c4ae50a59196237438188bca147049c04a50a1955a2ac437b8a10a13f026c065509d8496164c2d74cf190c6200213ec6850dd109ee13d82cd04f91b2625681488d8b1b2430886c499df0a7c34583148ac70a7c187455d8c8e1b1a1c9c55d0c26158a1c7c393057e0e3a65cccb919de1bdc678509b8c96156a38ec71d06c21baa17fc2ff0449426604d804b0161209e22c83b68e8f1d1c41350978136096c1f9804d016542564169093908e1f5a848c2f9044a0b341c5508f87e2012c0b680b087730e6c1dc508d956229f437e8a10844f0a8c086903a8447088c1608226a117041c082850b07d200d2516c9510b0628b2844c03f049e421e051908585161d6c42b87a2a10721543cb5081872e152401e83a48e8b028c3ae87450fae0e9283fc5490b5941f6178838ca0f7029426690798ebe205641b8814a0ef0e5c2a98043074941d610282030bf141ce01d821700e11e763a3879ca0e31f643cac81f0f2941be25786248f33215c3cc506d84da02fa835c0bf2087410c3cc506989660fb2833c05500e141962ca826b045d418e02182150a9e0712830c09301220bfc110505f85f60e4282ec45120b71834401905990ba20fa3eec8550fb9415e2c985aca0ab0aec3d5905390c61eca828c79710aa1d62827c05b017d1c461b686850e21413605f904b878e08ba824c759208f21543b2477b90aa1dea822c77d2087215c3b35041905e207c3b04793908e1e4a81fc4c10c661aa281ec41d08a11c4632e85050e221baa81dc65f04020b6281cc367206f1a4418941df83a2077c01a4ced841215f261ccced0b0230e281ac46102161252819c0a904c9336e32b865919b540c616e8319070d07660e681d90069) (ReplayFast.packedGroup 6 0x276e04e8edf0136054c73e47d590ae1f524bac96910ea02744ba49cfa12a0e924b4c09d12d1271e06588749373027484f89b9111e26fe1af83910586061a4dcd09f013a062476f83e907c225542848113030e0d9444583091edd26d63bd87589343268405049a5888a13724d0c3a313071d8c3e487da92eb0da413b82d3030d25c63f088470ed125a60b98ede92cb206442a87ee92bb101402d80a512b3412405e4955813a00b4015801900420f844a881890a0e0db40c3908b113a0694436495190ea067444e494d90ea06644364947824e02423dec8630f79237654081a511b924fe0fe8277057e08823a5c36904ed118e231874b0136032c1c78947127e12144494947813a062429984d7032b21c40ca887488c71d2c26985330e96134c32390bb01f61d2c23183e112460fa42899053128d252e44788ab0df622ca4a3c09b019622ac45986fb1002223a49ac2010af51eb61ae89348e931d243d688d49287040c20e8452927f14ac85a493583fa09da498c65b219124b622c850a91ff10fc312480186be0e423a7c12709251d2e3a78a2501f61d3c32488010d0a22f43a586c3088a125404d88ff011603123a7c0fb0e9e248e32d83012191247e1b585f891830b3415f82248e9f200407d88bd0e9e230404d80c511ff22ac44e8705111d23060148019024e03d245ec2f9154120061c788bd21191d3e04e809b0e9e13640b7474f8c8e027467788010e9e03ec460908d0ce3196c1808670918303ec17c88c111e3196c33848c185f20fa41f0809d14fa27bc4e7890515620c8c1c5835f126a143c276812f1dcd2006323838f117a1d3e3428a110d851d2e1f483d90c921b0c1a8c0e501d613721a7c8c7100103ee07d88f10e0a1be43a7874b069e230447f835112ea160c2c28a9d152214e448cc645121b16e42ad48ff955228c42398a349183230445e48f1871e03ec3a5895d0e9e22f43428a790cba160c2c28a75218e29c2460ca0d0d0a281245ed0a515091d3e07d874b11821d3c85e474b869e03ec3a588bc8f630d9c4b4474b88de121423d80e50e9618b431789b88e97254447889b5143a0a5404e809b02de12ec3d882ad0f5e1d2c3ff8439083a28823d8c09b037206ec0df8a31130628a42de826285570a5440482ab0e9b1d343d848f185da0b8c4a348d5852a0aaa45ec34f090a23d41a7838f024e235445e48e18cba1a1437348d58136031c0cac195111d22f61a780fb090a049c45e90c110ea141451e86fb13ed22f604e8189123d22e6425885190ba1ff23a7c34f06a304a4550434f81f60d3c1a8874f156a1c041c78a188ef31de408e474f81f60d4437d86f3071e28521a8c85106a21d3c3d9c4d721611d3e014801901e10d461a8885109a642c423b8a31005200644df80ee8e3b197c8664351869e214407d8351216a11dc38e86fb14791c7623b89f686a3027429584d703120d4437d88e1033224ea1a8c09d031223c445e819312350d3e42880fb0cba0d44342834f0f6614ac26b89cb0e3a24c43a788f1032622f23d9c0fb10a20d441a7809b0042006445380c7140202523a7c19911a90d3e49689cb0d0a19741a7852b09ae1b9c2f588b90f661d3c0cc819311e123462c188fe9173243445c434f869e18143728532869f24b44e586850cba25a437486eb0bd617c427384fd11a20bbc491890d069e0a5c4ed8199123124364a68199121924b64e586850d3219741b0871d155a25a4295892d127e29944a5492d8cba1c7427e8aad06c225a427386e90bd6234449182ef069e0a4c14a89a505e2271a1a7c6530b0626844f38a5d03ea0d3c15d87b90e96201c81e8a4908ee28b2463c86310910d4632e885101f628241b088c712d212ec29589cb0e3a1bb43398a61155a17ac4b8862906a2234645c87b38b0623421a8c351121a1d3e2c1892c86a30d444a5858313cd0d4607e82ef0ca60a5c1a8874f128625940fc82bb0f6a1ee43a4874b107e201c4a8847708d625544ac841d0c1a15a4229474f85de194c552874f0f660aec0fb81f513412a963fd8583145a11dc2358a4914ba2a6620e843894c3427c4534a0981f628245528701141928264288a0911ba28540cc89cb1271282607d8701129a160c50485eb0c09275e4578701111d25c64b885831531231e04d88c713ae032c43e49d7a13e229c4eb909f155a22024fec2c104ed275e42889d713fa280623b90b493fb026c0108019012a03124ebc36112d208a444549cb813a14140c449a58cba00a401086e90dd627f45008505217125a604e829f206d231e1b089cb118e26944b449cb91aa269683e89d6918f03ec1b090d520fa231a491c0ff01fa248a463c9d7134a07d44e580ff01fa29844638930a1ab09dc4f5c2c10715275e04d90d504c1272e17689d70ca627ac14b834f05761ecc3a787ab154a272c31483250555435604d802b003216f40f6825c927f25c449f896921a3170436250cf8c8e1b0a428c0fb071e42944288a8594321c14542485181f60e3c4608851219e257453c858511b229c23e6c7cd109b213c42650cf81f623043428705141a28164a6865d0b0616145048a05218f17ac29c8579059a1ba285ed0bd150a1bcc54050bd8dfe1be455a4a01805600842f585f10419271e2c189c691971914361485181f6198c222848f071e429442890a51196280454288c70332)) (q (ReplayFast.packedGroup 6 0x12ac87250fd872e43f23adc75b0ecd24b6206892ca2070f441ee84dc9073207c41c51018d9a178a3adc8570eb543fe02781eaa1fb092c415475b8eb643ea87cc05f21f143ee12580a2a1f3018416c50f7874a43d684a85aca1e3010487850f3807243c23abc7c90ead43c620b90ef8fe2026686d80a0812f025c00b8098a1db1a8c26650eb80aa268282cc52f0e7507c615d860d20b21ed20f4c1f1003a07a2874c38905f70bc417d80eea1cf059c07750e589521892558cab10802100c81050e38f0a06aa417c16f15791f460af882e8f770aec3e887baa1c30c24593477d90ae1df24e1c02f01e9204e4e18812a1bf3b9472681571d093b960a981611dc943763a990db90ae1d6a86cc1db0445435e1c28b34a1ab0e741f650d39f561a747d950a580724292506c09d141943365018a1b0df2284a786cf0d1d62057472b4f0d82b2059478650c98d1e0c3a863c6a30b5d430653e84e0a1630d7c858818e86270a7c1b283129cab057c0aa81631ca927f61ae89fd071142fe3508b38a17b05ac0c350bb96762cbc37c8b36a173149c26650b5853e0c4a858c2c3071142a61bd828c8f531f243d449a58a562692852c21920cd42860548ae0878710141e1483f907e1832416c3c51059427e09d800f04654236025816701b603da829c15502c63c0a820c3091bd535ae01281ea905f0554729482d868204e43bd87c0905701042a487448faf28b43f847979056215c3f843c3905e0ffc7da4075878e0f0c83f8549105220b442a88470f2e1f5c1178005074901ce03a800100e529262608b56939f41fc2a489ce900b213c4024311853e0c42417ca490d3220bc1ff900320821a7c6b590070a5a0fc42539052a11714c427050898ff21e363e4878ca10f168c2d08624a0a705b42705041a0061a8c7ff503786f606aa816c017004a42a2809c4670e6d35be1ff8d6b8812400255ac2f1071128f622284da905f28f41e383ff20063a6c4178fd8956328448028407200128461fe83fb20251ff686987fc905f28443b0881f105e41fa524c3ff14923ed2556c26901752aa611f85ae954b02741f64a9d823203c2548c6130c361b1a542c26915f12a0636d85fa94fb1a2c1884a7987da29d61cf8624949308ec1ff826906f60f1c14687a310ae20ac5244a7184d20a323e1c8570f8529b617d838894cb14642664a61a10620a252ec2611609293e393838e949316bc8014a3d84aa094c75047638f921d8a3c4c8370f1128d63cb88550f4128b642b88129453129c36d852d0a1d28860b184cc943b027406d86c89433099c50ac385051928460af80a4941b036c2598148941300e40514a058836280614889f78f4e1fda4f7c6610cba144a4f3c6610cba14224edc3d307a20efc41349cb843a02524e3c5292059268601c807092eb092c052477f906e1dfa4b4c4590a11255613b85fe92a30854844494d8d4609640b285af2082029249dc2a3054200d249cc0390432421a3d3c81f0f4d249e02089a0918f149420d4511903e20ba286c51107ba14322f4c5ef0bd20fb2375c65d06ce29b2187c65d0dd50ad614f82b5061e013c0e980db006922ce180822484df0a7c13748afa14222bc50a86f3143122be37d870115691d963b288550ea122664eb88aa8fdb1fb41e748878faa1fc2436c04110c3028c3d9c4150eab1d8c3e487f884df0d941874195908e1d520c6c26f213e22bc0ca838f0f660654389818d12a11ece84f826f115e1ecc84f81950e5222cc43a47b3a13e221c3d98861032e25d4295889c8f67221c84f819504de1ecc0c688af0e260e3a3d9d09f04de1ecc4574861a13e21c222dc8c710c106560ca909f111d065684f809d032a06241f4889907c2116c284892712d221b2493c1a51139246e3b388dd90ae20aa231c6f108c5116e04d80cb013a06540c4826f115e14bc2318270832b2264137819504e2237422d827104de0fa41f0891b110e144c04d80cb08de253248dc463127123760ca827111320fa41f0850f110e249c48d86fd1275065644c83e907c206542878950832b027404d80cb12a20654296816e91332984137809d11321c3c38c8a151502067446e8a4f12712266138826f213e118c457445b88c62852062c089018906361f4809d07c2143c284845b03191f2e1b0871b072109be3e5809b01962274137895510da066c44c9053137f0d7c1c4495592a209bc3e5809b019625544b4c473112525561f483e1217e0d842844951813a06244b4426f8f96026c065889d0d320fa404e83e1111e1c0c4aa8951034a09bc39b818910da11d428447cb81361f2c4df838f0f96026c4e389be92eb027404d89751c96058476b49c78e622982185c297061526fe065888e93730b0c15f8186916702744df47cb813626e413886f70f96272c06588b28f971f2c44c49b98f96027444c852f031125d60a981571ce9218e43188608f971f2c1b8809d013605c4065816f03291f2e29587cb12d3221c44cc09b138d221e04e817b02e63b623e5c09d0136272c0c4852d019609c437b88b28dab128c0c0813689ff260c05142718136032c137cd6f1ad602744b48875137225d4440827104de09cc4ed88711396062445984e709fe1b5444c886110ce218c42787cb0f6e279c43680ff05760bbc17088ab144a221a4f3c09d020e03940c3888706ca0d7c4459031111d) (ReplayFast.packedGroup 6 0x5cc0a991c7817a4124050511d9d06471c7e151179d06445c8eb911ca3b709cc060444987de1af422484e2a3b3166c834c09d20d1472e0b88173143a3b8a88ecfa9008247641cd91cb1f860fbc88e80a102a63b8c04e84ad01b644bc0a6817106ca0fdc05e87670faa0e8c218883f09c50fde1fb840b07da166c7e2511d8eb2411c88e51d9a3963f0c0a88fa9008202843ac9047223a475e02983bf1c29474e1348f64a23b0e6c1f7919f223a3f142cd840f07da3d9404e82691dc605cc05d51179d06474c88b51d589c605348c1c365107d445e7d480411f6a472c7e183c1154a1d643e980a10746054c2188047024e445a552c05b080a411c55280bd006205c40b99182a3a73ed402d84051d06472c7e181511f5201040508759208e1f7405e919f075605c40bd844b1f822a9429583db0a152a9602d840507de411c82780bd233e09cc0b9817b1f8a3b8c7e0859b08222a928e7d1cf1f514746029806ea39f01042a491cd930602828e5c24b10563ea28e4c05b080a461e8cf80bd02e205cc8c351c782a2016c202824b014a1d6482380bd02e647160b48ee2a387468c3b3504d84d206c482651c187e6096c02680b6a37f166c88251bd849e028a8d9d1b3209d46ee2048181018146e604e80db01de073c01a464f81de193c07851b785e642b28dac041049e153c051898393060e928d9c76721b6028a8d8c59f235f167431251ad808246ae1349191209d46a607780f10c9e42b289ec595036244f28d3c025011d46963dc881aa34716543dc5161880645828d0c457085d45b601c87670ed21f540ca87e122d9467e25384ad1f823b8c8c0c4092301467622b919b81ba10ba8ccc02f03d54476205911ca32f10142b58273232b0eb44b8904e81f303e400d80f2a32743744d051918ece463e86d918d847a028a883c039042e459488389a0a31712d431250d58d7a1ad487290d50c49462602781eb005e03c28c2c363107d42968c290a4a30f44bc7715185a1ba28228c1c6c91dc546060c080bca2ff1b54771517d87de45ee35d85cc94231d843ac879d208e28428bcc00b017d45de4a1876721b602928bac759014d1bbe1b386910ddd446e29c8578a097412c88d51738816447a899c403226545c61e883df0ba14146828822ea27f102c89f516f8efe0f3a8b6c3ad21d616041d2516b8932132a8b4c7db0ec602828b0c54f22c1459e22e8116a2cb153c1d25163837a0e928b0c3a50ad61f4c3ee83ac813302643ef515f809603da8aec6db0a11456e08681110069456682380bca2af1dfc3b580bca2ab1d9c05e40c38186410c1175153836208ba834c41120d1454603180348b5f1a742d7514f847e4536134914b0ece02fa8a5c7990b2609a43dc8013045d45262c987b8a28f441c1d2506b84d241ac88651458f6a20a28a0d141045d450e87c808ea2831e7c3f6513f80a641b289ec273045d44ee24c87eca27306cc01a5137893a04e289ac43101e11dce3b98866a26715ac1d647e390721f8a898c307046544be06d8148a25b3854895c039014144a68408e14a24f164c3da5125a21e3d92891c0530179448620783b6a23f014c88ec273017d446e02980be988709ac6215119a08e443a88bcee3222b036c07851138146444600080bea21f09a4060510d8b26442e1348230a1e71a441b38310a18309b4827503d83021b5481ac009017940c62c68ab184da178a53ec0530eb228a682380be942302fc005822e93b7411c4a1c269209d21ae029885d84d202fa42dc29f21811d16020874490af198481a485587f243ca427c3f9082d20ae1cb882a908f19644a14827881a209a1d1c39707450e9e1cb83a687430e5c1d043a5872e0e92228c65908a1211632c903c8cd3194c33444538cb2114a369c6550da51b3e32a86ce8da3195436843ad87320eb2421c57f19a10a9e14a82a685530a5415442ad852a0ab21d5c399075521061a39030907f0a7c53e482390462ac2419c06313b5208e1fc8a108fd3104451447c9909e1fa23b9c84f0ee51f1e3e487c68f3f1f243cf47838f921e0a3b7c7c90edd1ee642b87b8802b215c00a479190ae1e42252c8230949035e41180d6900f208c40347ff90461ffa40fc85d107d1f9642e87e48e8321743a0481990ba216a407c81f10d51f1640f87c48e87211c3a147e1908e1f823dac8550f691cfe42a873e901b2154419480b90aa2062306c8450c191fae421860c8fd3210430644a5901e12923f3c80d09491f9640584a4879f1fa41e747b98fce0f3a3dbc7eb079d1ed63f283ce85771ee415d47738f6e0aea3b8c7b50575035e3b980d68e831dc406b40158e8200523a1c74300291cfe39f8014a1ef0e5c2a4803d21ed413e202904e926b197c49a427d8cba09f245ec71b11791b2604e86c8829702740a54147813a051a0a6c09d0299053e04e814e877b0e6c1de43b587360ed2373c65d0dcd0c5614f83148ddf197437746e98cba1ba20a4c09d029110be1ce842e816b026c05a40b7813602da057c09b015d1bb632e86ec8af7197c2bd4ced8cbe33b22bec65f0af915de32f85768af3197c2bc43bb87360eea1dbc39b076d15061cf8540836f0a840db40b3813602ca058c09b016111863308460a11f1c7c49140fb8de203ea66dc09b211d20de3298cda903b20dc40e5109877e0242883c7d50ea5441620783eca1cb))) (q (q (ReplayFast.packedGroup 6 0x1ee4266843506a61a042c6858f0d3a207c43286d0a24f03cc7d4839707e63f0c4198fb5080a45225bac0f301a63ea41cb83f31f860fc47df83d500962dd4771816701b644bc0a6836524463f040c784090932041c0788431224e45aa871c05b24792dd63ba868301e6034c1f88fbf025a48ec9118fc10312146c8ef91bb246e002405686d51eca2dd43bd828321c548f620280bca47703cc06987750156488c91bcfc101e6012c8ef805100b63ed40939108a44748dc06987750d0602f42029222a46f034c3ba805b244720cc7da477581e6034c1f98fc31f5238543ba91fb8ece472e3ea9080a24b11741db4a9d807a0e8c54e806e8eeb3854029868301e6034c1ea91df224602ec7e0840b080a099c7e28fb50eea3b8c0b380db225e05340c1818510b703cc7d4803d07e63f0c1eb83d1009635ec6bf90810fb61d5c038806f042e046479480ef055e0c4416c86910aea17fa3bace1501e6034c341912300a602ec1e383c51f520fcc7e190810fa61dec09c822921ed1a0e0b987751dc5034e079804b1f52474c0698ee302ce036c3418fbf0eea449442d87670ed628b43c491cb1f82146c8b581a9153b10c454e51cb81a63b8c892885b0ece28b4079804b02ce3d9405b80db096644bc0a68185060e472c1e6858b0b2a3f148348127116e03c407784310996069455a88f2a3971e6411b910aa24b036c0798167081610142048fc51f6a3f041cd84b320d244bc0a685a3030a0c4242dd1250eeb03cc0b3817102f644bc2598fc08d07474c079804b1f52034c77181671eca02dc11b80db095a1b240a6830706ca1dd434187670ed61e643c4885b031e0b0c08391a9238244347e1485ba39647ec42d477581a63b8c06d80f302ce1b24256814d06ca472c0258f65016e08dc1e3840b080a102442d8fc51f6a3f048fd922311ba1e1a341c0f302ce472c88740d380d60e5c6bc8d7d02e648dc7e08409094648f47df851b24761d9c3b5877d145a1ee43c486d5027245ac0d481ab01a60354341843505ce04743ba8597107948f691b8fc101e6012c0b6923b0ece1df436a80d1154948ee7b292371f8209a48dd5237a44a3ed4202805b246e3efc24e84e702e60e5c6bc8d7d017a47143b387690006034c06a877d0faa1ee43f081390d060e8c1d283ab075a10d429a905ca3f7145429691faa473033466d51d381e6012c8e98ee302ce033405851d39f5238540b98053007a3d9410c80710ea2411c8e980baa46f03cc4d2c4a702da269291ac1e3215948ce27a844b076d449e8938810a46309b4060522f84d208b2916c593047e08ba915c2692453164c1175227829a460c0a4522580c60e6c1df8826a44703cc04d91bf20fe3f0a836c40b20d948861f8816b0161487e2d0852b242d47ee8fd81aaa43b09cc827521b85a609e290cc53d0779485e27084dd0c8e1a1c31252158d220d9c374521382e2448a908c3650299483e8b591df0ede205a906c1710181482e2f0920990721db2903c173224545561cc805b02e600548aa5205840a14fc0db52038a56136a900c58d0b5947fe08c8094a36304ac8f14a798d6a46c453c51fd880e1ed28fdc3851f8d47e62c9907ea3ef254c2c28a36a3eb113c0f851f3801641928b5c51b22d547c60b491ef81b605328f6c3ed029a1a4c18851e58ea6436c89551cf8eba424c84051c983aa00d2896d0811f8544a629884da9d0716541174741887212463ff87ea88931074228843910a2200a079ce8322523a0c0798fbf02c202843af88150f121d644059047225a35e46be91c908923ed41cd91ce88933a0c0798fbf089244b48e4816101421d648238d7b1af235f46bf840500b6475c05e91df1dc605dc7e084b3008e049c06d8fa9073202843ae90930eb21f741d583ad124e0e94225841d108a159429a8431086a150c4018491085e03d440f87410c8619cc39f91b10c4a06bc2a051c982c202843ac9047077e47247da512d9d0638540798fbf02c244b43ae819500a600e403882191ec9473e03188271f8210240bd851b0932477c27a84f7018206a40d584cb00b2015c1ab82e7083a1eec4048452a38b12740b99157026d467e09290f8a25301047d4444988923f0a88bc02503d91d6e8439068825304a409082d888933a0c0798fbf02c2473a1fbd043018103ce89483ef07ee054474181531dc612b406d86c9089205341b2844509ba14ac0c782c3024203c4079804f21590fde7418fa9008202843ac904722521d6c7da9117238a0fdc02880531c2a011c09391e487ef0fbc1cd919f23be02f47e083f70042209a8dfc39b237d47ae3c4876aa3d3411c8ef51c582e647148e551299d06445c3ad8fb51f863ea489480531c2a47a40a8815323ba3b8a851c047214547a63ad8fb507363a0c88b8fc31f5244a402888271f82002402080a10eb21dec36a8ee30eba424c0298e150a920e9c2188047024e44560b49114a3cf01248f2c0cb0121478e08f82d8a253010489490faa3c3019c16c51298eb2411c8ef8fc10eba424c1cd882700c644a28efc40902f602f28eec0db22db011c552c445024e03c23adce830eb63ea48ee804123ae3b8c02d8405154a1f4c8b291d307463ca4827843101b6013c8b680f1024e38528eec04102a202843ac90472393474c827511d88aa10ba3adce831f863ea4020875b223a47228ebc05b080a) (ReplayFast.packedGroup 6 0x1122969c7a714e14b465678ac90b0a2aea88bc017222d26c64d882aca59f010c8b252cd809e03d4965c02f03d94b2618d8b18a58f0fe487852c5880a49e2961c3ff08294b060c09122a57f057c0504c518c5a19a2626c4d30c8e1afa625c50506da1bb2594c1b307c60fa4024806100692c7e58f8b3506322ca2623c05322b201c2603c1810612301a622cc4518ba312c18c8c50988b31146268325188d311618f833118894af67d382551ee104262758448820b04240828034a57700f403752b98082028a95bc3ff017d457e14e82a322bd4ad63f78416a07b1dec823840920794ace86d87f1082d4ac62a483a4a55f18049305071a0e2072a956c2150515473602091cca557043c01a52a98cbe19742ff52a78e9a1832952c4e910894a8e82392a187fe030294fc3ff082d4a764438416a5370f9c1ea86010b994a663a6885e97d7160c5f55297808213fc1d152958cbe19742fa529380a601c2948c05324c53ea602780ee8e8b0e5c3a243c3851a0f0c3d38fa8a08b46ec82286d4a51f413c6d95127809e03e4078829d224d4a366188cc90b0a3342945c58d07fa1ed2944c05312b1142e0b8850aa50f40d409b528589320fec3dc528388ce0eda940c3ff2245139602d83ac89bf137c1ea84e48b1f436c823858f014149fe3458312a4fb0104922527b8d9a13da93cc05b075549de1f99098903f1d843b687718146163e00080bc82ff164c119417d807a0e5c24e87f10fde1fcc3ea87b9208e06541d1858f0b2202f40378071086a10cc40f817d02fe0bac0fa8770a4eb221c1d1527380820282938c023095a05ac0a686c92306138285bc2ad216e04722ebca2503cd173e2e783d70bad49be2f682090af11a260fe8220829712cc0a54203806a24ec10182d88d0f1a1c34483eca4db0d5c368526b802e00940f752698cea1b42933c63305ce0cc446a431382820c4a932c3fb08262594279526387fe105c8fc80bea4c3166c2e9525f8d0a0c3a532c49914c94976253841107d9496e1fe8416a4b347e48275257a2663f044274fc38a623f0a908c19515391f7e908912e8237015401e83970ea61f7c3f8806f0756105408d851f03420284493875d0892424c31b83a4a4ab0f9c26e52538a5a4572928c04b02da02da927c4b3249b059c897524ba48e49263aa912ca48f00e4922c16101414576208915ca2b345643a851318f32436c2c9824b0f72028c24b800522620532921c79921b6164c12587b9014a028c0998005046546be2eb85d10d0e46ba3a1c7430eb949068ac87eea47f149491ec173246b0ffc8c38414a3f31dbc3fc51d38f6a1fba8c3c7ef208e448a8a6c173017944b629284148eaf1d5c3fc506b8db6143270ace150759419e01f82431ec93f1686d87f1109d3f0e35d84da9f831f843f94fbf8a223ea63fb84169ecb213c794c75501453b8e24e87b89c2b160483349cb85160304341d0470f4112fe3d3829081e704944e540d7881205ec0604075801648b2001c4bf1c2a035c031839b01e60114001815101363ea403a83d507e20fcc7df8fc302ae164c77180db006a05340d783071eca08fc1199083105247e203acfa9097e385407980450006054405b82371eca1a0c79480751f853ed63cc90649e5303cc25f8e15000605440228f65016e08dc8e08f291afb06c4021854f20c641c41d2407584d247e44148075208e03024e7c397139d35e6011809481af035c7da485b8966063a06bc40500b60e640018d791afa1a0c42d8f29036202f47b287670ed208e413487990faa1f84061822d0756165c2cc8fa9008600541d183a50262108408080d70c6e1faa42dc00302a203cc8e08fc310b63b8c06d8f65047e41ac8a68307092e053242dc00302a203cc8e08fc3097e385402281571f7e0fc405b8237230e3d943b3906b0266452a05dc79d0eda02ea25fc4bf0006054407991d307e23efc1ea81571dc644bc06d814d06ca05c402583d30136014c89687d31f82411c0d79123017600d4205826700ca216c7e2512d81e6474c7d483f322593f0602980f323a60fcc7e18593000605441f88fbf07aa055c771912f01b605341b283070fb21f4c3ce9047046a477c13382731f823f140c1885a897f3ed407991d307e63f0c2c98055000605441f88fbf07aa055c771912f02e2036c0258fa9007a101491a9123097e1d9c91dc7d5074548de2cd85faa46b0e5c3dc87b50ea61f4c54e51d380d6474a911c4090946477c3b787eca427193491a41c5836207128bfd0472425449e06c82d8a0af0e943ec87db0f2a1d5c0e2800b00e135fe2c990f68d270c4434983ec9af71a642ea4b75a0e20712419c23f23f11dd629c862481ab1eec42940d3847e415a001c0f30096034c1f88fbf0eea2dd43b3877d145a03540018fc122d610c409380f101a2036c8bf400381aa2dd43b387d50eea03cc06983f31f863ea41ea83d300063b8c06d912f029a0d940c1812701e6012c04d8d7b1afe03c407784310b4e3ca415790f922720b622d3c0430aa60e9a001c0d516ea1d9c51687d50efa1dd434180f301a63ea41cb83f31f860fc47df804b093a04dc0688003024e20cc0788fb50862101426783a70b4e1ee206acb750ed620743b38a2d0efa1dd434180f301a63ea41cb83f31f860fc47df8d791afa059c771849d026e04e406a91271f82102428d916b09ee)) (q (ReplayFast.packedGroup 6 0x8dc3f887ef0f32411c7988fd71fa747cc8364fbd881a0fb2798c7ef208e000c5148fcf07e23dbc25683ff1e623f5403ac7ef208e1fc43cc826900ea2172798c09b237e3ef2514c7411c3601141ff8a291faa47049bc8f311ede08dc0d8826925021e641168307225a1fbc82380c102e205ec0a58fd2a5030ffc9404a2987fe28a4940c7f1225928a6292879907fe3dbc11f8269083248a43f7800b145142762d4909ca313038401a47419f6600f43a08e8d000646241d291cd0fa605440b08153208e3f3c77684ad225e05c49405189a71e3ecc3a08e8d00a6150c01e87f10fe6436c3ea81950142028c97d92bb00e2054411b81bd0862046410791891e614e3e94f8002a71b014c8ef44cd893213329c4c1691539475641e88590d51473e12b882a9b0f0fb453ac39d14e935ee01e824b239e028a4d2c58125e51d067e38d7b1f9e0fc49c48d7b1f9e0fc47d983ff082a1fc43ea92fb086236147768741134936161f8816d01b612b48ea924c8e833ecc1ff84151af61fc43ea92fb007a0e9431b87ef10160e5c6c28d87094605d43dc84f50cfb13dc29b841d0cfa1d026bdc52507fe35ec0a88fb3007a10543f887d5210245947ea91c11e6135ee7d9803d08361fc43f78a2d0faa0e942a1938d1f6600f41cb908122ca3f5479883f304b647040b38eed093a1ed4266858b1af54e367d9803d074a150c1e283fd099a3f5c34c908122ca3f5479883f30b364e2e12d85d4a713147c4d2c9a51fa53ef64a18fbc8f4b1e4c3d25387814647a43ac53858fe24a7a9c1c505061d4e0628f841aa5b7132c1fd881525b548ce2049232a6ff085c01d931ea30f0ffc8c3912c96eb2dd41d2537d842608e4029803b0ea201c2410c17b0812146c24c8820a6f7036c0a7504d881202f23a8c751208e1d4c3cc904ca3fb12648fe45fd84d2272a2fbc5fd07be17da9bcc3f3016d4dde06d8146a2730e6c0339138a6eb19ec35446398c7223529b9c09d0136437e72a90dea6e313ac974536f866a16a4353536d85de31424b6c48712d9228604d80cb11414dae24080ee8f7b1ef43d5536986c609da9b3c62f05514d9617893638c9242b28f0c62f23c14d8633d830aa6bf0dac376535d8dee4d6e33a86d2a6b30d8c2fd53558c6a23529a7c26911014d361ff9289a51244aa489c18112254cf6841877b046208b41e6800f02750fde20583f722794c962059324a61f127498789b50149487e34086d2a3cb00e402991e500e104de90f8136a0971d6482387610f3a412a98ec2f70c8642b290fc3c5017945de35d82609af30d8c2b14aa1847a45da44ec89f113a00d238bc2fd0e2e2a824a3c047128d2a9631f86709043208427a4201840208823b8c0471af22a92364cfe90d923a5c9a683ff243e3fdc28f817b0ee1487e30186071fd21b2474b83ff269e4d3499e8e250822129c3f4852d02e2367c7ef931d0ee310643f887ef21b6411c3b84d9f909e49e43f746c99fd20ffc9a786031b3a367c1f89359095a05ac9aa817102f61b247fb803101be487c83453559fd20ffc9a68f79221e1db43d3826926aa0a329accfaf1fd20ffc77b8173269a3de41bd826926af0304341828ca6ab0dec7d7534fa69e3fc29a9c26924b1446688c87eea69f3fa47bc912d0fde411c9a7910ea6a30584052534f9fd244b499e8e2502f63fdc3f790471ef248944a18fdea69b3de411d8faea4b34964427534b849a42a29a4c16b016d4d1e0d89064a37b00fc8de49a187fe014c10c89a0a68b11742ba82d8a67b3de4029933ca687059c84c5341849a4c0299ecfe907fe217499e8fe8a67f4ad442e533d87fe4ad2960c40925814cee11b933984d24cde42e868305154cd63129087073e497295ad04725692ab60298aaca6670f942ff434186fa0d023abc0550eae213a998c3f1134903ce02480f2a64b4c9405f52e388b24b8a997c44b07794cb602d9132a62f127498b47d78fae1332995c4e308ee13828e9d1d30825015e02b8177017945668ac806ea653134c07b53279d2e091c7d74d6b802e35aa992c76d1072178a41dc5e10f3e20ea991c06307714c8629c8576904320843b780bca63f0ffc02984170eaf1d5c03849a1882e1d5c4d0531d8a3e48947fb531b893a05cc09c43418d420d021e5c23d1d2d0f261e4801107964c5c18493198f021e7411953178612057409d531582c640da989c21b0366079a988c0d9023e03d2987c15b026d4c3683c80a4a61715642ab8624a613145c1fd841882370fe408d530782f2448a982c03d1c2b1fc43f787f30faa1f740ca8e1507494c0e1fe8418a4f3101493c529da53a4ac21e7c59304920c241e787b70efe1e7409d800f02fd4c061bd8290a5ff12740ab8136a5fb058c28d849921d94bee01e83a2a5f301041d152338932202c823851b23be05ec0289232a4f31f74823805b24f202f4225850aa5ef014c88352f587de0f9c2da84e2a5e701541d652f184ae028a977d05524cd117e259845f01be10ba976c9b50141209e1cd8826a5d7129c7e1c3ef1f854ba60818844887b1304319843c8d9f19d436751e185c619a2032c06523c14b9e1698224a5cb14a420d52e3894e103428452e1805e007407a49c3809e270c0f752df8152098296ec35f20bd4b6e3fa8414a20b0e6c88252d980a60ffc891876525754b5e29a81f0a5ab054c93944498206) (q (ReplayFast.packedGroup 6 0xb62921d2430fe150ae020929ca7df01049f75135824e44d2a14c041284f4acc8c65425801648a2a11c40721d5111e22382b301e91e5e15780f888271e5c209542187262d7aa0fc2550d4616caa0ec26b0b2a06c48a04ca186123282a0dc71304f950663ea83a0a82f0d741c5427986ba09e2a0ac54928270e9484a85b0a82305c450e540382aa4f343c3877d2805417640392e8886710d4219905ca59b1cc41c7407186c21bb2037c06f00e2046410792cc8f8f1f1c1a153ff88824ffa252c4a50fd5503e24c9148a66b1acc35c9334a81b1f4c840540b807a4a72a04c175094613daa03c575077950160aa940386124e3aa00d3311f394ffe06e8d50a7ef4fdc3a953fd836a1502554c59315514fee11d9064a7f309ac9d6445588aa4572115c22b051d124620e849115314fde3ea92cea7eb1b8434b50b7835a0d0c07e90b6a7e70fc40b684e2a7e30dec135823b051947be0b391eea7df0fe494e53d5883a07c2982d305109d049609293d49afb08e46be521b859e486a9f6c5110b6548b6841922ca7d71e6491453e9853a0a840f653e787f20fec7c153e585460a7407a50598db641629f1c58516c52d865b1858316c14f86023811f01b203c29efc84f110f221c96753a78ad64e9a9eec23b26014f6e10e821b05b14f661838234a7af201c4224c21850e0a0c61053d5855e3ea29e9c25521514f46044848ea79f047c06c8116a78b4f1420b53cd82ea4ef29e3c8dd106547fe10791fe9a5715242c9823f278e001469553cb90724e9a9e4c5490086094494e83c71a554f1e4198a6124594f163cb8832a7871e3481b53ad84764eb29d3c595274d4f062838736a767012410e93b2a77f00bc0f353bd82aa40da9ddc36b06ba1cda3e3c7c710614ee62228d84a6930fc49a453b7870a14840d551d58aa247529dac4ad09c54ece15781e6a76305d425184f4a75f23743d143cf82aa0f3a9d6c37b02aa0c24146933d0f414eae1bd830918f14ea606d816701e14dee259937aa74f09ac2f053a582ce4dda9d1c1630a364bf440990368e7f0fc439f53a182be06aa8f8c4ad23e14e7e29391c986fe06aa8ccc1e523913b9600d91989cab027c72a8ee4a73b4dec0b75079a0f2029a9cdc39b078222529ccc3d507ce174a97ac3ef0b9e4bd42ea539787fa0fe47184e458a2e148c722539580823ca67948416a7271414283848e96eb153c0d88b74a723197c1de4e8383623a0a3a1c3d10e850a6e14d9380a1d7128c3da49a58eba06543ac87dd08022694875538f894605d409c536f85460a7c0a6410d821a041c7d449c78a3e271a9b3c51d08294d762948740a317087404744b7896e462a98dc3fd22594c4e1d19311910e106a987c7f126111ece28f83fb0f654bee3d980a0a57f007c01981e687bf0f441ef85d4a577193485652818c22186c2af52718cc2044c16c525185e22002880c54f1f8d1e6e20391008f2719142af41c98f361e4c0e452498fe2436c93e522f874a487e4439308a407492493e4965878e25925bac04316e942de17090b6a38b055c8e251b9809e46e28aac40522a9452e11f914a8ea308e43a851f38c624dba889c3ff22250fde13983f682b7056c987518f87e249c28b0c3f92259447602191608793055c98d401380260f226bfc23f1afd44661b4818ea21b08fc88650f5808e4c426e5c2e326cd360e02493129ab70d349ae44e5880a13921a9c353243d3546257911c9a5743d41d24b6d87e249423a1c3df0ba50cfe2ca823285332dac59d870116d9071e14d84168173360c0e382991aa20fbc3a180b9008234ac04e84ad048e46fc19f4d519b0635420e3c743038e01046ad825301461d843e28dca8e7f12b4882429b910e0e9214cc74300820e5c14d829900b61cfc3ac92bea13b09cc0bd83f6867f028c19f87610b2a1e7414b8299048e08ca3a1cd831a9104ee0b491dc8173054c1cb829b052e0a643a192730ec21d643ce877b026a04ec05c83cd04693f5e11b85430ba91e563ca90629b0701046c1876123193f563ce817e9f8f0e94443925a9f6712f42d54f6f893213d24b2c4990a2e176c984896509ed372e1298fb29b8f19342ad41c7838e35a60b092731a7f436c94041c782c235a40208397013e1d0c939805100a61d8467e8795038e34fc6d3c12723cd071e14c82950a9e071c10790a29ad305841cb8d690e8649cc02990db250233f26b4cd6924fa436c3f888c7077e369a6b4c39700b61d0e14d829900821d0c939491f923e17d219fc33f1ad1370e1df90a29a73148c20c433f867e348c69c87611b071e7411e8f6e9a730cfc691823d067e348c05180411b41249e1cb8926867f3f1c025833f016e370c1ff8d6926f2372c1f88dc700ea44b219fcd69052e0a540a8816702da360c69c8dc706f64c6c3c087c504760cfa265c52509953f3e3f7912c9f8f3f1c6b44a1d82d228727d9c297052a057c7d94fc784d208dc7b790830f4242a46c14fb386f60cfa7b7c297053248ba798c05525753bb625392028e831d047e34771824e1dc23aad12d0eaa4d42746c0412319386e020929f0fe2436c46e87d5014642741d247419ede4e143a08e8d1f6601048c7474180060ffc20b87411dda05cc00183ff22323dba514c05b256a02f23a0c1670e81276e4ed87ee8e83000c1ff84170e82386c022800314523f3c1f88f6f016e) (ReplayFast.packedGroup 6 0x461c683817102e64e946964c05989e0fe45d58d5d225a1fe414f82a30ede1e0c81a90e31a5a05c45ddc4b3029d2eae295861e95af2eec1928baa8107020c6b682c7057a0e4414e8c0515ae0332602cc0516312b5e56b8083058e0af41c8829d191e35b4602c37f1a952b5e30f8477194d020e30f8ad71922020c0678c0508ee326423d829d0546012c8734c0581062b5c0678c910c3e3014242804b27c9301614e908d1931020e6488ad71936020c6b082c705960a740c7817b1809329e023812727c9020e044808327c9326e6488ad70c3e10c464d85311ab9326e653815102ae326c6964ca79ac2063416382a105960a7415180cb031e05ec9078045122e014401a4c9b858e0b2c14f82a3031e051a64ccd61058e0b2c14e8d2d031605d46024c918a5e187a645c07b010624ea56bc61f0a6214bc6ae829d053e2c5c30f8515058e0af46b08ad70932322c8468d0702c20e246a58b1906360c7c83d4c8b853a11dc58d4baf80c6251a56bcd61058e0b2c14e8d2d031605d456b461f858e0af41c4861e975318d49ba461f9a96187c5d4829f053a2ebc5918b19165e0c8419285290a4a2bfc59c8d6d22ee3572627d2251aa52ebe5d4861f1a0e2ebc2928d5d0a3e3584253837f1ada0a7c6de8d6704b2313c1308afc989f359c30f8d0704b22ea414e831904c22bea5d7c29f053a2c9c18c8b1c8c3f2ea430f8617058e0af414f83891a96336c6ae8525175e1b1c93b816721c234b2624cb27163a0c645974ac1853e0a745618ac106322b125dac4ad26dd2ea65d485251aba147c6b0933101952ebe14f829d175e2ed4653831919312ed614f829d063e0cc46454baf853e0a746488c9b064a32ca5d4cd4b058e0af41c4829f053a2ea46488c9b06460c845da938918a92ea614f829d1752322c197832d175e4e246274ba9853a0c6418e831b18922ea49c4c0a9019514f629e8578a047407428d902288af0ff4a0540df88ae037a384c6a106fe1c229c2c0db02dd45be1ee84e294f3129c1f7844527fe3bb435e8a78887f128c8b7938e81bf037c21f513380aa44ca914cb6718962b8241dc00f04691dce002922886f30de43b943cf8ad620ea009c49d00260f3a98bd43727014bfe29484189077165441d8e82812346c404852f792f606fc4c5433f83620cfa979c24704863c9294bc24928c11e4e1cf83d307ca174c3c985d0a20309047404c6f80864402636c3cd09ed30766368c1d0b0631ba838d2cf0a9e41c2924c1072351460e330848ea0bb010486d87d501420e941d1815120b943c639c84830e69437692491609b7b11147e14cd186be041c0c549c78a4a271a618c527202d2a769ae800288bf3344666858318610f162229182846704d409c800f079a08ca175c15302be3ba2037c09f21e243f497983c507ea0104051875d21260e9497b8543032a1d643ee877b208e4a5c218804f2886031c9cd8f291c7236fc6e08dbd2032409402990dd153a01bc8ef82eb1e0e0acc80f900308be1d6a97bcf2900050f1602090fd01461d748498195009e4bdc98b83c51e524bfa1e2c04101461d643bd90470ec21e7418483c523ba481c71c53179e5251aa97fce391e0e014c9c452f79c2e519c0014a9d825a4c5c0b780d100122a7297ad0db27094bce8ee8e3925ee3d3a8eec0411e5110fe21f842e925b129c49650f1a1fa010487891dd0142436c3f8929f1c892b2e55d858115954776123815128ca054c8ee8ee8a1e34bcc8788e44a06b05cc81a92fea5e743f497992f4a8cb057c0b08fcaa5eb057c70b52f3a0f251aa878c3ff21e141e60209464a0bb150c21892f4840f0fe420a42038406081c16c4e45848e000a175c04125260bac0298405258a4bcc871904f0cb203fc0fb83550576477c82e4e419c8a38f428e8e40878b0f141e3909e94cb01040b290790d422992a3bc3e709c5510e2ca9442a8cf0104a3344d18d421342a3ac83f0b9d51ce09380eea6234c441d2547187fe0104a2f841522b3065c0d09158a4f7102c251818124f551be0bd90e29b87018c6e1519f8126467c04b546d86c217eaa35c15f000551a698e80f4a8870104a2153b582e651828c1ca1d23e2460c9da538981b64e22a16c29d28594576297915ca8cf028c86d87f10eb2411c1ff90dd2246066c9615465a8be4a7aa31c8630da55186184817f001e04d2a2fc3ff0fe21fbc3f990db208e0654895912303264742a2ec4b30a5e24b2a2dc6cb21761bec37e8b5882b305940ac8f02a8b310243da5457944a07b29f6d3ed0ec15156012801d0121514e2c685aaa2b3014c8ac44c989321322a28c02f003a03daa27c2af00c951363cc822ea1bb282486e91d0a897196c32e873a9e530ffc7945345849628221dbc40f0e7a1ce433786dd00ca0edc9a283b8a8930cc457d54478fb61d8c95c544584964ae22f2c6cb0bc9510e205944184e6284650880a2a87f12dc0a7517981461d843ac879d208e45e49145275a4ea105aa1ec431247545d61848159267a45d22f2c5650bc923fe22188fea173058485c543b82a605d49db50b98d3a42e2a1cc6550cae177a9dac169276950de0a990ee899b146c266543586124cf2a19c1fd11654bb62c6907e83e30d1c0f846d582a64bb436a5431873e06d401a506b8a5e41aa5f2c58517c91b560a986d4a10b4214978542f824e111424a542d85e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b0c3f790471ed6385c029923523be05c450687569ed745547dc805b1ed61d5c1ff91591f9635a44638e890fe21fbc3be9047206a444a8acd33102763a24774804123ad45567b59153a44a1d5a889cee9017a443e06d81671fa312cc0b881489ed73dac7e4d3810fde411c7d6c3ff02f6443a4a3c3bf128d3da602d86db082217ec2fa82670aca4652743c409208e1ed400691de8eaf3eb400187571d0e01048898f289e5b0ff42b5884f27961fda773c19d05191d5e00183ff0eae3b9c20b47578eae2db47e44ee780060ffc7b48f2d04b601d47e8475780060ffc0018f2d0eae3f448e0816710b63b9a690c7f11a421fba3abc0030a4a1d5c7b44f2d9e5a000c7d6915187fe44c644384168a8306d42b98540a22708f47b450fb87fe502a875c03d032a424c8b19292a1cf086498f50e183c603d285cc25b0ba1427e48f8276a11717d448f90c8a0f70e143a0504d84da25427e7c40b24613ef612594409ecb0ffc94e800124c53a0e93c87588fc74cb43f18db38ad6163420185e09b5b17c41b586e89b3332e46798d9884ff0da413f4cf38df633ca6ccc6f3197533ce3808cf29aef0da49384cb38de61be46594d6785f2505a6b0c04122d20e9a6aec405266d0a4e134829310b9354e256816909b9353e35d908a9a7b1184247467d8c6e1fbc40584a3276243ac0ba867c9a7710442ff85f90db6181a699c26d051934be12b826922f1052e9ce814a9a5312cc04e839b1f7934863be904720691dd625784b107ce104436d8601255e17442fa86b70ee916be12b93510ec21d7c28888150b5e0f3485c4a15847e09a42d793af142914fe102853f0af5342e0b990e299f708e4a0e42ad85c20ab267bc6f316711676a2d8b5c8a8316742a04cf588fa4a0a64cd3eb0ecd322e02a83f92609140628084fb07d931fe1f786bb255d31ee029904c8f3f08f49a847838f061e7c84f4c79802a363a63bc03f1e51001e86d83ff049643ec052800702a244c261fd0431d051d46109875095830b2415e82251581300e002906496ef111407c4b7588222a023a8c0530ea24a4a56bc2a1053a013c0f64ac185420a74026825b03cd2a1692d91f9227d27de11e944292f3166c1f7925c851741941358037946a0a2a00ac03704d2005249dc7f10fde436c82391128107498c0008f28802b020c00a8037127608fc11e8d209277005404180cb05920b1c13b826115f11fae1ff875780ea1062341c1531541188e84481aa884327dc20d42938d060a22080c14302dd020e01b808306f6005408082c7057a0e240658c990b822cd2041c015006e040412e8d0b01060a4c2108d768b2f01047b24421954205440a981471a5d0a4e02482c9058e187c0658277269d020e00a8d0b006e020c67d813194121d6482383ff10d5040601b801501060b2416380cb04ee2a12041c015006e08f411d8d0a802b020c01b82c9058e188c00a8277057a0e24134809b020234f41bd899918f6322c5864101808a026c150829d212e096c0f380790116266c49d4083806e188c62782c7057a0e249a982c9058e09dc14f8db31aee0ffc1348075275644b469980831b59005601b82c9058e09dc31180150202010c11c81b1189e026c15e838904d20a4c09880a912f2322c61f4131858e0af41c482cb053e0a740a3818702620dec63c8c7706462e92098c29f1aee34bc0b99155180604c45bb4293961a0dec9ef8d76820308e462782c9058e362c13b8269209e1db43d382c7057a0a741c48d7306f60a2463b81bf15ad030e1bd8890802b188c6278037002a36746c5859307f208e40d88269176a016c0614015806e08e40d88293072e010c9e48cf51b66016c4a182690ece1da482387990faa00543f087ef22a60e8c1d28421258a4e042cc85970c6e1fac08093d68c47033415e82c9006e1d5c10f862316ea2b0469e821304722b925bac237006e1d5c0668623158235cc69e821316e92b0601b837b006e1d5c0668623058e0af41c482c9043e0a7c14e8b1916462bb4191830904262b040b38d288c470b1c15e83890592087c3118617053a33dc67d824d06f62bfc63f8c991662171c2b04757813601343ab893b00a200dc13492628eaf00dc16382bd07120b241cd8d3b04b6033413b8d4f07360a7c14e888d111222444428319050a33ec6bb803d0ead353e6c58d9d07fe01d44274d4b86f623ca69dc04d1a5b0a8416482bd053a08940f34d0796ee02a456a4cf984321d5a64dc2692521326614f829d19232c645918325167131fe57681bf16312b5e14f829d161a30f463c8c7f18ee02a42e3832315ad313e04d8c4e8b1f1fc42c787ee991f0ffc01c945f25ea10548ac912a90b7216c1ff8fce989f011430f4c058fde4c0a42dd0470ef640d20a3c2c705960a7c151814710b64dba5ddc24728852ed614f82a302e205cc0bd8d31177636625d5c3ef237d215636d852f0e71004e12480128c3f0a84151839b22a1020e0b58bb4806f2eac6b083fb0106187c28a818d10aa0e6c602893b006e012c0278d071a76353c43681c1053530165d58d610c3e145402891df208e1fbc96148559aa62eac6b0829d0546215467c8047180a35749848ca7024e1fc421880ef145a05448b54c05888a329a42ac29f189e35748f88d2d088a3014683815310a930160b6915e9757301467c8bab1aba313e1ff829f2496) (ReplayFast.packedGroup 6 0xa5e5c4f125d12d465ae8b5109e22b725e0cbc121a601ba5e0c6a10d3e3fc25dfcbbf179613045e04bad97962eb41948b9e97d72fc45f58b969a1314345a78756978b2e2c2c18bc4885f10bc34b862499d719741b0942c999b0384a1881ff18730e6c2bd4c2b8b760fd2602c07f076601a25f6c40f0bf60f9c8d090869087210c6664baf975e2a8a5f0c1551cb12e1e5f08b8917360ca45c34be18a1a3c345fc833d064e30aa5eccb8b0b0a2f225e9c0e526e624142c288e697332fb42c08b98975f16144b54b85980a30e46754b7d86b62d3617a8388898f131c2628b4c96f72dec68f81631a1d2dee0b0815f1b012d3e5a78b7b17a613c45f04b7b89da13ac5ec4b4f96fa2dec2748b8489872b445a784c316b50f2e1e5825504ae39fa514d199257507fe074918883f707fc0fd427f83fa09fa340c68110c609ac936467d909e3f04962411b8cfa383c7b38e6d1ec201045d78f630236383c7b391d714512ebe7b08d091c020efc5d74d098cfa383c7b38d091cdb336c7364baf8cfa2eba726c03928bd383e0018f6107fe231c33e87f10fde436c3be8799208e49f481a8e6d1d9e012c0b39343015e49dc1ea823700de49348f78171060e02f46a6c00b02fd19f60668e4d1ec60efc0668e4d1ec6018c1cd8d4d1cda000c022867d1ece3d847078095118e216c3f88ecf0faa059c96791b91e2939366a68e6d000619f47b3916100b6216c3f791191d9e411c3ab816701b63f448714e1580024462707c127019935360018f610cfa3d9c066927d21b61fc4707912c8cfb3d846a48e6d26621d5c00183ff0cfa458c0374d49813e032a514c13b1d9d19f61ff839707de12ec6a68d4922d23d8c0c6817b0a3e44649c080010fe21fbc14d87d5208e0e8c060867d1451383e1fc83fb22a63d8a285d0470f6a02f424b850a9b33016c92b4d6d80b6465a686c041270d34260018d091ad23d9a684c0031a123d8c1cd803d1a1a51c48954d0d831a1d7486d90930fe24ac49c0925b00de1d5c4bc8f6c9a1301ac08d49a5934a473208dc00307f2380401e805502363d9c70a916082373804001803d1a1239b408d90db28e20282684c4bb000600f41fc83991a9a352499893b90eae3b3c28f829b27021fc433e923a94533b3c25691bf04e63db24c1c03d13062822252c17b1f9d001e00184a51cfe4a7c3f88d6d01b6001a3dbc7b723a61ed428887d30b5613041d044a5800643f46cc85931a1a34242a483f90732016c20b8a2922321fc43f7812d11ba1f548a487dd0b560e8425e841f09ca18cc33c8569094936667d390fd1d0131ae0eb8c6a83f707ec01a468d8d1a1b9a6c3c3ef094e1aec97584e1086205444934d718d76137a514ce4d1d020ffc0b98a289adb43f47d38ee107fe4a7c1cc92428dbf1b7c1b4850e83970f5c92a41c3839600140e14ce999d23c7410c8df899d3085410b8e068fc709cc3f14c379e4a0c247614c358c42186c25c4c05980a30d42bf8c36980b16142c18ce8843f0b3415f821e94f30604623427184e23e4a349c4b3249a47bc0c2869290b70ffc42d44cd8fae231a138c271099a3e8453c93311f3529e61ff8271099a3e8429288c70fe21fbc3be9047206a3b7c259924d02e248d48718d991c1d05f620b817d24c509c673e8f7d1f2609c46b48f9a84e33e4c7be8e7d04e20fbc602427194f209c47c44c0587fe3c8a53ccf931cfa11147be804123ae3b7c50e8d5302e21454103d0e323f2081a138c271099a3e842068d6d1ae229e47c983ff1cfa3c8c7be45b58d6a16d435e8d86813300e404c84e497f71f5490844cd980a3e6c7c983fb02f6133473e81610b1e44b2266cc051f3613340b187408feb1fbc98444cd980a3e6c7c9851709ce14cc2668edf02ce012c06d8ac7019a1fd489a916a8feb3e4c6028f9b102a1fd498444cd82f6139c0968157207a06243c2881115ba2df40d584cd019602a45fd83350e813c8e0209158980b30147c94d7782a645e2602cf7d180a3b7c9c087f121b64b5473e816d27021fc41cb84a307f635dc9c087f121b61f5496a92cf1cfa47047914c0587f645dc7c48c051f4a09c42568bab1efa3e8c8b1d11900024a72602cf930a3e301476f9163232a383a8b1cc0522c5465650e8171246a3e4a8afd1a30fe130160ba84a31f26147c7be8c051cfa010498b4c059efa0e5c7c98b6d02da08dc8af8fa3251630128bcd03d0eb24b528bbcf9322d3016c88c516382763b7a8afd1c107ee3c8a8acd29d1f45110e2218eec9b3348947c44d77a2923e8a679d3f7252532260b391c098d70bcc9b146af83fa35da355c6ab0c121aba633c35f031d31960eb931c98030ce41948c8897f32fe46328bfb09e231aa5fccc6717f213a46004c6789d613b46334c8d86360cd41968c8c9973366465c8cf3197945560669096a233477c889d1f9270140c610c82151be136663658d9899671bec6594ba9864a2ea2223c04f088d1cfe04e873e9f97102c81847df84724d1a2a0c5570a8112d606d87de855b18ec15640df896a037a02fc05f279d3ee608391189b7f00546df4faf813a47b208dd0dd02353dae1f3921680df01bc0014ee98d1a0fb2744c9d324e501be0378fae941b411c685406f9ed628340378e889c2f014c13992b6941b28347748f6b1c2e3ee491e4a0d941a3ee628f85250eae4cc47e54a0d82ce)) (q (ReplayFast.packedGroup 6 0x36a2150c773189e24e400a8da904d20a8402d8d5c9273313c6df80151b5209a4827876d0f4e4f4c001477391ea24e44828269002a265c6d4805b080a250c99b87670542436c3cc8dbf0ee64bc24cbc8f51272241400a82c9058e09dc134829f12a23504024861f013a265c69b8309000524e648288f5002a09a449c8cfe920b005468a48f5802a355a150c01505420a7410782151a82012452c81e691cf033c57248d1914622862bf88ac9087005467f46e996420c64595461d8a0e0db4089830f0c3a11822f3c35501fa29a22bcc5f90dd114ee5ac8b5b0de62d7227fc23f049639ba1d3c04109fe0e9a224cabf08922af222dc69714e910be7a882431d590fae347906e836f01240db43b1809a02ba1d7c59314290bd67c782391e9d087e3988606836f086c70040e9808a4de2070c3fb226102166e782171cb901fe1ec83eb0ba901f61e983e50ba9005e17a8017059a0e22034c4ed06b24d6a00bc017036e03940348d81024e033c5664069836e0394070801705ea01f403483d907a60214514807e810b005c07080e500fa021403b8c05043d021617a80eb16fa2d34168801701c206dc07280e900fa01a473e864d2576484c042848509be30ac22d408597162eb45d38b9f0502046a03ec2f504420bfc042807d011a073c0f2425f91fa228401a41e591ea23dc01a4069836e039400b806900ff087c06292d080ef01dc5cc8be680ef01dc5c9857f172901de2c1858517c501a603b81b701ca03a40758579259a137c0708017169a0d7c1688ceb16fa0bd4909853b075e179c0f2807f00d20ec4684825f170e160c5d88bef06522e820f2c2f50c9a4aec0f280eb053a28a4a1883e307ca11cc21745e7920a2344473453987b64cca1d7c64d053a1c7429c911b07360ecc1d785e714520fa4217453b85ea193490980e901ca005c29d8a5522364abc1c7457981ca038400b8b4d05a239f407582f50af2193422d92ba8af34a340748ceb090a1ccc1c740e981d639f45a682d1002e0384072864905ea4d8c527845b15224a345f58ceb053a210c2bc838f036a1aec0748bd3114103a60748c0519992a4609382fe908703ac73e8b4d05a2005c07081b701ca192417a9363149e116c0748ceb053a2fac8558579205a50c222dcceb053a07745f5871d0a72116a224c2811575097e5d98bf306522e8a0dbc0e5036e03ac1c7825f0e4e4b3426f425f836e005c1c7825f0a622f7212fc1b7013603ac17a851509be2f8466d8b6d1e1a4d8a0dbc1b70c92039417a936323821b1439387231522005c12f844901c2005c5a682d11cfa33ac075829d17d615e62bd845b97da15e2224c2f5010e089212fc0e5159906de0db838e8397097c05b41b781d62d34072801706be39f4675812705fe06dc98e8489090e11d42868b4f23822efc71e8f951fde35fc81441b781d6072c2a1821f090a11cc0db8b4f08b62f445c18bf317ae18dc224445b8c5616145c68b73173611245c741cb81d2072c15991c108b614ec52a821e8a772f145e4445b85ea03ac24284730e662d3c22d92130ab6295405b853b07a2130e2ff860288b72f9c5bf8bcf17d206dc5ea86290893130422441cb81d60bd495d8bcf17d22e4c10f8ce9090a072a03bc0e500ed0bae28f8fe484c3116c1a9421f97b22f0a0ffcacb1591072e26081b797be2f6c2c28b9080ef2df45a6835f26ed005e5a6835f16fa05449bb8016803b210c664401783960e3c394873102a239f467580eb05ea098404d81b707ca0f5c03b80b7002e00740ff407781d6072c1c7872902a206dc1eb83e505ea33ac73e873104c2026c5a6921309864264736838f0e5e1cc42428077043e4a320dbc2f501d633ac73e81cb071e1cc439482610e5e0bac0db921316a614c45aa4b5387e617320dbc0e1036d0bae17a80eb19d639f40e5838f0e621ca413080e10e5e0bac0dbc2f502a2026c0db804d016e02bc1e980cd010e01dc5148ede836f026c17a90ad01d2184c05b80af036e0f4c76742eb85d6130e17a921303960e3c398872f03ae121494642eb8b4a097a130c15121be343c17585fb04c245f490983ef0ba50bae1e8916e839705445a6835f1cfa33ac5be80eb071e4ddc26190df09be072c88186bb0e4e17ec130c26105d62d4c12481551e1e310c0af8e4a9e1f057c72d4b53823608fc6218eeb02a63a2a175c2eb00dd130e5be8b4d06be2d4c09384c296ab3c3c0b1806e898705449bb80eb09be0bd478a80e9019a130c93b80af24263c3c2a48f2316a93c3e03781551e1d3c8e0cb8ade9e2b3c540b181551de53c567d581571dc12d4e04d815101d60bd49b18b5319b62db45f08f0d83a63b3e78681fe96a70e3c393872316a63b3c04380cc9d9f05441c787230e4e2d4c17a936323822a4404d80e101d23b3c05b83d31dbe4664786c07701993b7e946808901993b3e1c787270e460bd49b182f524264a340e980e9170a15ec1d98ccc96a7054417a9363013603a484c80af07a6484c63581d3251a07fc03f806907662e125a8c00b2281131e28b87ea8987054426384c295c70f441ea850e95b72d445a98ae309d22b6a5a9c4eb09da2d4a73ec2f506ba0e22736c2f5215a07fc30981b69cb3091c8ba4e0f80ce103ca034e01836607aa5f0c3d307c61372175c2eb17c136063968a249a3f102c2c68fbc9a1f0f5ca3b47d18fa2) (ReplayFast.packedGroup 6 0x1c045074cdf95561bdc5534cd582f6471a669c40517ad333e3b3877d0f324a5a666c583115932b66568929034a2472665c05b1a19332649a894e998f0ffc7528741197f057c5f740c384e21d04061837b071e032c44845b586f6000a061c5b5071e030c13845b58b6a09c465f80a90e820e3c1bd88f302aa058c78593b9203932fe1388741071e0dec65f4bfb8ece2fec3b440c381861d022dac5b504e133062c08a2e996b32d418d831f132532d64c08329142d25ee4bd8981064226ca4bdc31b063225ea656c19b0332280a2dac5b50e820e3c1bd8891197e1d0405488f302aa058c65645b5996a16d430349558cbe0b4416a865d12a916d63a0838f06f616d46638cc1238223cc0b193df1eb133061c7874106f633044484cc7996a0e3c3a0837b112233041bd89f907c60f4c00f80b70b824caa2daccb5071e1d041bd8891002a0f8c1e9802d07b60e6c6da8cc70b6a33048e084e309c23d24218851500864c4a663c39b071e1d041bd8891201e058c4798cc1815232fe11d8980996b1d041c7837b141d32b677c93b91fe902668f280990b0247323c7d33d0f1d1d9610c8764994719142ad49598082094c4ac80a2826f003c005877b208e04da64bc21719e507860e981e100691de607f82ef0ef219a2642c273254131d604e84ad1755134629184d098e747ac81b413782e604da638c3fb26cd310e104871d0be9301632f8c04987f12c49854c2b91fe3542607c2691ef5301632d845e98070b342bd891e96df018c105857a947f102424c914e90bf095c3b9826d000242123fec5c10e3e1b12356c6850c7a1c3436042b989d2218c678935b05724a92355c4d9219d1aa6393863985e2505a2f3c68b0d8d14de31f855a887726ac38089a8869703f41a58a688873107408e87fd08750e3631486ff0cd10b863918b2083e7050485a41098c86325c3208cbf0c7a3354335866d02120b8465681f3064a328c1ad838c85c3190c64b810916de0b843208cbf052a18fc665863d19aa066419892670f561ebc3a68cf10ffe14dc2368cc709821c0c35441098c8232fc21c8c0f0c7a33542438cc7098211d466086271856042221cc66b08724b7465644398c8232fc21c863d19aa190c64b863f19960b741988638887311d4660841d0c7a33542438cc70982189c3d7874d0ffe217c21b866b0c7e332c3218c970c7a335496e8cad0662300c2a486aa83e730146428643192e0a5431f8ccb19aa18cc5b782e111aa1eac3d7874d19e21ffc42f81f30a6e11b466384c1087a10e42a486ac8a6f2dbc3198431147e33042468659083a03fc42284531532145429b84010932469427b41f399e2190c64b82e1052a184c5f4819b199e331c2368cc10cb2211c2f383a903e615ea615c0fd02062dbc23a8cc0980b0d7417e839098070c0c2438931198e1c0c66a4bcd89ae1c94868474998061d2464b8cad198e03945e64c03998e32b40d28b6e8e93334c6638cad0e0a47846568749198d2f360d18bcc8e93334c174862f18061d244254c03865e0cc418c8bcd19aa328c93f819d181d157626c855c97e70be41c44befa56602925f6c06507792fae82a935497d3195c0fc85e697cf16145444be38e360e3a5efc9b9137d08262fa82090bf52f7629f857b073e00d25edc3ff1a4210625ecd13f04da102c90549cf8086164c12289ce97af095c1348d2f0b260014000822f208621725e2c0430389272e134817b13952f0e5e28bc290c30ffc4304bd599ba337c3808cae96b32d6c5ac8701165d2f4e1ff942697a3411c2c687b5001a41b21dac6610cbe0ed25e7c7f1046e41725e5cce519ce1c0465a4bc985860afc0c74ba98dfe13045d445b78b6e17141f64bc5978a31743798c5a978b1bec37b8c70978731d462f870118e52efe17882f903d92ece35886b714e92ec62c28a128b570f342d54bad807a415a5d3c3f3019a4d0a5d1c24307ed19de290927a8a6f18c433b85370c192e862a0919d0c492e7e1ff80bd23f2231a5cdc00124811ede1cb87b6973312cc0a44b958a2e126496d4b9384ae48044148831208e1d8c836800125e12e460b484ad143a12d40c74b8784e64adc5c38c3e971f438c8fc884e971b40f44084b8b8a5a361a5c3c05321d61da495b4b7d807a2df25c1c2691a552df68a392928773019c2ba83b880eb0ffc03a8416806f00dc3ef476580a64a4c3b2906c96e7164c12490c692e345cc4b89132969f148c20d4b4d847a300c8c64a81882218045404b2b852a0d2c82a82a88677131419d86a886d70dac342925f04fa1b0c4bc86c0869f18b45e5834f0cd12c8617e88f095cb0d8486442a98c6a0cc4154460ba1fe4c72304c41d087510e6304860b087121a6278835917964d6c4038868959705041374115822a4aaa08ec0ff02391aa631988d50f5e1d343ff885f0872182c3544ac98d1a23842e94abb87fa34e23f6c58d08161fb2548c273007e090c5084a7da09231ea4b4c52f12d1296623e84770e790a8600a82a11aae295611d800290871654205827322e6482c01e91730ece1da43ea819510860e921e7c273079d28a653e8a08942b146c7b748438b024a4a3b9c26d08164cda3a8c37d05190a8650a80150ee60a845608d41108600ec3a88d56942b36fc150801519fe164c87b8d8e9237034c48d885c932f1c043a042a1802a0a846ab4939802a))) (q (q (ReplayFast.packedGroup 6 0x16e42bc838b0a721614354ca2f126a254a2bcc39f0066007c1cd8a97151a26442bb89350bda25bc0f589a9037a0a0478b453985be0c042dc85c1054201f41f283d3073e00cc00f802d07b60e6c1c585850a72197434290d5218a07bc2bc86898bd615da2bcc3d3003e259c4c682231cfe022c05945398b72170406185790df610e43e589670d1214e4302468985f200cc00f86a903de1a223e5c39f073615542bd4579873e0e6c54f893512ed10e61cf839b1992282a1c5c5b901860e7c1cd8a890aee15ec2f582c1059a2a4c1c586fb140d0c0608482df00fa030c1cf839b060210e42bb857b0bd615e43e58585151e1bcc54947cb859a0b040618aaf15661bdc1c88a128af30b7c1cd839f00fa042421c85770bd615ec0618579155e2acc37b8555142515e61cd839f00fa0b7c0848301087215dc2f685bd0af617ac061855508762f0c1408f730af214541cd8f71083619963f787dd09c915e66598bcb156e1c0c50d4555859a27aa21cc0c307362a5c54d86670cca1bfc5178a77090a0f0423b846b11a601ac525843914bd0c0608482df00fa030c1808a971a5e2a6c4b386f305f21f2c54f4301873e0e6c2bb839f073624d42f5896f12e61bcc4bb410985be030c1cf839b060215dc49a857b24de17ac51c82c1059a24c44788109072214d650b8a1b0dea27e42418a028213289400f803303da030c29a8109151e26ac1428f17037e2752084c0c30e061bdc5438483021114d64b986f712ed0c0651282df00fa00cc00f89c9060217042dc89230c7a07ac4c6896705c206ec7a48a0a8603289403e80c3003e00c454d8535153e1bd4180453580fa2a6c16f853517c6282a29aca250186007c0188703060325b453b42df80fa0e7c1cd8a95126a15ec16082cd1aba2ebc16f8391141d01f603e83010aaa14d403e8ce7060215543a6856515162a8c50782f90af231e4468457981860f941e983db0ba62a9c0ed86f32502088455582cd03fa15e2673c3e507b64a546d448d18b8e263c3228a751ace1a2c4d3822913d91d366c38aa28aab357417e8a0e860301f406185550cb6289430b8d5d060219b46c086391516171c5538a330e06120c53d46398b0225aa2aac07d05be14d62bf8aa285bf0b7c55143018602357216fc37101860e7433186fb19ca2a2c55585c70cba1a143c98c79261501f60618033003e0a8431c82df11a214d403e81ef124619243a688250aaa15fc37d8a93127f19743428a748aab18e416f853500fa248c2aa4825942615fc503474d8c7214d416f807d124624fc2b28d0f1dbe39b229ac2df0c72159406185c10a6a15fc54787010c0a343c503453585be18e429a85559b6a3c34456453599ce170431c80c30a6a2a3c3818a73090628aa29ac2df0ce2189c67388d103ae17040dc85a5018600cc00f8027006214d42aa88250e9a3d64786848311621c0c44e4f59947626dc154c2dd0551339e2b282df11a2181468781d7037218e45098a070a6a16941f283db0ce2189c3208555104a1d347ac871719cd3d664d989f913f60ab424488be927f26442bf898a91a30b7c1118639127e36d404588d09a1f0f941ed88bd19cf0be4a0b85fe927f0b7c1808221059a1a2433886410c22423c2b280c307a6181429c830f1dda24fc68788c3090e339c5134d0f803e00c408c9468927f19c43208223003e00c4046946885bf18e41cd893f0b82343c2c08583151e2a345158a2508fa271452382df0c6a0f04238848900d6296c21c88ce9a1f00cc00f89630afe254c4b7847d144a07b400f8031091251a249fc6390066007c03e81eb127e343c4b1857f12de2894498894905fa07044a78f49865a3c92687c5810b062a345128931138a0bf40dd8a07050e3c5a49fc98b0b02250231cc5bd127e38f466685bd127e38f42dc839f003e00c41cd86050c72157c94086270c9a192c6878ef91e470f04787c08901e9343e2b280c3073625cc4b78d4112ae1bcc37f866712ee257c6878361061e13f41e0808912b601ac21c88ba9df3160c51b46398ab216f42b2893f1c7a355c2dc80c3073e0e7431c8539215e3be46a0843b0b0608a44f84ef9a57e0bc43e54d519ee208f47474639927e16f495f8e3d0b72030c2f886391a82160c5578d51156524fe2dc80c3154a24fc77c8f0d1e1d24fe49f85590c0a2a942dc85bd0aca0e7c1ce8f230a7242bc43f888504522232791c0c30be222d445886f311593be60618ef91e1b0e6c04583c09cff4bcc73f8e6f049a397a49fc2230c0a2a942dc8565018624fc786808b1e1f28dc51d8701117a27e2786c0c3116222b438088bd112124fe1f283db127e17fa77cca3714761bcc5204da5873636342b58da4887710ec4cc4edf84763b3e1cd8f7b0ad63dc273ece7d132135066a089729cfb2abc19a8a12999b333443d4e6d87363e9c2b58fb09c7b0e7c019801f0bae380631f855e9b7f12240474db5945615fc51b4da987360e7c2bb8d8d1b4a15ac54a4d8f95462a546c3c58312d536061e9839f073a4afc2af91ae9abb0f941e9893111e218fc2e64617857a185c4784c77848631da697cd2f1535355e4c8898d0b0625026a8c6f7142535064a7870112dd34be54b8701141534ae54d8aaf0b0625ca687c953146e34262c18a2e99e727e451b8701147533ae5558aa30df6283a673c5270a523f92672caa71546) (ReplayFast.packedGroup 6 0xd2452b86590c2e289433889351382190453b829505ba29140fc8a270912233407f92ee8c2f030c097869d11a103f616f830101861c0c07e88d1025e267449486170d3b1a7453986a989aa1aa234ec95f0d12160453b46178692030c381839f0736289433889351382190453b829505ba291432b81f9144e122436088cc81fb0b7c180839f0736120c30b82370d5211e434e8a25126a121c388899b124228bc4db88c30cae07e416e81c101fa2caa388ca47133e24ac54489c5119e0d2432b81f9052a0b74360d26701fa415234ec2df0d3a185c11b83010d52120c24386c11482254c3448cc08d8324ac0cc88ce8d532a9471e469d860224cc243819911ad1a6e2418a328c2f0b7c180848311ee0b7c1808483130a4e2444a44d58b7a14da1a5c2e7073e0e6c1a58be903ea229449a887a89a70e7c1cd86a88603030c3808907060227c487983948603030c38080c30602030c1b8860519c90c061ca837119ca17c421d88ad271208a44c842df82a2007c01882df060228949b5430186020b7a23dc36d27050b7e0a880c306e2007c01880f701e2289416f848519e50c06061870105be11ec0cf88da837f234450d8a170dea280a0c9c4d3141d01f603e8a2500fa06fc0a8801f00624dac07b41338c2e24fa097caa70e0629ea03ec38f00fa030c51e8193037e0c0409989f10d3600c40a883e3029a030c4848711126e04bc698893f0c921352099c1330326030c380869b037e05441c7807d19ca0b7c3448d2f0afe2a3c4c08cc883271a6c01881bf02a20f8c180814d071e01f4061839f14261b046728a170d921a2434e86ff1a5e280c0c9891d06da141418786110ab62092360c38f142604ce0df8151003e00c40998dc68d370e3c06186c11426286c3798a17117e1a6c1c786c1117e284c0618a1b0de6285c20981bf02a2007c0189328917f030c1c786c11426286c3798133142d1b06061838f082600c40df815107c60c040a6839517621bec4fa86c112da24f429581888d8304cc34d44d582a23322180c1bf02a20e3c03e80c3003e00c418084130d8213541ca46c181860e3c1808413037e054403e801f0062284c50d86f3142e135634586c1189a03da209c4d521990c061c780c3073e0e748578413117e0b7c5098301142d22fe0df815100fa007c01886c10c8e03da209c1bf02a2104c81c419393ba05441f183d3025e3bcc271819308f622fa3e5c59300b6488a209c3e3006205346738148872b1f2c38086fb156d04ce03e86c1037e0e3c061829d0c9224fc018815107c6053434c838b1436277450786f90d920e6c4ea81331dde3b441fc8413155104ce1ca839b026605547d38f6107f2164c8a28aa89b8f03dc222869a8d7f197434282a114e91a6e0df8151003e00c407b8647071e01f406186bf19921a1426a869b140525b618e896c9763030c1c7838b14251b06324868b0d8124260a8801f0062135453f865d0d0a24241508a750c8e192407b4a3d8c0e33924c0c39f1b8d14de1cf853692c329ec484c705154506fe061838b037d16a62c2895e89ab135454386fb14fd135638286fd1565134e55586fd14f506fe03e84d507260e3c1cf839b140e39b42d48a17037e253c49a908f104a282a0dfc38f140e0e3c5d884d5071e16a450b84d31212135c5018961136606fc792807d0c7a1b0434589dd12f6007c1318c37015248824b0c38f00fa030c324931d0d82284c342869b8df2286a2d4c07d1cda1b241c785a913021354269838f00fa40cc44844d5871e1a6c503807d1cfe285c73686c90b52260426a8a1312c2075c2c2894e92c3281c1cf8033003e0e6c0f689351b95135673f890907c60f4c51e890909a6007c01884d5144a258273fc69b1212134c1c784d71406283c1c78a070066007c73f8a131246515a73fc38f01861be450d86891b9715fc505469b921201f41cf8ca3071e01f4061839f0d3614dc672469b871e06e403e80c3142e1b2434d869f09760f8c1e9839f0ab6426c326863f13f6136c4d98a130a2a1bcc6e587af0ffe14ac21b87570006107c20e92649cdb0e3c507490980fa030c5e089088ac319342b04da9848a3c5a5f1c37f023524264848be3154d242603e86c491cb0e7c2ad44d3871e01f406188f309a623944838da90e061bf4484890b0c7a1a1435f4da991ca241c6d48a2511d936a647d801f00620a9407788e5090e241a472c38f11e6030c38087050df6242447d890b0e2223940cc88b7090a23da269c38f11e6030c1f180311b52134c48387050df623ec48589030cba1c4434282a10292239453a90390c9223bc476831902e63b82269c38f11e636a403e80c309a623ec37e86ad1215134e1c788f31b52007c01884d3090e03c26d4c0c307c60f4c270890909c61c0423c89069b0f1be45514d8187ca0f6c6b3c35d28d935761ae827699db25042c2898a99cf14143754cc9803e00c4077847b01ed1a261cf839b0d11303e66688a489ff13fc9934baf975e2a2a5f1c07d0c0d2f0e00f803101e927ae1cf839b0bda33b24eac00306123bc24b6c12f1dc106f697b81bb037a2712468c8d1156e1bf454148d18e061bdc54342df85be2abc3828a828f972acc37b8aae84fb0db413e453984e6303a1c5c37f070a3d82180c6ff14050b7e380870314fd04261ae8269128901f61cf839b00fa0b7c08483010b82)) (q (ReplayFast.packedGroup 6 0x223418c88d48383048c31e81c1115a227c06183910e0a22420e0c1c10246192444441c1824618f445681230d6e1bc432286270722478445f82e3109606e4853826511aa07044c5832d140d07060e0887e93630e4444849ab8722048c209893f054229ea4cfc2a1141d26761c88033003e009c018889110e6068c44e46bf8722224409186fd11521afc45a496d806600c400f8027113a048c1f1839f073a0f6c49f8625116a279c3ba875692c727fc2748a1a8d3b1a744bb42fb803e00c417d4301857a0c02499c2c505a20e22495d36501dd24666c38a7a921f18f449f48b18c8e24fa43dc39f073a363c5d7865f09fa191486144fd873e0e6c48e857687230e44091887b09fa22c4454490b8c7a22b2458c1230d0a1974107839f073a0a842f58625114a18f4666487b916a22a4091839f123221ec458889f121622b41c885851145242e24188949163030c09186f905c222b243dc1230e4e22a23bac93312550e461c888a902461c9c302439190f6048c1cf839b072224d43938d0e872321ec48e8d8105f2048c38983908bbb2aac2ee8a948d83091c08d469d92c613b4487433b85aa0b245d94301858e0e22091c6c110f622a4360939b003e009c0478093090a122418081230e6e1a2460741238d82007c013939b011e024c23981230256122424288b106021bc4454871b002e1dd44b6869d07c60f6c28482ed0cd22124425881912160cec4de82b913b1242e52b8a8710d226fc494433b86762ea448589e106b629b2485ccf126e20ae449e89f512160504668496d8d82007c013939b011e024c23f889692d72a342c18a8892bf257c2c08a7292c7139c274884512b525064d589eb153524de4b7857f12c524ce27384e9108a226a2b0c1e30ac124b61f283d30b9a484c2e9462f8c5e22fa34ec69d115924ae2768876923b0f9400f802d004e0f6c018839b04122f742fa469d8d821a722b0c39f0ac1245632d865d0e69235e5518a630ef2235a484caa3152a15fc54548f7873e30e2475ced51f223e340c0827312291b0645486c11161234616192e6917f0b8c4d891e0908b0e741cd811308c1156e1cf86270c5218c42ad8a8c900f0bbc33447ff85de0b9c50947758c6a18a44e846c1912a1dd43608711112a1dd4437839b078201ac0fc86f10e5611ac456889b0f5f18a43bc46c1912a07e4398872d05f21b04019801f004e00c43ba88ad113a21bc177838d1092218c03489bf10ed1eae2ee926c8d8307e436081f9116a1c6438888950eeb0e6c3ba47118066007c01380310e211dd604683c08e23224444e81a510dd1b0638d88b48d5303f41ce839b0226118429793c081fb03f40fc8a16825f07e40978ab68d3b4e6c00f80270d3736fc04944eb89d629ba32bc347063e0e1a32ac39f1c010b7e1b082de826f054c09b42b98dea0ae21f5c65d07d519061f9938a8c3b0cd460040698dea01a230bc52b125914d602593a885c318f417043b9881e0ee227ec361283507e634c81f8876f512c1db447b880a3da223cc249276911b61ea877488b7010c838443b87ae3daa1cac3fd25fd0d260b1939e867b0e7c1cd8934860307e445842bb88ee2f0a0fcc38f03f106f60de8963129207044a042ab8912432a0fcc0fd03f20c0419e801f0062432c4fc41f981fa284c061812f14360cf44d9863505c61bfc50181f90dd627741928cf308d614cc4ff84bb08ee27ec46a8a990ffe1eba0fcc0fd0186284c37f8a03067a26cc1718635052a04bc50d84e709fa14144ff891d020607e44ee832519e60aac42282ba855703f450982e305550aee23b89fa83f3040c07e8a130ca6030c672812f14360e7c1ce8691215e48546d685eb087634bc1aa81f90576201c2bf8845140e192c4fd433d944a03f40618ce5025e286c19e864d0d122094697433d8cba0a7453a8ce514261a246978825250207742c18d40860312244fc42ad855a23ac195897c855b0cf419488ee825f03f4061812f055a1bcc1c78a1285bf0f941f182d106b6116a156c0fd071e285a0dfc585151d04be061812f0d362a9c37a8a7a825f007c018812f091211f451280f4825f28ec35482a1025e1b2c06186f5037e29cc16f848708f22f0a0dfc67501861bd432a807d0c620ab4244848308fa23342388a25148a295c0df89c0855b030c37a82ad144e11e450f42ad8cea030c37a8655055a289a16fc65b07ca0f8c3218a750d2e0d6c83e42ad80fa18c42438a2508da230c4db8a23037f107414a854f0a8a4a9c156412f8d9603f429a80c281fb030c1b880fd0d961bdc0df82df072903f609780c306e233cc07e812f155e030c1b88ce5156e1a2469785831a823c34458412f81fa04bc54182df890628ea097c0fd147612240d288de81fb030c38182df060203f41a488d1025e36b430886710d390d2607e82df060211e41a4869b090627ac520846d1b5a18443398691090e19c44a98a1f1456230c51189df145e0b940fb863301fe196420e8297068e4b5a1a4c0c3073e0e741cd8aa50c7e28e424386a919be29344b588d7152a11b4857863305ca195c0fb8a6313da03fc14b8347063e29a43d588d5144a273207ec2df060203f41a4847b0c2e120c520461787ca0f6c1cd8c4b0906185c51c86a90bf1185e5198953145617ac660447b8906290423d86110ce10d260618703073e0e6c468899d0c3a) (q (ReplayFast.packedGroup 6 0x7c23b80f085b74d8c0b389b883ef0aec0fb87250e42005c1cd83c1053a005c058808b10f507de15d84d70162005c242813307c600cc00f802d004e0f6c018839b0186431429986c50d16120c235851324a233ac2dc83c11e1a01ac0f584f126c60b0416d8bdd106e10e444f862b11b627c45338a97023a0a5c07f81f68c571bec2c28a9289e325dc4b786fb129d13ae14382811331134e509828712dd0aee00b8485057511ce1cd83c088df005c058801f0062022407743918cb618f453a435192f627741a889ae871b4b7c058432f865e23b418e89ae865f0cbc18c88ee826719743428123002e02c400f803107360f04786808902660c5c45880f4862f007c016802700620e6c16482a117ba363a099c63d0e1a04ca0fbc1f7062d0e1e1f183db0db21422131cbb304c50aa631a82a925321a9a1acd05300050d4e4ca8993131224444348986866f0b441638bb285c70b1c16f40eb930200cc00f80ea85bb19141a742b784da01048d9427f92322aaa130c62b0ef107ce171873b018507960f28a8709d624f20f2c1e5125213a449241e589da13c452b4123873e0e7413040eb83ce0e4a073c0a90379005e0918a27002e27e451980e701d628dc38280c304fe1c3c51d89f9146e0ba43828033003e009c01881a3033a0794490836d071a214c3e7865713be1a440f9427f93f2289c0758a370e0a030c1748033003e009c0188737034606740d281e51242230c072927f136e18b44ef87cd108103ae4fc810b01d62902085c2a104fd039e51982a1002e048c08580e704ff1c5448780fc81cf048c00b8a33021627e45138a370e0a030c387827f056e00cc00f80270062039a15bc9f9144e067449086a9091509fe513827f13f1042e4fc8a2714821bf406180eb146e1cdc085827f834a230a085ca27148200cc00f80270062042c50f80e781ce068c0f2410b85d21bf4019801f004e00c462881a310920794431819d124249fc4ef868106a6266c2738fb881d71bf40618033003e009c018871f147603ac19b8331063e07944db89df01ca230c0cd8acb124103ae37e80c30e3e28ec0758865103219d481f8a1f034a120446140eb9ab601a427384e91242211451140178246005c07583610e26417c51982a1127e191c31e849481d7005c0918a27148228cc39380c30df20b8451b4017947607e400b871b1465005e51d81f90246005c4a9810b01d628ba085c10b147607e413f8a41144e288c2748a3b0cea07e43788a370e660bb44f5838d133621241ab9462821728ec520867503f21bc4513810b145e09fc51b873305da27ac1c6899b10920d5c43186d300d2139c422892084ff1cb427e410b947607e4075cef90e5a28ca00bca3b148219d40fc86f10246289c10782f914660a8439684d3146e18a407580171092218c3d5806913361abc4904017a3c2201c4db88c30216005a075ca370c5207e43788a2309d209fc433884d100a0e348f08807056e26dc46192a501d6287a13fc67503f21bc43d582dd0d9e266c49085d904fd048e0918a3285bb0d64278935a82470e444a9846f146e0bb409186f10e621c9438c89f9147629041a686290cd2214c3e791f714560e1c16e41238722254c2378a3703f228ec0918585145511be4a9872b071e27e40fc8a3b0cb60a841cf839d0c7a189434589df0c0e17044c282870636046a1c8c391146e1cac84781f914750e4610784d30cc60e440fc8a3b024636d21c8c20f09a61bc439887250e3227e451d8a4105d218a433a834d0cd221244318d5b0da21eac2ec899b04fe24842788a2308de06644614387824628ec0fc873113f20a144cd89eb1a110b761c38335066226144db85bd0ac1048e15087250c8a030c49f8a410df60e3c4fc40b1912a02c42418485024611cc16e864511450b764d888a905ba030c091839f07221bec4868a8c872322a41508123127e0e445494473873e007c013839b0782023c49a88a1114910e65098825140e161421c43919152048c1a7c39f12190b7605881230e4a22a2130c29d0c921892058c391112200cc00f80270062227405881230d7e1c1448540b18162048c38884d9112e0e7c1ce80c30d721acc130888905ba11cc18c888d053e49fc857862510ee22d4330865b11360d3c4564473824602c435986b908e51c46058812307c60f4c43984dd0c8e1c4406186b304c22224197847392da0a844544351865a25f2130c12301621acc35c839f073a0a743128261088a0d2e32d918284c30f8c1e98350838313a453140b18246007c1e981c1016602c41c883e300660e7401383db00620e6c448889d115217043fe90d1115a1bc4387865310fe2224130829523c21a2c93f91851092157443b850f110a33c444b93710696226c437847310ad21fe0e088a902460f4c00f80b10166434438788b5072222443fe88ad0de217040198031004e227432480e501da1b1c43788970ce621fc9b6477586123b52316c0e723c219a431689ba84c300cc00f80270062227445688b5111a1dd4444826123c1227e1a6834713e921fe1a6884910c61dd436942e392c2283a0e0c1c105c61c4635f889e85c7030c171812311521c7c45642e383821c4417180c28e23198c1c88123082626ac49f8705133d0b8e4ce83910e22039c072889f11221bc409182e9033a225c4448c5110ee18b4425927f214e) (ReplayFast.packedGroup 6 0x224097801f006203c20fcc017025e007c018848901e2001c1f180e703f2042c32d80fd0cd60a8453a839b002e2394300932109aa120c23883db0a12122409783d322521bc412f8535031207941a98757055a0b3c2b582e38736402477e885b20010b3e810902b10b63c4a156c0e7000e2a6c19a8a0a84bf150c0a891cd07c6001c07380fd07a644a400f80312166001c1f283e30d2e0f6c28480e701fa1bc40a081e506a639dc11d875683f3005c244800701ce03f4337866b11ca04bc1e983e5003e00c42e9921301e904be1cf909b0c9610c42a1800701ce03f40588033003e0e741cd80171e1a11dc23e87370e7a0c5c32e90af0c0216f453a81e70db2208c076800701ce0e8484987f3082e000c1568cb513e5039e003839f0066007c0978473002e18ac073864b2136157c17185bd156a079a073c47301620b3c0fc80170c561c6c209812f08620f8c019801f07b61194284825f02a203b449381ed08de0cdc75480e71e990cde237812f0986111419b446f88e60b3c0fc872d002e18ac09784650e36104c237425f859e07e4239872d002e04bc23284130c561c6c12f846f83ca11bc20983e3059e07e4239871b07b6005c097839b08ca14241cf857b05a6319a12fc41307c6001c1e984e104be0cde1cd82cf03f211cc00b841307c61c6c1ed812f08ca1424804901726a63e5212fc413059e07e4239872d002e18ac019801f004e00c419b84c5120e097c2c288e889870e6c16781f908e61cb400b83c100d604bc232847f0de2104c2928a7f14ae1ebc4664473802e11cc0d18413002e001c16781f908e61ccc1b0839b17e60e24160871d1b1d11ce23e812e859f04bc00382cf155e11f400b42cf800e04bc00b82cf0c5625cc0df839f00660e6c84d85bd0c96157c1e082e327660e22209c12f08ee005a1c8c48f2726211217dc0eb03450b7e0dc862e85b707f42fc42cf800e2a9a097c0170c5604bc38b8007059e1c6c34481f91a550b3e097871706c20e7c1cd8d8f0af607ce1608388825f001c058812f03e61cbc39880171e1a13f46c742c3803e00c455a80f483e7005c058839b03e607de04483c083e707cc1f1801f073a0f6c018839b01ea0bc41c482cf06be143c69e41f3800e070617e801f00624f9407a864305be0e220d1c39f0736242449a8bae8267069446940c387c60f6c284875714f60704555407781160892003c0b1003e00c41cd8017026607dc0d180070186104c23e83c1144a3c3a003c1a303ee04cc00b800703e6512c2398077176611f4653407783ee04cc0d1800703e6005c0588473011618f403b8033003e0b0c47292df03d50b0e0fb81330346001c0f982c500ee4c7405882c320660d42162c29f0d160e42161c06f000601d408d4007802e0e6c1e081bd002e18ac16e801f006602c403b81f707c60f6c09980070a1e4e240f5850908ca022401882db01e906f606580b0800f005c0fb807702a20b1438f801f073a00b40138031073606f40038461108a0b0c1698bdd05f511be19b869d069f25ac2c28581152d0cde53985a914fd0bee00b82dd0c56068c03b81f7026602c4019801f05f6032c05481eb26c610e46ab832d13b22704276891685f701bc00183fb0162105c3f887d520ee1fbc8238033003e0e6c06580a903d651bc7934007802e02c404481a300ee07dc099839b091e079417d818902ce001c03741bd802e07dc03b8151058a1c7c3ab80170162022416e81a300ee07dc00f839d005a009c018839b05f6123c23082c305a62f7409983e507b606f413384c2837b005c31580770066007c19b81eb26c606f47ad8f651e990cde058823701520cdc754882b203d0cde8ee8f651d710bee05880ed0aba1a2c96f8350858b18ac15080b107c600cc00f83db07361aec5d985c10b720f0416289e703d602249b1834b037a10c46a28d47172a350a0d1c2bb149e068a15dc0b104ff005c04580cc83470e3c49981a3066e0aec5d941a3871e1c8c1cf8ca3175d02de6f6885b1c7d01de0fb813300ee02dc0f9801701620334045839f0736068c1668d810afa363a0d1c1f7026601dc05b81f305f60e2205bc0b70e4601dc0fb827f14f6068c507427f80ee240a05bc07703ee04cc00b801f0062030c13f847d091203c203bc077016e1c7c30340b783ee04cc05b80c3071e104a05bc07703ee04cc00b80b107c6007c1ed80310de21c9c05b847300d60224237864902460d3c34586b3029a03c4232850904c206245aa81e50a9210e43ab831d13c9064e47d88cd033e280a05bc60f03ee186403b86c7088a2f8203bc01707a60e7c00f839b03260a8431585c10b7202dc278862d0d7618045d9857716f601da316c4f1002e064c31585c1003e00cc2dc81eb07a602dc0fb8133016200c40618413018a24aa278c017003e02c4018839b078211f404480f0832707dc09984f10c5a030c17081928c5b196c1f186bb0e462ecc47a936f002a0d646a5800289e307dc09981f304fe030c19b82bb12662eca15dc2bd0711098e1f283d3073e00b41ed90d514ea1acc061860704fd098645b890711f2098447e41f7806213c431682bb03ee0a7405880a90c6a0b1415782628c6b005c15d848303ee18b43928c6b24262eba316c017090607dc23b84850266007c01880c301e22f341c78cea8c573c3405841f7806207dc278c017090a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c03e80b107ca0f4c034871b0ba61734013834f1b1d009e034805d000e01f438d83610cba0e7c00f802d004e00c41cd857717ba1b5c1648a75066e29b41614069802e02c41cd81f700ba01dc003807d0de20e7c1cd80c501aa1804398857700d22a5c54d88d3149629dc3148807117210f206ac2f1125903165e1806980ba01dc00b800700fa1bc41cf839b078201ac23b84650e6618042bb8a971536234c3d78a5e80bb005c058839f003e00c41cd83c10112031402e8561213603d202ec0c5002e02c41cd83c10112007c018805d071a03ba02ec1090542017432f800700fa01a439280c5002e02c41cd83c1011201ac00f80310d121bc41f1864904c64b7c91380f108ca3c54130406980ee042400b862b00d203540758317128103ae07580770212005c31580070736017403e839f0aee01a42ec868913d61bc42ad819f10ce213433482e90871067e003807d0de2067c4d68999069a49a20cfc00700fa1bc4177867524d903ae03b8109002e18ac02e806913d6069206ac39b00ba007c0188027005a2f7416681f2818b042400b80770c56001c03480c501d633b42bc40c5800e08fc3644069800e0e6c034405d800e01dc1cd805d00d33dc47b983f90cca105a02ec077152e06f454d8629021206ec00b862b12ce0bb4329800700fa1bc41f183d30736067c1b887310e3629dc54f8069120213842628fdb1fca36541fc84170fee1fbc3d387dd051a0eb433481f506ae017406a4069800e01f438d8a9f0e6229dc54d8629016206ec4c680170c56259c17686f1073e00cc00f80a9018a0994334884910c601a4497835f137e0b0c84d8bbe833f01dc0de81090376005c315896714160a144d1819f0be2180a0cfc0771416005c003807d0e6e1214469819f016226349c48900837b042403b8a97002e18ac4b382dd17cd06ee00b862b000e1b24019801f046e03ac17141a387ca0f6c2fa8007025e0ae2084c10905760bea084c39b002e0f0408480170162022c003807d0de22ebc1c98aa305be2732084c561034501de03b8007037a1b2408481bb0e9a0e4c0ed898e80ef06ec0848565002e01dc31585bd1aad01de0dd8017016201dc3a6834f811643621a5c0f708fe03ba19bc3e507a6191c32585cc837b06ec00b85a5073e426c0188981003e06f4058431792e60a1450b42ef92ee0a1450d4109821206ea171c1eb04ff001c12482451e4906ee2b28017069e18ac49b4109846e001c03e83e507c60f4c1cf8109041e09fc17182ef0ba64abc76784d305021cc44d48a7f27760cdc2af864b0c9a3f0c18b89d103763cda19bc237156a4afa177c109041e0b743a642e38b06042215cc2491f610ab6003807d1ae635d45d94109846e005c003807d0de202c41cf839b04fe01dc150862b05ba18041e0897312de3b3c6d280890c5222ec40382ef1096429c40c81090abe19344a4833926a904262d28237000e01f4378839d257e4c2c33986a7066a253c0848ab480ef001c03e83e507a60e7c1ce83db0e9a174c3c9864503ba01dc94a891d17661c4c85783511ae501de003807d0676005c0588da517660af403b427f846e03ae00b80b11e1a03aa0dfc15f04b202920d2c96f13520a1450941a18072064e0b08cd4825f17744d3410b800e01f436b891c81fb31e4003c0b104fe001a073cfc10759001e097810b002e001c2418bae800f001c07380fd02162454097839f07361cf439c866b023a15ec2bb82c90dae29d208eca8b0c722a52085c0e7037e042c08e81a1034a23ca08ec00701ce03f408e872b021606fc08c81928217001c1f283e301ce047408582a10cb603f400b866b14ea1a5c39583db08e214240df8cad028206220dfc00701ce03f408e872b021604bc3788017091211c423e88df119a238c46788c9118a18cc26082b90cea21642a486a4823b04bc058839b002e18ac1e08089037e039c0978439002e18ac08e80e7000e03f439b8689025e06944af8a76823b005c058839b07820224315812f023a06fe46d88cf0b0a22ea08ec017000e18ac097811d12e606fc557411d802e11dc315812f023a291c528858512ad047607387ff002e0e6c1e0806b000e03f438c846b025e1bc41568a13151a2acc53382e3023a19d40588777103247cc9c4899085c7067c48342ad802e18ac235812f055a256c2c28a5a855b005c1cd83c10c66001c07380fd00d61bc43bc425f882e2e6c93a41f9a2324534765412f825e005c1cf855f0c9a192c058801f006206f61cd8f22825f001c07380fd01620e741cd812f002e07e412f82a1037a0f04297808906961cdc36d86d92616180a12fc1f9002e001c07380fd025e02c400f80310e7a121478690e107ca0f4c2e980ea837b07e400b800701ce03f4058839b0c56097c0de80a901d6180499082ad002e02c41cd800701ce03f4315825f037a02a40758601264215641e0808903f204bc1cd8823016202a400380e701fa0f8c1e991290a860e7c1ce80311aae0cdc39b848f072242bc2258461029e486c17182cf0826406c802805b1041104e1cd81c7082e00043f787dd07563eea171c39b1046039c20981c70002495c17188211f6d104e475827309d6251219bc5430a2a0e6c41180030eae105c98887ef000247a2156cd5701ce001c73e82ad0b06253c19a8972862f29442608aae84bf005c058839b0782) (ReplayFast.packedGroup 6 0x11e69ff82e688e743cc9bd446f89664572235c9431db5081e294820688cb12c42d182dc889f3b749278f9e889b1e9c9f841af835e4f621cfc6a30b560e7a221d3f11bc90b5e16b82d1030e27ba21eca1d1cb510e63be8799046510de2cd917a885b05b43b844138a3e500a1c3c38717c609c21f6c6bd08850f96297827087c7493c78f43db82ce0f4e06d8b991f390f3e13b85f6875b3b0c9278f38873f1a8c51042ed81b612d4176439d8b321ee21c8c11907210e6e20882f706a50e462188534871b3d5c7968f1c870f0dec83d436b8f1a4c521a9c411252a41bc16e4351815231621a7d3f11e490b0e28f93cd1d91078601f854f05860e92003c00703c10d3600385b6868f001c8ad4203800e080a08ac00702290cf6003836a8677001c34941fb800e07ea082c00702090cde00391d8865f001c2804317800e25e217dc00723310bde003868685df001c92e42ed800e3eba173c0070eb50b96003906885c7001c8dc42df800e17a20efc00703bd0b7600383ec83b3001c0ec4035800e00d2162c05b26710b0e3ed876304864ae215dd25b0fe20ae686d879916990ad60058fb4855b090489e42aba1be20ba154c3ff079d0a7e29f85fe84ff09a4007413d8b26092442787f111ba41fa007c309094606048dd87670efa1e64007813c84cb0df462a426388620986093853484171fc43f78799208e3f4a102c7f10fde1e64823906d00164fea0fbd03d0fdd07ce2cd81f283eb1a8429184cc83e7180423d41f198c602a45e3400f801e08b20f2d157226d070634a8314837b1e643ef41bb885a4c2a0d2c03b192d068e36d8c42833f129c929413382ca43b2097c6150971048e5a7837d1401047613992908217105c3f888dd16e500de1358213047200da084c16d16da026c25680ea81fb055423c40eb800e036c02591ef029212d40c78bc9020e044432782b501dd039e37b86fb16d103562c68bd8818b05b48b640c3a3f21292058c00702d212b406d9227096a28741f8804b1f5e13842818bc92492063a03ed0ef072901de1848eca80bb0bcc0ee92ba8067001c102820b006900c600390c91dd20c3a016c3f901ce213a013d3e316bd007e946871d08bd005e19882a8800f007c019800700fa005c013805d0c56120c38f871508fa00b426a86550062079a016c02d00ee2a3c31b8a5280ef00b43198631148d01760168627004e196c00b800700fa31e453a805d15162394358847d154e18cc526405d805a009c00b863708fa2932016c027000e01f4016805d0e461c7c507405d804e005c02e807708fa070203bc02d142e01dc013865b002e001c03e83e307a60e7c1ce839b08fa120c335847109b627ec501873913fe107426090af0cb210dc7ed8d971b2a27743fd8a750cf620f408585690aee282a03bc027002e001c03e83e307a60f6c241872d0e2a280c50b847d08e2136c4fd89630a1213047f7405d804e122400b402d802e00b417282e70c56009c00b8489117500b61b88027002e001c03e80b1005a1c3438f805d09fa247403b80c51b4501de016837100ee001c03e80270e420b1438f870d0cb6005c0588bb308e2035463580c325be0cba06ac027000e01f4386871f09fa0dc402e811c80ef001c03e80270e3e0f9402e83d30ba21c3400b80b109fa247403b8ffd018b0474097808b286501de013800700fa1c3438f84fd00ba005c0588033003e01dc0f5808b2866068c4c74077804e001c03e871f04fe263a02ec0270c7a0b1432d800700fa239435882ad0b8e048c1a8402d804e005c003807d07c60f6c1cd802d00ba120c38a847d091211c428480770d92180441180c509aa00c61f18027002e11c423e848907ca0a7432d864314ea1a5c00f803101e20f8c1ed8509000e01f43788acb03ca0d4c3ab823b1eed03161f183db0a120f9414e80270cb6190c53a869705ee001c1e9801f0062175411b90ad01e219040a88acb018901de0138017091211f4058862b003e00c42d2853700ee4b7c07840c583ca3f9c5f78e9480ef009c019860a80bb01740164069889a47d202ec29d004e196c3218a750ce60dc400b800700fa0e7c1ce848308e21ce41c3810b215e005c013847d090611c402e8659073e0e6c2bb83e307a6136c00380691fe63f846d08ff9089a113c28d8a7713c615bc2b481f080d3005c013847d090611c402e8659073e0e6c2bb83e307a6136c2448007152a15ac2b3856d1b123f747ed851b13c62334522834701fe4f5202ec39f073615dc1f183d309b6001c5358a4314ae297c2608fdb0ad63fca016c017004e007c01882aa804f005c03b802d004e001c03e80c50e6a11ac1cd806907a60f9402e85cd01fa197c99086d714ea189c24283c100d61bc446b40c580d20174003807d073e0e6c300857680ef01a40168027000e01f439e86890e6d01a60138077002e02c41cd8a0b00d229dc1e08089026501a603b8a97004e282c174800700fa1bc40168a9b0c52005c2358a5f0cd2212c428860908ee292a016c02700ba01dc156802d141601a414e829f13920c644f4406980ee00b40348a7700ba001c03e86b707c60f6c5d9893f0cc2279c54f8a5f09d2366a034c077005a001c03e8725152900b602e800700fa0cec47b402780ba001c03e839b004e1c9c19d802d067a1c745d7402d800e01f4013872700ee2a52013c05d002e)) (q (ReplayFast.packedGroup 6 0x3a447538e7309e2000c0168d171a26016c202839910ba14243b3876906e60df41bb87d5073a1f847578503258a13940f9856f0ad201a4754450980b610141aac35510b913c60168a551ce513ae84f85f8825f0bdc09786c28867180404d825b08663154208853289ab40c408d44d3809e03d49c284d285fb2ad41c482fd03da14fc5c2443398ba314c57f88d90b7e0bdc862808b03d10f8e1f18e05042a37da1fcc32515d50f8e10c82171e350f1611d8f8a810b086404241c38dc24ffc985405f859a1c7448f402d87f24acc21981c3005a017c8958a0909fe10cc1f1802d07de057c0a983c51dc1070e0e1843326a6380a268c42b08c10f8e1f18c8f00590f8e0e183e31c4200b40e191ad1c0d0f8e0e183e309d6380a239c15f02350f8e86e802c8387070c01683e327de11460b0815f02a63eac211c13b1dc10f8e0e18fc512ea00b20e1cd990385087e0b0815f1f99070e21983e30866108c10f8f7b00b6063488c81c2843f00b410f83f908a23ec422881111dc208f40a98bee88a3094c65f41118b360fbc1728110886700b4020884f258e1fc40af90db231a046a211c423005a213c3f890db08663dd43609350886700b442787f121b60fe4219823d17de10f60af8faa88671e7c0164423805a213c3f890db0faa087c97c927308620544024812701e2036c72a417798561892016cd9902ee00b402f8b8f02e205cc21e417780b600b402f8177171e44640b88173143a395a0bbc411005a129c2958d9e8223166c1f7809d095a05a450e80db05ba12d40c78111021a001c17d922707bd00b6016805b00be1424016805b00be0fe41cc885b225a2e7c88c92571cb61fc43f7817102ee3aec2598a2d0fba4b14272844b0ad20e749bd912f1d1643cc0a8850d1a46349475d852f1d7a3a6421984d0805b016c02f83f9073214dc88c84731a3634747598eb1109e2e3c931802d0cfa1fc43fb817102ee05e40b982670aca15bc225880f09e21b2c36d8eb70a5245242118451100620243f287bb0cf2135229bc05b00be11cc73a91191d6207cc75b89db25c911ce02d805f07f2216c8968b9f22321fbc0b890470fba413c96284e504ce112c2b289431c9639dc23984f08a1f166c30085f48a13495c75a45038a9a10d41d0443787de180421b44c98a2e1322280c01b259513062cf84c089fb1654558446b98e247e4960421f80be087c23593531cb90a460198bdc845708ac148449b8c022bd21cec49b0739087e02f846b27be39bc10a8239043d13c6208851307ce17fa26ac6670e0d11ae235803919f2419c6458f1688d7135483384fd09e208f423544f189fa419c27844fd87f24e5426a906707f21d5479b44d589aa1b0411e84d489e308f478b44d5a0ce0fe45f7859702a61352276c5311ae11356761813b1be512167688e0302763dd2235d0dd1e39113e00d922687b743cc208923687a70d1c0c743ada50a4c3a1cfd1fd0fe90e362cd8a8086cf093c01f852310c10d56969876c85d3126428b87d726110b1677091311d810aa611d823284a33e5c84b8f1c840f07dc984413d87822bba02fc05f277204f41288b8f02e63b4209ec251040e04f408d420784a2081c02f805b2232500214ac7a70a3e1fdc20d425180ea081c02f8b6d046e250c134876d0f4e42a4037423382e60c240aa8232840f081c9a9805f02da046c8e080b116da08dc04d8f171da20aa46858f7b0ece0c5c3be94051eed087e1fc82c4840f017c0b691c101364d4c9ef805b2232495c78f83171e41070e18b8f7682071e9c9804073842a4d0202fc05f040e4d4c7ba405f840e0e34039810300b6495c0e18b8f0cfa496401681710896159402f826700b6005488c885b043e4e940b380db173244bc0928b291ff2366c1ee83e705b20d9c2ff421f80ea3b420e1c05b07f244b488c8b9f10b61fbc0b890470385040e1c682070205070e0e1816708d5070e827826907a63b6a081c05b24ae0f8c4278b8f0cfa496401687f10fee05c408183550cb2099c2b2856f145a23743c887a70e8e149488c885b075a152c1cf81c304a236a20e1c54b0b6616b42c581c31ef634ec7bb41c3842a0a440e1858905d20a545f54073871a016c10383f90a4a44b45cf885b0fde1fcc3ee819509ca05c4066805b075244641e083db090a2cfc5a2821f0e562cb45a381990b0601ca1f1d3531ef10f6e711924f1bcd0e3602d9257040e0fe4292912d22322e7c42d87f70fde05c440790470fba413c27282670aca250c08d844f0b3613547bb4207840e0f6c1fc8399071a213c5c787f102e205cc46e883322923b5c24b924c871b4d4c7cb420787e60f6c02d911924ae4f7c1c691c102ce4d4c7ca8f991dae07cc0b9820704e10e361fc838d1eaa105c19b87ef141a3b221edc05b07c60fe48968b9f10b644643f78171208e0fe44a1811b02160f6c23543e387f244b43f887d5259e0fe489687ef0fba411c3fb880f0a4a016c5cf885b2232413c99684e502e2099c2b283e32382059c4a1811b089e3b642cd84d5882207cc2ff84d504e10f8e02d8b9f02e2446442d84eb07c63afa275c3f913b644b226ac6cb0e1113362a483a111ba1332269c797224d13362c98fb32291068e20881a2898b033493b44c39c0e35f46fc446588221192260c4b105b912161c78387165911fe1408c7c88f7197406d90f3287d) (ReplayFast.packedGroup 6 0x3cd47f28497042a12fc77880030a6e16260ab81730812146c0fc93cc897f3dcc1f9833700063f9c0b1824d06f605ec28d81ab097e1e2a293c0731e6a0d9c20780731d223f9401f92450a4e14de9128fe68a4f16243ac44cb849a098e0548bfc83f31e1c3c2877d208e4a1a039c36704c631d42d5809b062e06241ff80732262105c3f7904703f200040e38543086e0e1c1c784cb02e605ec76544cb877e3022162c3ff02360b1476c8f1f02e6055496787d3208e1dec94342c5a7021fc43f787d5259e3afc161c1552079098e039836704c648941ff84cb2262105c3fc878d058a3d541618f2a858b0ffc292885b058a14dc76544cb899613d642d88c7110e3afa131c3ff00e60d9c2cd85ab07e6026c882849700c60cdc89884170fde202c1318f5509ea112c287c3bf2241098e03983ff0b560d9c2cd83f30136441424b833704c6105c3fc878d0fde44c420780630a4a168c3ab8163262a059c2cb852702e24ddc9028f5f21e6143a2d1c367081e16261df923284c7046c13184cb9f2a038478e4263918e058c3f88a2d04c6132a2b7c597240a0a561df932280e70d9c2d5809b0ade31d418b818901360c5c63a85a300e605cc2c492e50836147c7fd83bf0c023032039cef5052a01ca2d1c59b07e6026c88284ab062e31d47bb811b0b463b422b7c3670ade3c5491285b280e73b0c0398ee08b6716d42d98ef510b63fba2d9c7f90f1a1fbc0bd851f207a06ac770837b1da115be2d583f3066e16d43fc878d0b663cdc79c8f250ade3c5a2d9c5ab06ce0fcc19b85b50fde202c3fb87a70b36026c882849700c60efc890844b0b6613d61ff817b0a3e13d22dac8c727023fba2d9c75700e63dda1dbc531076d07de9c0815503ed16b612788608b570d9c2d4c0cb0b3d168e18a83bf180d167e03189468b33010c2be4597808e0dda0a5c4b315c643cc0a5457da43e4592234c469224115e65e488008adf149429b456b870e2b122afcdaf10b634d2210c42126010d9e02a829b1e7e3dfc10a823904d20d9c2da828886cf06c411c87a30f22418c7ec429b80aa166c2bc829b1e323c9c134837b07fe4d5c9d6836702f63b141f982e51e850d9e065825d15f227f457f429b87fe01542bc829b04ba157c01f80a30eba436c84987f122ca4bfc1b38c7f1fc50a6e04d83f307fe0a6c18b91310ad50a6e1ff856f05360cdc2cb8d7d0af9165e2928bdb1ddd0a6e2b58d7d0a9e010c14d8f828ad70ffc7b8856b1fb9162613492a30fdd160e134893a8afb3e0442d8ed28af315e478c823b1e4d15e61208239023515de134817b26ad15be8988fda8ad708544e545698ad239841238f268ad3090c8804341800627547b98fed1fca3bc413483408ac301041ff91dd1fae071a1b3c59b1e663f6c7b88367007e093c4a88fe304ce21843008b750a2e3f722afce8f22a239822aec71d0bed156e1348309068113263f88a2d09910d0611d815d068250d43e0454b8b36104423682dc8a8b010472c45278d421f5c69c449183f6088221ac5cb02730bdc86240998a424722034c40500b6152a02ac09900aa01a4088c25b16d901560888055013a0c5c034405580aa00b4729811100061f4418480690b360fbc17780cb02e621c44458acb10e904460348055005a3aa404c81111ca6128c0ba80030fa20c2409c877f0ed6342a200c15d1ca5026604c8068875705545c4409987de0154016859b013239cc04d82ef02120eaa05ac0cd01690eae01680990b360fbc02a8e7301360bbc7c6805b1daa46043b3877d280a000a1d4c23b07550dce1c3838f17ee02a456c4099805a0ea404c813b04460f8c066813c81330fbc02a802d0b360264177809b1cc608e41b94099805a100478280990ece000c3be879905511006016817b21c61dac3c48401046e31fc001824d1d8e3d4c0aa93b6880300b4001802d06e60eae13f8ec680ab0eac02a8069080200b4341813b1de110068d683ab805a3dcc016806903c23c6c2cd83ef031a0bbc7c681111daa000c96a89b528090156016859b0756381402a818d1ee601a41f782ef1f1a441c78d81111daa4b540a989a487570eac1278435005a387c04f80cf075606e41d48213044604f21d5c52700d2027c01683a90ab6033c70f83c1005a166c1f7889305de38dc20080411bee33f46808399022211146f58b3d25aa054c36a84a30eb2473400487dd0f6a15342a283ab0b3212422adc02d214a094c0014527897601a228cc3d50b990d4e2328352891714647574435a88e4b3a034c02d00d2122c7c541e5861207921edc3db26f507ce0c081e48133016c01691df1a163c12034c48b005a3dcc0f98e05007a325c78d915500d202640b2800283e700b42458f7300b61014035855b00d201040018165238e49cc49391cd0ec21d7c21a854f0f8a1e24123802d000605ec29381f31f19156e02d8405005a0fcc2ad8f1b259e1f4c82391df1a163e3419b8ed48ab7000c0b191c102ce3b54184854b82e60792293c271070e1a841a48527216d14de0bd931485270dec149448b805a000c1bd848a8a1b033c5a24509871e42fa281c26904724cda278d28109e1122e11d8508884f15fc599430f8d1e19749858559095e109c214830f0a660afc47893d1091513c661a84b90c2a157a1cec0dd01b612e21bbc09d01b600d21b9c21500b6101499c4069805a))) (q (q (ReplayFast.packedGroup 6 0xc02e803b1c6a37dc70f854f07c6381412681231bd641040ae82690f1e2f1201dc07700763c6c7a5800300ba0f8c111808501360fcc8df81811d8e05747638003038208ec184832a830301dc01d808501360fcc8df84b31e9a10240298f1b000601741f1823b052500ee04280770302048c02e83e3007607840fa403b8246017403b83e3044600ea0fac4bf068100ee01d8189019a05ec569418191ea35f463c412380ba2e9c042403b8076325c7f3407780ee0a6a081c23b04fd01de0c080850246166c39f809b062e017403b8dfb1bc237bc2098df080ef0604042809b07e646fc2cd81230e7e070402e8223062e07d410c807703ee3c9461b8c290476180408141f787f6026c18b859b0e7e0fcc8df81f5092e0e5c01e8417038e1fc43fb85430f4e10dc3dc93dd0e820e1411540778eae01dc765823b15d6305405483aa83eb046c78f81f71d7d060610b808501360fcc8df859b02461cfc02e81f50382088c18b8181049a08541918601042a09346be8e23099638a210bc08501360fcc8df859b02461cfc02e81f5092e0c5c1628e0283eb021404d83f3237e166c091873f03820174111831703ea085c18c84210472040e22d8103071e3bd47fd838b0612309222dc74126ba0e2c5024421823609c47688f770a3a09041848c2706464b341c58c248633085c01d854f175a071c1fd82410ead07d6042809b07e646fc2cd81230e7e070402e8223062e180463f8237042e0c8c3ab85310a3e30ca091c055024607d402e8df507fe014c99f8f18851b1a5418841f5810a0a3400a812300ba07d46fc8df11bde0fcc19b8de103c2156c6ff41f58246021402e81f51e3a33a41ff8053267602ca0fac123010a0a3404d83f3237e0cdc24b801503c2326c08d81f51d7d0a3602e8319024637e46fd8df1010a37bc05993090fde411c3fb87a70fe21e641fd823704d22174146800b045a0c7418f82e886330c6402e80b301090c6602e8123046e0c647958f1d19d23d54081c3fb082e040c3fb4319810a08dc02e81230a4a2e9c18c803d21ce13d218ccf171e4a086421041238246017402a831922a2387218cc08506320fcc04d8465066e048c02e80550076132411183c108b61354109824d1831135601d8c971ee1116e01d8237062a439c22d44c9a1ce046a18cc12300aa0c62261c4c92611126e0298502863300ec9be831888b73e04769815d0612088c10b832b97122bac0548c1486333e047b8857d1f05078630085688247078422c8e0f00ba4dfc04283f3066e126c111809b237e125c0e084c30a4e0cac24d80cd071e093410a8aeb02462bb4714831908b50cae6f181f584e205740fa432395ea307c61480a9172e0c8c18e832b184630bc9b28c3a83031d5c08d8de509aa0ffc0c082390bf904be300812e83c301749bf857303c1166687993590621130e2618e208937454470841e180ba088c9bf80cd093639041c7853303c115ce67482151c06166470440b380960fcc06680b28adf03341c78aeb15ee2bb45788703063e1d022b4c40f0b364a5404d83f3237e12bc232838d0db617d4104857304ee18941ae86b70e6a18fc5a94527871a1d2c83544f18ba2232c9cc44b986fa0d5212ec04b02ce4de20f0c3871859021604281e100ba0f8c1118e6300063c6c129825d11cd11ae12781b104d2412a1b3c4b7237d090e57d8afd06322bfa0f0c1e1010a3a440f0808500ba387c1218217007e28243ae819525250786042805d03c206946eb408580aa12e4042805d1bea398401c85691e5102161b38c75097213c4724805d1b9a397411180850192149c43c8601062e39ac2358e6689e312e402e84f11bde0ffc6f9939504a637c2278c4b906ce31d402e822320f203242b784f1062e21e410c8f168adf0fec20b87ef208e26849608ebe8a4f086457a409982f6057c04c44cb86fa147450244b98972017463b91511ba512e626584b900aa069474744bf8a9e2df225cc4bf09720d9c26583fb18ea00ec10b8a791c9d12fe07084b989960d9c02e82230192021443c831726fa39da1b3c05d06ce12fc6f98dcd008212e46fc44bf86ce12fc73289a11e3912fe1b384bf0a4d14de02991188a4f3974873803d1cbd068602981a089e3268478f44bf87fe492a1b3c05d06ce12fc27881e11c4113c61b384cb807e0ffc029821720e6479462381950fe6065c96144bf86ce00fc25ccd3f24890d9e02e83671bb2014c83987530faa4b3c74943a9819e14cc5784367a6fe01746e98043118e1fc43ea91648513057481e42218302145c91a41c585e60882039c3fb272901761b38073097231d42d5809b062e000c02e8f4d07523c6a02ec4bf00e612e4001836718ea07140aa84bf0a9e0d9c03984b918ea16ac04d8317038a06240b9816d024e370c5bf805d16ed071602180031daa09341bd854f042a09a40e287a5051112fe1b384b918ea16ac04d831700e6000c7b98fe71e6a3bc4126827e897301cc1b384bf0b5612e47a58f8b0a9e149c7818173244a0d642cd809b07e644140c484f100062dfc2658ade89730d9c912852706ce166c2d5809b07e6441424b8045097e01cc207806309e2000c1ac85370a9e0efc89083b90852418425c82f70baa4a6c0548387071e2eda29bcec71e3616247a6452786ce103c031856e897f01cc1b3859b0a4e026c1f991051ee6) (ReplayFast.packedGroup 6 0x9da091d0f326b2158a08fd09110fa252c08040e78532039c67b8b36820f103c2f58294820309c411d874081cb12c49fa40d9968e1bcc5a54077979632cc67186f71961019e3309390800f16a4003405d881e2552003c05d0c020a8401d8541081e166c067811f05660abc51280070042019c1128d6b12aa170c8df84b7038205bc06c400780ba180408f8a2500760acc06782a10a82001c16888c101ca01dc0b780e301da12dca1f830d174101de153807681cb001c46082d100ba180408f8a2500760acc06782a10a82166c1b6836501b205bc08080ed013a44142df86971741036603b80db096e0532003c03b023e0abc067805d0542013c2a0800711a2073c0eb822506ee0aac16a81fd02de061c86f8abf05b608a4561400780ba180408f8a2500760abc150804f0a82103c2cd800712aa03640b780e301ca027489c81e081b3033c16d937700ef437c96840078c02289401d82af0542013c207859b12aa001c0b780e301da039404e913924e20b6424781830a65001e067803b0c020e3c1508541081e166c4aa8077020e158c0c390df01b22b145618871000e0c6c1554107855e0acc067838f009e027406d84b72272001c913814d04ee0b6487981830a660b941388449020e271c0af8322820f14cc06783a9165e0a1c5814077855e0a8402780030e8214a4091818721be0b4c06c8107158e01dc23b90b28247000c3a08529055e0acc1c7804f013a036c25b9139029a0b6487981830a66167208fc05d054200ec2a0840f0b3604b4460811f00460084935806712aa170c19091be823f04b4460803b009e033c02e8601071e0a842a0840f0b36047c4aa814502a205bc04e80db03b244e417f88b309a610c40a58533042e048c223847b287e20fc17289c706563fb2172d45b0531085e29980cf00062a740e98b028297085c0a582e4828b033c1c7814505b70c442b18611054f036c18c4145a6ee437c2b5411f825a2344460803b009e033c02e8601071e166c0c78187013a036c172913903b216fc17f827713860b8c10b8acb03ea047c08d87410a522cbc5888283160504b601d804f019e0174300838f0372166c0f481ed0b861704017802b036646fc196834505b605bc0a2812d05ca07d42998a9d02361d045978b27163a2d6c1c082a70f7a4d8216dc2bf05b600ea196d1bf054200ec2a0840f0b362554190c129088e3ea425b816e80bb16a402e41ff83fe0c8496441ff962e0cb459141d382361d5c5ca83308287000c3ab83fb172a2fbc742405d80ba103c2cd803b0a8207fc0a181d30566038c19cc16f06d24a54a1f830d0b31074e01d804f028623040f6802f222e07fc02e8541081e0ce407a81d3091211d4890433982de166c1b49295067217ec1b1943f273a191c28c43398b361b7487986e3273a1aac28c41d3828603244608026828700ec0ff805d081e166c94a85410286074c15780e300ca05bc159809d287e001ca3a4027804e2bd2198c23d1d09050e02e81d302de00ec0ff840f0b364a54157806501da038c159804f013a050c89c80070b9e09dc5d08685246d07fe16481fe863f0824182c2770bf507d664886e9063e0cc458b41d38076013c02e840f0b364a540b7809d01b644e40ff81d303ea04a407a41f582de036c027809d227215042078277246e0f6c879847b273a191c94d90c883a700ec02e816f01b6013c04e913903fe103c2cd92950252103c2cd805d02de027401d80db009e44e40ff929509a607d40e941ff857a089456b41f59166445c67a41d3881e00ec02e816f01b6013c04e913904ee48dc2cd84eb252a134c0e988d1031e1b8428286db0a0e0ce40ec83b30925074e01d816f028209dc04e8143237e103c2cd929503d2172c0e9838f071a42c20e9c0cf060a01dc23b8a59004e15ba08fc003070e2bfc58c8321164501762d4805c821b073c0eb803507b2174202ec05d0b36103c1b4803b021a0acc94a8541019e047c06d8340823f033c14e83190681017601d810d081e166c94a805d023e370a0acc1590005047e157829d00ca013c0e793db03ae047c2e883d901b20d1c8b3405d8b36103c086829d00760abc08b80cf00b9045e46881170449017601d810d055e0a74207859b252a150402e80d901b60b6486f857503fd0176157829d00ca013c0fa81d300ba0d0686f8acc83eb0ddc01a90df10e104361b8803b081e166c94a81f5009e0d0410d821d021a0b641519472821b018c0864341809e4fa40f6802f036603bc09291e283eb103c2cd929500760d0402793e903e90dc615f82cd007616a416d436986da0da42fd42db809e089488b81ed005e5144077834b08d1045e81d82da821b036422e811f021a045a1a0c03b009e033c56690df26e6036c077913905fd07d60f6802f036607d20acc15908023a9a19cc5cf0d56270a195c0030246249c191cea709163aa218cc4b702910b1606e844101e90a6e220930a8527338466e86fb195d09fe5cb8be517e108ae22c851283030604622861d192a0c8464f421788ee209a0fbc09d01b6013c89c805d03eb04a407741e1a2ce0b620c0c371191a3112091cb1d16060ce41908b5b107e2c9a042d44f05f501de93880652241017606d809d05660abc25b84b5244e019417d85ce807701dc02a803b1e7e0174715937d1efd00ee02e8085007605b4262403b80ee)) (q (ReplayFast.packedGroup 6 0xb7c5a2418d819206345128b21002d063606c818ba00e3a9471989a104e1041e179810682ef000c740875700e63e9a08fcb41027a16045a141158372169400bcb4916362d2c59686750dee005a06cc0d91691019e01d9155000e0f040648066805700ac00c40e58a66050c66140678a66050c59f4035822a1182015ca251642060200cc0031d023edc3ab8fa7008248ba003c007244a0062003c03b003201240038c7500560b2c16382c9002a23d430f8dbb1a6e09a40c88277122500ae015801900c6001c207803b0b360e3c3008c7f1ace096c06581008057001c015809b006a1aec0c64035800e006401a8601077e0eda01ac02b07d2026c00380cb023d00ae2cd803b081e1504003801907de018c03390d5220a12ac031806709524c2c32085a88033001c00c83ef07da001c00c8317007600d4015840f0042019c0148c750a82166c0bb80e504de185a01ac09b01920a84453402b881e001c00c83170042019c014803b0a821af435a817680330064180803b000e1504207859b006a180421b9295005500d61c78019800e31d401d801905960af416382c91582005447a8cff1b7634dc0c58225019e08640ba8ad28033001c01d85410032180421b86bb122a00ae066855921ca229c5d54019800e0fbc01d8541081e166c0ea801903ee435200cc03b000e07f463a81d50a82166c32080cf023e43940c482b30076001c0fe8c7503aa15042cd8641019e047c87284ab11fe00ac00c81c1092e0fa411b83ef0b9a103c32881f5054e000c3ab811b153a445c1fd814f0fee1fbc3d3880b006a085c36585eb265e13ca10bc1f50e8228641b74035881e00c401a848308e22b6a08fc11f175507f601d81d50a8215648728bab03ef026c0c6c0cb023f0e1c447402b8cda0ac432840198076001c2cd81d507de10dc2a0840f0ba217540c682a121aa0064015809b019207ac460925f023d0756168840f0b360b5413b92a88287050c29485211861074e6578c69050e30ca0ddc4af187d063651282a703d100d620783b9076a00d20a5cd67063d045e07d89d7022d050e4e39022827f42eca2d859d0e0a2daa097cb49167e1c0c596406580ca148c28e823d1d61048e10b8b06820f23044688225207607f42ff40f395ea2c141408b1280cb08f4191403580ca449416c400780761504207859b000e026c1f9909704b646fc09f8063189e019c01a854b095e1194278930b0c4a190415986470272021c4e14035800e00d409f4085810e074a01ac03b212e313c1f9809b237e096c207825d03820624097803524c24abc083838f077e103c031806726460ee407985ed06de478c0914035881e018c03391bf05ee00d498581d5010a10a40449120825f096c1f9809b0b36190409785d0828317c40a5413f807645540034035881e018c03380490c3e00d40dd91be8247103c03180670092025489081d1022a4f6a080c049071229b48c5408580920b12003c5a9010a18041c7800680bb21f40c6887905022202003c59b00ba001c04281010b760a8401d85590a820c8208bcaa51155040600380850b72180406781010cb6197407382711a0a37144d08d268203033c00380850b7216ec2de8601054200ec2ac8541061a045c01480dd237e4c2c3478123063a2a940804117807615040038559010a16ec150830d019e16e42de8601022e048e51290df05322b445628997159d045e02780f706963ea41dc82ff03ce009423440858246166c2078d6714da0b94003803b009e34b408b80850636079c0158326810b00ec0fb82e50b36103c091804f1a5a045c09f8d67252a001c93083d9010a00ec0fb82e50b36103c091804f1a5a045c09f926107b244e46b38a6d252a001c07a829b1ace0e3c36b8304827f038c18e412da1e60c7a091c2e503ee00ec0278d2d024604fc20782e5007634b42cd929503ee15040038559025904fe071803b055e103c2cd9295000e15642a0926107b20bec19c80648247048c172803b009e34b40fb803b0a82001c2ac840f0b364a54096c5c50641048e1728123030249841ec93990076013c0fb859b025a05ba091c2e524c20f649cc803b009e34b406781f7000e103c2cd8295027e048c93083d9273200ec027859b025b036c0a0812c827f00ec0278151081e166c94a939d02de0da409f913902861d2c1c64143828610c409484d2864f00ec027840f0b364a542ac85410b8a0d341cd82f7073a0a6c07a42e583ee103c2cd92950076001c2ac85430a8208dc2e482e506430c340b7431d80364efa18dc2af0b36103c6b3838886230c4418d8333064e2c8a18dcafd063a2bfa188cac3157a0c6c562411791820be408b41f78076001c190804f1a5a07dc188429582360a545528b35160a0a1c57a41f7881e166c94a85590a8212dc25a81f68643001c01d85410ab2103c2cd92950b92150c11b82e5061a0c460678340861b02741b342e5802a31e468a898319fd0406073810085b72cd45b186fb16cd04063a0810115fe512458442a79166383c23883b885332b14568833515790a563a0824396ca2d8c3808b3484532ba41fc8af6842f2bfc3808b08827317042df813903d107fe0ff824283c3327464983251975074e04584948287000c0e98142829f106c001414b99520a0c64141458a46147475891dd1fdd04b62079139029e43cc2cc85fb061a) (q (ReplayFast.packedGroup 6 0x1c02a865b144a08940f793690a7e515403b85fe80bb00ec0108055000e166c320801901260cdc08f805d0229024e003859b00560064208803b0042005c024895500aa19041f785c3036e35ac065808f04de01de37291b080bb03ec18b80cb042e05bc86f837d158900ae01d80210b9e08dc2cd85cd07b2006420892950c82005c003805500561b9402e806100ee086c04584eb0af6090c309867080ef0154003803b0b36008432085cd0b9e08dc03080190822005c1ec8049020228940834061998e401a02ec04900ba08740e693db21f204148f3405d80920182015c03b0b3617341f78641000e015402e80d88043001c0108017003201542cd802b0b76024c03b811f01f6022c08b41078196090a010c03b0032001c02a859b005616ec2de8093023e01dc0108aa503ba22bc3d8822481270cdc01d8411000e01542cd809b062e0b740dd855f1b55008601585bb0076005c02480770042032c049407780760064208800700aa166c16e807703750186065919e802f001c1e0803b000e01542cd812d025e018432080c9165a2d2400b8b010b86047c08a870306fa053a00bc0190076001c449831716922cb420881b900aa166c2d28107002e17c458782830381041e5128107168e17c43808b0f050609c2030c03b22aa16ec01d85590aae001c00c81b900aa16940648060825f00ec2cd812f0c821432097c12d0076076c93083f30a1904b601d80070032104402a859b025a190428680c9027a2cb45a488930302170c08f82dd025e1bdc27d8b4a83032d040f48a250b0a2d1a096c03b000e00640dc80550b4a155c2ac802b0b76033484b8061831a0fac44982de805700ec00c8411000e166c94a81c318850066003803b0b3600ac30081d5009201842e683d10032359c5f982fc8203445c28081ed052206cc275401980aa001c00c82370076096c01586010b3601842e6817707a20754080812d0dba43c2096c02b0c02166c03085cd000e00640ea83d100aa08dc01d825b02ee04040659295009204b40fa81d70302009a080c03b04b6032c300859b02021b7439c87350bf6121c1b1809703ae07d2080c03b04b6032c300859b252a012409681f503ae467a030c02b0c02001c1038061059a0d841ae855c80c300ec003801903aa078c0ed8055046e096c0bb82070056155c0658281126601243008101030201845b782770bee43cc5b082288503025c5a48b1b14da0c941ad8b24840f01540038019046e00ec12d817703c600ac30081b90b4a032c0fa90f30e721cd4241801683ab00ec00c825b005618040038030803300ac30080070076166c2e792af0e86017c140801907120bc46c181d483031224337914280cf3a7c74d8e9d040e394200cc03b000e00ac30085cf255e019c879859b0e864a5414086d72616017c1f983d90a8631fc02a80190302037415790f905f50a060158601000e4abc1f9803187821432015c03b00560444018412b9efe14747c1403180620154003823700e60e3c015803101960fbc2cd8055000e04ac2e68237022a05dc1be8b3116720a0459786ff0dea2cdc59d8a250dd607d2140c37d165a120c0738b370bd6109a095c23707de16f403981150196435a018c38f0b360154003802b07de00ec2ea811f0ab2155c9308031019604ac073865d21ca226416f40779a2236342b08daa8057001c01d80550b3600ac320854305020e3c03b42818286401c7f190151c2a4c4203bc02b006200ec84b81430b3619042ac825b07e64984299809b050201dc18782de850301245128aa511e2175c18e8303004a432c04a42179f4e000c7408d691f6d00ae0158237000e01540658073028a05dc03f837d0a1207de7ff8fdb23ba3a720a7c0031d02160c0a7407f9efe39c47b893e710d901762cd85cd19720f442fa831f041215ec15f861311e100ae0158031000e0154065805d0dd60e3c1128a250a66050c5ac80d880bb015400383df007606dc03f8049050207dc10b8a2500b90a0602a80070a66050c06c8b2f16ba1bdc5ad426f83d2289407380d8844b06047d380031d0201948ee4145828a2a7474d90011fb229947ff42178b3607bc3d6829e83ef166c7728d6b052235742ff406583ee046c11e8e808057001c01d80550b361564065802b046e17242de81db00e6150c08a801906fa2cd457a8b210aaa1c745b0405d8a66050c29d80d88057032c01d8031000e085c32e802b15ca0d8403281d504ee498416f88bd00b9019602482c10436049c8a1402b80aa00ec00385430ab21bac015859b044a047c08a812300ca14cc5ac422580aa001c2dd824301b1085e02a8007019600ec2ac80310b36019c08f81150256085c03285330a75085e5838b090de62c2a095c049154a23c42eb812b234d07f61be81e083ab1c740ea41f78476091c73841d58b360f442dd84ea83833dfc73881919f0235a47b8411fa00e3a942b08fe2822b3dfc73885611ee10366803900f1d4a35a47f140cf885600d2033c59b07a216ec6214031800e166c03383ef038206442e680cf01b217ac2f783c1112600c4460811e81b3033c02a800700ce0f040e083ef0b3606442ea823700e603640678a25071e00ec00383c10229033e0e080ce80e7401c7528fe300e640520e0d1550075064601d85590aae001c03383c107de06e402a85a50192224c0c6865d21ca) (ReplayFast.packedGroup 6 0x1c3439080490d7605dc02f81f700ee03640e6802b0b2e032c028808116962cfc27480728057049c34c8cef00f610c407a80f9005600a406880cf02a2022c56d8067189205c40ad85171df501ee2618e9b1fb2056449340798a36312203bc59b03ae073c2e8917107b20c7c60183690c4200d45fc402b891a43d426880f4804f166c02e8064804700ec01086010032166c02e8023004b032c01340238076006400f804900aa001c49c801700421c342cd860100ba00ac2e5802308220cdc1c6820904ce149c2388475012a0144032806124c60092030ce810106000a012ce9b1fb2151477d402380aa001c2cd803b0042180400c805d1272005c00f804900ca1c343908177004a1a6c0118051024e025c23e847101e2054402f8adb02e2018474d8d0d1fb101869c0851f0ff24f0c03f405fa0023f748ee8e9e804b00842cd803b0c02006402e80ca803f001c010859b0076180400c805d0061006602a80071272005c01086b10d76180434c803b0b36068c030809b212e47040a8801900ee455403c805f03bd006601d80612382054484b809b0b36001c01086010346015449c8017009e1ac435d869922aa009400f808900f601dc98580dd0882006203bcdab1b620ba46d7405f81ba4c2a012c03b00aa001c49c801700421ac432d930b00be001c2cd80210c02015449c80170e1a310c1ee803b0d62196c98587212382068c02785c70d76009407690a32336330c028844b00e63ffc28f900880e714944109000804b079c01290a280c3001c010860100aa24e400b85c700ca032c582405f8c02166c386847d08e2310c1ee919a803f301400f845f261603740194021871e017c03083f30822026c02a80071272005c2608317219e00ec026802104b643140f7802f03d2425c039808701e901ce01d915500c3017c02a80071272005c039831700ca118c030407380aa001c49c801700be01cc2e085bf066e032c03282aa80e701cc02f841100aa001c49c80170076166c03b821b011e13aa03bc03b00aa001c49c80170042017c2088073009200ac11b806101f6166c21a810080e7017c0108055000e24e400b803b0b360f040648b2d031600c42e085bf00ee01cc4918b4680e7224c38286fb167e0cbc5a5405f807601cc84b91c100aa001c49c801700be248c04984d909ae02140664093807601cc8e0815100aa001c49c801700be248c34c853301ca024c1e088c124be050c079409380aa001c49c80170d3200ec0399097238205442cd802100ba0394049853304b6017c491808b028603cc0a08c6081cb401c80a82e9201d01ce01d8055000e24e400b805f01ca08dc2e0807302ee039c28a807f06fa04160658b3481cf08dc03981d71246032c09f86eb163d039602a80070042039c49c801700be248c032807302ee039428a807f06fa032c57f40e587de166c2e8803b00aa001c49c801702ee041409580e506fa19742f785eb12fe4ff486a410584ca01fa073c055000e24e400b805f01ce08dc2e0807302ee0514018807f06fa2cd40458caa81cf01540038939002e017c073806500e605dc0a2807f06fa2bfc0458c5281e7331465486fb0e91039e491820f07822304064925f168e2cb45a586fb200e3f8c719803d263d03668b8859b03de14fc275408f926a184c30d86c280bf015401d80071272005c02f85c1011e425c0668b6d01b103961be8c5b0df2317a06cc03b004201540038939002e017c2e0808f23821a6404d81510a66050c09c85f3012603642198c1b050a310206ccc2108fe30b2049cf7f1f060ba47c0408f8076008402a80071272005c02f85c103d2289403b804903d614fc032807302ee3074047837d01b1023e62b8581182d01de1e080c903022bba02fc59b0076008402e8055000e24e400b80310196009c0248a251262445c181808e80bb0fcc85c402b8092166c8b885d11dca35ac1ec81b7052213aa010c03b00aa001c49c80170b3616e42e285570ab200841a9841118861b8494a930b005230ac361402180aa001c49c80170b7200ec02785c70a8600ac010892303a2077402e809b212e470403c808b010e077c07280cf09ae124a02ec0cb00ba1bac0ff806502ed008600380551272005c2dc803b0b8e15642cd802100ee024c02f83e116da16e42e385590a86032c02e833d01e6019413880d9825601fa049c055000e24e400b803b0ab2171c2dc802100ee150c92f8b6d00bb032c16d8fe30e8209c402e8ea480ef1b0c29981430d0a0a4c03b409181962d5a03bc1d304e1017612987448057001c1e080551272005c2dc80cd168900864988a3905820afc92f83ce80330bec07a40178b36006420880170042180436d814a80430e3c00bc019002e180442a40178b36006401d80210056175402e81d7046e0cdc00b8077011601540038641023e024c33880e721e607d4740800323ba3e9a015c01700ba01dc046808b00760154003859b0042190401583ef0b860364048806502450246512847d138501de01d859b004219040658019082201dc2ea895500ba075c02a8007023e0cdc00b821b043a0124049867101ce1b9487c8090812718441f6831503ea085a03bc02b0b860fbc01d801700ba086c10e8055000e166c01086410032032c06c807701ce197437291b121f2479a03bc03b002e017410d859b0042190402480190822))))) (q (q (q (ReplayFast.packedGroup 6 0x4502049c25500050236204819280ef3abc017c40917ad0086017802080cb01940468f9d11ea3ddc2a483ff012601dc70440939eee386c73b83ff0a92359401681c7082e3e0c00080430fe21fbc0318f1f0faa411c1d0914d017a10c476c8171211a165c0b380db056606d418c408d811a019404a902f0126390c7fb8097807a439a049c02d202200540228ff707fe454420b8f5b0fde411c04b90290eae0dec1df85311956330c8588093181a08dc0b993491e21025e1ff802d2022018c0228dc90a4a216c788859701b6059c0da826910ba0304000817126260c6421882b301ed025603a806481272d1465581f12162065c606409187fe023e1bd859304d20d549e9800b289a1e8a046c065011a3ae47fb804117a50236032808d011e3a5487d8dda811f473c4d08e22811b0194016808d1d3e032c1df8b44811b019401691cf0b523f72045c549284102262c6826d08162e4c42f85810bc1021e3b787ec80f3010412b93ed25e101ce1bd825516e620c43d48a7080cb407c7c68b831fcd00c63788031010a01947c6838500e60e3c038800720423c143ab826b0612021a039c14300e501960428079277214a404480310eae0194102930280cb1bc4044838700621d5c76c815500c90226378808500f20e1c1c780310eae001c7cf8b3527723c4c0aa8bb904760d4203cc6f10a6614a43788078810f32746bc8c80810b1bc41c78387020901ee294809080ef00f40e340658a5205cc311839480bb436c3f8925a80631bc4018807700ba0e3c032807182d64704058406982d60fbc07480b480cb1bc41c3800307de14840038b6d046e0194366840700d23b543ba815502ea502421c881a80cb3e44a018f0880bb01c403b83ef00621bc400380850d9a0174001838f070e0194034807b1ce501a63788cbd0dda1bbc346806880f7000c0af86f1070e0e3c1f78007010e1bb4377868d11c201ea043c6f1071e05a45de406587de1bc40038ac919790176018807700e2021436685210de2001c1c7838700ca394c0ba805d010e32f2032c03100ee01c404280890fa21bc41c38237080e1b3429080070082029c3ac880b2812019476a4089810a1b341f786f1000e2b241c78387197902160038ead000e3e440448f09070a1484045823725721d7c3c480850005022e1c286f100060e3c1298c58811350ec4e992d4810b50449d04081889615941dd407180621bc40038feb0d9a000c1bf808102f601c2040c0310de214840038feb0d9a000c1bf805c80ef14843788072806300c41c280770a3a1bc403c8533071e05ec6058109031101de01883850de2032c1c78b3480e714cc03c403180e600c403b83ef0de2001c04086cd02360e3c1c38cbd0dda1bbc34688e1159201ee15f85cd2426021203bc6f1000e39ec3668077019601ea042c37f03c101de28e86f100ed01c60428071010f312c6054085982615e465e40818de205ec08d838f070e04240b681891dba01fe0aa8b7880631bc40038533006101e61c78387195d01de670805d0dda1bbc03886e711c20dfc1ba836d194a19cc5ea8079182100c628e86f1006201da03cc17503320c2c0168b710f7e11d4240880519b2211c66b407787f614747cc817b08321fe43c68349023501ce03983ef07f61474378800700ee01e405c84190fe2436c95c823715920fec28e84190fde202c823802d0d9a1bc488c817b00ae016460992a109ee13e45e4880104ea127c32c8453197a20241c187ba80f301cc03c807680f705ec914407987f6147420c87ef0ff2411c405878d271a49ec04c84231c2101de28e800700f201041fd851d000e106497d87ef02be054c8238eeb271a04ec03b407987f610640bd858f02be3ec203bce190132057c74440738a3a1bc4003853300e600c63668ce100e223840188bd480e70fec28e800700e6010410f92fa80e70fec7f9930902f605842c7406991c20afc0fe92130b990196135806526be32f42aa826b04f2321a033c02d1ee1019664380711901018613d8b1280bf0ab408d405d99c201c4657403f807e16b202ac595073d00ee53e8a08806b167c7a340318dda1b9c15f861111e100ae2978454804f0f74845402582ae01a2011c49d0b11008600d80ce803f10344b4401d87de353a00cc6f11781005e04e833a800f00ec02a80070042180449c8017003a0b8439480190b36017401880490e26007c17c806502961eb41f0841122e217dc02f81cd126a188401a874f0116020456d81d906be089a00fc03b00aa001c2cd80210c02017449c8017003a0b84012401d80421804013905900aa001c49c80170042166c01d8601003201740328023003e007435d80cb168a023404084770056075c0e78597055500ae97080f90b2e05ba00ec055000e24e400b80210d76166c01d860100320174032817703ee017c013873b21e6007c01086012896008c01d821d00aa001c49c80270e761b7487c93db0b36006410d804923620074045807903ae04340718310803b28c4249801d021e0a42013c03b00aa001c49c80170042006400f80230e1a1c84331865b0436083c2cd860100ba1ac4013802b08220e342938599063e17d4133847108ea119c36f856508da12cc63280f902a201840338ca11ca1019e05287610e8e161a015c0550076001c49c80210c02005c00c801f0046086c013859b00ba) (ReplayFast.packedGroup 6 0x436c2399272818b03147ce408581ce02140cf8019006200f422c83ff025d021600c8031191e0212097c02d253a3e12096c02d1f0a115c7c340859cf6115c73c4031810a001c09682710c0a00c2042c085000e04b40a580e7003200f40b69275086213b2042c007025a052c0738019026604bc04241338a6e39da097c6bb007a105c5e78f28810b0214138412d81ce48e400380e7003204b473d8b8b028209c2096c0e7003204bc016812d1ce104be003810a825b2e2c726839504e1042e25383ef023e185c6de84450265039e0738019025a033408590fb1f2d042e097810b01d7012c04d8167268602bc1ea80ea825f04bc1ff885b029d04b600381591f3216940738019019a04b41284159800e039c00c8ba722aa216c76e812d1d7d042e08583ff029f00f494e8eda8217014c1ff82211abe358c0be8f9c81cf00646478e750a4a042c0738e788217001c0858e7a810b1814042414b87fa0fec7cf414587e212b40b59221089e13820a1c39722be496a02ec24700ba4ae20a0ce4d25c904ce13e8eec825f0ffc01e924f02e24b6489181190ece50f429a412d80a62e1a073c03d01cd0066701812f00323dd409683ff00a64dfc78b811b009a001c7bc80cd02664884768412f823a3dea06fc0df025d04fe12083f6827b05cc1fb4139993202fa099c15502e6333c8a640df82d612b406f83f1081a11642958d29231e279c90c843a825f0fc404d840d08b2129c16b8617023e0b744dc836d17da061c169853c825b323c00c8e9307fe014c0168e8f2232105c74a87ef22fe185a095c17102f6185c7fc41238d96047e29592e280fb00b475040199c06019c25d805300fa001c066923f1da2047c22c846f04e203a400c407d9ef601f40668123025605c48c3412b8a4a3dec1ff924f1da205cc6908add15760f92091c053023f44647bb407d87fe39bc01c81a102c24d340b9807d1eee05c4768945d04e10436823810c822f00b4718411590b637b2086c17b021a041a087c595152104364b292a0816b096405a410b87fa44b43f790471c2d041e24c8e86820b001c082923f1ded0416259918702e24932080c3ff021502a661e8ba501522c32055cb9d01562bfa07bc1630a3603da07dc35b06be4dea07bc17b18e61292076c02d1f01028e12b83a68113095c04480a281d3181c003860481cb00b4730407787fe01da030c53900c10066378801901c9039e2a4931080f3152403c408981121d82015c3e70056421a04ec02d1d45019679e805984da102c2ca823d057228443b380ec8077019401782710076016404e8f8f018a382c01680c31f0902767cb8f8f018a382c0168f85013a216c76d409d80c6011404d8dc3024e059c06d81fb01de0b8c0e2405980ca00bc01d827100b2027470580c58a6e3e3a04ecf8f0a3e032c04e40a782d2029a04ec02d1f0a14c41df8b3e80b300bc01d8f8f1cf201941fd8f9700b206847054059805e00ec7c7802d0b523e1201dc065005e09c401d8059013a039c0628f7481cf019401782710076016404980e6814b112c05240e7813a3e2c062d23901870efc298816d024e370c5b6942f18ca2dda04ec09d1f163dcc7bf805b072e164c91181091da90166032802f00b2030c08d408fa232003404740c38d46058c17440599aaa356402c8002814b018c28740598812146c24c92fd00b220442c68e86813b00b40498f7080b305ec24c92fd02c6204440b904710163a1c3c691df00ae030427b859103560164936835706f100ee017806500763dcc08d8e6f0f6606fa01dc02f00ca00ec049c3fb22c500ee0658e73049605ec665803b1efe167c702408f8b260eb2017c06501ce00bc0478fe900de024c2098ef681274ee47f48e9700de0f2c0af87b30149022641c8088811f023c032851f0fd501fe03f8a1c805f01947e4802e8117147c0614077805a44c47a2402f81ce0194017807701163c1c91c82690006055482280d10189022e084807782f63aac06580771e9e000c129803b1c720124020817b0812094c1bd895902be028c66580510ebe400c3c481a70232442203bceab02f610241278d0d103e002c3ca402f80ee03340738cdb047e019403b817b005d01fe256809d009e05a425a83d2805f03a401d802e80ef039c032808b02f601dc0498003071e0e1c084807e80ef0194073808b00ed01fe0c48f0b06e601fa07ac0cb15c1037620484a302aa07e49de40a7a25e12d49f0818e8117022c07a8093009203740b5818902f6428405340dd87e210240bd8531088a137424b80dc81eb032c07a8169031205ec57040f5819604ec0c4817b0fa22ae2045c3930a92022c04980f502d606240bd826315bd03d602283f1039503ce2a4883304d203c648d8829001648b2074cd7f1bad039e073806501d23f2480c40c381864c0a076c00120d903a607380650812146c0bd826901821dac3c4931500dd039e032808f01ce03a417587ea81d3023c263806481cf023c03283fb278903963628b64810f0e5c043913e811f0194204800304aa023a071c397010e129206ed14b04d203663b380c0819f00b474740c9a6121fc43ea8e152561022e065808a817302e45e840bd805a402a05ccfcb09de3f3a017c02f1bad02d60b2930d026502c60bd93a2814f4d240bd818917fd0266409916a812b102424c8a3f001600342c9823f04d2)) (q (ReplayFast.packedGroup 6 0x1d643d390470121013678f9113009901d672e808b1ccd01be1028756809b013478f405d9cde022c74a404d82f63212024c7f70fde20e44058c6d00e900be017804900822f4c0574049809a01f400c80490172018c05e80c91b86049c03b805d00de2d5405b902910b63c42064c019009202e45b6816d1b86049c0eb8b76817b006402492250173017403783ff005e02bc01684170ff21e3405c90110a3e05ec9e6825f262a3bfc2188d85201502e602e80af07fe105c3fc878d00de00b405c80bd0a4a216c98a910f1dfd02e602e80af07fe105c3f7904700de0dec01682690786030411b817326923bfa03ec3ff00ba02bc20b87ef208e01f47d68eb880fb006402e922500f901de0b382e2809b01dc017915100ba00640578fc9009902de05b80ae80ef00bc02e8076816f147c9c0817b211240da057c01900ba00b47c285a900320174017802d1f0a0ffc9128f9d0a3e105488c87f10fde00043be87990faa02bc1d1806f1f2e10c414482611db502be1f88b6d00de08dc1198edb02121034057409382e6471a017c05d0d920064049802d1fbe48947fb83ff005e0e14037823b0aed024e02e8f78812309b47738fce80bb017404f80190196167c02e83ff28560242040c3f10101023e79793bd02123b32040c4ad01a501d62ef808109f1017602e80750126039c3ab407580ea0174047801900d612ec7bb811b27021fbc1618484811f3ddc0478f7480bb006402e80b9244a02dc03a80ec80cf006491280668173017405c8019244a040405940b9805a00649128fda80bb017407880150192026c1f882ef0b42129c20884650a56279c47f8eed0d3208fc1348aa9017220a2064c3ff020a026c1f882ef0b16046c12480c8820b00649128091805a4af47d380911ee103c600c9225005a01d4738405da6620172069c16b09c1017600c9225013a00b4738805d1d1d02e68239083284a4ada059c02d1f4d01369128f5a80374d4400d8a1080570854026401b800a414200cc01b003201d401540978c0600ea042d0470171019613480f101a501567f993091ff100c601687f70f4e4fc47d3402b803600ac712802b00aa455401840558056006c00c80071ba60164713404d836208e414540318036001c713801904d637cc3ef823921061e8400d92ad003100ae00d8019006201548aa86c904d20ffc435876d0f4e00ac017806f04761d42015c01b006201548aa801907fe21ac3b387990efa01340158ffd019a04147f8922100de0aa477b40558036006402a8e9709fe04c202ac01b0032001c08e85391d32014c95b8039232100c600d8019006201549be8f3a80ab006c00c800700aa3cf402982190ee608dc05940558036006410983ff093500c602a80071d2e00c479d405580aa019472f4055806e3a64018c46b2379006e00d8097006200b402a80751c5d015608a8117006202141ff809700aa006c72384170fe21fbc3cc904700de09a411d885d001608bc116858b06121cfc6f64117822a00c41ff8097003650a46ee4085810a045603a8030816f0ffc20b87f10faa0e5c2664085822e025c00d8e3f019a02140758114810b025c00d8e3f022e02dc042806e822f00c403a83ff012e006c6ee92031c7d0156018805d003600c401580550116390a02ac0550056006c0168e2f1a06045c2ec80de80ab006c01583971c7e046402a8e4282330464018811724b61fbc823910f1f9d0466015801b0229045e015801b005a00c408b8dd51bba04bc08c8fcf0eda411c41c87ef1f964e04365811f1bb504660b8817b0c2e376a08bc9f7006101761368f648037001c04b801b022e0464091807100b9048e00d802d012e37a4018802d27f2384a08cc031003600b404b8e131c5a001c9cb812c80bb00b400d809700b9006e00d8007012e04648aa91511bf9006e0998119012e00c40669097027a12b40b58069028a488411b851500364c0c0a687f102460c1c3cc833e827b046401880cd212e025c0a58df11bca08e409e414ba7f2110c6f08141946a0ab2099c0310232025c0669097026631bc6fc41338232033484b809707fa44b43f881bd024708146f84119800e025c08c8ddf006208f40038097023247746ef41198062025c08c81230116376a091c031025e496c3fb883907fa048c27e412f80620ff404b81191bb23744096c2052259046615d803080572a140154097812e00aa089cfd50fb1039e124859307fe03267df907e818b1b6c08f405d9baa017470940af895a05a4176408582c6493c0b883ff0a4a44b43f887f90faa1e340d481190a6a10c41d18001173d01ee41d8134806301ec91c803080f700ac703807b1c16021470480c90031021601583ff006202146f184b3019a44b43f8804b249e059c8f7879902e202bc1838b9f046e3532042c3ff003212742a485930f6d01ee0158e070062216c5d38de2806300ac0188e0b0032386c6e740318056001c7068dcf00322eec08d402b803200f4018808501ce033466d80e70a5600ac13880e900f500ae00c8031007a00ac042c3ff253a0312015c0e7010a0fc404d88f5094e14b4015812d08221fa40cf86db05de279c089842508ce168499a873708760d7c85e402b81ce14b4253808507e2026c47a84db0d7204b420882ef13ce00aa096c0e7010a006401888f501be04b2042c019010a0ffc09984170fe2) (ReplayFast.packedGroup 6 0x75666980ec8383164c11f81c12215023e0018255011d074e8e58767271907469e3876680ef01846b7857700ed073e08a86a30b260924a0941cd8726062c1118af283832984554408f8812070425c808e822f1a7c35181168397072c08e41c18b2609a40e041cb8d4650520e3ce8d00a608648c941c5872e488a0e1c15b015e037c6bb80d281f7012c06d80fb02ce43a205dc269017644320e0c40909462d4491141bf8b2606aa0dec14f01e246b409841bb8612000a0dbc309004906d62088016835f1d9c3cc910c8113050c0208088834f2a840764085901a02120cfc0cd19b601720a4d0c1033e3f3a09cc173034d01fe0b380db02920a349d2400580fe06bc8f84001881609cc68f824b000a000409c41b380ce51bc08a41ad8262475c05941ab9dc61d9c8a6408588160212013c3e7004d00a620193a6804300a4010408980b2022409e41a982e6055400e8bdf0151069e0bd809c834700f43b241a184aa4f4c9d792ec833f05cc041419995aa42c4586419784da43049048db2814f12b4053419182e205cc50e8140831f06f43b34015802a1dd20c6c0150789062e00a83e2830f00548204181802a0d620bec01513a905e600a87d082ef00542174175802a0bd20b7c0151c8905ae00a902482d300546e04003802a000a0b2c0151a25056e00a8eac82b3005468b414f802a3aaa0a5c0151b71051600a8db6828700546eb4141802a394a09ec0151c7104ce00a8f4e82630054801412f802a407a096c0151f1d04ae00a8f72824700547c8411d802a3e2a08dc0151d4d046600a9018822f005480e4115802a405a087c0151d51043600a8e36820b005470f4101802a3642078c0151fd103b600a8fd881cf00547f240e5802a3f9a070c0151b25037e00a8fea81a7005481040cf802a38ea064c015203502f600a9026817300547c640b7802a3bc2059c0151e0d02be00a8f0881430054763409d802a3c12048c0151e05023e00a8f0a811700546f54083802a3bea040c0151da901f600a900480ef00548004075802a38aa037c0151e7d01a600a8e9a80cf00547ff4061802a3dfa02fc015200d017600a8e3480b300547024055802a3d32026c0151e35012600a8df6807f00547a54035802a398a018c0151ea100be00a8e90805b005473940199a32005601a801900822f4c00a4019806a027c00c80cb005a00c401780070b3e3f8200ac035013e005400c803f008b018c1df8da6807f00b4018802f000e3e1a01ac03f005a00540178019008a470412d815116da097401a9225006201341ff802f000e105c16787ef0ff205ec81e878d00b900d6018802f000e00d2022c019006200bc00385a9013900fe0188019002a00bc003803f2382096c0a8802d1f0e48947cf93810fde40f412e8edc807f00c401780071cf500d6806885b1e0100c601883ff24b61fbc82380570fee203c41c87f10f3216541398143190a50e42f185e1256e05cc0bd81790cfe15b42b3800b000208d47e39275052e15342bf841f0f92183443387e70f761b4c29284bd07061c2a018c3ff00aa00c4024803f006a0112024c031013e032c02a802d005e001c00c827b00c203a42988b110a3e012457c8d51244a01647bb4049846e020a018c0190092017c034931b0fde04340338031244a01ba033c0671eed01a601680191fb63dd4912808b1fdd017e01781110029015601780070a710116016801926364e047ed92251fdd00fe0b0843c806b1fc43f790db208e4444050401d9a0e2fd200ac015006a007401f91510089013601780070a4a147c8154045808a007401a801507fe00bc0038f571eba1494896817b0ff20dac797403f805e001c7bd8ff30a4a00bc0038ff31ff201540bd87f90f1a4c547d84035802a013404f80cb007e4544016802f000e00d400c404d807e4544026405da06e3baa026c045003a005401780071cd23d7428f817b27024224047403f808a005401683ff005e001c7f08f3d025600fa022c01d002a00bc0038f9f1e4203847bd403f9f620dec126853926ad007600a802d07fe00bc0038019244a3d1c8988fe0802b006400e809f0196167c00e8015005a0ffc022803f1e66480c7a04045805a064200ec01d18de00541ff801900ea0114026826d011601740319225077e3d54292912d0fee1fe43d3878d0eae0dec0b1828f23fe06b202ec04d002a00b41ff8f41225a1fdc3d393f11e4d007600a801900ee017c136801d244a022c7f7852500f9007601683ff1fb644b43fb87a7269602ca00ac01d18de005404f80cb00b200b400c859f1e31007600a83ff021e00b400c8f331e2e48940484015802a31bc02e808b07fe00743ab837b27e208ec1aa82b50f450076017801900ea0174136802d000e4894253852b1e4e0dec0578ec500d205ac040801d0b8209ec1c78c80815f0ffc0b992b51f9d01d600c80e5244a01d202ec01518de013601680191e3248940264015815e005413680492662022c3ab81412695012600c80cf244a017200ace6f005e0054003802d1ee2037c7bb817b0a3e00641df806307fe4e0488c87ef0092003482386cd254209c42ed86bb0a62508c0408ed0815f00b40178015000e397c7998f1701be02460458f3880fb0ffc20c82390415017e1ff8f75225a1fc43cc805e80ef0ffc79b8f17225a1fdc3d3834e807f00fc8de824f0ec2))) (q (q (ReplayFast.packedGroup 6 0x33c8f282190245006e20582730b2a05bc00d403b8082024a019c03b0066027c065859f000e013c02d8044809f01bc03e904d00c10116003804500da46d4018404582464474026403b813e01140198007000600ec5dd81228077010400389f7235601f2014d0c10eda20e401440338256114404f80cb0b3e069a002c033000a00ec42180e48067001401d840b02f600cc001400580761654139810d02f6035c5d187670092436c3cc81051aee49f4045800500b900ee00b8007011a032403c800700a6034c222809f0386343401d804f02ed023603c80070072014c04680d280f3001c067406d847a0ada02fc27301ad015e13480d6808f001c0b5913f04da04f4013c0d7209e04bc9128130802f001c06f4013881205740f94007802e009c02f806d020a004c04f80e1020231e402380c7000e039c02b8002800f001c22c8e0f088a14ac062811f0c2e1b843728129091e28945bb80030e2e1ab418981f480db004c02f808f00f1015e923875f102a1d740ca8759208e1d843e281610072014c12c86a3129a0f1c1e69289260e015c05a84cf033a066c1a1806d0c760842047c0e5008e4e343b390db268901e6013810500bf004c013805f000e04f40e3812c80bf43f40094047800e03c2013c013002e35242cf4017804e004c0768017000e1b24669812a804f011c003813100be009c03a405f8026011c003813100be019c93e87610a2201842a4941f0005017e0238013000e04c409d808325aa1d843ac879d026e018412b922a808f004c00391ad21fa04b2012c025094e14ac93c8759288900ee88a81211721005e00380168067057c94440178076004c00b829d0546011c09388f5194e03bc2188151006636746c58257176a2572019c8f51ac249cc3ac90470a92017a00bc0170066004a00bc01700770f04009809f0a19009e6bf8060802f005c009809f01960fd4047813100c2019c2d780790a92009c01d80a30a5e2922047c1270082101402d90fd025a04640b481ad032646d406d812f0266111c23c40178026027c0658025002e018412b8a5c802f027c09d8041080a016c0bc801724e61044253852b1d05017e134928e806703c40ea812a804f019c2d7805e804b027c0de812c802f027c09c8179238d004e003801701e200bc09580212662039c001825506f6058c01280b702e602dc00186a302fa20b40094025836a03ec01380ad0155008609580f101ca05ec00193a306f6039c22293b902da02dc0c480dd02aa2de428a8b81149e137a00cc10710224bf40014017800e008400c8017004a00cc0d281328067009400b806b019a00ca012c01700d603349988003004a04b408c816306f6009c059817306120f243bf876b1559009e0b380fb1589009600b806b019a000c99880251afe020408e90810fa61dec00a83c8804b000c01e805302ce036c92784b3029a0ec40b88307046e164c05d81ca802f005c012813d011e067a012c017266248940018181004a02cc08c813102e6101402d81e4804b4894998800317060204030811d002a009200bc0170726009c066813d006715240e640278966036c0b3814d00964cc4093864f01de03ec00185e7263a46dc01980e9004e04640b1827e804f152401340338a5e1b6c39b402780060e1c08b8cb6802f12cc06d8167029a0c1c0a3801700b2067c001813d0d46070200bc411002e0f5c9278183030a12cc06d8167029a012c998809b024e0984092864f01f6179c01380e90a5e1b6c809846e804f4a549ed82d921f2080c01990750419006600c814f1afe00b200cc019029e00b406581430282167c0b9806903a2438a00cc0270042241400c408f8116055c24e854900061a8c04581870b2609243c188310b61006606d93ff0286053c00c83f5024e0b9c22389cf0069009e09d81428043001c01380210006029404c812f011e027204cd38d0ece1df40e98098814b000c025803d0212059c06d80a5025e15240e740a580a62fec9c64099a80a02ca047d0810fb21f4c3ce877b01f901de840814e80c70e5c89d40278042009c029810f029e046c8ef84090ece0e5ca07810e804f043c0a7819123f631ea010c0070042009c031813d021a067c04a805880c7018c03b812f016604b408c8023000501de03b80b9022a01cc001407780c6000c0c0807701624bf45c6808080ef000c08e81030121018e130843100c604bc096811902f6146c001816301324c52031c167024e012c06d80ef054a018c05c81150a92000c1bd825502c61a8c3e3941e80c709842188167024e012c06d80ef0136000c03b8dc300c60b8c179849080ef01dc0b180b1241e016c030407783661d9c2a49418804f00840a1811b021e1264204814f072e45240bd84090ece206c8718a15014a01a2010c445014e009c03b8cdb02da0334093916d011e0efc07480210a62137c38f848e811f11140b6812701f22db42168c6b09be14c430340778286043c0a781410b5207640344027888a029c07a8cdb019a00ec09386f103ae0efc047803b0de22db411b83f102da009c030838500ed009e07c82a5046e342c3b387690f861f842728565004e138c34c8003070e05541a1408f872e027405980830102016c04741d782da049c22280f916da10b40eb82f318d64fcc100802681eb11140538189027203d20ecc3970f95029e08480a70285) (ReplayFast.packedGroup 6 0x34029800b000e11146c2812b02460064040400d801e0024006811c802b35b4033400d801a003c20484e70016001c084805902460204095858d09460e5c3dc92231036016c33b8061018609c2006c4090016001c004800102b6046c0a1858d0276050401784a3072e5164414800302f210fc97683290019003e007800b000e0024000815b0236050c017813b002e0502007c009033e139c00585a5004205ec00a813b001d005600e816d0029007600580070012032400b8090802b139c0c4800b0b4a001c0018015015e05543018b80801f002c00481450296001c0648409001e129407180150ece127c25088dd00ca2aa42a391d4802b002c1bd80148037001c2d28096803316340e240178946038a00ac255001634cc04287a0801f129413680168017002c0008007001e056c0168015031e00ca00ac001021e001c0ad802d031e1292009c00100a6016c00d400f8016003c0048013000e032408e801500ba00640098009023a001c0c780c8802b001c0048013006e0322009c071000605b40038013015e00ac040401382aa004c66d80d122da0332007c00f025e05ec003816b001606e40ba83f6801f002499881188017001c007800b02d6000c0968047089a1db2005c003000e09ec0058001002a056c139801d0002043c016837b02f6066200ec00b00490056065800b8006001c00481110192005402e811d031a0dec00590650f3a1db400cc05f1286045491280668017001c00480c90816002c1aa4015800e002406482730816014c05f87670f321df403591c102a22e9c0488173061209cc2ca807a802705cc003827b061204d43bf876b0026048c1bd82690029005e3b5881d0eda20e420586cd0a4205ec636879a802b08ec0d4400f801e00240008035266200fa007c133001200fc02a80070062000401a804d04da12943b5881d0212028433b816d088a2db42768237001e1d02008c00d212a4202004c001001200940878499002e102c00891c300020024012810f02f6005c009c40b23b500460008009072e00ba006c54928a50026009800d005203ac0668017001209b42058011025e009c2ca876f00c603c2008c00d005203ac06681670012005c8e080030022000c0b380db009604fc0b8807f057e049c8d4400d802600a4006800704f6005c004826d013a04e40c48157000608ec00e4013800601cc004400d8012005c07b80028013005c139800d005202e40018019010200540ae80130012411200cc00d005202e4096801702ce09748e08237213a0132006c00d0032007c05c4019802e165400c400d802e1654139840b001a0202008c01701ee00a402a400d80da003400891c4803f00e400bc003000e005c069817b0a36048c98a8785208e015a00bc017000e048c0038023015e00ec20480d3080a01f491284b3005200040ad8269047e0ebc13d80cd017a007c00186a306f6058c58a8713015100ee0038023015e00040ad803b0086034c09182690966493c8f78171060e06bc06040438076001c04a81228077001c000815b004602bc644816a804706ec00380230812034c01483c90f0214445b980028047001c24e802301a600a401d80cf00a6481c3b391c50022452201dc0070046034c014922500fa016c1cc81be8047001c00180230245005e00b8007006200a42c9803b015e0144001403b8052001c01882450362010c2a98025096600ec8f7908d060e0a940e4817e807700a40038031048a06c42598025086247bc06f83070226169a01cc025081609cc01c8767241a493a01cc273005216340128799096647bc18382310492000a014c029007204c40038d6d02d500e6003802902d61654139840b004a489409e8053017e1d9c3b487d5032a03c41cb803d03560e8c8e88391016500a6012803b00724894022804923821654139840b005203b41cb806d02ce020a024cd6d00c1011601c9225007601140268061243a1d9c3cc804e808b00e4912803b04e6102c01280450ece03048878148808b1e643ef802900dd00e6022803b04e6102c003827b004a033402c9097110601243ef8cfb0f32125c01c4045807609cc003827b00d60114012403b800e09ec01280df024609a401d9225008900ee003812304d2009403e904f0ece1f5401d92cf006100ee003825b04ba00ec0014051836209041849319079100e62ca827308161d9c41a80bf243a0304028807502e2103422c83bd0bca00e2036c1731dc60362027c2ad0005011606690970316088c573403b80fa06dc0574025800200bc0128069244a050c003800102b6068c0164033800e00040ad802d227e430400d40258002001c6b6815a8037050c9128068800b014c136932480030004012840b0bb200cc002801b008a017408583ef0a56111403a8d5300b6022c01d8104808b006c0198005000200942ec80450216210c073404580a600cc0028001004a102c02283ef0a5611146a9804f010600ec076404f9ada0092022c01b004a25c4033401b8036009201cc40d045500060008039025900ee0a9803a8083142ca06403980720094205826d04ae28a4019809f0112041201cc033027a00e40129191227d00060008025804a00cc00280070082032400b80cf021635ec0b54025806600140038041019214ac2228017019e00e403e91d7015e354c1e883ef004901060b08033000e)) (q (ReplayFast.packedGroup 3 0x3c2058005021a447c001800500161d9c3ea908101c9000e0068003001e002c00087e300d1000e0008003000a043c0178397001648940a18459081a14ac009800f0b1a102c2d2850b0fa601da007c0070002056c002800701a600369988003800e00240648009002a00240738009000a0454912805d00a61164206800b0b1a102c1cb80030a5e0102001c00b0012001408a922500ba000c08b8010800b003c006806b000e002400292390191003e00c8005801a003c005858d000a1b34273801a801f00040078017005d0066003800102b5005e0bd800d18f61d9c3ea90810015003e007800d0012039c0e9800a801f) (q (ReplayFast.packedGroup 2 0xf404380d50d9619fc3b38769023e1f540ca87e100d23cc4962857107460e9407f841d0aa2416a00bc0150016003c0018007000248940ad819700d100560058011001e000c002800700023aec20580f280230004017800fa662001400380d3000609b4002800b01ca06843ab40038006001405c400d8006) (ReplayFast.packedGroup 1 0x68001000600140058007001204540649225032e019a000c017002a002c008800f00060014003800102b605640b2801302861634136932520da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31911 : (runProg 6 (evenMask 217) (s31911,get4 s31911 0) p31911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h52 h56 h71 h74 h80 h85 h88 h94 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s31911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7771 u104 104),(R u1 Z3 1)⟩,⟨(R u91 Z971 91),Z4526,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),Z5221,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2887,(R (R Z6818 u88 88) u94 94),Z2887,Z2887⟩⟩,⟨⟨Z177,(R Z3994 u8 8),Z177,Z177⟩,⟨Z1202,Z4666,Z1202,Z1202⟩,⟨(R u108 Z2265 108),(R Z5538 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3118 57),(R Z6983 u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4172,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1429 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2416,(R Z5999 u104 104),Z2416,Z2416⟩,⟨Z3277,Z7368,Z3277,Z3277⟩⟩,⟨⟨(R u7 Z739 7),Z4328,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1624,(R Z5069 u56 56),Z1624,Z1624⟩,⟨(R u52 Z2651 52),(R Z6512 u94 94),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3447,(R Z7654 u88 88),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3757,(R Z7810 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4558 u36 36),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u57 Z2074 57),Z5333,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2942 121),(R Z6842 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4026 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4710 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2290 37),(R (R Z5668 u36 36) u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3174,Z7006,Z3174,Z3174⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4216 u36 36),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1505,(R Z4836 u8 8),Z1505,Z1505⟩,⟨(R u16 Z2445 16),Z6090,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3302,(R Z7510 u88 88),Z3302,Z3302⟩⟩,⟨⟨(R u16 Z790 16),Z4402,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5097,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2738 101),(R Z6561 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3545,(R Z7681 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1100 21),(R Z4588 u36 36),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z5424,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2975 121),Z6873,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z4082 u36 36),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1380 91),(R Z4755 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,(R Z5767 u36 36),Z2341,Z2341⟩,⟨(R Z3206 u94 94),(R Z7309 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z647,Z4256,Z647,Z647⟩,⟨Z1524,(R (R Z4862 u8 8) u36 36),Z1524,Z1524⟩,⟨Z2537,(R Z6370 u104 104),Z2537,Z2537⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩,⟨⟨Z901,Z4444,Z901,Z901⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5150 u36 36),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2794,(R Z6620 u104 104),Z2794,Z2794⟩,⟨Z3598,(R (R Z7707 u94 94) u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R Z4634 u56 56),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨Z2222,(R Z5466 u36 36),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6950,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4118,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1397 27),(R (R Z4780 u8 8) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2379,(R Z5849 u56 56),Z2379,Z2379⟩,⟨Z3251,(R (R Z7343 u94 94) u98 98),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z686 16),Z4290,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1586 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2592 u98 98),(R Z6474 u88 88),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3378,(R (R (R Z7633 u88 88) u94 94) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z926,Z4484,Z926,Z926⟩,⟨(R u101 Z1897 101),Z5177,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2829 u56 56),Z6765,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3645,(R Z7739 u98 98),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,Z7782,(R u1 Z9 1)⟩,⟨(R u91 Z980 91),Z4534,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z5258 u36 36),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u57 Z2915 57),(R Z6824 u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z185,(R Z4000 u8 8),Z185,Z185⟩,⟨(R Z1222 u8 8),Z4676,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2269 108),Z5587,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3137 121),(R Z6989 u94 94),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4184,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 Z1455 21),(R Z4811 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2429,(R Z6057 u94 94),Z2429,Z2429⟩,⟨(R Z3288 u56 56),(R Z7375 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4340,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z5076,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),(R Z6533 u98 98),(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3472,(R Z7659 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,Z7834,(R u65 Z28 65)⟩,⟨(R u21 Z1044 21),(R Z4566 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2102 121),(R Z5359 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2947 57),(R Z6847 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,(R (R Z4036 u8 8) u56 56),Z287,Z287⟩,⟨Z1329,(R Z4718 u56 56),Z1329,Z1329⟩,⟨(R u101 Z2307 101),(R Z5710 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,(R Z7011 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4228,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1509,(R (R Z4845 u8 8) u56 56),Z1509,Z1509⟩,⟨(R u16 Z2455 16),Z6238,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3306,(R (R Z7514 u94 94) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4412,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1765,Z5120,Z1765,Z1765⟩,⟨Z2771,(R Z6570 u104 104),Z2771,Z2771⟩,⟨Z3551,(R (R (R Z7689 u94 94) u98 98) u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1104 21),Z4602,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u74 Z2162 74),Z5436,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2979 121),Z6918,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z4092,(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1384 91),(R Z4762 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),(R (R Z5775 u36 36) u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3210 u94 94),Z7314,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z666,Z4264,Z666,Z666⟩,⟨(R u27 Z1558 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2553 52),(R (R Z6449 u88 88) u94 94),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3331,Z7538,Z3331,Z3331⟩⟩,⟨⟨Z908,Z4452,Z908,Z908⟩,⟨(R u37 Z1882 37),(R Z5154 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2798,Z6680,Z2798,Z2798⟩,⟨Z3613,(R Z7718 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3885,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4642,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u108 Z2253 108),(R Z5490 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3075 u44 44),Z6957,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u74 Z499 74),Z4128,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1401 27),(R Z4786 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R Z5853 u56 56),Z2388,Z2388⟩,⟨Z3259,(R Z7350 u94 94),Z3259,Z3259⟩⟩,⟨⟨(R u74 Z704 74),(R Z4298 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1596 91),(R Z4901 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2597 52),(R Z6485 u88 88),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3385,(R (R Z7638 u88 88) u94 94),Z3385,Z3385⟩⟩,⟨⟨Z931,Z4496,Z931,Z931⟩,⟨(R u101 Z1902 101),Z5181,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2834,Z6770,Z2834,Z2834⟩,⟨Z3666,(R (R Z7745 u98 98) u104 104),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3742,Z7788,(R u1 Z16 1)⟩,⟨(R u52 Z999 52),Z4542,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1998 101),(R Z5294 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),(R (R Z6829 u94 94) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z189,(R Z4008 u8 8),Z189,Z189⟩,⟨(R (R Z1227 u8 8) u56 56),Z4690,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2273 108),Z5601,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3144 121),(R (R Z6993 u98 98) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4196,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z4819 u8 8),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2433,Z6068,Z2433,Z2433⟩,⟨Z3293,Z7389,Z3293,Z3293⟩⟩,⟨⟨(R Z776 u71 71),Z4360,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5081,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u37 Z2708 37),(R (R Z6539 u98 98) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3489,(R (R Z7665 u88 88) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4574 u36 36) u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2117,(R (R Z5378 u36 36) u56 56),Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z6854,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z295,(R Z4044 u8 8),Z295,Z295⟩,⟨Z1348,Z4726,Z1348,Z1348⟩,⟨(R u101 Z2316 101),Z5735,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3186,Z7022,Z3186,Z3186⟩⟩,⟨⟨Z624,(R Z4238 u56 56),Z624,Z624⟩,⟨Z1513,(R Z4853 u8 8),Z1513,Z1513⟩,⟨(R u108 Z2473 108),(R Z6254 u98 98),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3310,(R Z7521 u94 94),Z3310,Z3310⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4426,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1800,Z5133,Z1800,Z1800⟩,⟨(R Z2778 u38 38),Z6584,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3570,(R (R Z7695 u94 94) u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z1108,Z4612,Z1108,Z1108⟩,⟨(R Z2193 u44 44),Z5452,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,Z6923,Z2998,Z2998⟩⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,⟨(R u91 Z1389 91),(R Z4766 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2355 u38 38),(R (R Z5783 u36 36) u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3233,(R (R Z7333 u88 88) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z671,(R Z4274 u36 36),Z671,Z671⟩,⟨(R u27 Z1565 27),(R Z4876 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2558,(R Z6457 u88 88),Z2558,Z2558⟩,⟨Z3351,(R Z7544 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z913,Z4460,Z913,Z913⟩,⟨(R u101 Z1889 101),Z5162,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2802,(R Z6720 u94 94),Z2802,Z2802⟩,⟨Z3620,(R Z7724 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z3978 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z4650,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u108 Z2257 108),Z5506,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3100 u116 116),(R Z6973 u88 88),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z507 74),Z4146,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1421 91),(R Z4792 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R Z5870 u56 56),Z2401,Z2401⟩,⟨Z3264,(R (R Z7354 u98 98) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z724,Z4306,Z724,Z724⟩,⟨Z1606,(R Z5038 u56 56),Z1606,Z1606⟩,⟨Z2606,(R Z6492 u88 88),Z2606,Z2606⟩,⟨Z3403,(R (R Z7643 u88 88) u98 98),Z3403,Z3403⟩⟩,⟨⟨Z935,Z4504,Z935,Z935⟩,⟨(R u101 Z1940 101),(R Z5187 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2841,(R Z6795 u94 94),Z2841,Z2841⟩,⟨Z3690,(R Z7756 u98 98),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3750,(R Z7805 u104 104),(R u65 Z20 65)⟩,⟨(R u52 Z1008 52),Z4550,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5317 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2935 121),(R Z6837 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z193,(R Z4018 u8 8),Z193,Z193⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4702,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2278 37),Z5636,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3158,(R Z6999 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z565,Z4206,Z565,Z565⟩,⟨Z1501,(R Z4827 u8 8),Z1501,Z1501⟩,⟨Z2438,(R Z6072 u104 104),Z2438,Z2438⟩,⟨Z3298,(R Z7503 u88 88),Z3298,Z3298⟩⟩,⟨⟨(R u16 Z783 16),Z4380,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5085,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6550 u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3519,(R Z7676 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1096 21),(R Z4582 u36 36),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5412 u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2955 57),(R Z6860 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4058,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u27 Z1372 27),(R Z4751 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2325,(R Z5747 u56 56),Z2325,Z2325⟩,⟨Z3196,Z7028,Z3196,Z3196⟩⟩,⟨⟨(R Z642 u5 5),Z4246,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1518,(R Z4857 u8 8),Z1518,Z1518⟩,⟨(R u121 Z2516 121),Z6285,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3314,(R Z7526 u98 98),Z3314,Z3314⟩⟩,⟨⟨Z883,Z4434,Z883,Z883⟩,⟨Z1814,(R Z5144 u56 56),Z1814,Z1814⟩,⟨Z2790,(R Z6607 u104 104),Z2790,Z2790⟩,⟨Z3578,(R Z7702 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,Z4626,Z1115,Z1115⟩,⟨(R u108 Z2201 108),(R Z5460 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6929,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4110,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1393 91),(R Z4773 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,(R Z5819 u56 56),Z2374,Z2374⟩,⟨Z3240,(R Z7338 u88 88),Z3240,Z3240⟩⟩,⟨⟨Z679,Z4282,Z679,Z679⟩,⟨(R u27 Z1572 27),(R Z4886 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2585,(R (R Z6463 u88 88) u104 104),Z2585,Z2585⟩,⟨Z3372,Z7556,Z3372,Z3372⟩⟩,⟨⟨Z921,Z4468,Z921,Z921⟩,⟨(R u101 Z1893 101),Z5171,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2806,Z6725,Z2806,Z2806⟩,⟨Z3639,(R (R Z7733 u98 98) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z173,(R Z3986 u8 8),Z173,Z173⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4658 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2261 108),Z5521,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3111 57),(R Z6979 u88 88),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4160,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1425 91),(R Z4799 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2407,(R Z5982 u88 88),Z2407,Z2407⟩,⟨Z3270,(R Z7361 u98 98),Z3270,Z3270⟩⟩,⟨⟨(R u16 (R u7 Z732 7) 16),Z4316,(R u16 (R u7 Z732 7) 16),(R u16 (R u7 Z732 7) 16)⟩,⟨(R u16 Z1618 16),Z5062,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2642 u116 116),(R (R Z6501 u94 94) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3437,(R (R Z7649 u88 88) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u27 Z954 27),(R Z4516 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1959 37),Z5214,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2855,Z6800,Z2855,Z2855⟩,⟨Z3696,(R Z7761 u98 98),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R Z7773 u104 104),(R u1 Z5 1)⟩,⟨(R u91 Z973 91),Z4528,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1970 37),Z5223,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z6819 u88 88) u98 98),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z180,(R Z3995 u8 8),Z180,Z180⟩,⟨Z1203,Z4668,Z1203,Z1203⟩,⟨(R u108 Z2266 108),(R Z5544 u36 36),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3123 57),(R (R Z6984 u94 94) u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4176 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),(R Z4806 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2417,Z6018,Z2417,Z2417⟩,⟨Z3280,(R Z7371 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z763,(R Z4330 u36 36),Z763,Z763⟩,⟨(R u16 Z1625 16),Z5070,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 Z2656 52),(R Z6525 u94 94),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3449,(R Z7655 u88 88),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7811 u104 104),(R u65 Z25 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4560 u36 36),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u57 Z2076 57),(R Z5348 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2943 121),(R Z6843 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4028 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4712 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R Z5671 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,Z7007,Z3178,Z3178⟩⟩,⟨⟨(R u108 Z600 108),Z4222,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1506,(R Z4838 u8 8),Z1506,Z1506⟩,⟨Z2449,Z6093,Z2449,Z2449⟩,⟨Z3303,(R Z7511 u88 88),Z3303,Z3303⟩⟩,⟨⟨(R u16 Z793 16),Z4404,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5099,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 Z2740 101),(R Z6562 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3546,(R Z7686 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1101 21),Z4592,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u108 Z2155 108),(R Z5427 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2976 121),Z6875,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R Z4084 u36 36),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u91 Z1381 91),(R Z4756 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,(R (R Z5770 u36 36) u56 56),Z2342,Z2342⟩,⟨(R Z3207 u94 94),(R Z7310 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z648,Z4258,Z648,Z648⟩,⟨Z1526,(R (R Z4863 u8 8) u36 36),Z1526,Z1526⟩,⟨Z2541,(R Z6372 u104 104),Z2541,Z2541⟩,⟨Z3321,Z7534,Z3321,Z3321⟩⟩,⟨⟨Z905,Z4446,Z905,Z905⟩,⟨(R u37 Z1878 37),(R Z5151 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2795,(R Z6621 u104 104),Z2795,Z2795⟩,⟨Z3599,(R (R Z7709 u94 94) u104 104),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z4636 u56 56),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u108 Z2250 108),(R (R Z5469 u36 36) u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3052,(R Z6951 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z491 74),Z4120,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1398 27),(R Z4783 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2380,Z5850,Z2380,Z2380⟩,⟨Z3252,(R (R Z7345 u94 94) u104 104),Z3252,Z3252⟩⟩,⟨⟨(R u16 Z687 16),Z4292,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1590 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6475 u88 88),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3380,(R (R Z7634 u88 88) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z927,Z4488,Z927,Z927⟩,⟨(R u101 Z1898 101),Z5178,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2830 u56 56),(R Z6767 u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3649,(R Z7740 u98 98),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3735,Z7784,(R u1 Z10 1)⟩,⟨(R u91 Z982 91),Z4536,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5264 u56 56),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u57 Z2924 57),(R Z6826 u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z186,(R Z4002 u8 8),Z186,Z186⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4680 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2270 108),Z5591,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3138 121),(R Z6990 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4188,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1470,(R Z4812 u8 8),Z1470,Z1470⟩,⟨Z2430,(R Z6058 u94 94),Z2430,Z2430⟩,⟨(R Z3290 u56 56),(R Z7376 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z773 u80 80),Z4348,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5078 u36 36),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2700,(R Z6534 u98 98),Z2700,Z2700⟩,⟨Z3473,(R (R Z7661 u88 88) u104 104),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,Z7835,(R u65 Z29 65)⟩,⟨(R u21 Z1046 21),(R Z4568 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z2106 121),Z5361,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),(R Z6848 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z288,(R Z4038 u8 8),Z288,Z288⟩,⟨(R Z1330 u10 10),(R Z4720 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2310 101),(R (R Z5713 u36 36) u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3182,(R Z7013 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u108 Z611 108),Z4232,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1510,(R Z4847 u8 8),Z1510,Z1510⟩,⟨(R u108 Z2462 108),(R Z6245 u88 88),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3307,(R Z7516 u94 94),Z3307,Z3307⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4416,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1787 u36 36),Z5127,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6572 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3563,(R (R Z7691 u94 94) u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3859,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 Z1105 21),Z4604,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2170,Z5441,Z2170,Z2170⟩,⟨(R u121 Z2980 121),(R Z6920 u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104),Z4094,(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104),(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1385 91),(R Z4763 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),(R Z5778 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3211,Z7315,Z3211,Z3211⟩⟩,⟨⟨Z668,Z4266,Z668,Z668⟩,⟨(R u27 Z1559 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2554 52),(R (R Z6450 u88 88) u94 94),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3337,(R Z7540 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z909,(R Z4454 u56 56),Z909,Z909⟩,⟨(R u37 Z1883 37),(R Z5155 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2799,Z6701,Z2799,Z2799⟩,⟨Z3614,(R Z7720 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3891,Z141,Z141⟩,⟨(R u21 Z1152 21),Z4644,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2254 108),Z5493,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3090 108),Z6958,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u74 Z501 74),Z4132,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1402 27),(R Z4787 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R Z5857 u56 56),Z2389,Z2389⟩,⟨Z3260,(R Z7351 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z706,(R Z4300 u56 56),Z706,Z706⟩,⟨(R u91 Z1597 91),(R Z4902 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2600 52),(R Z6489 u88 88),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3386,(R (R Z7640 u88 88) u94 94),Z3386,Z3386⟩⟩,⟨⟨Z932,(R Z4498 u56 56),Z932,Z932⟩,⟨(R u101 Z1903 101),(R Z5183 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2837,(R Z6771 u104 104),Z2837,Z2837⟩,⟨Z3668,(R (R Z7746 u98 98) u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3743,Z7789,(R u1 Z17 1)⟩,⟨Z1001,Z4544,Z1001,Z1001⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5309 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2932 121),(R Z6830 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z190,(R (R Z4010 u8 8) u36 36),Z190,Z190⟩,⟨Z1254,Z4692,Z1254,Z1254⟩,⟨(R u108 Z2274 108),(R Z5604 u56 56),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3149 121),(R Z6995 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4198,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1496 u94 94),(R (R Z4822 u8 8) u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2434,(R Z6069 u104 104),Z2434,Z2434⟩,⟨Z3294,Z7390,Z3294,Z3294⟩⟩,⟨⟨(R u16 Z778 16),Z4364,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z5082,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6540 u98 98) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3491,(R (R Z7666 u88 88) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4576 u36 36) u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2122,(R Z5399 u56 56),Z2122,Z2122⟩,⟨(R u57 Z2952 57),Z6855,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z296,(R Z4046 u8 8),Z296,Z296⟩,⟨(R u74 Z1353 74),Z4728,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2317 101),Z5736,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3187,Z7024,Z3187,Z3187⟩⟩,⟨⟨Z628,(R Z4240 u56 56),Z628,Z628⟩,⟨Z1514,(R Z4854 u8 8),Z1514,Z1514⟩,⟨(R (R Z2485 u80 80) u104 104),Z6258,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3311,(R Z7522 u98 98),Z3311,Z3311⟩⟩,⟨⟨(R u65 Z859 65),Z4428,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1801,Z5135,Z1801,Z1801⟩,⟨(R (R Z2779 u38 38) u56 56),Z6590,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3572,(R (R Z7696 u94 94) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,Z4616,Z1109,Z1109⟩,⟨(R Z2194 u44 44),(R Z5454 u36 36),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6924 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1390 91),(R Z4768 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2367,(R Z5787 u36 36),Z2367,Z2367⟩,⟨Z3234,(R Z7334 u88 88),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z673 16),(R Z4276 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1566 27),(R Z4882 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2560,(R Z6458 u88 88),Z2560,Z2560⟩,⟨Z3352,(R Z7545 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z914,Z4462,Z914,Z914⟩,⟨(R u101 Z1890 101),Z5165,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2803,(R Z6721 u98 98),Z2803,Z2803⟩,⟨Z3632,(R Z7726 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z3980 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4652,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u108 Z2258 108),Z5507,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3105,(R (R Z6974 u88 88) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z508 74),Z4148,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1422 91),(R Z4793 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,(R Z5871 u56 56),Z2403,Z2403⟩,⟨Z3265,(R Z7356 u98 98),Z3265,Z3265⟩⟩,⟨⟨(R u16 (R u7 Z726 7) 16),Z4308,(R u16 (R u7 Z726 7) 16),(R u16 (R u7 Z726 7) 16)⟩,⟨Z1608,Z5057,Z1608,Z1608⟩,⟨Z2632,(R (R Z6494 u94 94) u98 98),Z2632,Z2632⟩,⟨Z3408,(R (R (R Z7644 u88 88) u98 98) u104 104),Z3408,Z3408⟩⟩,⟨⟨Z936,Z4508,Z936,Z936⟩,⟨(R u101 Z1941 101),Z5190,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2842,(R Z6796 u98 98),Z2842,Z2842⟩,⟨Z3691,(R Z7757 u98 98),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R Z7806 u104 104),(R u65 Z21 65)⟩,⟨Z1018,Z4552,Z1018,Z1018⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5320,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2939 121),(R Z6838 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4020 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4704,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2284 37),Z5656,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3169,(R Z7001 u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z570 16),Z4210,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1502,(R (R Z4828 u8 8) u36 36),Z1502,Z1502⟩,⟨(R u16 Z2439 16),Z6077,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3299,(R (R Z7504 u88 88) u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u16 Z784 16),(R Z4384 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5086,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2729 101),(R Z6552 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3521,(R Z7677 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1097 21),(R Z4584 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z5413 u56 56),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2956 57),(R Z6861 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z4060,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u27 Z1377 27),(R Z4752 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2329,(R Z5748 u56 56),Z2329,Z2329⟩,⟨Z3198,Z7029,Z3198,Z3198⟩⟩,⟨⟨(R Z643 u5 5),Z4250,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1519,(R Z4858 u8 8),Z1519,Z1519⟩,⟨(R u121 Z2519 121),(R Z6354 u88 88),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3315,(R Z7528 u98 98),Z3315,Z3315⟩⟩,⟨⟨Z894,Z4436,Z894,Z894⟩,⟨Z1815,Z5146,Z1815,Z1815⟩,⟨Z2791,(R Z6610 u104 104),Z2791,Z2791⟩,⟨Z3579,(R Z7703 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1140,Z4628,Z1140,Z1140⟩,⟨(R u108 Z2203 108),Z5461,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6930,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4112,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1394,(R Z4776 u8 8),Z1394,Z1394⟩,⟨Z2376,Z5829,Z2376,Z2376⟩,⟨Z3245,(R Z7340 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z680,Z4284,Z680,Z680⟩,⟨(R u91 Z1580 91),(R Z4887 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6469 u88 88),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3373,Z7558,Z3373,Z3373⟩⟩,⟨⟨Z922,Z4470,Z922,Z922⟩,⟨(R u101 Z1894 101),Z5172,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2821,Z6726,Z2821,Z2821⟩,⟨Z3641,(R Z7735 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z174,(R Z3988 u8 8),Z174,Z174⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z4660 u56 56),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u108 Z2262 108),(R Z5532 u36 36),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3112 57),(R Z6980 u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,⟨(R u91 Z1426 91),(R Z4800 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,(R Z5986 u94 94),Z2411,Z2411⟩,⟨Z3271,(R Z7362 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u16 (R u7 Z733 7) 16),Z4320,(R u16 (R u7 Z733 7) 16),(R u16 (R u7 Z733 7) 16)⟩,⟨(R u16 Z1620 16),Z5065,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2644 u116 116),(R (R Z6502 u94 94) u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3441,(R (R Z7650 u88 88) u98 98),Z3441,Z3441⟩⟩,⟨⟨(R u91 Z964 91),Z4520,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1960 37),Z5215,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2856,Z6801,Z2856,Z2856⟩,⟨Z3707,(R Z7762 u98 98),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R Z7774 u104 104),(R u1 Z6 1)⟩,⟨(R u91 Z977 91),Z4530,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5237 u36 36),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z6821 u88 88) u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z181,(R Z3996 u8 8),Z181,Z181⟩,⟨Z1206,Z4670,Z1206,Z1206⟩,⟨(R u108 Z2267 108),(R Z5550 u36 36),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3132 121),(R Z6986 u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4178,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1446,(R (R Z4809 u8 8) u56 56),Z1446,Z1446⟩,⟨Z2418,Z6028,Z2418,Z2418⟩,⟨Z3283,(R Z7372 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z766,(R Z4332 u36 36),Z766,Z766⟩,⟨(R u16 Z1626 16),Z5072,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2662 52),(R Z6529 u94 94),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3469,(R Z7657 u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,(R Z7815 u104 104),(R u65 Z26 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4562 u36 36),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u121 Z2093 121),Z5352,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),(R Z6845 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4032 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1307,(R Z4714 u56 56),Z1307,Z1307⟩,⟨Z2299,(R Z5689 u56 56),Z2299,Z2299⟩,⟨Z3179,Z7008,Z3179,Z3179⟩⟩,⟨⟨(R u74 Z605 74),Z4224,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1507,(R (R Z4839 u8 8) u36 36),Z1507,Z1507⟩,⟨(R u16 Z2450 16),Z6095,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3304,(R (R Z7512 u94 94) u98 98),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z796 16),(R Z4406 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5104,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,(R Z6564 u98 98),Z2753,Z2753⟩,⟨Z3547,(R Z7687 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1102 21),Z4596,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5431,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2977 121),Z6877,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),Z4088,(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨(R u91 Z1382 91),(R Z4757 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,(R Z5771 u36 36),Z2345,Z2345⟩,⟨(R Z3208 u94 94),Z7311,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z654,Z4260,Z654,Z654⟩,⟨Z1553,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1553,Z1553⟩,⟨(R u52 Z2544 52),Z6380,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3322,Z7536,Z3322,Z3322⟩⟩,⟨⟨Z906,Z4448,Z906,Z906⟩,⟨(R u37 Z1879 37),(R Z5152 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2796,(R Z6628 u104 104),Z2796,Z2796⟩,⟨Z3603,(R (R Z7710 u94 94) u104 104),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4638,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u108 Z2251 108),Z5481,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u52 Z3063 52),Z6953,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u74 Z497 74),Z4124,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1399 27),(R Z4784 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2381,Z5851,Z2381,Z2381⟩,⟨Z3257,(R Z7347 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z691,Z4294,Z691,Z691⟩,⟨(R u91 Z1591 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,(R Z6476 u88 88),Z2594,Z2594⟩,⟨Z3382,(R (R (R Z7635 u88 88) u94 94) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z929,Z4492,Z929,Z929⟩,⟨(R u101 Z1899 101),(R Z5179 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2832,(R Z6768 u94 94),Z2832,Z2832⟩,⟨Z3661,(R (R Z7742 u98 98) u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,Z7785,(R u1 Z11 1)⟩,⟨Z985,(R Z4538 u56 56),Z985,Z985⟩,⟨(R u101 Z1995 101),(R (R Z5273 u36 36) u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2929 57),(R Z6827 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z187,(R Z4004 u8 8),Z187,Z187⟩,⟨(R (R Z1225 u8 8) u56 56),Z4684,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2271 108),Z5596,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3142 121),(R Z6991 u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4190,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1489,(R Z4815 u8 8),Z1489,Z1489⟩,⟨Z2431,(R Z6059 u94 94),Z2431,Z2431⟩,⟨Z3291,Z7383,Z3291,Z3291⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4352,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5079,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u37 Z2703 37),(R Z6536 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3475,(R (R Z7662 u88 88) u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,Z7836,(R u65 Z30 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4570 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2109 121),Z5366,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),Z6850,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z289,(R Z4040 u8 8),Z289,Z289⟩,⟨(R Z1331 u10 10),Z4722,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2311 101),(R Z5716 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3183,(R Z7014 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z618,Z4234,Z618,Z618⟩,⟨Z1511,(R (R Z4849 u8 8) u36 36),Z1511,Z1511⟩,⟨Z2464,(R Z6246 u88 88),Z2464,Z2464⟩,⟨Z3308,(R Z7517 u94 94),Z3308,Z3308⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4420,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1788 u36 36),(R Z5128 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6578,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3564,(R (R Z7692 u94 94) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R Z4608 u56 56),Z1106,Z1106⟩,⟨Z2181,Z5443,Z2181,Z2181⟩,⟨(R u121 Z2981 121),(R Z6921 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104),Z4096,(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104),(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1387 91),(R (R Z4764 u8 8) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),(R (R Z5779 u36 36) u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3219,Z7318,Z3219,Z3219⟩⟩,⟨⟨Z669,Z4270,Z669,Z669⟩,⟨(R u27 Z1560 27),(R Z4869 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2555 52),(R (R Z6451 u88 88) u94 94),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3339,(R Z7541 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z910,(R Z4456 u56 56),Z910,Z910⟩,⟨(R u37 Z1885 37),(R Z5156 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2800,Z6717,Z2800,Z2800⟩,⟨Z3616,(R Z7721 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3974 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u7 Z1158 7),Z4646,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u108 Z2255 108),Z5494,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3094 108),(R (R Z6971 u88 88) u94 94),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u74 Z504 74),Z4140,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1403 27),(R Z4788 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R Z5863 u56 56),Z2392,Z2392⟩,⟨Z3262,(R Z7352 u94 94),Z3262,Z3262⟩⟩,⟨⟨(R u74 Z715 74),Z4302,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1598 91),(R Z4903 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2601 52),(R Z6490 u88 88),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3388,(R (R Z7641 u88 88) u94 94),Z3388,Z3388⟩⟩,⟨⟨Z933,(R Z4500 u56 56),Z933,Z933⟩,⟨(R u101 Z1904 101),Z5184,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2839,Z6776,Z2839,Z2839⟩,⟨Z3670,(R (R Z7747 u98 98) u104 104),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,Z7790,(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z1002 52),Z4546,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5315,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z6831 u94 94) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z191,(R (R Z4012 u8 8) u36 36),Z191,Z191⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4696 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2275 108),Z5606,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3150 121),(R Z6996 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4200,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z4824 u8 8),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2435,(R Z6070 u104 104),Z2435,Z2435⟩,⟨Z3295,(R (R Z7501 u88 88) u94 94),Z3295,Z3295⟩⟩,⟨⟨(R u16 Z780 16),Z4368,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1659,Z5083,Z1659,Z1659⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6545 u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3495,(R Z7673 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3820,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4578 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2134,(R Z5404 u56 56),Z2134,Z2134⟩,⟨(R u57 Z2953 57),(R Z6857 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z297,(R Z4048 u8 8),Z297,Z297⟩,⟨(R Z1355 u94 94),Z4730,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u101 Z2320 101),Z5737,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3192,Z7025,Z3192,Z3192⟩⟩,⟨⟨(R Z639 u5 5),Z4242,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1515,(R (R Z4855 u8 8) u56 56),Z1515,Z1515⟩,⟨(R u57 Z2490 57),Z6260,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3312,(R (R Z7523 u98 98) u104 104),Z3312,Z3312⟩⟩,⟨⟨(R u65 Z866 65),(R Z4430 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1812,Z5141,Z1812,Z1812⟩,⟨Z2781,Z6600,Z2781,Z2781⟩,⟨Z3574,(R (R Z7697 u94 94) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1110,Z4622,Z1110,Z1110⟩,⟨(R u108 Z2197 108),Z5457,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6926,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4106 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1391 91),(R Z4770 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,(R Z5788 u36 36),Z2368,Z2368⟩,⟨Z3236,(R (R Z7335 u88 88) u104 104),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z674 16),Z4278,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1570 27),(R Z4883 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2566,(R (R Z6461 u88 88) u104 104),Z2566,Z2566⟩,⟨Z3353,Z7552,Z3353,Z3353⟩⟩,⟨⟨Z918,Z4464,Z918,Z918⟩,⟨(R u101 Z1891 101),Z5166,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2804,Z6722,Z2804,Z2804⟩,⟨Z3633,(R Z7731 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z3982 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u7 Z1168 7),Z4654,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u108 Z2259 108),Z5508,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3106 57),(R Z6976 u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4150 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1423 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z5943,Z2404,Z2404⟩,⟨Z3267,(R Z7357 u98 98),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z728 16),Z4310,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u16 Z1616 16),Z5058,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2639,(R (R Z6496 u94 94) u98 98),Z2639,Z2639⟩,⟨Z3432,(R (R Z7646 u88 88) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u27 Z941 27),Z4512,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5208,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2853,Z6797,Z2853,Z2853⟩,⟨Z3692,(R Z7758 u98 98),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R Z7807 u104 104),(R u65 Z22 65)⟩,⟨Z1029,(R Z4554 u36 36),Z1029,Z1029⟩,⟨(R u57 Z2067 57),Z5321,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2940 121),(R Z6839 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4022 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4706,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),(R Z5659 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3172,Z7003,Z3172,Z3172⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4212,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1503,(R Z4831 u8 8),Z1503,Z1503⟩,⟨Z2443,Z6079,Z2443,Z2443⟩,⟨Z3300,(R Z7506 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u16 Z787 16),Z4396,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5091,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),(R Z6558 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3524,(R Z7679 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1098 21),(R Z4586 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2143 u10 10) u44 44),Z5420,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2973 121),Z6869,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z4078,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1378 91),(R Z4753 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2335,(R Z5749 u56 56),Z2335,Z2335⟩,⟨Z3201,Z7036,Z3201,Z3201⟩⟩,⟨⟨(R Z644 u5 5),Z4252,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1520,(R (R Z4859 u8 8) u36 36),Z1520,Z1520⟩,⟨(R u121 Z2525 121),(R Z6358 u94 94),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3316,(R Z7529 u98 98),Z3316,Z3316⟩⟩,⟨⟨Z896,Z4440,Z896,Z896⟩,⟨Z1817,Z5147,Z1817,Z1817⟩,⟨Z2792,(R Z6617 u104 104),Z2792,Z2792⟩,⟨Z3589,(R Z7704 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),Z4630,(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨(R u108 Z2205 108),Z5462,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6947 u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4114,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1395 27),(R Z4777 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2377,(R Z5847 u56 56),Z2377,Z2377⟩,⟨Z3246,(R Z7341 u88 88),Z3246,Z3246⟩⟩,⟨⟨Z681,Z4286,Z681,Z681⟩,⟨(R u91 Z1584 91),(R Z4888 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6470 u88 88),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3375,Z7559,Z3375,Z3375⟩⟩,⟨⟨Z924,Z4472,Z924,Z924⟩,⟨(R u101 Z1895 101),(R Z5174 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,Z6728,Z2824,Z2824⟩,⟨Z3642,(R Z7736 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z175,(R Z3990 u8 8),Z175,Z175⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z4662,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u108 Z2263 108),Z5535,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3116 57),(R Z6981 u88 88),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4168,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),(R Z4801 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,(R Z5997 u104 104),Z2414,Z2414⟩,⟨Z3274,Z7365,Z3274,Z3274⟩⟩,⟨⟨(R u7 Z735 7),Z4324,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1621,Z5066,Z1621,Z1621⟩,⟨Z2646,(R (R Z6503 u94 94) u104 104),Z2646,Z2646⟩,⟨Z3443,(R (R Z7651 u88 88) u98 98),Z3443,Z3443⟩⟩,⟨⟨(R u91 Z967 91),Z4522,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1961 37),Z5216,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2857,Z6804,Z2857,Z2857⟩,⟨Z3708,(R Z7766 u98 98),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R Z7775 u104 104),(R u1 Z7 1)⟩,⟨(R u91 Z979 91),Z4532,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1972 37),(R Z5248 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6823 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z184,(R Z3998 u8 8),Z184,Z184⟩,⟨Z1212,Z4672,Z1212,Z1212⟩,⟨(R u108 Z2268 108),(R Z5583 u56 56),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3136 121),(R Z6987 u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4180,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1447,(R Z4810 u8 8),Z1447,Z1447⟩,⟨Z2427,(R Z6054 u88 88),Z2427,Z2427⟩,⟨(R Z3285 u56 56),(R Z7374 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4336,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1628,Z5073,Z1628,Z1628⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R Z6531 u94 94),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3470,(R Z7658 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7817 u104 104),(R u65 Z27 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4564 u36 36),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u121 Z2096 121),Z5356,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,(R Z6846 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4034 u8 8) u56 56),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1328 u10 10),(R Z4716 u56 56),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u101 Z2304 101),Z5691,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3180,(R Z7010 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4226,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1508,(R Z4842 u8 8),Z1508,Z1508⟩,⟨(R u16 Z2451 16),Z6100,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3305,(R Z7513 u94 94),Z3305,Z3305⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4408 u56 56),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1737 u38 38),(R Z5105 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2758,(R Z6569 u104 104),Z2758,Z2758⟩,⟨Z3550,(R (R Z7688 u94 94) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3854,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1103 21),Z4600,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z5432,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2978 121),Z6881,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4090,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1383 91),(R Z4761 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,(R Z5773 u36 36),Z2348,Z2348⟩,⟨(R Z3209 u94 94),(R Z7312 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z665,Z4262,Z665,Z665⟩,⟨(R u27 Z1554 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2547,Z6384,Z2547,Z2547⟩,⟨Z3326,Z7537,Z3326,Z3326⟩⟩,⟨⟨Z907,Z4450,Z907,Z907⟩,⟨(R u37 Z1880 37),(R (R Z5153 u36 36) u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2797,Z6665,Z2797,Z2797⟩,⟨Z3604,(R (R Z7711 u94 94) u104 104),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z4640,Z1148,Z1148⟩,⟨(R u108 Z2252 108),Z5487,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u52 Z3070 52),Z6954,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u74 Z498 74),Z4126,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1400 27),(R Z4785 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,Z5852,Z2382,Z2382⟩,⟨Z3258,(R Z7348 u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u74 Z702 74),Z4296,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1592 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2595 52),(R Z6482 u88 88),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3384,(R (R Z7637 u88 88) u94 94),Z3384,Z3384⟩⟩,⟨⟨Z930,Z4494,Z930,Z930⟩,⟨(R u101 Z1901 101),Z5180,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2833,(R Z6769 u98 98),Z2833,Z2833⟩,⟨Z3663,(R (R Z7743 u98 98) u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7786,(R u1 Z15 1)⟩,⟨Z989,(R Z4540 u56 56),Z989,Z989⟩,⟨(R u101 Z1996 101),(R Z5276 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2930 121),(R Z6828 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z188,(R Z4006 u8 8),Z188,Z188⟩,⟨(R (R Z1226 u8 8) u56 56),Z4688,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2272 108),(R Z5598 u36 36),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3143 121),(R Z6992 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4192,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z4816 u8 8) u36 36),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2432,(R Z6060 u94 94),Z2432,Z2432⟩,⟨Z3292,Z7385,Z3292,Z3292⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4356 u56 56),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z5080,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u37 Z2706 37),(R (R Z6538 u98 98) u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3488,(R (R Z7664 u88 88) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,Z7847,(R u65 Z31 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4572 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2112,(R Z5369 u56 56),Z2112,Z2112⟩,⟨(R u57 Z2950 57),Z6853,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z294,(R Z4042 u8 8),Z294,Z294⟩,⟨(R u74 Z1347 74),Z4724,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2313 101),(R Z5734 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3184,(R Z7015 u104 104),Z3184,Z3184⟩⟩,⟨⟨Z621,Z4236,Z621,Z621⟩,⟨Z1512,(R Z4852 u8 8),Z1512,Z1512⟩,⟨(R u108 Z2467 108),(R Z6250 u94 94),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3309,(R Z7520 u94 94),Z3309,Z3309⟩⟩,⟨⟨Z830,Z4424,Z830,Z830⟩,⟨Z1799,Z5131,Z1799,Z1799⟩,⟨(R (R Z2777 u38 38) u56 56),Z6580,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3569,(R (R Z7694 u94 94) u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3861,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1107,Z4610,Z1107,Z1107⟩,⟨Z2188,Z5447,Z2188,Z2188⟩,⟨(R u121 Z2982 121),(R Z6922 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4100,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1388 91),(R Z4765 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),(R Z5782 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3232,(R (R Z7332 u88 88) u94 94),Z3232,Z3232⟩⟩,⟨⟨Z670,Z4272,Z670,Z670⟩,⟨(R u27 Z1564 27),(R Z4874 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2557 52),(R (R Z6454 u88 88) u98 98),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3341,(R Z7543 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z911,Z4458,Z911,Z911⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5159,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2801,(R Z6719 u88 88),Z2801,Z2801⟩,⟨Z3619,(R Z7722 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z3976 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 (R u7 Z1160 7) 21),Z4648,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u108 Z2256 108),Z5496,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3097 108),(R (R Z6972 u88 88) u98 98),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u74 Z506 74),Z4144,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1404 27),(R (R Z4789 u8 8) u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2398,(R Z5869 u56 56),Z2398,Z2398⟩,⟨Z3263,(R Z7353 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4304,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1603,(R Z5020 u36 36),Z1603,Z1603⟩,⟨(R u52 Z2604 52),(R Z6491 u88 88),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3390,(R (R Z7642 u88 88) u94 94),Z3390,Z3390⟩⟩,⟨⟨Z934,Z4502,Z934,Z934⟩,⟨(R u101 Z1939 101),Z5185,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2840,(R Z6794 u88 88),Z2840,Z2840⟩,⟨Z3689,(R Z7754 u98 98),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R Z7803 u104 104),(R u65 Z19 65)⟩,⟨(R u52 Z1005 52),Z4548,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5316,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),(R Z6836 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z192,(R Z4016 u8 8),Z192,Z192⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4700,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,(R Z5616 u36 36),Z2276,Z2276⟩,⟨Z3155,(R Z6998 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z560,Z4204,Z560,Z560⟩,⟨(R Z1499 u85 85),(R Z4826 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2437,(R Z6071 u104 104),Z2437,Z2437⟩,⟨Z3297,(R (R Z7502 u88 88) u98 98),Z3297,Z3297⟩⟩,⟨⟨(R u16 Z781 16),Z4374,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5084 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6546 u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3517,(R Z7675 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z1095,(R Z4580 u36 36),Z1095,Z1095⟩,⟨(R Z2138 u44 44),(R Z5408 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2954 57),(R Z6858 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z298,Z4052,Z298,Z298⟩,⟨(R u27 Z1365 27),Z4732,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2322 101),Z5741,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3195,Z7026,Z3195,Z3195⟩⟩,⟨⟨(R Z640 u5 5),Z4244,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1516,(R Z4856 u8 8),Z1516,Z1516⟩,⟨(R u57 Z2493 57),(R Z6262 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3313,(R Z7525 u98 98),Z3313,Z3313⟩⟩,⟨⟨(R Z878 u85 85),(R Z4432 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1813,Z5142,Z1813,Z1813⟩,⟨Z2784,(R Z6605 u104 104),Z2784,Z2784⟩,⟨Z3575,(R Z7699 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1111,Z4624,Z1111,Z1111⟩,⟨(R u108 Z2198 108),Z5459,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6927,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4108 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1392 91),(R Z4771 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,(R Z5798 u56 56),Z2371,Z2371⟩,⟨Z3239,(R Z7337 u88 88),Z3239,Z3239⟩⟩,⟨⟨(R u16 Z675 16),Z4280,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1571 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,(R (R Z6462 u88 88) u104 104),Z2574,Z2574⟩,⟨Z3359,Z7555,Z3359,Z3359⟩⟩,⟨⟨Z920,Z4466,Z920,Z920⟩,⟨(R u101 Z1892 101),Z5169,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2805,(R Z6723 u104 104),Z2805,Z2805⟩,⟨Z3635,(R Z7732 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z172,(R Z3984 u8 8),Z172,Z172⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z4656,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u108 Z2260 108),Z5510,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3110 57),(R Z6977 u88 88),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4152 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1424 91),(R Z4797 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,Z5974,Z2406,Z2406⟩,⟨Z3268,(R Z7359 u98 98),Z3268,Z3268⟩⟩,⟨⟨(R u16 (R u7 Z729 7) 16),Z4312,(R u16 (R u7 Z729 7) 16),(R u16 (R u7 Z729 7) 16)⟩,⟨Z1617,Z5059,Z1617,Z1617⟩,⟨(R Z2641 u116 116),(R Z6498 u94 94),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3433,(R (R Z7647 u88 88) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u27 Z945 27),(R Z4514 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1958,Z5211,Z1958,Z1958⟩,⟨Z2854,(R Z6798 u104 104),Z2854,Z2854⟩,⟨Z3694,(R Z7760 u98 98),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7809 u104 104),(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),(R Z4556 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u57 Z2070 57),(R Z5323 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2941 121),(R (R Z6840 u98 98) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z247,(R Z4024 u8 8),Z247,Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4708,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2287 37),Z5661,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3173,Z7004,Z3173,Z3173⟩⟩,⟨⟨(R u74 Z593 74),(R Z4214 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1504,(R (R Z4834 u8 8) u56 56),Z1504,Z1504⟩,⟨(R u16 Z2444 16),Z6080,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3301,(R Z7507 u88 88),Z3301,Z3301⟩⟩,⟨⟨(R u16 Z789 16),Z4400,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5092 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),(R Z6560 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3525,(R Z7680 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1099 21),(R Z4587 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u108 Z2144 108),(R Z5421 u36 36),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2974 121),Z6871,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z4080,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1379 91),(R Z4754 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2336,(R Z5760 u36 36),Z2336,Z2336⟩,⟨Z3205,(R Z7308 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z645,Z4254,Z645,Z645⟩,⟨Z1521,(R (R Z4861 u8 8) u36 36),Z1521,Z1521⟩,⟨(R u121 Z2529 121),(R Z6369 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,(R Z7531 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z898,Z4442,Z898,Z898⟩,⟨(R u108 Z1853 108),(R Z5148 u36 36),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2793,(R Z6618 u104 104),Z2793,Z2793⟩,⟨Z3593,(R (R Z7706 u94 94) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),Z4632,(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨Z2207,Z5463,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6949 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),(R Z4778 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2378,(R Z5848 u56 56),Z2378,Z2378⟩,⟨Z3247,(R Z7342 u88 88),Z3247,Z3247⟩⟩,⟨⟨(R u16 Z685 16),Z4288,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1585 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6473 u88 88),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3376,Z7560,Z3376,Z3376⟩⟩,⟨⟨Z925,(R Z4476 u36 36),Z925,Z925⟩,⟨(R u101 Z1896 101),Z5175,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2827 u56 56),Z6729,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3644,(R Z7738 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z176,(R Z3992 u8 8),Z176,Z176⟩,⟨(R (R Z1199 u71 71) u88 88),Z4664,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u108 Z2264 108),Z5536,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3117 57),(R (R Z6982 u94 94) u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4170,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),(R Z4802 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,(R Z5998 u104 104),Z2415,Z2415⟩,⟨Z3276,Z7367,Z3276,Z3276⟩⟩,⟨⟨(R u7 Z738 7),Z4326,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u16 Z1622 16),Z5067,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2649 52),(R (R Z6504 u94 94) u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3446,(R (R Z7652 u88 88) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u91 Z970 91),Z4524,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z5218 u56 56),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2858,Z6805,Z2858,Z2858⟩,⟨Z3713,(R Z7770 u104 104),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31911 ok31911)
