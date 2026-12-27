import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s11414 : Store4 := (node (node (node (node (node (lf 155655) (lf 876635) (lf 1144037460319125600) (lf 155655)) (node (lf 46732801155093) (lf 794719) (lf 7674728314962298044424) (lf 46732801155093)) (node (lf 125906229469349) (lf 8657969261) (lf 7674584209669826576410) (lf 125906229469349)) (node (lf 1564839) (lf 3383707) (lf 1564839) (lf 1564839))) (node (node (lf 4630585349) (lf 61579094270024) (lf 936823494652878856) (lf 4630585349)) (node (lf 5838675991) (lf 64328745918533) (lf 7231790287708884205582) (lf 5838675991)) (node (lf 7114014766) (lf 7852564533) (lf 936838891037130788) (lf 7114014766)) (node (lf 35188466204724) (lf 3539287) (lf 35188466204724) (lf 35188466204724))) (node (node (lf 1543626759) (lf 12618104422856248672278) (lf 1071946878650048548) (lf 1543626759)) (node (lf 102265185853586) (lf 16175128745) (lf 7305793436785970806798) (lf 102265185853586)) (node (lf 4362461225) (lf 8389615707) (lf 1062952874743267388) (lf 4362461225)) (node (lf 12953575583) (lf 95667981778990) (lf 12953575583) (lf 12953575583))) (node (node (lf 756688309946753156) (lf 8389402709) (lf 114357799878707) (lf 756688309946753156)) (node (lf 6510092319) (lf 68177238007914) (lf 8781650056275731136526) (lf 6510092319)) (node (lf 93091568025198314593337380) (lf 139104597409980) (lf 8707863110767084290118) (lf 93091568025198314593337380)) (node (lf 450399549786701828) (lf 1080959577745129518) (lf 450399549786701828) (lf 450399549786701828)))) (node (node (node (lf 548899) (lf 1958097) (lf 1135043455203901560) (lf 548899)) (node (lf 378330957612228612) (lf 8657838161) (lf 8707754990291166740488) (lf 378330957612228612)) (node (lf 8412526037914533249156) (lf 132507192107217) (lf 8781587012478017601562) (lf 8412526037914533249156)) (node (lf 3825639449) (lf 3440927) (lf 3825639449) (lf 3825639449))) (node (node (lf 4630683653) (lf 14430150867) (lf 693632411363393550) (lf 4630683653)) (node (lf 1677910025) (lf 13134568224772871192612) (lf 8707556835206096961550) (lf 1677910025)) (node (lf 15839109284) (lf 16443416757) (lf 7305793462074738245692) (lf 15839109284)) (node (lf 106115557187765) (lf 3482023) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 9597689991) (lf 16711868569) (lf 103362683437107) (lf 9597689991)) (node (lf 12617752724) (lf 131956832239784) (lf 8781532962685419290638) (lf 12617752724)) (node (lf 4295344168) (lf 16980598971) (lf 891820486949388356) (lf 4295344168)) (node (lf 8657575997) (lf 131951865495664) (lf 8657575997) (lf 8657575997))) (node (node (lf 3087253519) (lf 8322236500) (lf 8190993954647226564616) (lf 3087253519)) (node (lf 52780853346328) (lf 131957302001836) (lf 1071934785230585870) (lf 52780853346328)) (node (lf 134702859460773) (lf 1148553160883421374) (lf 1062958372301406278) (lf 134702859460773)) (node (lf 15302434948) (lf 1008911879311720512) (lf 15302434948) (lf 15302434948)))) (node (node (node (lf 1335429) (lf 1630351) (lf 102266125385786) (lf 1335429)) (node (lf 117110136316053) (lf 15101321425) (lf 8707800026287440527368) (lf 117110136316053)) (node (lf 1384489) (lf 958563) (lf 7674728330355460833316) (lf 1384489)) (node (lf 12416622761) (lf 3391797) (lf 12416622761) (lf 12416622761))) (node (node (lf 13221568645) (lf 5704933445) (lf 78073916481550) (lf 13221568645)) (node (lf 10268876937) (lf 15906676901) (lf 8191093037137563779086) (lf 10268876937)) (node (lf 385039) (lf 974935) (lf 8191246184813662093372) (lf 385039)) (node (lf 106115557073053) (lf 3449251) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 180157179838382084) (lf 136354475983000) (lf 936857579513495603) (lf 180157179838382084)) (node (lf 6375596047) (lf 7315742819) (lf 8707754993589701623822) (lf 6375596047)) (node (lf 434227) (lf 8658067573) (lf 936856483223175236) (lf 434227)) (node (lf 12953567420) (lf 783718703803252776) (lf 12953567420) (lf 12953567420))) (node (node (lf 114358941237384) (lf 53332690034719) (lf 7674539163777948139528) (lf 114358941237384)) (node (lf 11208532131) (lf 504464188275212334) (lf 7674728321559367811092) (lf 11208532131)) (node (lf 9002857884217955877012) (lf 70927023743041) (lf 999913475076243536) (lf 9002857884217955877012)) (node (lf 387349155137732614) (lf 1144019868133081152) (lf 387349155137732614) (lf 387349155137732614)))) (node (node (node (lf 89070240841860) (lf 1712209) (lf 1080969474155085888) (lf 89070240841860)) (node (lf 7822230218758660702340) (lf 126459139874978) (lf 999873892657643528) (lf 7822230218758660702340)) (node (lf 10920724715757726105608) (lf 8121131061) (lf 891802894763343908) (lf 10920724715757726105608)) (node (lf 94905178124558541550665754) (lf 3359035) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1105927) (lf 7852433429) (lf 1071941381091909658) (lf 1105927)) (node (lf 49481915809819) (lf 13208400242012121219110) (lf 8191201123528620867598) (lf 49481915809819)) (node (lf 7449468943) (lf 2023639) (lf 936852085176664124) (lf 7449468943)) (node (lf 4362592315) (lf 95667175841838) (lf 4362592315) (lf 4362592315))) (node (node (lf 684626317392527492) (lf 1007707) (lf 999913472794427443) (lf 684626317392527492)) (node (lf 999886538786652302) (lf 876643) (lf 8707800029585975410702) (lf 999886538786652302)) (node (lf 1482931) (lf 8389500989) (lf 8191291226307494019142) (lf 1482931)) (node (lf 581699) (lf 810743600102408238) (lf 581699) (lf 581699))) (node (node (lf 1204243) (lf 567506335982895134) (lf 738665114269679624) (lf 1204243)) (node (lf 55528894308389) (lf 7584211053) (lf 8191291198819703324692) (lf 55528894308389)) (node (lf 417815) (lf 70926621089889) (lf 1062971566440939614) (lf 417815)) (node (lf 40136939708425) (lf 1026943870007279712) (lf 40136939708425) (lf 40136939708425))))) (node (node (node (node (lf 286727) (lf 7114276930) (lf 1117024658647875696) (lf 286727)) (node (lf 234200376172232708) (lf 70925010329681) (lf 882780302345797640) (lf 234200376172232708)) (node (lf 6641602578041397330052) (lf 7584194641) (lf 7674728324857902694426) (lf 6641602578041397330052)) (node (lf 1564823) (lf 3424519) (lf 1564823) (lf 1564823))) (node (node (lf 172037) (lf 15101206673) (lf 936823497270362120) (lf 172037)) (node (lf 14429642899) (lf 59930162274341) (lf 7674512145478718750734) (lf 14429642899)) (node (lf 7114014754) (lf 16980582645) (lf 999889285820432420) (lf 7114014754)) (node (lf 68174016389178) (lf 3391845) (lf 68174016389178) (lf 68174016389178))) (node (node (lf 2617368583) (lf 12618104419007622332438) (lf 936852081955274803) (lf 2617368583)) (node (lf 103914386186389) (lf 16711999657) (lf 7674728318260832927758) (lf 103914386186389)) (node (lf 7583686697) (lf 8389615675) (lf 1071960073998024764) (lf 7583686697)) (node (lf 17114341567) (lf 105563586428992) (lf 17114341567) (lf 17114341567))) (node (node (lf 1171471) (lf 68176164110420) (lf 129754385612908) (lf 1171471)) (node (lf 4295213080) (lf 68177036656740) (lf 999877191192526862) (lf 4295213080)) (node (lf 93091568025198314593337364) (lf 70927023726687) (lf 8781650087062056714310) (lf 93091568025198314593337364)) (node (lf 450406146856468484) (lf 1116988374764159022) (lf 450406146856468484) (lf 450406146856468484)))) (node (node (node (lf 297256268312133636) (lf 1712271) (lf 1144050654458658936) (lf 297256268312133636)) (node (lf 117108257235091) (lf 794705) (lf 8781541966586139164680) (lf 117108257235091)) (node (lf 8412526040113556504708) (lf 16175194321) (lf 936833393478991898) (lf 8412526040113556504708)) (node (lf 8120639541) (lf 3375401) (lf 8120639541) (lf 8120639541))) (node (node (lf 4630814725) (lf 14430134419) (lf 738668407637180430) (lf 4630814725)) (node (lf 1677893641) (lf 13134604257418382180388) (lf 8781343811501069385742) (lf 1677893641)) (node (lf 15839232173) (lf 991351) (lf 8191237177614407335996) (lf 15839232173)) (node (lf 103916399665325) (lf 3391859) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 13355786375) (lf 16711852185) (lf 891820483057057843) (lf 13355786375)) (node (lf 1302559) (lf 136354878750888) (lf 882783600880680974) (lf 1302559)) (node (lf 7516569640) (lf 17114816699) (lf 8191291225207982391364) (lf 7516569640)) (node (lf 8657575997) (lf 136349912006776) (lf 8657575997) (lf 8657575997))) (node (node (lf 783713206245908614) (lf 8322285652) (lf 8707502788712033533960) (lf 783713206245908614)) (node (lf 6442975256) (lf 138554573168812) (lf 7674584206371291693076) (lf 6442975256)) (node (lf 9002857885867424759972) (lf 70927023841345) (lf 1071965571556163654) (lf 9002857885867424759972)) (node (lf 125358554259588) (lf 1080969473349779520) (lf 125358554259588) (lf 125358554259588)))) (node (node (node (lf 1204359) (lf 1958111) (lf 1080962877085319220) (lf 1204359)) (node (lf 6641530511650192507012) (lf 15101313232) (lf 8781587002582412951560) (lf 6641530511650192507012)) (node (lf 2751782921) (lf 111830139851395718072385586) (lf 8781532974780047196196) (lf 2751782921)) (node (lf 12416622745) (lf 3359031) (lf 12416622745) (lf 12416622745))) (node (node (lf 11074183301) (lf 5704933397) (lf 936830091722645524) (lf 11074183301)) (node (lf 12416393353) (lf 15369543845) (lf 8707601871202370748430) (lf 12416393353)) (node (lf 909359) (lf 2040055) (lf 891816088902877244) (lf 909359)) (node (lf 139101174472877) (lf 3416479) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 324272367914237956) (lf 136354475966616) (lf 936857586157355078) (lf 324272367914237956)) (node (lf 86441664369572064459407374) (lf 893035) (lf 8781541969884674048014) (lf 86441664369572064459407374)) (node (lf 483379) (lf 8658067565) (lf 8781713136357328388164) (lf 483379)) (node (lf 12953567416) (lf 95669055520814) (lf 12953567416) (lf 12953567416))) (node (node (lf 114358941237384) (lf 69825364451415) (lf 7305649318299359805448) (lf 114358941237384)) (node (lf 15235063971) (lf 567515133149790254) (lf 7674737328758622568468) (lf 15235063971)) (node (lf 466995) (lf 70926889590897) (lf 8781713142954398154832) (lf 466995)) (node (lf 459406749175660550) (lf 123154966773832) (lf 459406749175660550) (lf 459406749175660550)))) (node (node (node (lf 73733) (lf 6443114568) (lf 8855401012569777553438) (lf 73733)) (node (lf 7822230220957683957892) (lf 1876069) (lf 8781713103371979554824) (lf 7822230220957683957892)) (node (lf 11342749833) (lf 8389566565) (lf 8191291207615796346916) (lf 11342749833)) (node (lf 1548349) (lf 3547567) (lf 1548349) (lf 1548349))) (node (node (lf 1006706695) (lf 14295916741) (lf 891802890870874148) (lf 1006706695)) (node (lf 49481915785234) (lf 16040911075) (lf 8707709957593427836942) (lf 49481915785234)) (node (lf 7449468943) (lf 1693419988264583224) (lf 8707863105269526151228) (lf 7449468943)) (node (lf 8523358271) (lf 783709907710230552) (lf 8523358271) (lf 8523358271))) (node (node (lf 756683911430455428) (lf 745499) (lf 1062963868517138483) (lf 756683911430455428)) (node (lf 999903581552459918) (lf 1941613) (lf 8781587005880947834894) (lf 999903581552459918)) (node (lf 1466531) (lf 139105067180221) (lf 8707800060372300988486) (lf 1466531)) (node (lf 1613893) (lf 864786795630952494) (lf 1613893) (lf 1613893))) (node (node (lf 1812111379) (lf 1843297) (lf 7305757404690416893960) (lf 1812111379)) (node (lf 234209173339127812) (lf 70926084202577) (lf 8707800032884510294036) (lf 234209173339127812)) (node (lf 93696104730989123072213014) (lf 70926621089857) (lf 1071978765695696990) (lf 93696104730989123072213014)) (node (lf 44535120453641) (lf 1035951069262037088) (lf 44535120453641) (lf 44535120453641))))) (node (node (node (node (lf 548871) (lf 1712327) (lf 1135039057157390448) (lf 548871)) (node (lf 378315564248088580) (lf 6510338129) (lf 7674737322161552801800) (lf 378315564248088580)) (node (lf 8412526040113757855906) (lf 8657969233) (lf 8191246166121964421146) (lf 8412526040113757855906)) (node (lf 9076653869361316282518) (lf 3375385) (lf 9076653869361316282518) (lf 9076653869361316282518))) (node (node (lf 303109) (lf 131956429430928) (lf 98415418540040) (lf 303109)) (node (lf 14429642887) (lf 13134604257418382426180) (lf 8781316789903305113614) (lf 14429642887)) (node (lf 130304812884133) (lf 16980549813) (lf 8781713118765142343716) (lf 130304812884133)) (node (lf 68173815038004) (lf 3457381) (lf 68173815038004) (lf 68173815038004))) (node (node (lf 4764852231) (lf 9076798001593970114710) (lf 936852084572684348) (lf 4764852231)) (node (lf 10537353364) (lf 16711983273) (lf 8191237152325639897102) (lf 10537353364)) (node (lf 7583834159) (lf 8255266875) (lf 7674737355146901635140) (lf 7583834159)) (node (lf 17114325179) (lf 116558702706772) (lf 17114325179) (lf 17114325179))) (node (node (lf 2013388806) (lf 6443188308) (lf 130853897240686) (lf 2013388806)) (node (lf 6442696728) (lf 138554573168868) (lf 8781713106670514438158) (lf 6442696728)) (node (lf 93091568007182266614972436) (lf 115457138711704186634616894) (lf 999907977518104646) (lf 93091568007182266614972436)) (node (lf 15302557893) (lf 1080962876280012852) (lf 15302557893) (lf 15302557893)))) (node (node (node (lf 1106053) (lf 1827015) (lf 94569275555880) (lf 1106053)) (node (lf 117108525670547) (lf 1056865) (lf 891787501600555016) (lf 117108525670547)) (node (lf 8412526040113757855876) (lf 16175177937) (lf 846766898489557028) (lf 8412526040113757855876)) (node (lf 4362543145) (lf 3457321) (lf 4362543145) (lf 4362543145))) (node (node (lf 10000343173) (lf 117661972979858) (lf 846754799298174990) (lf 10000343173)) (node (lf 10330428896601853558792) (lf 15369789605) (lf 693632416530776078) (lf 10330428896601853558792)) (node (lf 129754989961380) (lf 1040503) (lf 882808889648119868) (lf 129754989961380)) (node (lf 139100906021045) (lf 3473779) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1122313) (lf 16711950489) (lf 891820486345408580) (lf 1122313)) (node (lf 2080595983) (lf 136355549839528) (lf 7674737325460087685134) (lf 2080595983)) (node (lf 7516717102) (lf 2072701) (lf 8707800059272789360708) (lf 7516717102)) (node (lf 532537) (lf 1008893187614048286) (lf 532537) (lf 532537))) (node (node (lf 114908697059465) (lf 1826911) (lf 8781289765007005958152) (lf 114908697059465)) (node (lf 1335331) (lf 1957999) (lf 846758102396534804) (lf 1335331)) (node (lf 9002857885867424759956) (lf 70927023808625) (lf 8707863116264642429008) (lf 9002857885867424759956)) (node (lf 1630279) (lf 1116998270368809024) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335431) (lf 1826959) (lf 1080966175620202554) (lf 1335431)) (node (lf 7822122132367603810436) (lf 6913040483) (lf 936823497874341896) (lf 7822122132367603810436)) (node (lf 2751766537) (lf 2056437) (lf 7674737337554715590692) (lf 2751766537)) (node (lf 1531963) (lf 3408183) (lf 1531963) (lf 1531963))) (node (node (lf 13221666949) (lf 7852433477) (lf 891797393312735258) (lf 13221666949)) (node (lf 1269787) (lf 130307497435301) (lf 738668412804562958) (lf 1269787)) (node (lf 7449468967) (lf 2089207) (lf 8191291220809935880252) (lf 7449468967)) (node (lf 103915996946589) (lf 3359103) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 324281164007260164) (lf 778331) (lf 936857582130823238) (lf 324281164007260164)) (node (lf 105014032031887) (lf 8255299691) (lf 891790800135438350) (lf 105014032031887)) (node (lf 417827) (lf 8658067517) (lf 1062957272789778500) (lf 417827)) (node (lf 12953551032) (lf 123156846215264) (lf 12953551032) (lf 12953551032))) (node (node (lf 13959831694) (lf 69825364451359) (lf 7674584199774221926408) (lf 13959831694)) (node (lf 1351717) (lf 1144046262788341934) (lf 8707754996888236507156) (lf 1351717)) (node (lf 516147) (lf 70926889590849) (lf 1062963869859545168) (lf 516147)) (node (lf 126458200121478) (lf 1008922874427998292) (lf 126458200121478) (lf 126458200121478)))) (node (node (node (lf 1409359877) (lf 7516856392) (lf 8855301945472603127860) (lf 1409359877)) (node (lf 7822230220957885309060) (lf 59930162520133) (lf 1062924287440945160) (lf 7822230220957885309060)) (node (lf 3892690978) (lf 8389566517) (lf 8707800041680603316260) (lf 3892690978)) (node (lf 35738222026805) (lf 3375433) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 1543577607) (lf 16443416773) (lf 936838887815667748) (lf 1543577607)) (node (lf 837756402579759250) (lf 15504007367) (lf 8781496933888400261134) (lf 837756402579759250)) (node (lf 130853629116558) (lf 8523849851) (lf 8781650081564498575420) (lf 130853629116558)) (node (lf 4228341791) (lf 92369446895656) (lf 4228341791) (lf 4228341791))) (node (node (lf 756688309476966532) (lf 6376087635) (lf 1062963869255565392) (lf 756688309476966532)) (node (lf 999903581552427150) (lf 68726792478821) (lf 936826796409225230) (lf 999903581552427150)) (node (lf 1482805) (lf 139105000128700) (lf 8781587036667273412678) (lf 1482805)) (node (lf 55531042054213) (lf 1026916382216585262) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 5570207763) (lf 6510338129) (lf 8191201120230085984264) (lf 5570207763)) (node (lf 450381955452911620) (lf 8657969263) (lf 8781587009179482718228) (lf 450381955452911620)) (node (lf 1564857) (lf 70926084087873) (lf 1071986462277091436) (lf 1564857)) (node (lf 44535120437257) (lf 1080987065535823968) (lf 44535120437257) (lf 44535120437257))))) (node (node (node (node (lf 286739) (lf 1827025) (lf 1144046256412147824) (lf 286739)) (node (lf 378330957410877444) (lf 8657838175) (lf 8191246156226359771144) (lf 378330957410877444)) (node (lf 8412490009117514285188) (lf 16175194349) (lf 8191291202118238208026) (lf 8412490009117514285188)) (node (lf 4362543157) (lf 3408153) (lf 4362543157) (lf 4362543157))) (node (node (lf 565253) (lf 5839167571) (lf 666610813599121422) (lf 565253)) (node (lf 1253401) (lf 13134604257418382426148) (lf 8191048001141289992206) (lf 1253401)) (node (lf 12617883812) (lf 16443547829) (lf 1071946879858491428) (lf 12617883812)) (node (lf 68174016389172) (lf 3408231) (lf 68174016389172) (lf 68174016389172))) (node (node (lf 79187223900077411688054791) (lf 16711868629) (lf 1071960072789655603) (lf 79187223900077411688054791)) (node (lf 12617752730) (lf 16712081577) (lf 8707745986390446866446) (lf 12617752730)) (node (lf 7583834153) (lf 17114833147) (lf 8781541999571487998020) (lf 7583834153)) (node (lf 532541) (lf 123155772473440) (lf 532541) (lf 532541))) (node (node (lf 3087130630) (lf 8322285658) (lf 7674485120582419595272) (lf 3087130630)) (node (lf 6442975262) (lf 1135039063399366828) (lf 1062927585975828494) (lf 6442975262)) (node (lf 103915996881045) (lf 1148555360443547838) (lf 8781713137456840015942) (lf 103915996881045)) (node (lf 14228693124) (lf 1080966174814896186) (lf 14228693124) (lf 14228693124)))) (node (node (node (lf 1204357) (lf 1958087) (lf 98967590502452) (lf 1204357)) (node (lf 117108257235077) (lf 8657838161) (lf 8191291192222633558024) (lf 117108257235077)) (node (lf 6912548903) (lf 132507124990160) (lf 7305793448880598712356) (lf 6912548903)) (node (lf 4362543129) (lf 3375413) (lf 4362543129) (lf 4362543129))) (node (node (lf 11074084997) (lf 1744981) (lf 1071934784022142990) (lf 11074084997)) (node (lf 10268893321) (lf 15906676933) (lf 7674584203072756809742) (lf 10268893321)) (node (lf 1433647) (lf 974951) (lf 7674737350748855124028) (lf 1433647)) (node (lf 106115557138605) (lf 3408249) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 40134926082057) (lf 136353804877976) (lf 107764153057348) (lf 40134926082057)) (node (lf 6375596059) (lf 7449976939) (lf 8191246159524894654478) (lf 6375596059)) (node (lf 7516717096) (lf 8389615725) (lf 8781587035567761784900) (lf 7516717096)) (node (lf 1056833) (lf 1080950781652107294) (lf 1056833) (lf 1056833))) (node (node (lf 9731948680) (lf 69825498701915) (lf 639585922467348488) (lf 9731948680)) (node (lf 303139) (lf 567515133149790310) (lf 7305793440084505690132) (lf 303139)) (node (lf 9002839869819446395028) (lf 70927023808577) (lf 8781650092559614853200) (lf 9002839869819446395028)) (node (lf 56630687899719) (lf 1135012668878323776) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 1335443) (lf 1958031) (lf 1008911880117026880) (lf 1335443)) (node (lf 7822230220957885309074) (lf 7181475939) (lf 8781650052977196253192) (lf 7822230220957885309074)) (node (lf 3825541129) (lf 9224480056518695862450) (lf 8191246171619522560036) (lf 3825541129)) (node (lf 4094124059) (lf 3522871) (lf 4094124059) (lf 4094124059))) (node (node (lf 13221798021) (lf 5704818709) (lf 936833390257528858) (lf 13221798021)) (node (lf 49480036737042) (lf 1892455) (lf 7674692289463813898254) (lf 49480036737042)) (node (lf 7449600047) (lf 2023655) (lf 8781587031169715273788) (lf 7449600047)) (node (lf 139100905971885) (lf 3383707) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 92918464454789) (lf 745555) (lf 108863664685126) (lf 92918464454789)) (node (lf 122606218076303) (lf 909419) (lf 8191291195521168441358) (lf 122606218076303)) (node (lf 417811) (lf 8389566573) (lf 1071964472044535876) (lf 417811)) (node (lf 565315) (lf 131952939237488) (lf 565315) (lf 565315))) (node (node (lf 13959831688) (lf 432397797070389278) (lf 8781388844198808289288) (lf 13959831688)) (node (lf 55528894275619) (lf 1974385) (lf 891794098670321684) (lf 55528894275619)) (node (lf 417831) (lf 70926889525313) (lf 1071971069114302544) (lf 417831)) (node (lf 44535120453701) (lf 1008923973939626070) (lf 44535120453701) (lf 44535120453701)))) (node (node (node (lf 2483101701) (lf 7516979281) (lf 9298167925027583557696) (lf 2483101701)) (node (lf 2080579607) (lf 59930162520101) (lf 1071931486695702536) (lf 2080579607)) (node (lf 7113916450) (lf 7852564565) (lf 8781587017975575740452) (lf 7113916450)) (node (lf 68723839311925) (lf 3408215) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 4764803079) (lf 14295802005) (lf 936838890433151012) (lf 4764803079)) (node (lf 86871888846994) (lf 9076870067985174806694) (lf 846754803861651470) (lf 86871888846994)) (node (lf 130854635823246) (lf 8389615723) (lf 999902479959965756) (lf 130854635823246)) (node (lf 8523341871) (lf 11544002704) (lf 8523341871) (lf 8523341871))) (node (node (lf 756688309946753158) (lf 6376087579) (lf 1071971067906097203) (lf 756688309946753158)) (node (lf 6509813785) (lf 61579966890084) (lf 8707863079980758712334) (lf 6509813785)) (node (lf 33538661720085) (lf 139105000063164) (lf 936857582734803014) (lf 33538661720085)) (node (lf 378341955748773892) (lf 1035923581471342638) (lf 378341955748773892) (lf 378341955748773892))) (node (node (lf 10403094675) (lf 8657838175) (lf 846751505326768136) (lf 10403094675)) (node (lf 450388552522678276) (lf 7584211025) (lf 936830094944108564) (lf 450388552522678276)) (node (lf 1515671) (lf 3358983) (lf 1515671) (lf 1515671)) (node (lf 1477224663142154308) (lf 1117015862554853472) (lf 1477224663142154308) (lf 1477224663142154308))))))
set_option maxRecDepth 524288 in
private def p11414 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x165c2e48209053615040c2854281130cf423f805f0162022429685c9006e04b406483be81130cf423f805f016213b40118449014e08dc2d880c901120f141de824b01f2036a1c5c5c1067a11fc1c5853303ee14b42e485410b6b0c0c2f6438b841e150c17f85b484b309641d2433d867a14b41c580430baf07f42e0433d867a15042f385d705f208242a145d78bae14cc01b820f0a1a150c08a85f58266052a2f3c33d0a82010c18185e70bae083429945e7872e14fa2ebc03f067a150400d85d70a7200dc2868115041201442a18185053607a401a80ab09d916d61cb839b841a14fa1c5c2050a6600fc1058207097e019429f433d867a06fc276433d87160cf42da853287170cf429981fb0a720abc18681e5045e0b941a682070a7e0954134433d840a010c106853f04aa09f419e436b855e07a219ec265064308bc142c2af03c909de142821a82db0a0412a827681fb0b7c07780fd02860fea05ec07f0179058e190816281230ca4048816c865b0dac19e832c8243048408e82010735074e0e9838a8aab179c2aa820b098d15560988555039e0bdc0a645f3805a0d9a0d8c1b102f917c617b85ec831b052c0c6814c829f04540a745e78a9a0bdc2f345ef851a073c1f3457f8b0a0b5c2bf403d807a02a402845e78bce087a2f6c28b043d176616b85d88bd7029c07545e98162017a2cec00d0b39179e14485548bcb059c081439784fa087a0dec153037a0e5a16ac2cf05aa171a0f9c03f03e5178e15882e6828b051407345e186c60bba029c03f03f2014a2efc01700220262110c30504410f9e05580ea87cb0bfc10e408f8066026400b81088117023c0458018833b0f941f5819d07cd177604885dc8147028c00c45dd865205ba0efc02703bd015600f803b00a9024e019809283c3075c0f045db8606087a1c3c2f905c10d7e12d8386869707dc2e041f1807e07c20b2c34b062504660b2835f0159043e08781188bb304cc090432b86320caa2ebc30300c109fe12a827e865f0cbc050c03f04aa02822eac25b04c91706145821a8b6b00fc2d0c01b0b4103f607780fc8b070344034425980060fea009c01300b9090606b80be805700ac15181e28143096412b802103f207c402980a103be0d940f881f3046a0a541204537826204721fdc2d3023d0fde1a9828d04d507be1f983f703de0fea29ac2a3030914be0ec8588896f04440ae80fa830b0b3c2c140b3846e0992057c0b3015e06120b6c19302d9020e00b80790212057404144458502170a221c0a701c900de01b82b303d10c561598314879702ac03d4279819e097c1c340b7819e097c05b4043808612dc10b85b505ae14da0dfc0350b81010e1e5852f08861114106853501a20a0412a806504ee09e403480e501ce09940218041037e063c11383970742090a1e5c0450b0201941e585348ba7005408443cb8276084c29b40db81b60f2a0c0c02d030101ee03d808480cb034403245d1827601a22e7c03b00a5168605580528727075c1c94263869a098a2c4c2550b990e9e01a85888573005c08342b5856a168204ec1150219025e04e800f012d0a9e01f801b03e604341b281df052a043c15c831f074e0dfc15345cd85ae080a1c9c2370725172e07785848b930abc2cb45c7854e0e8c18945c5847608f418b40bb84b602ea2e1c25504c9170611f81e68b7f004c02c45bd81de047a2ddc35306020b822dcc009023d16de1598596855b03cc15645b5842a084429a852f076309541d845b38402099a2d8c23703c516be12a82028b5b00ec03242ad855a0aee15d82988b1700ec2c5457f8012080a1dbc13100d10ece08d805c8003000403240678076019a1d8c1d904050eb60338003023d0eae0988580875300ec1d2c13100cd078601381e085730cbc15c41df83ae077a0f1c1d703c50d960eb81e086770cc42bf432b86560cea121c33104850cb6196836483e707640f9416182a205820b2c15102c907c60ec81f087070ec41c143a387520e921cac3b307550dfe1d983a2808f0edc0234313875a0c4a0bdc39502f5011e1bf804687070e0c0234369866a0da20b6c15902d90afe19b82be848b0ce412245ab853616a608882b7059101860fd821c80bf017c00680608b4f0d64133410d807e1642082c10d002204121cdc00701750e5e0bd839b072d1696017811b0219168e18285688b4300dc0f4441f851a107a2cfc15d01310eae1d583128b3b0054083459b82ba06540d04599838e039a2cbc03103d11656099814c8b270a6c0ae810a84ff09fc13340bf80fe02fa2c8c01b00a9163e018805c8b1308fc04a43b586b20b821ccc11501f50e4e01381de87230a2c1104315806e07aa0e2c335038a0c521c6c0ef0b1106660a9819883a70edc1da41838306074a1c3c07b016d0e0612d80b686cf02c402c4361876e0e6206dc3190656062c06d416382a2058a1a5c3a9071905c60ac817081b70cec0b0834b075d036606c818301b50c96192835c86bf0e1c1a5c3b307210c561a5836683ab0e041c9817a82d705640b5416f82b205ba0c0c0b100b904fe16982e0827b04f40c0813e83a30d8418a835e82fb07540be81d08b1b075c151802b03c1162e09c80668b13009407e4587805604540fc803f00a9161616b8133023d0906120839f86260e7c1d983aa8b070be416f4581808a019a2bfc2270481) (ReplayFast.packedGroup 6 0x31e03f80c6844f0acc101c035047e07aa0e9c195018106ce06b82fa832f065c28141a58222017a0c6c1b501310006000838082f3096c134417386460d72091c195024505961aa827e81fb0b5c07e4151841e139209fc027021d04ee1aa826a81b702c406d40bf818602fa087c5cf0b5a037c10d4059802a004402c410d866a0bd2049c1670125040e1a9813e8127024c1cc40fd82760eb2067c0cf02a9036e0b381508173057408140a18162056a041c2110172085c04182f101b606940d9858d0a2a10f421f851f059e028206dc2f1010602e410b80db01fa157417c81850266161414d814b0006001c0768111021a0904279410d804e02ac2d081dd010903f617880830172085c06d81f903ae0b4c1e281f3065e080a06dc0f503ae108c2108493059e05d40c2838706820a8414e82f90266036c0bc814b031a043c12e816481e70d4c17040f185a616ea06ac1f9021902e604182f102e612442ad80b90ae6124422e845b004e161c0ef81f303e20d9414a8227063e0b5405040b98ab6161c057c2ed054d020e108832705e2009c19582170172009c1788327065602bc06a82170162029c02481d7005e046c041829b030a15dc14380e5839e03aa041c0a703a60adc074808309fa0b3c07282f90bc103a607480f1057d03a6079801881cb074c15b830f0aee0b3416782f902ea0bbc124827304ea106a06ac04905e2056c10b8027017302e40c280fd0a3d02e6151851f05721452057c32b064e0bc4065833d014e03a410b832d06560bc4193833d042e02c415180af028613aa057c29b0236074c15b8049004e032c05380e9016209b417880b901aa02bc07284fc81d30a1c0e780e8867b01240ad832b004e0c9c178833d0196055407e804902b6148219ec0cb02aa0cf2195c32705e2085c19582f1064e085c02680f5042a05e42b7432b842a0caa19ec2a30a410566180839a815f0a6c017811b02b202ba196c1850aed02be08d802f014e0a6c0e98083066e02bc078c0f100310cae2b785350a350c9e17882170ae60cac178832d00920c9a196c2f1042a15b2195c11b0b961472193c181028613ea178c2110bda0c0c18282f103ee15a2179c20d0af50bc6178830304390bc610b827b04390b2612d80b285730b3c1d840a183ae02841014093802e024a0e1c3eb080e070c1b44047832e011a13dc30505fe15f2084c111021109e60e38594848300cc120425f836a04220adc02f076505660ac815b021106de09781b68483041c08481670255074e18782c88377033c2cc41b785a616f20d9c1a503f2157429a8514835b0a8c07ec2d301f906a616983b0834b11d429a849282f30be4167813305c20bcc178814b029a06340dd81d3021d05de09982f282eb0b3c10141738ab607e42484157800e021a0aac1cf050e039a0a9c07f018602520a8c07f0186024a0a1c2370889039609982cf02ad036e16b813305e102ee14681cb01cd02e62b884ff04f2142a056c00f0571022612d826680db09f4144849880af096c12a8506808f097c06780b88017011c005806d02a605540a88089085a049421580db06ce0474224814305360504217830705ca06cc0db841c808f082c02b8089008d015e0aa80bb00ae10dc1a58585086a083c21c405784f6002c092815302aa054402b8433087a1124061811d01b6117c0a08143060e104c20a81a90831015e2f6802702aa054c2c2811d02aa05440a180fb08820d2c107843a801701b40058089085a054405d827b01ca10a42138075018602b4207816708560d9c14d805681cb02ec13d8429084e022421680c3077d002e105800a81a701fc061803302ce026a056c15302a2103c0d6841080af0c34173400b801605542c282170679011e0aa8585042e111a005c04700160224021400b8be2002a023c00b0be202ec13d84370866030c120845905021114117807f0186054c0aa80bf01960394073811d014e0efc0a0809500ee015c206400b80da0b9c1a680470016010c0a981510349011e173834d008e118405d827b086e10cc061824104fe1162023c34d00da002e2eb827b017605e40b9817702ea075c145800b04ce0d2c12a8383008e0e241c280d3015a039217dc07f018105ae193816a8313059c082411985f617b207cc1890231007e00f80f8837706ec196418b83160caa0c9c1930bb910be036842e8893054c0aa812385ae048a1e2c15302aa048a1cdc1cf0299055e17c82f08177055c0a980ba8017055c0aa8027001509ee013827a873300cc2f2438b804e16c21b3c15502a2009407f433d853605540a8802701fe0ac4220427b82ae054411b808681f305540a8839881b705540a8802501f502260a98151038e0682036c15302aa14da02dc1fb03e500ae19e847f071614e401584ed00b612fc0368543041e0eac299406d871614e419e847f005613b402d84bf02721604034853301a20e6a02dc02d00da01241b3402b80b6143419e847f011214cc106853f041e150c1c5853901b600ac03684be80b70cf423f80890a66083c2a1820d0a7e012c1c58539005e046c02d806d097e036e06885d081130e2c29c833d08fe022403680da81130cf423f80890236143407c802b09d903e619e847f005a0d9c02480db875612fa015c0db0a5a0e2c29c8237005615041868207044a14fc13d85c281b70cf423f838b0a72)) (q (ReplayFast.packedGroup 6 0x9742294169867606f41d041478456028a0a2c05b0a52017c23d40a381460912097c3e907fe0dec1fe410d851a0432072c0e5025e0ddc1bd8408825f0fb41b983ee823b0df41bc83ec821b0a2c120410b87d20ff41b88400817702ec085837b06e2102a085c40306de101a072c40508060dd41f540bb87d60fb41b683f080ab04c4258403980aa00e400a820f090a085c1d484cc81030d5405d81cb0196074c0d14055807201540408015041e11ca040c055002a083c18382130a2e017c08e850e80bf07f413b4055841e085c01c80150102017c0fe8055056e135202fc01500720204072805f0426133a02fc25d05ea16b403380cb025e0c1c0868549060e0a741098285069a017c282822f02f103961cb82f707520474260408185ea123201dc03b00c900e610b820f0071012e02585f280bb00b402e403980720054266855f00ea04c40e7808101c902ce06883b68143051c0a44069828a01a2040c149014e069201cc0150142005401c8075060e13540e7830507d60f5c0d883c8807301d400a82db0b92020401c85f2810317b4145813105ea0eb404084f7040202ca040c44d0896152404084ee81ff00940f180ff045e167a057c12705cd028617a851880bf0abc14281e9001e004415d85c50692030200ac01502d200dc0df80a1042e042c02f81f905b602ba085c0370215028610b81bf006e0284085c3ab0985028601b858700bf0eac233401580be085c0b480a1002a0eac0588037095e0ac408d810b054e1374021815d03920d540d340a182d2017c10b803701420eac257405f82d2085c01b83ab016203bc012802d00ea017c12f811101f6057404c822f042606420b4c3ab02d20c1c01b821709860a74109834d09ae0954190826882d307ec0b48037072607e4233839303f200dc0a18215091d07ee01b85c903f6085c26141fb82d208dc01b8213042e064622284d682d300dc10b84a281cf073c14680e6813b0a34132405d80fe006201bc09d006e0d2c02e82a3063d01762da805c81230acc048405d81be01742db809c80bb0d2c02e8553042e0eac263405d869609741d5809d03f60c1c056811b05720a2c10c82fb02fa017403a84cb060a0faa02ec11b005e012402e824d082e064406440ad82360c1c15c82ad05620af4017812504da0b242ce80ad02d20d6c02e83170492092c116417785ae05da08ec27d04aa098a04ec34b023a172c18e809d03f70bd42ab409d823a172c08e831d013a17242da82f50af9027604e82f5093d047618e80df0b6a149418d81fb04360a24293408181de009408e85bd068a080416c826704ca0ddc1a8823301d60c4c04083a3054a03fa18ec3ab063a085c17a84ca863f0bd424141478222051c2f5805c863b0eac18e85b50bda0c142e4821709cd0c762da8323063e027418e821f05ee0c140f2849c863f0c7c14482130a450c7e18f847903f6086a191c5b504fa0954191809d072e0bdc182826309390c8e1918305072d0c8e23c81fb04ed0c7e182821e83cb0abc14e81e5069a09ae117826a84c70abc14e826303c90c76109806c831304940c4431b8a26172423b431982660fea009c00f00250c46060859b01310bee0e382fa85eb0c142f640918b3a024201cc03907490b2e12582ca859304942f142ab8236064403a85e883230124050410d866e04320b7c071077d05ae194819102dd04060c8810102d50a5e1ad812683ef0a5c0fb81fd090d0a5e14b8558837306e40fc81f7092106e624481fd0ab506661a181b9033105ce1a38172852f07e424740538042014a0ecc1d90b99065e0cb8042852b0c6414a82a506fe062a052c1870149060e099829681bf0a2c15f407b859201ec06f835e82e30ca40b8417f82fe060a154c04500c90a5e09884c883170ebc0c541bd813e06f209dc28d0275070615483110555063601881e6821303b40844095831a0252085c125021503760e080dc813b07ec04e419f86360a5a0b0c3bd0792051c1e140a5863a067c0b040a3814a028a0f9c1f903e50bc609483d285070a0c10f42cd823602b215ec333066e0b2a15cc2b105990a661ac82b884eb0c0c17c854e84e7075c2c441eb857a0a62082c10504e6082c0214105897607ac02d80d1020907ae1398207008504160aa802a812300c4159811b03d60414048858e84e709cc2f6417583b205d202dc05b05ea17b4021405b84ea14ac02d82f500860c0c18f427585e214f417a8043041e09d4298431f8b9214ea02ac11500a9016e23e805b0a560bd4021827305ea010c030c1fd0439016e23e805b05ea010c0308531063e083c29e431f85ea010c03085310b16084425c405b85ea010c17b82ff060614f429d82af041e14c401f81fb00b616a42c842fb839e00aa17ac2f1041214f2178c02b05bb0bf416e42ef86a60d64015425f801e16fa083c25f020d078e01381e284c708bc131425982620962176c0090b090b8e14d82e685bb04cc1cd42d5859e0be41da42d3845e111214bc29705ba0cfc2e342bf85fe087a15cc5b305c5042e019816702150ade1448220854f00bc2e9805c854707ec2e040e5851a0392150c27d0b850976150825d0bd90a862f6830505fe119410784570696113c2e485c103f6109214ec2af05c909d60fb821d04e70c14015426d824a0ac42d2413f83fa04fa12ec3050606118a120c2810ae1) (ReplayFast.packedGroup 6 0x10403880570002010400a81fd008a001411f803500c601fc01880cb00be010c1ac82030536030414c819501c2068a02fc07f018602f404d81ab02dd00c600080410b5a07a2000c005002a0114018805f01a20ea4000814480bf01fc06883a904aa0a0410085a70086030c22183a6800b001400a824303f900160208015075208041078004808300c400a81fd008a0634117817e800b0aa4002403180620112002c44505020954068812f0436086403282390466099c0028041069e16bc0b682d100bd015e06c805704550116107804480f700540e5404580f6087c02282590aa9011603d830b008a01ec10f82f703fe040c08c404580f60c2c03d80cd0426011202cc09104010116031807500b2043414983f3008a01940fb4059805a02c42f48059058e08b203dc21d0412084c03d409181e2043a03dc06300ea033403d8091039607040e780d104820372048c06300ea092c086829307fa094402280910372093403281fc812300b405885e900b202441f982c505860fe40f781dd048e0fd2128c24103fd09362c6811d0552037a125c06300ea0aac086829307fa0fcc0dcc2410371092611781e2848b0a340de422d85260242115c293021a0f32066c21d041e08ac10480cc8457083c11683ab045613d2116c20f045a0eac122814304261582122c207028603c42b2422d841e08b412280f10231091602280650426090e07881ea82ff0fdc0f540dd879e0fac0bf80dc84830c0403d4093824a024a01dc03b091508f62228562847708bc0c6422d875607fa115c0f109ed03361d581c48143071c050814c80af033402b4229827a0bc2110c5cb01bd087e1848014805308dc014421d8412005202bc0d1028d00460088056832f00440cb40438022010a10dc01108a9086600884508403004424841ff8022156a0fec0110ad907ee00884fa83eb00440ff41eb802215c20f4c011091d079e0088480839700442a641c5802215120e0c0110a9506f600885508353004426141a5802213c20cec01109f1064e00884fc8323004427f418b8022153a0bcc0110add05de008849282e700442bb416b8022140a0b0c0110a1105460088500828f00442834145802211c209fc0110ab904e60088558825f0044279411d8022145208cc0110abd043e008849481cb004428840df8022146a051c0110a4101ce008847480db004428f40698022128a033c01109b5018600884d680ab0044257404f80221332025c01108cd00de00884d880431374008c01104220a2c06f82190042005401b810f043d004606f80550432008400a82db009e0044264834b023a08342708143094a01d402540558432008400a85ed01fa0c1403080d105e60c1401b821900aa0082030c28b00d217b202ac0150ad5008601085b500c1013e02785b50432015400a8061806e168c2f640558022172401b80df009e16d42b3404f80221724010c20d028a17b2008c5b50022013c0108146809f008401b801101be159c10c83a9042e0472010c01101be00dc2f68219002a043a008c021002204fc0108011042204ba010c011041a0084036821e8043086400a830505fe127a008c219042201cc00880610042013c1078219027a09ec0988118809f0c5411782a1041a137a010c01104220ea425985cb02a1004603082b5037e0864010821100e6005409e825d055e0a14106801105ee087402780550262086400a813301c901561ee83d102d60b0416383d907be0a541f1404f827a04540278067072e0152033c3dd077607040c9824b06fe0f640c583e280230a1411e82af06d600440f5800d014608ec18b82b5053a0a5c17440618042084403083a9098d018610c8021042201cc00a813d03060ee4030820d05fe03f42e684c5043e09bc0bb40618306019c26440218b6a01840108037091204e409fc20f0935018609f8061004204e410c808302c10186181806082c300dc0a8811c8273008410c808305fe05840b985db02f204e42e880e1029905e6147846e82e7008410c808302c204be07e846a82330c3c1f04021843200540108173025e05cc01b8021023105ce10c8015004205cc0bc80e7093d05e610c8015004205cc108846d01a2083424b41738042083403682be821f0c142b540218042058401b8219002a07f414582210ad50086108816103fa00840878219002a0e4418284e882c307f41f24147806e1222051c3390145051610c830500f504be01b848a82330464246411d89a60054268410b8b26021a072c4e1050613a2051c33703e9024612982510452028a03dc07b01ca024401b856880f701ec04880e505fe083c2be407b8122087c048827d00f5039603d809104fa176a048c575012201ec1078577059e02ee17685ae8123024403d40ad822a0e32048c1a90abd00c601882d303cd01ee2b885b50af1017e1cf8242802b085c00a400f801e051a01cc11b012100a6014807a802b005401c8307056205f409282e8802b005415a8038802b00e41838015041e05e402f80ad023601d415580c902c1017e10980e5002a083c0c88145021601cc183805f017607141a38325033a0474149812e81cb0054107810b00e60c1c072805e821700541078191060e0694039817300be0a4c086810a834b00e4158830705c905160a2804283230c1c01c812505620ba202fc55f0a92123402f856482f3))) (q (q (ReplayFast.packedGroup 6 0x24014804100c20044186801b0076026406a81f30b560242020c207006d00a6020820d040e00a2020c0a1040a018201fc02f05ba02ca017c067005e081c05e402f805e0374004806f01760a1c0e7803f014606fc1f380c6807f073c14380cf01b209540a180c704ca030c1178055077d00be0178041007e02f2020c20700cd00be033806f038e010405e8291005e0f52020c165017500fe14380ba80130104004803f01f10106105804a807f03c402740098012012a017c3e903620f1a004c30d040e0024104820b044603cc017804f05fa073c0e1403b861a079201cc1f903e100be027809f06c603ca010c1eb0416021a004c20b00110046010820b00220a3404340258042082c008828d0502021a010c0110219006606f811d0a5e01b2008c28d042a081c010400980de0892002c037042a001402c804b001208bc2228062800b012c01b8005010616dc00640058096004402182b5000a036c00c4005809600241178445000a0834032810d0ba9001602582b5001a0164004822f03c60a6c0088043024a00bc01b8049000a03a401d4011809600dc008803f008200940cd80388083010415a819b0255010601b8011004900fe004822f006e111410a80de804b00340418015008d00460258011001208bc22285cb006e002411f800d0106005404240118096002411780f50336032409d8171004a00442e4812d081e057c0c84025801208bc0cd80c9006e03d404181e3002a049c0cd80f5001205c4207815f01ee16140c94019806e00640068025046e085422280748077046c165815a804b0b740c84019801a009400c8068804b0034012807300cd009600a8023810600da00cc193002a020a006c0230032079c00d80fd0316003411780e1003a0f2c03c800702d611140e080d702460302011c1a5002203940118043003203f4006822f00ee00941df80c302d609142ea40258066049401d81ca804703f40c580e100be0b6c03580ab0bb206540d98040803303f400880e5001a008c0d2802501c200bc024818b05ae04cc08f80ed0032022c046803b039600fc0888092804b011c02140238022039407e818b001a015c16d806b0046010c0e380e30299008e16d822f024a01ac011802f05ae00fc08f8111000e03b4012405780460044072802f01fa062c006822f0396015c2c2815d02ad004607a800d045e004403d83f70379038e0de830105fa01ec0c540ab833605ac0cb8120807f01ac01f814880d701ec099818a801b003403d818b007e1654006807b03160bf40de403f839e06f2006c00903ce006c070800d034a02ac10881c5007e0144071814100d5038e0708211038a038c0758217031608540ba8271038101ae0ac81bc801b002403b80ef001a00cc07281b701c201ac0658215038205540de40ef81c203bc18c8217031503be07080ef01ca085c01dc18b04ea09e401d805681fb085c0704001800212b207cc00108d503ce000846c81c300040d440dd800212f206cc0010955034e00084a681a3000425440cd80021282063c001094901a60008068817b000427040bb800213a2033c00100cd02e600084ca8147000426440a18002133a030c00100c1027e00084688133000426240978002137a043c00109c5017600084b4809f00042374035800210c2014c001009d00860008020801300dc0048015010606340e580f10379009605c8086802303942e5818a801300240c6803701de012401285cb031600440b08029032600b40588181022203ec0ae809900f202dc0424011831a00dc00485cb01de062c0128049012e01740588181096e177a004c037031a011c021809f001200d40208083004e09cc2c28221000e03b401780d3024a00440ce404185ae02ec0e04035831a00dc06b85d9032a030401a82dd037900d601a82dd014500d601b8083024a0012008c23702160e2a004c09f05ae06340238043006e00d400881d90b0a00242d78211027100d6106818d008202840e2803502d5028601b80830b0a03b4024802f024a001400c409f831a011c021818b00da027c0b080290556064a04fc037031a062c0698097832601ce0a18084808f0134039818b038e011c0b0809702f20a04222814301d6166411a8193013e032c03f80f903a6068204bc215006d011e01b8047010b08540bc4073806e01cc10a807585ba07aa039c133006e01241408073005e0282039c27301c9016610b803680ab03ac1e180a7035e025a01bc00100aa00dc078802080ab000400a806700aa010c0e38075027a04cc0be83da80ab000400a813d00ce04cc16b80750b7a0f4c092805480970004039804b00b2020c0f3407380e607a40008215009501ce02c8255002a05dc0f381d70b99016602c817700e6080417c82cf01e6043a039c05902ee172c15a807280b3005402c401d803a0212059c00109cd0216055808481370c3415882e4812307e41b24071818e025a022c249013100ee0b38042800301c410280fd0002011403883ab0a8e081c2b1823d047600ea022c1310b02076c02280fd0b06158c103807181fa00041d5813f041a02cc0bc4065841a051a031c22102f1017e0e582d50315015e09982f9030a052c2c2829b021101060a8811d006b096c0ec403184aa15fa002c2b10599000600083ab002a001410781fe800b0eac078820f02310006103820900c6) (ReplayFast.packedGroup 4 0x9ac0a940018022000401b800901660094103802104aa099c1a6809a8003000c01b81bf017200240598025040e008412a8267069a1114117830d016200b402e800700560bec05781bb0b32006c00080cb00260c42003c003006e06fc05c800901660094103802104aa099c1a68445045e0c34058802d02a6000405b8079000e025417180fe8013000c0df8011016202e40138009035a0172004c11b001205740b3802b05de0bec0d3401d806e0744082816506aa072404b829102fa107a00dc29b020201c40224009805a004c153829b0089000e01b82070012006c001801d019a09cc063401d8286028c0c182d70b72162200dc0bd05ba021a001c01b003a02f40018597053606142e48096803b006c04380f1043a025a00dc2d3031a00460018009841200da001c02f00220b3c004801b05f20ed41708357069e0d4c16f803b006614d400f814f022a0a7c0a58137006a007407d80030b2201440c7803d005207541ca839d04ae05d40fa401d8036061c01e81d500520e3c1ca8163046601f400e4033805e004417c8595002200bc16782f9076a0b7c14d82e105b601bc09985d90b0a17d409e822907a60f040768111025606d408383d900660294062838f016a0d840cc403b826a044c0a54029839a00f40bd4011802200c40174011807e)) (q (ReplayFast.packedGroup 3 0x3d40f081df045e08c406a80530072044408b8113014e02a41988189011e010c0ae81c7034e06840cf8261076205a42cc400184220002003c20b0001000e10a80018006000400383530012007407380cb017e00040038353006e002406880cf040e025a004c007069a00dc18682e5006e0c34003834d05d60a6c01b82070002001c1aa8003037e003c04c805b03c608bc004400f856200dc1038255001e08bc0048126801f0274000400980060044058802d006e025400b8013058a0814007824e800f001c01b8207004a000413f808901a5001e01b82070002000c03f800704fe020402d4007804a000c00880b1005a) (q (ReplayFast.packedGroup 2 0x2004c015000a0b742f78008802308bc18a8128801b008c006400f809a01da000c00103f500260c980018002002400781c50046005409f800304e604e2007c001001200141018227053602b408e400b80620082004c00503da00240df800d0046161c00a800300310026113800d00460ac4005800503f2) (ReplayFast.packedGroup 1 0x38005001e00040038009002a05cc001800a8013000c0008007001a0084004801108890006003800080130a4c08683d48003001400480f10bde)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11414 : (runProg 5 (evenMask 217) (s11414,get4 s11414 0) p11414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h24 h38 h46 h52 h70 h80 h85 h100 h103 h108 h116 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u46 (R u16 (R u6 Z686 6) 16) 46)
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s11414 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u37 Z1885 37),(R Z4888 u8 8),(R u1 Z9 1)⟩,⟨Z475,(R u46 (R u16 Z2439 16) 46),Z6840,Z475⟩,⟨Z924,(R u24 Z2874 24),Z7312,Z924⟩,⟨(R u91 Z1387 91),Z3341,(R u91 Z1387 91),(R u91 Z1387 91)⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z2037 u8 8) u38 38) u168 168),Z5997,(R u1 Z39 1)⟩,⟨(R u27 Z522 27),Z2558,Z7043,(R u27 Z522 27)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),(R u57 Z2955 57),(R Z7545 u128 128),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u158 158),Z3724,(R (R (R Z1521 u14 14) u22 22) u158 158),(R (R (R Z1521 u14 14) u22 22) u158 158)⟩⟩,⟨⟨(R u1 Z99 1),(R Z2193 u44 44),Z6393,(R u1 Z99 1)⟩,⟨(R (R Z670 u69 69) u109 109),(R u116 Z2680 116),Z7128,(R (R Z670 u69 69) u109 109)⟩,⟨(R u24 Z1206 24),(R u57 Z3111 57),(R Z7731 u128 128),(R u24 Z1206 24)⟩,⟨(R u91 Z1585 91),(R (R Z4754 u8 8) u14 14),(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨(R Z193 u100 100),(R u46 Z2341 46),(R Z6625 u128 128),(R Z193 u100 100)⟩,⟨(R u16 Z787 16),(R (R (R Z2777 u22 22) u38 38) u182 182),Z7165,(R u16 Z787 16)⟩,⟨Z1329,(R (R Z3210 u110 110) u128 128),Z7788,Z1329⟩,⟨(R (R Z1735 u38 38) u162 162),(R Z4822 u8 8),(R (R Z1735 u38 38) u162 162),(R (R Z1735 u38 38) u162 162)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u103 (R u101 Z1987 101) 103),(R Z4901 u8 8),(R u1 Z17 1)⟩,⟨(R (R Z485 u14 14) u138 138),(R u46 Z2449 46),Z6853,(R (R Z485 u14 14) u138 138)⟩,⟨Z933,Z2888,Z7375,Z933⟩,⟨(R u27 Z1397 27),Z3463,(R u27 Z1397 27),(R u27 Z1397 27)⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z2093 121),Z6105,(R u1 Z44 1)⟩,⟨(R u16 Z570 16),(R Z2564 u52 52),Z7065,(R u16 Z570 16)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R u121 Z2982 121),Z7688,(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨Z1527,Z3830,Z1527,Z1527⟩⟩,⟨⟨(R u65 Z115 65),(R u108 Z2259 108),(R Z6529 u128 128),(R u65 Z115 65)⟩,⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R u116 (R Z2696 u100 100) 116),Z7135,(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),(R u121 Z3138 121),(R Z7740 u128 128),(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152)⟩,⟨(R u24 Z1621 24),(R (R Z4764 u8 8) u14 14),(R u24 Z1621 24),(R u24 Z1621 24)⟩⟩,⟨⟨(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),(R (R u46 (R (R Z2354 u14 14) u38 38) 46) u174 174),Z6743,(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135)⟩,⟨(R (R u16 (R Z802 u8 8) 16) u144 144),(R (R Z2802 u102 102) u117 117),(R Z7172 u128 128),(R (R u16 (R Z802 u8 8) 16) u144 144)⟩,⟨Z1351,(R Z3262 u128 128),(R Z7795 u128 128),Z1351⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z4852 u8 8),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u103 (R u101 Z1997 101) 103),(R (R Z5090 u14 14) u22 22),(R u65 Z22 65)⟩,⟨Z501,(R u108 Z2466 108),Z6860,Z501⟩,⟨Z989,(R u57 Z2916 57),Z7523,Z989⟩,⟨(R u91 Z1422 91),Z3564,(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨(R u65 Z65 65),(R u46 Z2122 46),(R Z6167 u128 128),(R u65 Z65 65)⟩,⟨(R u108 Z606 108),(R u116 Z2580 116),Z7090,(R u108 Z606 108)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R u57 (R u27 Z3015 27) 57),Z7700,(R u24 (R u21 Z1151 21) 24)⟩,⟨Z1540,Z3861,Z1540,Z1540⟩⟩,⟨⟨(R (R Z162 u8 8) u132 132),(R u108 (R Z2274 u100 100) 108),Z6569,(R (R Z162 u8 8) u132 132)⟩,⟨(R u16 Z733 16),(R u37 Z2706 37),Z7142,(R u16 Z733 16)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u46 Z3170 46),(R Z7747 u128 128),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z4785 u8 8),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z2386,Z6771,(R (R Z401 u70 70) u80 80)⟩,⟨(R u65 Z859 65),(R (R Z2829 u39 39) u183 183),Z7249,(R u65 Z859 65)⟩,⟨Z1358,Z3273,(R Z7811 u128 128),Z1358⟩,⟨(R (R Z1787 u39 39) u163 163),(R Z4858 u8 8),(R (R Z1787 u39 39) u163 163),(R (R Z1787 u39 39) u163 163)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z2011,(R Z5144 u14 14),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z509,(R (R Z2537 u97 97) u117 117),(R Z6877 u128 128),Z509⟩,⟨(R Z1013 u52 52),(R u57 Z2950 57),(R Z7538 u128 128),(R Z1013 u52 52)⟩,⟨Z1470,Z3589,Z1470,Z1470⟩⟩,⟨⟨Z88,(R u46 Z2136 46),Z6285,Z88⟩,⟨(R (R (R Z642 u5 5) u14 14) u141 141),(R Z2616 u52 52),Z7123,(R (R (R Z642 u5 5) u14 14) u141 141)⟩,⟨(R u24 Z1158 24),(R u121 (R u91 Z3041 91) 121),(R Z7711 u128 128),(R u24 Z1158 24)⟩,⟨(R u27 Z1554 27),(R Z3995 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨(R Z189 u100 100),(R u46 (R u37 Z2284 37) 46),Z6609,(R Z189 u100 100)⟩,⟨(R Z772 u80 80),(R u37 (R u21 Z2719 21) 37),Z7149,(R Z772 u80 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u46 Z3178 46),Z7771,(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4813 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z406,(R (R Z2406 u39 39) u175 175),(R Z6805 u128 128),Z406⟩,⟨Z898,(R u24 Z2863 24),Z7267,Z898⟩,⟨(R u27 Z1369 27),Z3281,(R Z7847 u128 128),(R u27 Z1369 27)⟩,⟨Z1822,(R Z4883 u8 8),Z1822,Z1822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R Z4898 u8 8),(R u1 Z10 1)⟩,⟨(R (R Z480 u14 14) u138 138),Z2443,(R Z6847 u128 128),(R (R Z480 u14 14) u138 138)⟩,⟨Z930,(R u24 Z2875 24),Z7354,Z930⟩,⟨(R u91 Z1388 91),Z3343,(R u91 Z1388 91),(R u91 Z1388 91)⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u103 Z2046 103),Z5999,(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z554 91),Z2560,Z7045,(R u91 Z554 91)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),(R u121 Z2973 121),(R Z7560 u128 128),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149)⟩,⟨(R (R (R Z1524 u14 14) u22 22) u158 158),Z3776,(R (R (R Z1524 u14 14) u22 22) u158 158),(R (R (R Z1524 u14 14) u22 22) u158 158)⟩⟩,⟨⟨(R u1 Z100 1),(R Z2194 u44 44),Z6501,(R u1 Z100 1)⟩,⟨Z703,(R u116 Z2682 116),Z7129,Z703⟩,⟨(R u24 Z1208 24),(R u57 Z3112 57),(R Z7732 u128 128),(R u24 Z1208 24)⟩,⟨(R u91 Z1586 91),(R (R Z4757 u8 8) u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨Z300,(R (R u46 (R Z2350 u38 38) 46) u174 174),(R Z6706 u128 128),Z300⟩,⟨(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144),(R (R (R Z2778 u22 22) u38 38) u182 182),(R Z7166 u128 128),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144)⟩,⟨Z1330,Z3219,Z7789,Z1330⟩,⟨(R (R Z1737 u38 38) u162 162),(R Z4823 u8 8),(R (R Z1737 u38 38) u162 162),(R (R Z1737 u38 38) u162 162)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u129 129),(R u103 (R u101 Z1988 101) 103),(R Z4902 u8 8),(R (R (R u1 Z18 1) u5 5) u129 129)⟩,⟨Z489,(R u46 (R u16 Z2450 16) 46),Z6854,Z489⟩,⟨Z934,(R u116 Z2891 116),(R Z7376 u128 128),Z934⟩,⟨(R u27 Z1398 27),Z3508,(R u27 Z1398 27),(R u27 Z1398 27)⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z2106 121),Z6113,(R u1 Z45 1)⟩,⟨(R u16 Z576 16),(R Z2567 u52 52),Z7066,(R u16 Z576 16)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R u57 (R u27 Z3003 27) 57),Z7692,(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨Z1531,Z3835,Z1531,Z1531⟩⟩,⟨⟨(R u65 Z118 65),(R u108 Z2265 108),Z6533,(R u65 Z118 65)⟩,⟨Z724,(R u116 (R Z2697 u100 100) 116),(R Z7136 u128 128),Z724⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152),(R u121 Z3144 121),Z7743,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152)⟩,⟨(R u16 Z1622 16),(R (R Z4765 u8 8) u14 14),(R u16 Z1622 16),(R u16 Z1622 16)⟩⟩,⟨⟨(R Z347 u69 69),(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u174 174),Z6745,(R Z347 u69 69)⟩,⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144),(R (R Z2803 u102 102) u117 117),Z7207,(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144)⟩,⟨Z1355,Z3268,(R Z7796 u128 128),Z1355⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z4855 u8 8),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u103 (R u101 Z1998 101) 103),(R Z5123 u14 14),(R u65 Z25 65)⟩,⟨Z506,(R (R (R Z2485 u80 80) u110 110) u128 128),Z6861,Z506⟩,⟨(R u24 Z995 24),(R u57 Z2929 57),Z7529,(R u24 Z995 24)⟩,⟨(R u91 Z1423 91),Z3572,(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨(R u65 Z69 65),(R u46 Z2124 46),Z6201,(R u65 Z69 65)⟩,⟨(R u108 Z611 108),(R u116 Z2583 116),Z7092,(R u108 Z611 108)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R u121 (R u91 Z3029 91) 121),(R Z7704 u128 128),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z1541,Z3875,Z1541,Z1541⟩⟩,⟨⟨(R (R Z163 u8 8) u132 132),(R u108 (R Z2275 u100 100) 108),Z6570,(R (R Z163 u8 8) u132 132)⟩,⟨Z750,(R u37 (R u21 Z2710 21) 37),Z7143,Z750⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u46 Z3172 46),Z7766,(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z4799 u8 8) u22 22),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z2394,Z6797,(R (R Z402 u70 70) u88 88)⟩,⟨(R u65 Z866 65),(R (R Z2830 u39 39) u183 183),Z7257,(R u65 Z866 65)⟩,⟨(R u27 Z1362 27),Z3275,Z7815,(R u27 Z1362 27)⟩,⟨(R (R Z1788 u39 39) u163 163),(R (R Z4861 u8 8) u100 100),(R (R Z1788 u39 39) u163 163),(R (R Z1788 u39 39) u163 163)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z2033 u8 8) u38 38) u39 39) u168 168),Z5288,(R u6 (R u1 Z36 1) 6)⟩,⟨Z510,Z2541,Z6881,Z510⟩,⟨(R u116 Z1031 116),(R u57 Z2951 57),Z7541,(R u116 Z1031 116)⟩,⟨Z1500,Z3620,Z1500,Z1500⟩⟩,⟨⟨(R u1 Z89 1),(R u108 Z2145 108),Z6365,(R u1 Z89 1)⟩,⟨(R (R (R Z643 u5 5) u14 14) u141 141),(R u116 Z2621 116),Z7125,(R (R (R Z643 u5 5) u14 14) u141 141)⟩,⟨(R u21 Z1164 21),(R (R Z3076 u44 44) u52 52),Z7724,(R u21 Z1164 21)⟩,⟨(R u27 Z1560 27),(R Z4737 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨(R Z190 u100 100),(R u46 (R u37 Z2285 37) 46),Z6617,(R Z190 u100 100)⟩,⟨(R Z774 u80 80),Z2753,Z7150,(R Z774 u80 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3193,Z7773,(R u121 (R u91 Z1295 91) 121)⟩,⟨Z1712,(R Z4815 u8 8),Z1712,Z1712⟩⟩,⟨⟨(R u1 Z411 1),Z2435,Z6830,(R u1 Z411 1)⟩,⟨(R (R Z904 u22 22) u146 146),Z2867,Z7269,(R (R Z904 u22 22) u146 146)⟩,⟨(R u27 Z1377 27),Z3282,(R Z7848 u128 128),(R u27 Z1377 27)⟩,⟨Z1825,(R Z4884 u8 8),Z1825,Z1825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u103 (R u101 Z1985 101) 103),(R Z4899 u8 8),(R u1 Z11 1)⟩,⟨(R (R Z481 u14 14) u138 138),(R u16 Z2444 16),Z6848,(R (R Z481 u14 14) u138 138)⟩,⟨Z931,(R u24 Z2879 24),Z7365,Z931⟩,⟨(R u91 Z1393 91),Z3432,(R u91 Z1393 91),(R u91 Z1393 91)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2063 u100 100) u102 102),(R Z6026 u128 128),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z558 91),(R Z2562 u52 52),Z7051,(R u91 Z558 91)⟩,⟨Z1139,(R u121 Z2979 121),Z7564,Z1139⟩,⟨(R (R (R Z1525 u14 14) u22 22) u158 158),Z3780,(R (R (R Z1525 u14 14) u22 22) u158 158),(R (R (R Z1525 u14 14) u22 22) u158 158)⟩⟩,⟨⟨(R u1 Z101 1),Z2222,Z6503,(R u1 Z101 1)⟩,⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R u116 Z2688 116),Z7132,(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨(R u24 Z1210 24),(R u57 Z3123 57),Z7733,(R u24 Z1210 24)⟩,⟨(R u91 Z1592 91),(R (R Z4759 u8 8) u14 14),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u174 174),(R Z6710 u128 128),(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135)⟩,⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144),(R (R Z2800 u102 102) u117 117),Z7170,(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144)⟩,⟨Z1331,Z3234,(R Z7790 u128 128),Z1331⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z4834 u8 8),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u103 (R u101 Z1995 101) 103),(R (R Z5073 u14 14) u22 22),(R u65 Z19 65)⟩,⟨Z492,(R u46 (R u16 Z2451 16) 46),(R Z6855 u128 128),Z492⟩,⟨Z935,(R u116 Z2897 116),(R Z7521 u128 128),Z935⟩,⟨(R u27 Z1399 27),Z3512,(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z2112 u97 97) u109 109),Z6125,(R u65 Z63 65)⟩,⟨(R Z589 u44 44),(R u116 Z2571 116),(R Z7067 u128 128),(R Z589 u44 44)⟩,⟨(R (R Z1147 u70 70) u88 88),(R u57 (R u27 Z3012 27) 57),(R Z7696 u128 128),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1533,Z3839,Z1533,Z1533⟩⟩,⟨⟨Z141,(R u108 Z2268 108),Z6535,Z141⟩,⟨(R u16 Z726 16),(R u116 (R Z2699 u100 100) 116),Z7137,(R u16 Z726 16)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152),Z3158,Z7745,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z4777 u8 8),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩⟩,⟨⟨Z386,Z2382,Z6746,Z386⟩,⟨Z830,Z2806,(R Z7247 u128 128),Z830⟩,⟨Z1356,Z3269,Z7809,Z1356⟩,⟨Z1765,(R Z4856 u8 8),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u103 (R u101 Z1999 101) 103),(R Z5134 u14 14),(R u65 Z26 65)⟩,⟨Z507,(R u57 Z2490 57),(R Z6862 u128 128),Z507⟩,⟨(R u24 Z1001 24),(R u121 Z2931 121),Z7531,(R u24 Z1001 24)⟩,⟨Z1447,Z3574,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z70 65),(R u46 Z2134 46),Z6257,(R u65 Z70 65)⟩,⟨Z618,Z2586,(R Z7094 u128 128),Z618⟩,⟨(R u24 Z1155 24),(R u121 (R u91 Z3038 91) 121),Z7707,(R u24 Z1155 24)⟩,⟨Z1543,Z3880,Z1543,Z1543⟩⟩,⟨⟨(R (R Z164 u8 8) u132 132),(R u46 (R u37 Z2278 37) 46),Z6571,(R (R Z164 u8 8) u132 132)⟩,⟨Z764,(R u37 Z2714 37),(R Z7144 u128 128),Z764⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u46 Z3174 46),(R Z7767 u128 128),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z4806 u8 8) u22 22),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z2398,Z6798,(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z883,(R Z2854 u117 117),Z7262,Z883⟩,⟨(R u27 Z1367 27),Z3277,(R Z7816 u128 128),(R u27 Z1367 27)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z4869 u8 8),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u168 168),Z5604,(R u1 Z37 1)⟩,⟨Z511,Z2547,(R Z6882 u128 128),Z511⟩,⟨(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),(R u57 Z2953 57),Z7543,(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149)⟩,⟨Z1501,Z3652,Z1501,Z1501⟩⟩,⟨⟨(R u1 Z90 1),(R u108 Z2157 108),Z6369,(R u1 Z90 1)⟩,⟨(R Z665 u69 69),(R u116 Z2623 116),Z7126,(R Z665 u69 69)⟩,⟨(R (R Z1197 u85 85) u88 88),(R u57 Z3106 57),Z7725,(R (R Z1197 u85 85) u88 88)⟩,⟨(R u27 Z1565 27),(R (R Z4752 u8 8) u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩,⟨⟨(R Z191 u100 100),(R u37 Z2287 37),Z6619,(R Z191 u100 100)⟩,⟨(R Z775 u80 80),Z2758,(R Z7151 u128 128),(R Z775 u80 80)⟩,⟨Z1307,(R (R Z3207 u110 110) u128 128),Z7774,Z1307⟩,⟨Z1726,(R Z4820 u8 8),Z1726,Z1726⟩⟩,⟨⟨(R u1 Z415 1),(R u46 Z2437 46),Z6834,(R u1 Z415 1)⟩,⟨(R (R Z906 u22 22) u146 146),(R u24 Z2868 24),Z7270,(R (R Z906 u22 22) u146 146)⟩,⟨(R u91 Z1379 91),Z3284,(R Z7852 u128 128),(R u91 Z1379 91)⟩,⟨Z1831,(R Z4885 u8 8),Z1831,Z1831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u103 (R u101 Z1986 101) 103),(R Z4900 u8 8),(R u1 Z15 1)⟩,⟨(R (R Z484 u14 14) u138 138),(R u16 Z2445 16),Z6851,(R (R Z484 u14 14) u138 138)⟩,⟨Z932,(R u116 Z2886 116),Z7372,Z932⟩,⟨(R u27 Z1395 27),Z3433,(R u27 Z1395 27),(R u27 Z1395 27)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2067 57),Z6101,(R u6 (R u1 Z42 1) 6)⟩,⟨Z565,(R Z2563 u52 52),Z7063,Z565⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R u121 Z2981 121),(R Z7566 u128 128),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u158 158),Z3786,(R (R (R Z1526 u14 14) u22 22) u158 158),(R (R (R Z1526 u14 14) u22 22) u158 158)⟩⟩,⟨⟨Z113,(R u108 Z2252 108),Z6525,Z113⟩,⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R u116 Z2691 116),Z7134,(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨(R u24 Z1219 24),(R u121 Z3132 121),Z7739,(R u24 Z1219 24)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R (R Z4761 u8 8) u14 14),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩⟩,⟨⟨(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u174 174),Z6740,(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135)⟩,⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144),(R Z2801 u117 117),(R Z7171 u128 128),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144)⟩,⟨Z1350,(R Z3260 u128 128),Z7794,Z1350⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z4845 u8 8),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u103 (R u101 Z1996 101) 103),(R (R Z5089 u14 14) u22 22),(R u65 Z21 65)⟩,⟨Z500,(R u16 Z2455 16),Z6858,Z500⟩,⟨(R u27 Z945 27),(R (R Z2909 u88 88) u128 128),Z7522,(R u27 Z945 27)⟩,⟨(R u27 Z1400 27),Z3563,(R u27 Z1400 27),(R u27 Z1400 27)⟩⟩,⟨⟨(R u65 Z64 65),Z2117,Z6161,(R u65 Z64 65)⟩,⟨(R u108 Z600 108),(R u116 Z2579 116),Z7087,(R u108 Z600 108)⟩,⟨Z1148,(R u57 (R u27 Z3014 27) 57),Z7697,Z1148⟩,⟨Z1537,Z3859,Z1537,Z1537⟩⟩,⟨⟨Z161,(R u108 (R Z2273 u100 100) 108),(R Z6566 u128 128),Z161⟩,⟨(R u16 Z728 16),(R u37 Z2703 37),Z7140,(R u16 Z728 16)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152),(R u46 Z3166 46),Z7746,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z4780 u8 8),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z2385,(R Z6747 u128 128),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2827 u39 39) u183 183),Z7248,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1357,Z3271,Z7810,Z1357⟩,⟨Z1773,(R Z4857 u8 8),Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u103 (R u101 Z2000 101) 103),(R Z5141 u14 14),(R u65 Z31 65)⟩,⟨Z508,(R u57 Z2493 57),Z6876,Z508⟩,⟨(R u24 Z1006 24),(R u121 Z2945 121),Z7534,(R u24 Z1006 24)⟩,⟨(R u21 Z1455 21),Z3579,(R u21 Z1455 21),(R u21 Z1455 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u46 Z2135 46),Z6261,(R u65 Z71 65)⟩,⟨(R (R (R Z640 u5 5) u14 14) u141 141),Z2594,Z7120,(R (R (R Z640 u5 5) u14 14) u141 141)⟩,⟨(R u24 Z1157 24),(R u121 (R u91 Z3040 91) 121),Z7710,(R u24 Z1157 24)⟩,⟨Z1544,Z3881,Z1544,Z1544⟩⟩,⟨⟨Z179,(R u46 (R u37 Z2281 37) 46),(R Z6598 u128 128),Z179⟩,⟨Z765,(R u37 (R u21 Z2716 21) 37),Z7147,Z765⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u46 Z3175 46),(R Z7768 u128 128),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4809 u8 8) u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R Z2404 u39 39) u175 175),Z6804,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z892,Z2859,(R Z7264 u128 128),Z892⟩,⟨(R u27 Z1368 27),Z3279,(R Z7817 u128 128),(R u27 Z1368 27)⟩,⟨Z1819,(R Z4876 u8 8),Z1819,Z1819⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168),Z5736,(R u1 Z38 1)⟩,⟨(R u27 Z518 27),Z2548,(R Z6883 u128 128),(R u27 Z518 27)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),(R u57 Z2954 57),Z7544,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149)⟩,⟨Z1513,Z3718,Z1513,Z1513⟩⟩,⟨⟨(R u1 Z92 1),(R u108 Z2158 108),Z6371,(R u1 Z92 1)⟩,⟨(R (R Z666 u69 69) u109 109),Z2646,(R Z7127 u128 128),(R (R Z666 u69 69) u109 109)⟩,⟨(R (R Z1198 u85 85) u88 88),(R u57 Z3110 57),(R Z7726 u128 128),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u27 Z1571 27),(R (R (R Z4753 u8 8) u14 14) u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩,⟨⟨(R Z192 u100 100),(R u37 Z2291 37),Z6621,(R Z192 u100 100)⟩,⟨(R u16 Z784 16),(R (R (R Z2776 u22 22) u38 38) u182 182),Z7164,(R u16 Z784 16)⟩,⟨Z1324,(R (R Z3208 u110 110) u128 128),(R Z7775 u128 128),Z1324⟩,⟨(R (R Z1734 u38 38) u162 162),(R Z4821 u8 8),(R (R Z1734 u38 38) u162 162),(R (R Z1734 u38 38) u162 162)⟩⟩,⟨⟨(R u65 Z437 65),(R u46 Z2438 46),(R Z6838 u128 128),(R u65 Z437 65)⟩,⟨(R (R Z908 u22 22) u146 146),(R u24 Z2869 24),(R Z7271 u128 128),(R (R Z908 u22 22) u146 146)⟩,⟨(R u91 Z1381 91),Z3340,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z4886 u8 8),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11414 ok11414)
