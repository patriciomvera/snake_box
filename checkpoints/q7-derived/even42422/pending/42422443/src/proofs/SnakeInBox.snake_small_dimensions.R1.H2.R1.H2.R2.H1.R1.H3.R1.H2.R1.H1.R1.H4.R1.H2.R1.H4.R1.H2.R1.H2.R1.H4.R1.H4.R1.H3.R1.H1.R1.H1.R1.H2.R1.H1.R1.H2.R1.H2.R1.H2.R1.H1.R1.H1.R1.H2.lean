import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s26263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608580) (lf 98967589650476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687899719) (lf 1152996279988125704) (lf 56630687899719) (lf 56630687899719)) (lf 2056437)) (node (node (lf 110512261243017) (lf 3309953) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436111) (lf 7379472340983537303592) (lf 3154436111) (lf 3154436111)) (node (lf 1098995421161226388) (lf 882783596853886990) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70926889607277)) (node (node (lf 5838675991) (lf 878307491728326696) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 9396215820) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194654) (lf 129752305074196) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358969585)) (node (node (lf 103914654638229) (lf 1135017070347386952) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905971869) (lf 1062957276212330564) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040960235) (lf 1071960072789737532) (lf 16040960235) (lf 16040960235)) (lf 3326235))) (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 105565196386356) (lf 2751782921) (lf 2751782921)) (node (lf 1695949) (lf 666609715362562060) (lf 1695949) (lf 1695949)) (lf 8389566565)) (node (node (lf 918828891447050372) (lf 14228676692) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362444841) (lf 8412616109902717845544) (lf 4362444841) (lf 4362444841)) (node (lf 15101255833) (lf 999877188910628878) (lf 15101255833) (lf 15101255833)) (lf 1153060609606910140)) (node (node (lf 31338296188949) (lf 1026927928967725100) (lf 31338296188949) (lf 31338296188949)) (node (lf 16711688377) (lf 1071934784626606094) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 87966299504672) (lf 15101321377) (lf 15101321377)) (lf 9482770506747171700928)) (node (node (lf 2080563215) (lf 1080987068958376032) (lf 2080563215) (lf 2080563215)) (node (lf 8523341855) (lf 1062971569863491678) (lf 8523341855) (lf 8523341855)) (node (lf 13429788191944845590572) (lf 1153029265336959044) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966965354530) (lf 126458870415456) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 129756131000460) (lf 103363488743436) (lf 129756131000460) (lf 129756131000460)) (lf 991351)) (node (node (lf 1543675923) (lf 878307490654584856) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 8264979113515059462196) (lf 1466531) (lf 1466531)) (node (lf 1117010369560772760) (lf 6936696429023057936404) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 140203773386943)) (node (node (lf 10268876937) (lf 900827139937992756) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026805) (lf 98417028677664) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162274341) (lf 12616957988) (lf 59930162274341) (lf 59930162274341)) (lf 3211529)) (node (node (lf 53330676293663) (lf 1144050657881211000) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362543137) (lf 666607514057605128) (lf 4362543137) (lf 4362543137)) (node (lf 69826572574767) (lf 17180917830) (lf 69826572574767) (lf 69826572574767)) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (node (lf 7315365933) (lf 9371954879332323426328) (lf 7315365933) (lf 7315365933)) (node (lf 14698602707) (lf 1071933684510752780) (lf 14698602707) (lf 14698602707)) (lf 2056315)) (node (node (lf 83418980732527781374738436) (lf 1008913529384468508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516135) (lf 98415418146824) (lf 516135) (lf 516135)) (node (lf 69825498701911) (lf 882786896194338836) (lf 69825498701911) (lf 69825498701911)) (lf 70927023611969)) (node (node (lf 270365) (lf 963877535526600768) (lf 270365) (lf 270365)) (node (lf 106115557187765) (lf 2023460) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400242012121219110) (lf 122052099571748) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326223)) (node (node (lf 864779649745649816) (lf 136349911810076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 581699) (lf 9127100424) (lf 581699) (lf 581699)) (node (lf 70926084202577) (lf 130857722298476) (lf 70926084202577) (lf 70926084202577)) (lf 3211591)))) (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (node (lf 6912532515) (lf 116559775957036) (lf 6912532515) (lf 6912532515)) (node (lf 12027664485213765386246) (lf 9445732839631948070920) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2056419)) (node (node (lf 7379454317793297612932) (lf 10469531676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 9371720700947792756776) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 9529753614) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389500989)) (node (node (lf 10671562903) (lf 1026927928699289640) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 1153019920293822476) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 882793492458536992) (lf 1843297) (lf 1843297)) (lf 141304358772929)) (node (node (lf 103364831715476) (lf 1026937276360065108) (lf 103364831715476) (lf 103364831715476)) (node (lf 9298023808194401697948) (lf 974918) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16846282987) (lf 130854501072956) (lf 16846282987) (lf 16846282987)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 3825541129) (lf 123157785346106) (lf 3825541129) (lf 3825541129)) (node (lf 1679499) (lf 7231844329804901122060) (lf 1679499) (lf 1679499)) (lf 7852564533)) (node (node (lf 1215997190170861574) (lf 15302418532) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369129474180087848) (lf 9150666016837537234984) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 15101239497) (lf 1152999578522927118) (lf 15101239497) (lf 15101239497)) (lf 70927023726687)) (node (node (lf 10330428896601853558792) (lf 1144021519279570988) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9150449853405299277976) (lf 882803943187972116) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 999887084515360800) (lf 6913040483) (lf 6913040483)) (lf 9482761497348356702400)) (node (node (lf 122606352326807) (lf 1035953271707844708) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114341567) (lf 15972810803) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091565) (lf 130855037943876) (lf 139104396091565) (lf 139104396091565)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 368653) (lf 139653010145376) (lf 368653) (lf 368653)) (node (lf 62128917192777) (lf 107761535320076) (lf 62128917192777) (lf 62128917192777)) (lf 2040055)) (node (node (lf 10134659219) (lf 1026927927625547800) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 9372026958916594040896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 87970862596116) (lf 16846151899) (lf 16846151899)) (lf 9445881518900173848766)) (node (node (lf 12416458905) (lf 1080971125033140276) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 12013797408) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134604253569890156580) (lf 107757508788260) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3326217)) (node (node (lf 53330676293657) (lf 105563317338136) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744801) (lf 81372987424776) (lf 141300197744801) (lf 141300197744801)) (node (lf 13503521126143666995246) (lf 14898937936) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3326269))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 8264916049926136627228) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 129751768203276) (lf 1744981) (lf 1744981)) (lf 8523833403)) (node (node (lf 86321931657349) (lf 1135014318951071772) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564857) (lf 1062947927477813256) (lf 1564857) (lf 1564857)) (node (lf 1576329145255452758) (lf 81369229738004) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 70926889525345)) (node (node (lf 4093878285) (lf 1080969471201927232) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021045) (lf 882808893070671932) (lf 139100906021045) (lf 139100906021045)) (node (lf 135255434215590) (lf 140746078945316) (lf 135255434215590) (lf 135255434215590)) (lf 3326229)) (node (node (lf 1008911880453062808) (lf 95668115193886) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1613893) (lf 7231970428395444469768) (lf 1613893) (lf 1613893)) (lf 8657969261) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3195229) (lf 548883) (lf 548883)) (node (lf 11342766215) (lf 131952938975276) (lf 11342766215) (lf 11342766215)) (node (lf 40136939708425) (lf 8781713103371979554824) (lf 40136939708425) (lf 40136939708425)) (lf 1859763)) (node (node (lf 1171595) (lf 11543273516) (lf 1171595) (lf 1171595)) (node (lf 130853629116558) (lf 7084387486198430908456) (lf 130853629116558) (lf 130853629116558)) (node (lf 14967038103) (lf 103363622961166) (lf 14967038103) (lf 14967038103)) (lf 139105067180221)) (node (node (lf 14429642899) (lf 1135014319756378152) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 846775145766289422) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 1062937480237711392) (lf 70925010329681) (lf 70925010329681)) (lf 141304224686305)) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 140749501890630) (lf 4362592315) (lf 4362592315)) (node (lf 62129722712109) (lf 13153910852) (lf 62129722712109) (lf 62129722712109)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (node (lf 12349415560) (lf 125357211287616) (lf 12349415560) (lf 12349415560)) (node (lf 1794243) (lf 76970511859724) (lf 1794243) (lf 1794243)) (lf 16712114389)) (node (node (lf 1215997190170861574) (lf 16644595832) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369155863667114024) (lf 6862999537914772619308) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14295834777) (lf 1071934784022380558) (lf 14295834777) (lf 14295834777)) (lf 115457138711701987074490430)) (node (node (lf 84122774184073) (lf 954870335063883822) (lf 84122774184073) (lf 84122774184073)) (node (lf 516155) (lf 12013699092) (lf 516155) (lf 516155)) (node (lf 15772459235) (lf 1153009474127659040) (lf 15772459235) (lf 15772459235)) (lf 3252619)) (node (node (lf 122606218043535) (lf 1144039662764933220) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 17181892736) (lf 12819226783) (lf 12819226783)) (node (lf 8855504637150434525356) (lf 129749620490310) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 7315234853) (lf 136355548954736) (lf 7315234853) (lf 7315234853)) (node (lf 184725470445649) (lf 999876089399001100) (lf 184725470445649) (lf 184725470445649)) (lf 2039929)) (node (node (lf 29138736029715) (lf 1135014318682636312) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702859460757) (lf 806222407751811080) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389402653) (lf 81368558370836) (lf 8389402653) (lf 8389402653)) (lf 70927023841393)) (node (node (lf 155033153011730) (lf 878307492936286266) (lf 155033153011730) (lf 155033153011730)) (node (lf 35738221977629) (lf 103366105989156) (lf 35738221977629) (lf 35738221977629)) (node (lf 134156258156770) (lf 1071964470836232228) (lf 134156258156770) (lf 134156258156770)) (lf 3260685)) (node (node (lf 88521357631641) (lf 94568469331996) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197695649) (lf 720650712538939400) (lf 141300197695649) (lf 141300197695649)) (node (lf 140203907735727) (lf 17180917840) (lf 140203907735727) (lf 140203907735727)) (lf 3547567))) (node (node (node (lf 22541666164743) (lf 3219847) (lf 22541666164743) (lf 22541666164743)) (node (lf 15839109260) (lf 9298113862040845713436) (lf 15839109260) (lf 15839109260)) (node (lf 5704818709) (lf 666610814874189838) (lf 5704818709) (lf 5704818709)) (lf 16980599003)) (node (node (lf 117110136348821) (lf 900827138461597726) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 846775145632071692) (lf 1564851) (lf 1564851)) (node (lf 140202833862871) (lf 1153002877057810452) (lf 140202833862871) (lf 140202833862871)) (lf 70926621089857)) (node (node (lf 2214830101) (lf 1144021520621748288) (lf 2214830101) (lf 2214830101)) (node (lf 106115557138605) (lf 107764152582212) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449976939) (lf 15972810788) (lf 7449976939) (lf 7449976939)) (lf 3424537)) (node (node (lf 29140078370853) (lf 102265856147496) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868501719538221060) (lf 107761266884616) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 141303419363565) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 102266258800686) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 9445372553860781031436) (lf 13490495625) (lf 13490495625)) (lf 8389599349)) (node (node (lf 147337511141389) (lf 13087752250) (lf 147337511141389) (lf 147337511141389)) (node (lf 3154485289) (lf 8855301938875533361192) (lf 3154485289) (lf 3154485289)) (node (lf 16711868629) (lf 107761669537806) (lf 16711868629) (lf 16711868629)) (lf 139104664527037)) (node (node (lf 1253401) (lf 878307491996762156) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 98415820800014) (lf 12416622745) (lf 12416622745)) (node (lf 8657838113) (lf 107762877497376) (lf 8657838113) (lf 8657838113)) (lf 141303956250817)) (node (node (lf 6375612447) (lf 1135024766928781398) (lf 6375612447) (lf 6375612447)) (node (lf 4228341791) (lf 2023504) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930605) (lf 999906875724660804) (lf 68727060930605) (lf 68727060930605)) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3506535) (lf 4630585349) (lf 4630585349)) (node (lf 7181131811) (lf 139651399532616) (lf 7181131811) (lf 7181131811)) (node (lf 8634058124478226382986) (lf 1062926485121433612) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980549813)) (node (node (lf 927837190347636870) (lf 878294296514854936) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 417827) (lf 8855446056262632734764) (lf 417827) (lf 417827)) (node (lf 16711950489) (lf 129751902421006) (lf 16711950489) (lf 16711950489)) (lf 141304358887647)) (node (node (lf 88520954912905) (lf 1116999921649516590) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004373065261234) (lf 1153019920830693396) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8634112179769926238370) (lf 130852622024736) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3514795)) (node (node (lf 999903581552427150) (lf 1117024662070427760) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592289) (lf 8781280757807751200776) (lf 4362592289) (lf 4362592289)) (node (lf 1957999) (lf 1071978764487606342) (lf 1957999) (lf 1957999)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3473779) (lf 2617319431) (lf 2617319431)) (node (lf 4094009381) (lf 6346436649659320827928) (lf 4094009381) (lf 4094009381)) (node (lf 12470386349580669698066) (lf 1152998479011299340) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 1693423836756623416)) (node (node (lf 46731190542357) (lf 878297595318222876) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319124) (lf 98415417786376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 191323345518620) (lf 1071938082556903444) (lf 191323345518620) (lf 191323345518620)) (lf 70927023808609)) (node (node (lf 1286173) (lf 1080971125435793466) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 16576544804) (lf 68723570810909) (lf 68723570810909)) (node (lf 134156258156740) (lf 573476) (lf 134156258156740) (lf 134156258156740)) (lf 3211535)) (node (node (lf 123708011454623) (lf 116558702215196) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231151776) (lf 882780298319003656) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9372022478413690945710) (lf 129757271130206) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3260741))) (node (node (node (lf 9740205152082650513412) (lf 3359103) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 385063) (lf 6420241643651337650206) (lf 385063) (lf 385063)) (node (lf 117112149942421) (lf 8707529813608332689422) (lf 117112149942421) (lf 117112149942421)) (lf 16846250171)) (node (node (lf 7822230218758660702340) (lf 1144021518340046878) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 135799081926668) (lf 1564823) (lf 1564823)) (node (lf 122609976598687) (lf 1071938082557263892) (lf 122609976598687) (lf 122609976598687)) (lf 141304359002361)) (node (node (lf 1946329101) (lf 1026930679290298440) (lf 1946329101) (lf 1946329101)) (node (lf 139101174472877) (lf 13153894451) (lf 139101174472877) (lf 139101174472877)) (node (lf 8255299691) (lf 107764756545596) (lf 8255299691) (lf 8255299691)) (lf 3195163)) (node (node (lf 88253503491431971867082756) (lf 125355600674856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 1071931485487415304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 17181843692) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 47833655336967) (lf 122054918258696) (lf 47833655336967) (lf 47833655336967)) (lf 2007267)) (node (node (lf 756688309476966532) (lf 10201096216) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449600047) (lf 8264916056523206393896) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 78070023487502) (lf 1761367) (lf 1761367)) (lf 8389615677)) (node (node (lf 5838659603) (lf 900827139132686376) (lf 5838659603) (lf 5838659603)) (node (lf 4362543157) (lf 16577036300) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161129118) (lf 130851816718356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358969537)) (node (node (lf 103914654638221) (lf 1144024269602144328) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 12013142086) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906726115) (lf 12617121852) (lf 15906726115) (lf 15906726115)) (lf 3359007))) (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 131953475846196) (lf 3825541157) (lf 3825541157)) (node (lf 1679555) (lf 666609716033650700) (lf 1679555) (lf 1679555)) (lf 8389566549)) (node (node (lf 918828892453707914) (lf 14362894422) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583670313) (lf 8855337967672552390696) (lf 7583670313) (lf 7583670313)) (node (lf 16711868617) (lf 9530032142) (lf 16711868617) (lf 16711868617)) (lf 1139548161054703804)) (node (node (lf 31338296188937) (lf 1035935128222482476) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416524441) (lf 806232304161914900) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490593) (lf 10737991712) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506747171569856)) (node (node (lf 6375596047) (lf 1117015865977405536) (lf 6375596047) (lf 6375596047)) (node (lf 12953575611) (lf 1112518865231642718) (lf 12953575611) (lf 12953575611)) (node (lf 13429788193594314358828) (lf 122058944790596) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 882782497476739084) (lf 16040845519) (lf 16040845519)) (lf 1040503)) (node (node (lf 172051) (lf 900827138058944536) (lf 172051) (lf 172051)) (node (lf 1466515) (lf 8855446060660679245876) (lf 1466515) (lf 1466515)) (node (lf 1117015867253129368) (lf 7231844334202947633172) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881521099734106334)) (node (node (lf 12416393365) (lf 954870335466537012) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026797) (lf 98417028759584) (lf 35738222026797) (lf 35738222026797)) (node (lf 64328208785445) (lf 1062952873400696868) (lf 64328208785445) (lf 64328208785445)) (lf 3227913)) (node (node (lf 35736342732825) (lf 1144052856904466556) (lf 35736342732825) (lf 35736342732825)) (node (lf 8657575969) (lf 7231790284410349322248) (lf 8657575969) (lf 8657575969)) (node (lf 69826438324327) (lf 1071986461069115462) (lf 69826438324327) (lf 69826438324327)) (lf 3178813))) (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 8855193845887406506012) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 1152998479011381260) (lf 14430134419) (lf 14430134419)) (lf 8523849851)) (node (node (lf 83418980840616371454885892) (lf 1026927927893983260) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516119) (lf 135798813491208) (lf 516119) (lf 516119)) (node (lf 53332690001951) (lf 8191237155624174780436) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590897)) (node (node (lf 1946329101) (lf 1008913531800387648) (lf 1946329101) (lf 1946329101)) (node (lf 106115557187757) (lf 129749620252708) (lf 106115557187757) (lf 106115557187757)) (node (lf 13208400238163494748198) (lf 655396) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3178773)) (node (node (lf 1008894837821505688) (lf 138548935098396) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1614019) (lf 1062924286098178056) (lf 1614019) (lf 1614019)) (node (lf 8657969263) (lf 140753327095916) (lf 8657969263) (lf 8657969263)) (lf 3227975)))) (node (node (node (node (lf 286727) (lf 3490135) (lf 286727) (lf 286727)) (node (lf 6912598055) (lf 123156845821996) (lf 6912598055) (lf 6912598055)) (node (lf 12027736542807803314182) (lf 129751499767816) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2056403)) (node (node (lf 900812294652502150) (lf 13087506460) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458745999) (lf 7084360464600666636328) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104419007622332438) (lf 1062927584633061390) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 114852675792889672658419772)) (node (node (lf 10268893319) (lf 1035935127954047016) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 806225706689396750) (lf 4362543129) (lf 4362543129)) (node (lf 6510338129) (lf 87965628137504) (lf 6510338129) (lf 6510338129)) (lf 141304224751857)) (node (node (lf 103364831715468) (lf 1035944475614822484) (lf 103364831715468) (lf 103364831715468)) (node (lf 9298010295745849426076) (lf 2023494) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1941613) (lf 140750105870396) (lf 1941613) (lf 1941613)) (lf 3277089))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 101166412513416) (lf 131953878499386) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695939) (lf 720652911562194956) (lf 1695939) (lf 1695939)) (lf 7852433461)) (node (node (lf 148436083138566) (lf 15436636262) (lf 148436083138566) (lf 148436083138566)) (node (lf 1369155862459154472) (lf 9298239969427482083368) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 16711950549) (lf 999877188910710798) (lf 16711950549) (lf 16711950549)) (lf 69827243663455)) (node (node (lf 10330428900450345598984) (lf 878300895061114926) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1531963) (lf 98416223371284) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 10738073632) (lf 7181475939) (lf 7181475939)) (lf 3162371)) (node (node (lf 105014166282383) (lf 1080989267981631588) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 15973376110) (lf 12819325103) (lf 12819325103)) (node (lf 139104127590573) (lf 140750642741316) (lf 139104127590573) (lf 139104127590573)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 892973) (lf 131956697071716) (lf 892973) (lf 892973)) (node (lf 1513271053890756680) (lf 8781532961585907662860) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2089207)) (node (node (lf 14161191059) (lf 1080947480969371672) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1466487) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 137453853434066) (lf 8707583860102396117012) (lf 137453853434066) (lf 137453853434066)) (lf 9408965512754617893054)) (node (node (lf 12416393353) (lf 1116999922052169780) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 16577200160) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497681093) (lf 999906875724562468) (lf 130307497681093) (lf 130307497681093)) (lf 3178765)) (node (node (lf 10625756950164884652056) (lf 123155503644696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557171361) (lf 8781316786604770230280) (lf 106115557171361) (lf 106115557171361)) (node (lf 13503584177088541573166) (lf 1071978764487606352) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 8855211860285916020764) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933445) (lf 130851279847436) (lf 5704933445) (lf 5704933445)) (lf 8255266875)) (node (node (lf 99516339658901) (lf 1144021518205829148) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515687) (lf 1071931485487259656) (lf 1515687) (lf 1515687)) (node (lf 1576312652513853470) (lf 9932685332) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 70926889525313)) (node (node (lf 237581) (lf 1080971125838446656) (lf 237581) (lf 237581)) (node (lf 103916399599773) (lf 103366106071100) (lf 103916399599773) (lf 103916399599773)) (node (lf 135255904018598) (lf 14898937892) (lf 135255904018598) (lf 135255904018598)) (lf 3227927)) (node (node (lf 303139) (lf 94569274638376) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 103363220307976) (lf 55531042054213) (lf 55531042054213)) (lf 7584194641) (lf 3260747)))) (node (node (node (node (lf 548899) (lf 3244381) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 136350985551916) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453641) (lf 639588117598289932) (lf 44535120453641) (lf 44535120453641)) (lf 1728691)) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 130854635823246) (lf 8264979106917989695528) (lf 130854635823246) (lf 130854635823246)) (node (lf 1108007568553951382) (lf 8781496933888400261134) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224719085)) (node (node (lf 14429708439) (lf 1144021519011135528) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 882803942785318926) (lf 8120639513) (lf 8120639513)) (node (lf 53332689952801) (lf 103364830920736) (lf 53332689952801) (lf 53332689952801)) (lf 141304224686273)) (node (node (lf 2214846487) (lf 1008923977362178134) (lf 2214846487) (lf 2214846487)) (node (lf 4362592303) (lf 655411) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478821) (lf 1062957271447289924) (lf 68726792478821) (lf 68726792478821)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (node (lf 3959808045) (lf 131954281152576) (lf 3959808045) (lf 3959808045)) (node (lf 1925315) (lf 76971182948364) (lf 1925315) (lf 1925315)) (lf 16712114357)) (node (node (lf 96217938911367) (lf 16913031292) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 16711852185) (lf 1152999578523009038) (lf 16711852185) (lf 16711852185)) (lf 115457101795695841518534718)) (node (node (lf 10268893333) (lf 1008913530592428078) (lf 10268893333) (lf 10268893333)) (node (lf 1007675) (lf 16577101844) (lf 1007675) (lf 1007675)) (node (lf 15369789603) (lf 122056528871456) (lf 15369789603) (lf 15369789603)) (lf 3293443)) (node (node (lf 122608365592719) (lf 1080990367493259366) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 1153057310265835630) (lf 17114325167) (lf 17114325167)) (node (lf 9298240007368015970476) (lf 130849266335814) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 138554572243056) (lf 4094009357) (lf 4094009357)) (node (lf 1513271053890756680) (lf 9395814412) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1693423836756623476)) (node (node (lf 46730922074131) (lf 1144021517937393688) (lf 46730922074131) (lf 46730922074131)) (node (lf 846777897163571348) (lf 806225706286743560) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8389304349) (lf 81369229459476) (lf 8389304349) (lf 8389304349)) (lf 70927023841377)) (node (node (lf 155035032076316) (lf 900827140340645946) (lf 155035032076316) (lf 155035032076316)) (node (lf 68723839311925) (lf 107764152565796) (lf 68723839311925) (lf 68723839311925)) (node (lf 129757741859012) (lf 1153029265336860708) (lf 129757741859012) (lf 129757741859012)) (lf 3293453)) (node (node (lf 106113677910173) (lf 98966515908636) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194305118368) (lf 87970057289736) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9372026984762366017742) (lf 1071986461069115472) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 129754989961356) (lf 6346436652957855711262) (lf 129754989961356) (lf 129754989961356)) (node (lf 12544308434414017740820) (lf 666610815545278478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980598971)) (node (node (lf 6641530511650192507012) (lf 954870333990141982) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466535) (lf 882803942651101196) (lf 1466535) (lf 1466535)) (node (lf 140202833862815) (lf 999880487445594132) (lf 140202833862815) (lf 140202833862815)) (lf 70926620958785)) (node (node (lf 2214830093) (lf 954873085252239432) (lf 2214830093) (lf 2214830093)) (node (lf 106115557138589) (lf 107760126050372) (lf 106115557138589) (lf 106115557138589)) (node (lf 8255283307) (lf 17180917796) (lf 8255283307) (lf 8255283307)) (lf 3490073)) (node (node (lf 55528357437477) (lf 105564391079976) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940559313576148996) (lf 8707745983091911983112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140753663541484) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 105564793733166) (lf 15503515783) (lf 15503515783)) (node (lf 13490487432) (lf 5903624713299868942348) (lf 13490487432) (lf 13490487432)) (lf 8121131109)) (node (node (lf 1206988891270258692) (lf 13087801408) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4362461225) (lf 9298023796645367906344) (lf 4362461225) (lf 4362461225)) (node (lf 14430150809) (lf 8707745986390446866446) (lf 14430150809) (lf 14430150809)) (lf 1153060609606975724)) (node (node (lf 18143619768341) (lf 954870334929666092) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622837) (lf 12013649934) (lf 16711622837) (lf 16711622837)) (node (lf 70925010214945) (lf 8707745996286051516448) (lf 70925010214945) (lf 70925010214945)) (lf 141303956119745)) (node (node (lf 18144022421519) (lf 1144031966183538774) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341883) (lf 129754385449040) (lf 8523341883) (lf 8523341883)) (node (lf 68726792429613) (lf 13153992772) (lf 68726792429613) (lf 68726792429613)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3539303) (lf 1409392645) (lf 1409392645)) (node (lf 1342104577880981538) (lf 131955623329876) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15906480325) (lf 1071933684510392332) (lf 15906480325) (lf 15906480325)) (lf 16443547861)) (node (node (lf 927837191354310794) (lf 878296495538143256) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 417811) (lf 8855301942174068244526) (lf 417811) (lf 417811)) (node (lf 16711753881) (lf 130851414065166) (lf 16711753881) (lf 16711753881)) (lf 141304358887615)) (node (node (lf 101715631349909) (lf 1135014320159031342) (lf 101715631349909) (lf 101715631349909)) (node (lf 137451571470514) (lf 98417028399136) (lf 137451571470514) (lf 137451571470514)) (node (lf 1876069) (lf 140748226822176) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 1318945) (lf 1135039060579942512) (lf 1318945) (lf 1318945)) (node (lf 4362575905) (lf 7231763262812585050120) (lf 4362575905) (lf 4362575905)) (node (lf 62129856929895) (lf 1153043558988234822) (lf 62129856929895) (lf 62129856929895)) (lf 3408183))) (node (node (node (lf 4764803079) (lf 3506547) (lf 4764803079) (lf 4764803079)) (node (lf 3020201997) (lf 8855220865286147522584) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 999876089399083020) (lf 14430150867) (lf 14430150867)) (lf 17249018101)) (node (node (lf 46732801155093) (lf 878300893853155356) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574676) (lf 846775145363636232) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 191323345420316) (lf 846758098504220692) (lf 191323345420316) (lf 191323345420316)) (lf 70927023808577)) (node (node (lf 2214830101) (lf 1144021520219095098) (lf 2214830101) (lf 2214830101)) (node (lf 95507501207548606221221916) (lf 417828) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1892455) (lf 129749620408356) (lf 1892455) (lf 1892455)) (lf 3244303)) (node (node (lf 106113677893785) (lf 123155772080156) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027620231119008) (lf 74771488604168) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1974385) (lf 130856782774366) (lf 1974385) (lf 1974385)) (lf 3293509))) (node (node (node (lf 9740205152083657170950) (lf 3383707) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 516143) (lf 6641602578033813061672) (lf 516143) (lf 516143)) (node (lf 16443416773) (lf 87970459942926) (lf 16443416773) (lf 16443416773)) (lf 16846119099)) (node (node (lf 7822230220957683957892) (lf 878296496611885096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023615) (lf 999897532962947084) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 122055723565076) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002353)) (node (node (lf 4093878293) (lf 1035937878545055816) (lf 4093878293) (lf 4093878293)) (node (lf 139101174472861) (lf 13154803780) (lf 139101174472861) (lf 139101174472861)) (node (lf 909419) (lf 8781532987974186729532) (lf 909419) (lf 909419)) (lf 3244315)) (node (node (lf 88255274414894044227608610) (lf 131952670539816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412634141899923931268) (lf 999873890375827464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 958547) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 3154452519) (lf 105564659515436) (lf 3154452519) (lf 3154452519)) (node (lf 56630687883271) (lf 8707863076682223829000) (lf 56630687883271) (lf 56630687883271)) (lf 2007251)) (node (node (lf 900803497552822404) (lf 13087473688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468943) (lf 8855211866882985787432) (lf 7449468943) (lf 7449468943)) (node (lf 52232641470535) (lf 78070694576142) (lf 52232641470535) (lf 52232641470535)) (lf 8658067565)) (node (node (lf 5838725143) (lf 954870334661230632) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 1062947927746248716) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918370892693662) (lf 140747421515796) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358904033)) (node (node (lf 103914386137229) (lf 963886881576763476) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 122057803939910) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16846266603) (lf 122058407919676) (lf 16846266603) (lf 16846266603)) (lf 3522847))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 138550545711156) (lf 2751766537) (lf 2751766537)) (node (lf 1794253) (lf 81373255860236) (lf 1794253) (lf 1794253)) (lf 8389566517)) (node (node (lf 7527046286980775231620) (lf 15033524320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583834157) (lf 9150485872852442087464) (lf 7583834157) (lf 7583834157)) (node (lf 14430052505) (lf 1062927584633339918) (lf 14430052505) (lf 14430052505)) (lf 1153060609204256956)) (node (node (lf 10330320810210796666888) (lf 1116999921515298860) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711622825) (lf 98416223092756) (lf 16711622825) (lf 16711622825)) (node (lf 17248821409) (lf 1071944679626948640) (lf 17248821409) (lf 17248821409)) (lf 9482770506746634698944)) (node (node (lf 86441664369572614550765582) (lf 1135030264486920288) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953575599) (lf 15839158380) (lf 12953575599) (lf 12953575599)) (node (lf 139104396091621) (lf 8707863109667572662340) (lf 139104396091621) (lf 139104396091621)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (node (lf 368677) (lf 136354475212896) (lf 368677) (lf 368677)) (node (lf 14966972559) (lf 882782498147827724) (lf 14966972559) (lf 14966972559)) (lf 974951)) (node (node (lf 5570207763) (lf 954870333587488792) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (node (lf 1117015867118911640) (lf 720657308937617428) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445881521099734106302)) (node (node (lf 101715631349897) (lf 1008913530995081268) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311931) (lf 135800424103968) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418382426180) (lf 1071960072789655588) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260681)) (node (node (lf 53328528777241) (lf 85772107743256) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268288241696) (lf 666607517010395144) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 61030076833839) (lf 1153051255569743942) (lf 61030076833839) (lf 61030076833839)) (lf 3195197))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 6641602571436743295004) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 122055186694156) (lf 14698569875) (lf 14698569875)) (lf 8389615723)) (node (node (lf 86321931657363) (lf 1080949679992627228) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123072213014) (lf 12013600776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 107762072190996) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 4093878293) (lf 1026927930309902400) (lf 4093878293) (lf 4093878293)) (node (lf 106115557187741) (lf 129754385448996) (lf 106115557187741) (lf 106115557187741)) (node (lf 13208400242012120989734) (lf 129749620490276) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3227925)) (node (node (lf 8265006124671624773784) (lf 139648446742556) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1728707) (lf 1071931485487136776) (lf 1728707) (lf 1728707)) (node (lf 7584211025) (lf 140753461313646) (lf 7584211025) (lf 7584211025)) (lf 3490121)))) (node (node (node (node (lf 548871) (lf 3539287) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 125355869110316) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 130851011411976) (lf 1646665) (lf 1646665)) (lf 2056371)) (node (node (lf 900812294652502148) (lf 13087522846) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 104465350049934) (lf 7379508369780556333096) (lf 104465350049934) (lf 104465350049934)) (node (lf 12618104422856248573974) (lf 7231970431693979353102) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141304224768237)) (node (node (lf 14429659287) (lf 1080971124227833896) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 806232303759261710) (lf 8120705081) (lf 8120705081)) (node (lf 8657838175) (lf 87966299226144) (lf 8657838175) (lf 8657838175)) (lf 141304224751841)) (node (node (lf 103364630315148) (lf 1080980471888609364) (lf 103364630315148) (lf 103364630315148)) (node (lf 9298023808193998979228) (lf 129754385449030) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129722712165) (lf 107757508804676) (lf 62129722712165) (lf 62129722712165)) (lf 3326241))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 12349415590) (lf 109964048269376) (lf 12349415590) (lf 12349415590)) (node (lf 1794255) (lf 87970325725196) (lf 1794255) (lf 1794255)) (lf 16980582645)) (node (node (lf 148437156880390) (lf 16107044931) (lf 148437156880390) (lf 148437156880390)) (node (lf 1369155863667130412) (lf 9372026945722454507560) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 15101239449) (lf 9530114062) (lf 15101239449) (lf 15101239449)) (lf 115457138711704186634747966)) (node (node (lf 10330428900450345582600) (lf 878307492130979886) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4228358203) (lf 98416223453204) (lf 4228358203) (lf 4228358203)) (node (lf 7181492323) (lf 1062937480238071840) (lf 7181492323) (lf 7181492323)) (lf 3195139)) (node (node (lf 122606352326799) (lf 1117018065000661092) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 16577839214) (lf 12819325087) (lf 12819325087)) (node (lf 9298240007368016167116) (lf 122052099571782) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 4094009381) (lf 131956831289446) (lf 4094009381) (lf 4094009381)) (node (lf 184724396580936) (lf 9445615748240659480588) (lf 184724396580936) (lf 184724396580936)) (lf 2023655)) (node (node (lf 945853788350218387) (lf 1080971123154092056) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568007182266614972436) (lf 129754385539180) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8389402709) (lf 846758097832935444) (lf 8389402709) (lf 8389402709)) (lf 2105473)) (node (node (lf 6789122479188201341064) (lf 1135014320561684532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860061) (lf 1062947929088426016) (lf 68723570860061) (lf 68723570860061)) (node (lf 134706081079493) (lf 13153894436) (lf 134706081079493) (lf 134706081079493)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 131951596797976) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197728441) (lf 720650709586149384) (lf 141300197728441) (lf 141300197728441)) (node (lf 140203907735783) (lf 15838576720) (lf 140203907735783) (lf 140203907735783)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 12617883788) (lf 9297933718055750565916) (lf 12617883788) (lf 12617883788)) (node (lf 5704933397) (lf 140746884644876) (lf 5704933397) (lf 5704933397)) (lf 17114833147)) (node (node (lf 117108525703317) (lf 878300893987373086) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515671) (lf 1071931486091722760) (lf 1515671) (lf 1515671)) (node (lf 1576329145255452702) (lf 1062930883168223252) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 70926889394241)) (node (node (lf 499741) (lf 1116999922857476160) (lf 499741) (lf 499741)) (node (lf 139100906021037) (lf 12617932860) (lf 139100906021037) (lf 139100906021037)) (node (lf 1108016365720846502) (lf 1071978764487606308) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375385)) (node (node (lf 124256760676515) (lf 95668786282536) (lf 124256760676515) (lf 124256760676515)) (node (lf 55531042021381) (lf 8781496930589865377800) (lf 55531042021381) (lf 55531042021381)) (lf 8657969233) (lf 3293515)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745419427) (lf 138550008840236) (lf 11745419427) (lf 11745419427)) (node (lf 44535120437257) (lf 639588118269378572) (lf 44535120437257) (lf 44535120437257)) (lf 9224480056518695862450)) (node (node (lf 147336437276676) (lf 13087653934) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071961176664227982) (lf 8855274917277769089064) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101255893) (lf 882783596988366862) (lf 15101255893) (lf 15101255893)) (lf 141304224719037)) (node (node (lf 14429642887) (lf 878297596391964716) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 98415820718094) (lf 12953526453) (lf 12953526453)) (node (lf 8657838161) (lf 882793492593016864) (lf 8657838161) (lf 8657838161)) (lf 141304224555201)) (node (node (lf 2214846479) (lf 1026938375871692886) (lf 2214846479) (lf 2214846479)) (node (lf 4362592287) (lf 1466448) (lf 4362592287) (lf 4362592287)) (node (lf 68726792478765) (lf 1071964470836248644) (lf 68726792478765) (lf 68726792478765)) (lf 3260709))) (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (node (lf 7181131821) (lf 138551351017536) (lf 7181131821) (lf 7181131821)) (node (lf 1925339) (lf 999876089398722572) (lf 1925339) (lf 1925339)) (lf 16980549861)) (node (node (lf 783713206178758790) (lf 17047249022) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 434227) (lf 9297996777246626889772) (lf 434227) (lf 434227)) (node (lf 16711950537) (lf 122055320911886) (lf 16711950537) (lf 16711950537)) (lf 141304358985967)) (node (node (lf 10805780631) (lf 1026927929101942830) (lf 10805780631) (lf 10805780631)) (node (lf 104466222637234) (lf 1062947928283119636) (lf 104466222637234) (lf 104466222637234)) (node (lf 15504007331) (lf 9445732852826087604256) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 855771900802154638) (lf 1117019164512288870) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114325151) (lf 630578717038575624) (lf 17114325151) (lf 17114325151)) (node (lf 9298226494919463764140) (lf 140746078945350) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473717))) (node (node (node (lf 1006706695) (lf 3391859) (lf 1006706695) (lf 1006706695)) (node (lf 7315365933) (lf 139654083887216) (lf 7315365933) (lf 7315365933)) (node (lf 5839167571) (lf 1062926485121712140) (lf 5839167571) (lf 5839167571)) (lf 13872528070710259515448)) (node (node (lf 46732801122323) (lf 878288799225069596) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098981675520925874) (lf 666607519627640840) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 191323345518676) (lf 9932406804) (lf 191323345518676) (lf 191323345518676)) (lf 70927023841345)) (node (node (lf 155035032059922) (lf 954870335869190202) (lf 155035032059922) (lf 155035032059922)) (node (lf 68723839311901) (lf 12013060132) (lf 68723839311901) (lf 68723839311901)) (node (lf 134155788370116) (lf 5369282596) (lf 134155788370116) (lf 134155788370116)) (lf 3326221)) (node (node (lf 123705863954589) (lf 102265050841116) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231151800) (lf 8781370829800298774536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8855513644349823500462) (lf 1153051255569743952) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195205))) (node (node (node (lf 9740061028098481635332) (lf 3416479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754989961356) (lf 7379454321087469649950) (lf 129754989961356) (lf 129754989961356)) (node (lf 14295916741) (lf 8191020979543525720078) (lf 14295916741) (lf 14295916741)) (lf 17114816731)) (node (node (lf 7822122132367603810436) (lf 1008913529518686238) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466519) (lf 98415686500364) (lf 1466519) (lf 1466519)) (node (lf 122610245099679) (lf 9932767252) (lf 122610245099679) (lf 122610245099679)) (lf 70926084087873)) (node (node (lf 4093911069) (lf 963880284506996808) (lf 4093911069) (lf 4093911069)) (node (lf 139101174472885) (lf 107764152664132) (lf 139101174472885) (lf 139101174472885)) (node (lf 893035) (lf 1071986461069115428) (lf 893035) (lf 893035)) (lf 3522841)) (node (node (lf 55528894308389) (lf 109962437656616) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565910645915652) (lf 8781532959386884407304) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175186156) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 131953073193006) (lf 1384489) (lf 1384489)) (node (lf 876611) (lf 6936642381429482881036) (lf 876611) (lf 876611)) (lf 8121131093)) (node (node (lf 774704907278172292) (lf 13422911560) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583686697) (lf 7822320299542938452008) (lf 7583686697) (lf 7583686697)) (node (lf 15101255881) (lf 8781532962685419290638) (lf 15101255881) (lf 15101255881)) (lf 9445872513900345131196)) (node (node (lf 18143619768329) (lf 963877534184423468) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526441) (lf 16577052686) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976450596896) (lf 8781532972581023940640) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141303419248833)) (node (node (lf 52229017165847) (lf 1026943873429831776) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228243487) (lf 130853897093200) (lf 4228243487) (lf 4228243487)) (node (lf 13429734148749317144620) (lf 1062957271447371844) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3178861) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966160048162) (lf 131955757547606) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 13758931085) (lf 1152998479011020812) (lf 13758931085) (lf 13758931085)) (lf 16443547829)) (node (node (lf 7600842271574514024582) (lf 878297595049787416) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 8855446057362144362542) (lf 1482931) (lf 1482931)) (node (lf 1008923978503880856) (lf 140747018862606) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304358756543)) (node (node (lf 10805780629) (lf 878304193998700596) (lf 10805780629) (lf 10805780629)) (node (lf 137451705688242) (lf 882803943993278496) (lf 137451705688242) (lf 137451705688242)) (node (lf 55531981545509) (lf 882808885621522468) (lf 55531981545509) (lf 55531981545509)) (lf 3383707)) (node (node (lf 35736342749209) (lf 1144046259834699888) (lf 35736342749209) (lf 35736342749209)) (node (lf 8657575997) (lf 78074452492296) (lf 8657575997) (lf 8657575997)) (node (lf 69826572574823) (lf 15838576710) (lf 69826572574823) (lf 69826572574823)) (lf 3473719))) (node (node (node (lf 1543626759) (lf 3539315) (lf 1543626759) (lf 1543626759)) (node (lf 7315234853) (lf 8486511163792654336024) (lf 7315234853) (lf 7315234853)) (node (lf 14698586323) (lf 9395896332) (lf 14698586323) (lf 14698586323)) (lf 17249018041)) (node (node (lf 46732801187861) (lf 954870333855924252) (lf 46732801187861) (lf 46732801187861)) (node (lf 516153) (lf 882803942382665736) (lf 516153) (lf 516153)) (node (lf 1567320846488993820) (lf 103364025614356) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70927023743073)) (node (node (lf 2214830093) (lf 900827140743299136) (lf 2214830093) (lf 2214830093)) (node (lf 95509714830349899919622172) (lf 1466404) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 61029808365639) (lf 130849266253860) (lf 61029808365639) (lf 61029808365639)) (lf 3260687)) (node (node (lf 123708011454621) (lf 125354795368476) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620096901280) (lf 74772159692808) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 62129856946257) (lf 140752387571806) (lf 62129856946257) (lf 62129856946257)) (lf 3342661))) (node (node (node (lf 9740205152083657170948) (lf 3408255) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 385039) (lf 6862963506918730334248) (lf 385039) (lf 385039)) (node (lf 14295802005) (lf 9445453619753585475598) (lf 14295802005) (lf 14295802005)) (lf 9372081034554964132026)) (node (node (lf 7822230220957885309060) (lf 878297596123529256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1368215) (lf 9395658764) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 8707863083279293595668) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304359002337)) (node (node (lf 4093878285) (lf 1080973874818842696) (lf 4093878285) (lf 4093878285)) (node (lf 103915996946589) (lf 13154312260) (lf 103915996946589) (lf 103915996946589)) (node (lf 876643) (lf 12617039932) (lf 876643) (lf 876643)) (lf 3277083)) (node (node (lf 88255274378863047984037892) (lf 138549740404776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 9127460872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 111830139851395718072385586) (lf 3342675))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (node (lf 6912548903) (lf 109962706092076) (lf 6912548903) (lf 6912548903)) (node (lf 12027736550504451858498) (lf 8781650052977196253192) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 2007219)) (node (node (lf 900812293645844612) (lf 10470121500) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468943) (lf 9297933724652820332584) (lf 7449468943) (lf 7449468943)) (node (lf 52232641372183) (lf 999877188910350350) (lf 52232641372183) (lf 52232641372183)) (lf 8658067517)) (node (node (lf 84023517438318590189256710) (lf 1008913530189774888) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639541) (lf 1071955127001006092) (lf 8120639541) (lf 8120639541)) (node (lf 9371950412022486253726) (lf 9445795896623801139220) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358904001)) (node (node (lf 87971467526284) (lf 1008922877850550356) (lf 87971467526284) (lf 87971467526284)) (node (lf 9298023808194401697964) (lf 1466438) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040943843) (lf 129754989428796) (lf 16040943843) (lf 16040943843)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 105565599039546) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925325) (lf 6936696424625011425292) (lf 1925325) (lf 1925325)) (lf 7852564565)) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 7583834153) (lf 8855446054063609479208) (lf 7583834153) (lf 7583834153)) (node (lf 16711868569) (lf 1071934784022298638) (lf 16711868569) (lf 16711868569)) (lf 2089087)) (node (node (lf 10330428900450345598996) (lf 1135014320024813612) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622809) (lf 846775146168942612) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668512) (lf 1153009474127577120) (lf 140752589668512) (lf 140752589668512)) (lf 9482770504547611443392)) (node (node (lf 88521357582479) (lf 1144037463741677664) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 16577822828) (lf 12953575583) (lf 12953575583)) (node (lf 132507057823917) (lf 129755526299716) (lf 132507057823917) (lf 132507057823917)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (node (lf 499757) (lf 138553498501216) (lf 499757) (lf 499757)) (node (lf 16040714383) (lf 8191237151226128269324) (lf 16040714383) (lf 16040714383)) (lf 974935)) (node (node (lf 188435) (lf 1008913529116033048) (lf 188435) (lf 188435)) (node (lf 33538661720085) (lf 8855446067257749012544) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070931) (lf 720657309608706068) (lf 14967070931) (lf 14967070931)) (lf 9445881521099733975230)) (node (node (lf 10805780617) (lf 1026927929504596020) (lf 10805780617) (lf 10805780617)) (node (lf 33539064504365) (lf 1112511164489383968) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134604257418382426148) (lf 107756837699620) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293449)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421857) (lf 8191020976244990836744) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438291503) (lf 1153052355081388102) (lf 69826438291503) (lf 69826438291503)) (lf 3309885))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 6862963500321660567580) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 8781650055176219508748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615675)) (node (node (lf 117108525670547) (lf 1116999920441557020) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515699) (lf 16577003528) (lf 1515699) (lf 1515699)) (node (lf 69825364418591) (lf 8707745989688981749780) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590849)) (node (node (lf 237589) (lf 1035935129564659776) (lf 237589) (lf 237589)) (node (lf 139101174472891) (lf 129750358917156) (lf 139101174472891) (lf 139101174472891)) (node (lf 135255904018658) (lf 130849266335780) (lf 135255904018658) (lf 135255904018658)) (lf 3277077)) (node (node (lf 1008911880453079192) (lf 92369580261406) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1859779) (lf 1152996279987765256) (lf 1859779) (lf 1859779)) (lf 70926084186193) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3178845) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 126455380754476) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453701) (lf 140746616209416) (lf 44535120453701) (lf 44535120453701)) (lf 1859795)) (node (node (lf 1155211) (lf 13087604776) (lf 1155211) (lf 1155211)) (node (lf 130854635823270) (lf 8855247895680004816936) (lf 130854635823270) (lf 130854635823270)) (node (lf 14967038163) (lf 846754799969337358) (lf 14967038163) (lf 14967038163)) (lf 141304224768189)) (node (node (lf 10671546515) (lf 1116999921246863400) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 98415820439566) (lf 3825541145) (lf 3825541145)) (node (lf 6510338081) (lf 10737713184) (lf 6510338081) (lf 6510338081)) (lf 141304224751809)) (node (node (lf 846764701413179532) (lf 1135023667417153620) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564735) (lf 135805524607046) (lf 1564735) (lf 1564735)) (node (lf 68727060930667) (lf 999906875724578884) (lf 68727060930667) (lf 68727060930667)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342758024) (lf 123158187999296) (lf 11342758024) (lf 11342758024)) (node (lf 1925327) (lf 9445453618654073847820) (lf 1925327) (lf 1925327)) (lf 16712114405)) (node (node (lf 148437157003279) (lf 16107724912) (lf 148437157003279) (lf 148437157003279)) (node (lf 1369155863667130408) (lf 8855220876281263800364) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16711852233) (lf 1062927584633421838) (lf 16711852233) (lf 16711852233)) (lf 115457138711704186634616894)) (node (node (lf 88520954929301) (lf 900827139535339566) (lf 88520954929301) (lf 88520954929301)) (node (lf 499771) (lf 135799618797588) (lf 499771) (lf 499771)) (node (lf 15504023779) (lf 1071944679627030560) (lf 15504023779) (lf 15504023779)) (lf 3227907)) (node (node (lf 122608365609119) (lf 1135032463510175844) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 17181335680) (lf 17114325179) (lf 17114325179)) (node (lf 9298240007368016167084) (lf 655430) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 138553901154406) (lf 3020201997) (lf 3020201997)) (node (lf 184725470322760) (lf 76971183226892) (lf 184725470322760) (lf 184725470322760)) (lf 2023639)) (node (node (lf 1220629) (lf 1116999920173121560) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 806221308240166920) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510256157) (lf 882786895388770324) (lf 6510256157) (lf 6510256157)) (lf 70927023841401)) (node (node (lf 3959676957) (lf 1144021519816441908) (lf 3959676957) (lf 3959676957)) (node (lf 35738221977645) (lf 1112518861070893088) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008066820260036) (lf 1062957271447273508) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244301)) (node (node (lf 10625756967207516209176) (lf 92369446043676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197728417) (lf 7231844327605877866504) (lf 141300197728417) (lf 141300197728417)) (node (lf 132507192058031) (lf 15972810832) (lf 132507192058031) (lf 132507192058031)) (lf 3522881))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 15839232173) (lf 8855337961075482624028) (lf 15839232173) (lf 15839232173)) (node (lf 7852433477) (lf 666610812592488462) (lf 7852433477) (lf 7852433477)) (lf 16980599019)) (node (node (lf 117110136316053) (lf 878307491057238046) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023609) (lf 1112477078286237708) (lf 2023609) (lf 2023609)) (node (lf 123710025195679) (lf 1071938082557181972) (lf 123710025195679) (lf 123710025195679)) (lf 70926621089889)) (node (node (lf 18143888187405) (lf 1135014321366990912) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021021) (lf 107756837699635) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 15838576676) (lf 1925227) (lf 1925227)) (lf 3408153)) (node (node (lf 55528088969251) (lf 98967321215016) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940565910847266882) (lf 8191237149027105013768) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 13577380161132323242064) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 139649520484396) (lf 15503515811) (lf 15503515811)) (node (lf 1477224663142137864) (lf 78074720927756) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2007157)) (node (node (lf 147337511018500) (lf 13087703092) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176664227982) (lf 7379562412976084877352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150857) (lf 882783597659455502) (lf 14430150857) (lf 14430150857)) (lf 141304224653501)) (node (node (lf 7895918115861830975622) (lf 878300894926897196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 135799216062478) (lf 12416622761) (lf 12416622761)) (node (lf 6510223393) (lf 882793493264105504) (lf 6510223393) (lf 6510223393)) (lf 141303956250849)) (node (node (lf 4228128799) (lf 1080981571400237142) (lf 4228128799) (lf 4228128799)) (node (lf 8523358271) (lf 974928) (lf 8523358271) (lf 8523358271)) (node (lf 68727060930661) (lf 1153029265336877124) (lf 68727060930661) (lf 68727060930661)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (node (lf 7181131823) (lf 131954818023496) (lf 7181131823) (lf 7181131823)) (node (lf 1925259) (lf 9395535884) (lf 1925259) (lf 1925259)) (lf 16980549845)) (node (node (lf 927828394254614662) (lf 878287699444989976) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 483379) (lf 8855392013067104190508) (lf 483379) (lf 483379)) (node (lf 15101141145) (lf 8707863079980758712334) (lf 15101141145) (lf 15101141145)) (lf 141304358985951)) (node (node (lf 10268893321) (lf 1080971124630487086) (lf 10268893321) (lf 10268893321)) (node (lf 1126004373065261234) (lf 1112518860265586708) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15772442787) (lf 129753110380576) (lf 15772442787) (lf 15772442787)) (lf 3326211)) (node (node (lf 999903581619609750) (lf 1135033563021803622) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1581121) (lf 76974940848136) (lf 1581121) (lf 1581121)) (node (lf 9298240007367613317292) (lf 14898937926) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3522869))) (node (node (node (lf 1543577607) (lf 3424627) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 6346382606463792283672) (lf 7315234829) (lf 7315234829)) (node (lf 5704933395) (lf 1071933684510670860) (lf 5704933395) (lf 5704933395)) (lf 1693419988264583224)) (node (node (lf 29139004497941) (lf 878296495806578716) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 806232303356608520) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 191321466372124) (lf 1062930883167944724) (lf 191321466372124) (lf 191321466372124)) (lf 70927023808625)) (node (node (lf 155035032076306) (lf 1026927929907249210) (lf 155035032076306) (lf 155035032076306)) (node (lf 68723570810925) (lf 12013142052) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008066820260036) (lf 122052099489828) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162383)) (node (node (lf 106113677910169) (lf 105563585773596) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595545760) (lf 846751500763168776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9372026984762365821102) (lf 1153052355081388112) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3227973))) (node (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 8855193846986918133790) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 81373390077966) (lf 14295916693) (lf 14295916693)) (lf 17114816699)) (node (node (lf 7822230220957885309074) (lf 1026927928028200990) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 98415686582284) (lf 1564839) (lf 1564839)) (node (lf 140202699612319) (lf 1062930883168305172) (lf 140202699612319) (lf 140202699612319)) (lf 116061638510494949099438144)) (node (node (lf 33537050976269) (lf 1008916280780783688) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557073053) (lf 135802840023108) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449960547) (lf 882808885755805756) (lf 7449960547) (lf 7449960547)) (lf 3162395)) (node (node (lf 55528894341157) (lf 123156577386536) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 9127378952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 17181843694) (lf 3260753)))) (node (node (node (node (lf 1138823) (lf 3342687) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 102266661453876) (lf 2751782949) (lf 2751782949)) (node (lf 22146793538) (lf 7231790286609372577804) (lf 22146793538) (lf 22146793538)) (lf 8121131061)) (node (node (lf 918820095354028164) (lf 13423370312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7583834159) (lf 8265042157312772997160) (lf 7583834159) (lf 7583834159)) (node (lf 16711950551) (lf 78070694854670) (lf 16711950551) (lf 16711950551)) (lf 1153060609606975676)) (node (node (lf 18143619751945) (lf 1008913530458210348) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 1062947927880466446) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 9445615759235775758368) (lf 17248821471) (lf 17248821471)) (lf 9482770506747171700960)) (node (node (lf 52229017165839) (lf 1035951072684589152) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341871) (lf 16577708126) (lf 8523341871) (lf 8523341871)) (node (lf 13429788193594314407980) (lf 1071964470836330564) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3195245) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966965370924) (lf 125359358771296) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15906480269) (lf 846753700457709580) (lf 15906480269) (lf 15906480269)) (lf 16443416757)) (node (node (lf 1204243) (lf 878300893584719896) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 9372026949020989390894) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227672) (lf 9445795893325266255886) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140204578824415)) (node (node (lf 101715094446217) (lf 878307492533633076) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 1112496870838009888) (lf 1548349) (lf 1548349)) (node (lf 64328745918533) (lf 103358791122980) (lf 64328745918533) (lf 64328745918533)) (lf 3178761)) (node (node (lf 53328528793625) (lf 1135043458626453624) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862567457) (lf 8707502788712033533960) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129856897071) (lf 15972810822) (lf 62129856897071) (lf 62129856897071)) (lf 3506487))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 4094009357) (lf 9150593950447406153752) (lf 4094009357) (lf 4094009357)) (node (lf 14295916691) (lf 1062926485121794060) (lf 14295916691) (lf 14295916691)) (lf 1153058410315284664)) (node (node (lf 83417800140907063963435012) (lf 963877533110681628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 466967) (lf 98415418064904) (lf 466967) (lf 466967)) (node (lf 1826911) (lf 8781496937186935144468) (lf 1826911) (lf 1826911)) (lf 70927023743041)) (node (node (lf 4093911069) (lf 954870336271843392) (lf 4093911069) (lf 4093911069)) (node (lf 95509714830349899516968988) (lf 974884) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 61029808136231) (lf 140746078863396) (lf 61029808136231) (lf 61029808136231)) (lf 3293455)) (node (node (lf 123708011454617) (lf 131951865233436) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 999873890375467016) (lf 565315) (lf 565315)) (node (lf 7584211053) (lf 9445795937305731367006) (lf 7584211053) (lf 7584211053)) (lf 3162439))) (node (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 909359) (lf 7084324435803647606824) (lf 909359) (lf 909359)) (node (lf 16443416725) (lf 846754799298052110) (lf 16443416725) (lf 16443416725)) (lf 2072701)) (node (node (lf 2080579607) (lf 878300894658461736) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 12013633548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265145767599913156766) (lf 8781650059574266019860) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304359002305)) (node (node (lf 88521223348365) (lf 1117002671837872200) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905971885) (lf 16577495108) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007723) (lf 1062952873400778812) (lf 1007723) (lf 1007723)) (lf 3293467)) (node (node (lf 88255274414894044026257412) (lf 95669054717996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 1071931485487497224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023669) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p26263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62c4e84f5d847e3c7e39a877e8f830b943e887c0902b1c9478f87268ef321c43bc47458e8a20527adc16b02c2309a7acc7410e9b21c43a64f578786362a6f9c2bf1be53d564b189710db225b2424c81510921f627a9c6750d8d3d46344859e9e9f34042388da69e9b0ecc1474f4b80ca012404146bb8d760a2c2eb4339857e0eb419c4f49865e289a7a3c51909b13d161dd82ac9e8705fc09e81e29e8309bc501483590ce20d279fc155001e090279ec65d0e45215642a85fc9e77057c7924f3984ee064405d474590921d1241fc4d710221fca03ec83f10e21fca03dc07d000201ea79bc7510f16073a3b2c85f0ec93cd63bd8f3381860552798c86510451dde3bb886f0fa53cbe107828e9e5b1ddc43787869e0f1ae47834f2b80ca011c043478d8f961e32794c5890b0e1852793c1ad1ddd02ee04880ba9e4b0eec0e6485387c6012c20c83fa9003214c4004eef8a463bba301c6030c121a8a791c6b90bad3c861398a6a9e3f18b435143378ce60cda78ec3e70c291f1643887c49e370c7c1e94f198a1a136278bcee103cd3c56717883c9e2704e40424f1180ca38d2787c46909b51d563e587548f1721243c5479b8f3621bc3d3481190e22042786c21d01053c2e0b084d89e1338a426c4f078a3e140a782c32f047d3bfe0478efe9e0705d426c4f0181223bfe03280b69dfb00cc04b4efb88a60ac477cc7ad0ff13bde327864b09f93bd601980789de705a404c4ef184ae026276ac15d1daa030c758477d90921df2777c6b90a053bb602580889dd71a3c34a86149dd33b7404b4ee788fa03d2772c68904d205f42cf8dff01313b8e42188169dc30f241e882fe8853108c2148edf85860b040174edd9bfe167a0a2c14501093b6e39485d10e451eb640e87ac9db30f443944ed79032135a756c03f1d593b5601d816f01293b4e0d381ab05fd3b461038de69d9f145c2294843903a210a282c43d01491406282842d0a01394e32583af1ca51b1e32586c69d9b012c20c83fc9d97198c32186d10b821ab2764c2bd01d60c6416b4335857e0cd23f7c7ef083d3b1e3ea87f29d8b00fc761c097089a3b063aa87cb0ff50cd61d683349cfb025c3a780790e87217c3a148799cfa21e275fc7591d7b21c441f4ebb87521c1c1ed4eb990f621e275bc1a302a13ad60ee83d89d673aac04b47d590e21f52758c1511d5f38143a54ead812a0fc4755c7550f961f72754c7e310be1d6a753c81b10de1fc2752c14101091ece43387b29d47036c16546598c821962750c20f051a0ba41164e9f842615a274bc3a51d2d3a7606d8ce49d3739a41654e998c9613c436382f909253a5e107828c9d2b051c0424e4f8c92393a735c2b50c3e39aa749c14703c9395e31a8e569cd719041838e6a9d2304f40794e8f8766174414bc20f052d0b5615e83170c720b52746c649064a393a745c3b30ba93a2618e83a907a93a1e17b822c8cbf1924192865e9d0b192432f48058c8218746fb86570f6f39f4402473b8e761eda165c2b505953a0e325866d0d853a0673981289cff0af41ba83150c720b5a72ac64d1ca939f643d88609cf70afc33b833c9cf316a435047cd8f9a219643388649cef350412f8c369ceb04ac739c73910d50b6e15e82da9cc70afc7314e71857a0c5416b4e6f8b5209ca736c3110c820ad430f81f11cd7195c1648e698f62218a733c109076a06d2732c6390d3d1f3e39d87ce8ee31dc40954e6387460cd2730c0830835397e404883790a220da72ec6490c5e3954175865e9cb71924319831b0cbd214e43a876e8e7b1cf442985fc9cb3390c3b64e578b4a1a6a72ac52f0ad11ec643a87b09ca719dc36347b98e7a1ee4172483190f620c2728c07317911dc63b888670f99393e316865e9c9b0dec0c547738c7a0b6239cc7390ee537d615f8df49c970afc32586770c29392615e82d485b30af416c4e47828202226fac6771be93916418887b0ed9390e43d8804852719b4362429185220bdc14947678fb21a96424876685a70af416946a18d4a18043504e418c6a1a8c30485508ab30afc19a45538c6e1a8a1eec5530c0615621ecc3dd05d20f6271fc70907521b1a71ec17f1c77023c026809e908321043ebc85f0fad38e617b83d4891b191c2464df1809e37c271bc08f009e10f4050456b863a0c8c0f34231842615aa117c22f05d608c271ac091017138ce01e825b012e38c6155874d10e21ea20eac1d5036d38be437879a8e63025c3a787310fae0fca716c4d91c571d44714c84910291e8e1ef8541008a0fca39ac7350f45389e2c084389c4b04e40794e238fb61e5e40e87968f3b21c43ce4e21850a02b270fc7570f1d3806700879c9bfb00f46fe80969c3b011411284111c37016c03c4e198af609fc11e4e17810e021470ac3230459201e24485fd100e384e43a88548fbf21bc3ef4e118f2221c43a04e0f8bbe1672706c5750b391ebe17287af10f61ee2705c79b10de1d2a704c05f015903a61da866d01d1381e3a5875790de1d5a702c86f0eed380e3bc8e0190e21d626ffc843103a1d4a6fec1fd1bf71d3c3c9c85f0f2537e616f82e3078937de22a848881d3192c27986fd0d8d039607280e9005d37d61d7833c9be70ebc33b83389be310f41fd4def843215b26f6c493021a13126f5c5290a8d37a618182b503ee0d3c1644de78a521582329c6410ca5) (q (ReplayFast.packedGroup 6 0x41662ba87bea0af1ae42e950559dfe0ec478841b3888a06cc77f50538aea092c11e50518aea08f2825d04b07e1413e007823ca09b11c47e3904b909240c2824c3070ca9411e070800900ed4116061902c9f8f010c7e350438a96153430a5041a062406c81fc76110313e561f0805f032a00547ca503d8a82383a81dc2ff027e3d2a707c5711c1d04de0a5813705fd3de6816850f1c0a3de281cc31905ad400e801809aa06f0a2414582fea06b06640e65033836206cc17f50318a1e135a817c0bf001e03ec16281fea05b06640a84fe782de3f9c80a502b8af608f2814c447016d409e035806d05fd40962c28438a04710ec7d1502180a210ec23e83f8a03f3cb40e54f97832a3e5c0a8475d8f161d72723c0491c8d407606180e0a037067c0554467891e119a703c05f032a05740558e070129406614380aea02f400c04a5015823e01da809c27d01590cce023809e86630cc41998e1281a307ac12281f901a21cba808ceab08b1403e12d8096a0034004704500d863a08b2805c1a3015d4026079863f01e9401e0d684451e01401622380b91da63c02801ceab07e540063ac874d012d16162c285830c293ffe07980f50c7e39227fec63d05b53fee20582770ab61752758c24f0af607ac7584ff9849215ec77e8ff78eaa1fba7fac57b0f753fce2bd87be9fe30f8c21d84389dcf01447734fe3845e27d2754c25b044a3f8c7b340fd88163aa470440f781fa006407b4fef84b6089477acefd1eb23bd27f6c14903d13fae29482070ac2189c419881b0a8d3fa61d583369fbb3f7404a4fe79eb202527f2c25b1c3a3f8e7ac8efc9fc305e42388eac9fbf1dd44174fdd8e9e1d0c03b4fdb834602aa7ecc74b1faf1d5c7db4fd583223f4e2238efe9fa30c941164fcf88e203827e6c419010921663a9874b0e6a1d5c42c4fcb801602b27e4c03d03d6026c705ce0b1c313f1e23883f09f8b3edc7e1c7590e9a02627e0c72b1f793efe33f85ac9f7b1d2c04d4fbb8e521c9c33686ca875f0ebc33b86ca9f73151c41587e69f6f09f4704476b906e1daa7dac0b700d60bfa7d9c47d07fd3ec635280e29f5f1df420f4fad828e020a7d5c4450a053ea62c285831f4f11d423d86149f4b1d5404a4fa3809611f47c24fa18c6e1a7a7cfc7df0e7d3e3e7c78f989f3b013407d45a18a8207ac2d08f150479117e22f80cc9f371ae427e4f998186059c0a84f978efa1d740554f958eb202aa058c0b11c0208f27c9c21d05553e4634285e90b453e3e3bb84589f1b00840424f8b83d608f27c4c7bb0fa53e1e1fc863b0aa13e1620c83f89f0710d44284f8184fa3e043ac80ac9f031e742ba827d0f7e004c11e4f7f8aea07ac39b87ee9efb051c0454f7b9eea08f27bcc80f09ad3dde7b580829eeb1e943f74f27887a013c04f4eef82d60262768c81d10653ac6143823c9bef05e401d809a9bdb01441ff445988e20fd2062c46d090a031422c4de78d721c92440ce0502a200443dd487b8066025209dc2631df904be097813b05fd21d622380ba90e30154056486f812e00040564867850a382242fc1a31d6e217600480aa90b715c414285ca90b302b4005823c8e6300fc39848578c9e37b242ac03b1d611aee22386ba90a3110c777482d888e3c9a412c6451da11fa63228de68ac719142b145658c8a15922b0c6450ac10fc61ef83f087eb0f7c1fa43ef87be0fba1f9c3df07e5122632384888fa3191c6fb46558c82195232bc6410cad122e323848a8d5f190c35746b18c861ac2359c6430d651ab632186ac880f0f84203440b87c2102a164c2b505910b3615a82cc88130f842044337857e0cda3c2c7d10f091dd63e887748f97219c3f447378f961cda3e4c7cb0f911e963e587a48f331f2c3cc47818f961e023b4c7cb0ed11d863e587608f7f21c43df401590e200523c8c8710f21202e412880a9007209440147e5904a1f92415c8511059207643a8854903721d4415478390f61e0a3fec81d11011f1e40e87c6820f217c083472f90be1cba3f1c85f0fc51eee43787ba8e5721bc39547ed90de206a2fec85d0bf91fae42d85fc8fd3215c2fe47e790b217f222cc7fd08b1107e3f5841e8f7f1fa420f47bd8fda107a3ddc7e7083d0b963df82e48ed71ef4172472d8f760b92083c76b020d005639680148e6f1cdc00a47338e660052397c72f00291cae39580149ee7012c1fd4ecd87c63b32282c08f0a093b2e1cf8eca9d3f193474f42938c960a4a744c7071d1138fe3258e3e8463193411840b5812202d205ec09101791b0e32586c2867b0afc19e433b857e0cea365c64b0d951b1632586c488cf0f9423340a3811e028a052c08f01490276047809c87f30f8c1fc46c98c961b22066c2c301990b5e15e82d68ad319342b44def8c9a37ba2b6c64d0ad9159e32685669bd318a46f4453987ce14e21fbc3e307ed0ffe1f183fe87fb0f8c1fe43fb87c60fea0f6c2c103d902de04880b68143023c050409f811e027a249c64f092502e622380b89ee31c2c7464df187c637c2758c16301863ac404d484b903a212a7b7c6a90b953db60c881e29ed7019c03482fe908321042ce4f69881e00fc7b4844e8e931f2c3a44f698fe61d3404a408d8826113a045c08b002e02327b3c05b1de93d9628f87269c270b942fe8e130f7502e6048806d051202e27b1c6350d453d8618b80f29ebf) (ReplayFast.packedGroup 6 0x13c1ff513b8282131289cc05b082201da02cc0590f7100a6014801b01f144de3fb844ca26b17b42294e138a52384a899d08300f544c620a8c0aa25f07cc0fa835ea233179422742cd9cd20b321a1c34314412ad602583fe9567099404d4ab18c3a1952533c6370d3529962798a07876a1b221acca0b0892281a1a6c0c3007644640aa4349857a0d641a48ab3069a29921a4c35906960d245364359857e0af455a8ab106b2299a896c40f171544ae6f985d6a253068c6515127882a00e403b5125807e025a891cb0f00aa2b627cec2bd05863e72890c7f1089d217e702875710bd447e3a687f3089d44762f890a2a02f00fc80b511b822200ba88cc77d0ea2026a6a1c25f04b6350a61cc2591871445e2078ceaa2273ae4410510f9d8e113a884c435084a17c42d650498c3e4122862c03f1d660fc2216c435085a41ee326864b0ba53bc602a80788e630f7c3984ee5855a3ade3d6907a8b77402c2cace031d6d16466b185951a1e145c88785908b2b16ec6a6843b1ade358c8628d710bba16ec6a68d631de2142c6b5843d186e3b9466a90cd0e9a1fcc22785951912401c5f09107882635622cac5bb1a9a10f461b8ee519aa43346b18ef1218a35c42858d6b0ea6212c3a58595087635bc2128421220e140c353885aa18b16ec6a68d631de2142c6b585151ae610f461b8ee519aa43343a5842510a220b48838c889de316ec6a6843d186e3b9466a90cd0e9a1fcc6b184510b76353421d8d6f0bd6358a772d10f0b2a16ec6a6843b1ade43147728d4103023bc43a88e29222613643429108a22b15c43dd51139dca35040c090c50b2a358c28a91099ae604f48844ee5a18a16ec6a6910f087a30dc21d8d6f1ac61094134868901321d4471484d90a2a142c6b98d6b10a235c42b885dd1dc943162dd8d4d221e10f461b843b1ade358c2128191218a06046a082690d1202643a587510eae38144408e2902a215c426c80091ae2145428580ab1ae635ac4168c889de3443c2dd8d4d087635bc21e8ef1186d43162dd8d4d221e10ec6b7843d218944462f58450a21f16ec6a6843d02d630da886d007191116562dd8d4d087a30dc0b585090b2316ec6a68d63087a30dc21d8d6f0b2213642ca874b0e9a1fcc228858f21d21eea2cac0950132001c2cc8595211211422c8c80f103238a43aa87f7012a026422880070b221eea2ddc5bb1ac5442e0c884fea2130f3c0f251079c0a1d5c0c880ab001244160b58150a207011c042510182f2433487fce2b09ad43f686b840f21f71fcc87cc7d51f8d43de20a8be08b7716ec3f0c40f1ab116ee2dd87e0a1eb017c20550f384ae025a868c74d0eae434404a50f1807e0522877c085010e083c70a50ed810a021c10781369ebb09dc7ae4edd9dba026a875c05f081143a61f08d58a1cf15ec7b750e59e66038c1a584daa1c71a2426d50e19092136a3e4c7c91031437e29283cf03d1437642484d6a1b710fc71d50d99d82114286bc40f2109435616780f2a1a3000405550cf8aea09023f0c7e11a9a10ec21e8d6f1ac630dc22687f30fe21d34408816b012a026426c80070b2a1eea866c03b02f202523f0c7e10fe611346b147e187be1d343df90c9186e10fc2ba8d6e8b770f7c212850b0a2e14546b58d0f1ae616ec22787f30fe21d343bc87d50eae1f844288d7121921eec61b857121991f860c881ad191202ac000800907e2133c0a845bb8a2a35cc28b8d0f0a1635ac28483df084a1f845f090071ab2322402f90cf032202ac3ac875b0f7e1f8c204840b090616ec7cd8d70a19f21442f28d708fc310942108039219e43443f08c89035a13fc2418d5921a7016c20450d180aa00e486787410eb201e414e80aca19f0f7c3a687d50f7e43241f98c370b1a433621f8d6ea1973b1c1f850c982d6431e01f8094a18b30dc862825713a143162c58270a187111c78845b78c36194a2d7c5af084e16da860c66d09e238fa85fc20f045942f6095851d21771dd44134671805e3b7c10a82fe8cdf19bc3388438a1730e7c356428b851606ac05d423f84fe08fa85bc40f089942d630f865687af07741b983d6a167198c35650b18c460c2c1a98ea2a15f1bec1d985d1052542b630e81271ce619521e2c39507893b261c08ec8a157036c0934ea788963a9c27450a98dce0c3432a87cd8f9a0f12853c5eb0119429622787610159428e2c085b2a14319b4363509f807a099c04b509d8a16112a84dd07d011942661da86caa12f1eec26d856f0cfe16ca84ac7bb107a167a849ced110493f7e7ef8546a123056426c5015806a4052847c033029305cc04a4135829204d417f4f9b88863e6a846c16b09ad3f0612781eb1f81422e22281ad016d1d863b087faa1131eec3f8508783d6030c00a4f7f81863dfa7cac0c31f29421628b844c8f331e6442250838e921fea840c6b90a013f9e02d80331fcd41fe0f581fca0fb1f8c3fa507b8ff2113a6ffcdff012d41e676080969f5706b47d54ff78aea3fda83bc7570f4d414e0059052a0eb18f47245073801601e27d7cfaf02a941c608c80f8a0df14ec6f8506d82823d2a827c5750fde1e043d2904e9c47388c0fe506b8e9201e2834c1b1016d419e01080f88a5f14bc30a504fa09e0542832c4c9098e410a831c5750496167442187bca0c301142a083f4a0bf15d43dd505d80be02aa82dcebd0f11))) (q (ReplayFast.packedGroup 6 0x140a84ac5710bbe425290fd21f20c548de00780e2a46b058426b4f1584ba15d478a521f84ba15d40f587bb0f1e3dec14e907e9103462444087f09e2b3c5490f502b84fe092c8154f159e2a3e2a275c19909d51e9e1dd815f065e0ab48d787a6a45f05c42389030a05740ac78a903ca43f150490cc25d0b39457e9178445088e457c1ef8dcd1b9e486441e903d1ac5457e1ef840f243e36f46db8dbf0a26457c919d1150fe148be206922f18ba4544918cdaf08222ff2917c40d082a103c5fb8c5322a30194023915093f3150411289f8a1ef43dc6b14e2b807e05ac9168e2b013541a60359068a45b05ac26c522b8836227a660c17d02f2330286ec47121ba3f1a755c09b1d560fc28b7c03f02d20cbc8b7809a8eef3f1c3bb8f989813142c28a8c08a45311c466a522782723d2a8f3d1e71f8d489601f9079a0f2113a911c4f309f612fa099c06b036212440648133022d34d628585151a6948860bc8cc8a43f103c691502b83d640aa90ec173206147fe21091fea437093c68752199fea373a0a9c19902a5485e2b78fbea42b103c227521380ca3c4a908c51308a147b68f683f0a41f3b048ae520d8f4a1fea905d0d90129482622281ad0175481e1d18336a40b180430485549f6b3b4c7da52038c9e044c17f51eb8e561cfa098c1311e9529563548a54a3573b048c44e23808a388a7e0c03d1f813e5e0b08f969f1f010c7c745a184a216821e2c1bd078946661239198a35305ac8d5434d82c60d32856c31321593de60b08f789f9309247e440c587c2031242dc5df10b539a61838e68a337148c8cd4011802600421ebc31507ad3f861ef8fe088b3010c22c50b5887e47aa1cdc39b23513cce18390b48517111c1454467898e119a738c1671e65210642083f286e70dcc73851b586ea46d28a3c04f228d44f621e913c9d9318e476452018c5e197a8ffc42f0b6509062bd8240a3fb3b1c22751fb8e561cfc03c4ec79d8e0fca8b7c7530af645ba8fcc3c305590a561d28294a1ab1cbc3ad4143828643528fbc21d1c8d3abe0b590c91d5e0aec15b81549d173a2c2e95011807e404486651f58a2a11428f9c3df1d591cde1ef82bb0572015420a8039089e1cdc3fd51f18a2e135a282c04f0a09449e02d9126a1f743ec84251ef8826453a81ec25d207947b6763844aa09b05c482651eb84d602828f4c18506653c4e0248f12a3cf3aac6fb51e58bd6098c8f1d1891d82464a8f0c0651d29477e1378e36a0a71fc43ab87f30f3a09f48299012a3bb1e4c3cf4f599eb201ea823c50b0899411602a901a9e3b0f9478e4ed782b641123b4c517082a00e4238811f02e23b5c3a48769208d40760ad901ca3b700dc8ecc22522e1475e70f907e83fb002c0fe51d587c21eea8e9c4f30d8d3ece0288fb2a26f135c7149136a3a31f4c3ee87d70eae1d243fa80ad00f20a742274e239c460fca8e7c22500aa00dc8e6d1c700f1472e7e38126a393144c22651c78e7e46de3ab9012a0d741ac3ee4fe986da3fa2734d1b71cd241228e2c43f01493ebe197857b1f5d18a631482ca9eb705b47ad503989c604b2077c63f01de40e28e1c20b0b7e1fa28e0c61b062219528dfc31315611dc608981b8878b03fc1858771078946f625980f2a377040409347338f2e1cca8dcc625059546de30f82c8a36b0c548d9c6391c9146c61d986c88757198c357433d87560cf27bfc0411efd02a60b080a8a35f38bc702823b001e05528d6c761201537ee6fd81fea153186485451aba20a3abc04c51a98cd21aba3b9c3170ee521f618d82d68d6721f435951a7863618cc72451a583d607e2738c63f01e239c28d1c74300e938460fc8e1100e946861d585589f8b09247e2519f8aea3b728cec8a7114a00ba876c3b121d93a960248ea4a3371af40d78502a3330cbc8b68f1f047d465e19182fea32b0ddc1ec519382e602628c8c2ab06120ab27a2c2591e893bce12f8ef2a31f07ac70c500f807a403a0a8c0c701fe054202cc05700b1456612c9158a31b404c890c7572241462e80990770555462628b8450a30f0cbc8b6800f1e71461621985d8a30701b4147435d877a0d7211fc57b047d45c602d841322e1460624184eaa2e345c4046517f86320b4a75bceb7055545f608c81cea2f74224225517980ba066c05551778dc2172a426c7a5109945d608c850903cd28961638a24a2e701542279171a10601e220ece3101310d76343835c8023004420e916d065e1dfc8b7c735048145b6197816d02a902a60ca81cd0f121e1c3bc8757015200240a8516b862e0b4a1c6c181079e0e328b4c445016d459e86c90cca2cb142c228516380960ff22b1c2070ac545861d086b08ac714a42b1515f8bba11428aec249012d433e2b885791f713fee02f87570fbe3fec056441f8aea0954197841f0f7a1df439a8155001e433a8adc43f04d6028a8acc3bb0561455e0b081509f0b011c21e8f849e73381471781531e7208ea8aac24b0bd615d4228807d0b39454e01c841507e14546788905521d93b4601f83f08ae714a42b98ed10fd1442e3ef875700be43ac05584832215453e02d840aa29b02dc0f3806b00da3b828a5c7af21613e9626c8fa51031452634b85aea1ff43fc04c50ab860a42aa096c1050fa1049609682df0249451e21e83f8a28b217c3a551438906046425f51419b9a44fe2078dbca27b) (q (ReplayFast.packedGroup 6 0x89412282aa9aff0084029807719da04640bf80f4971f02e41458447035a14849048b8d171e09dc7da813503ce0edc1e58ee5048e35fa6f5c03922e202341128deaa49341649244841823a210408d526387ba292a930c64f0c96140292dc0b90516111c15e83151f6941369308e349083413442085eb07be496c2f58c032412498613b8f1517c1497e13086890b45210680385eb07be496c2ba88411ad549762f583df24b7048c84e525384fe15ec0f58f7aa4931fcc823504da09a302c1ef9249248a378484e924f9fe61fca924c065028e011c04191e11fa606449198ba70eee40146808317063a3cb2919c4290eee38f459a4f2d82fe3cb2826cc0b200e3762423c7bf108d121e24387f10fea1f7c3a1904ca39705b426c4e45904a39148e5522380b62d9a7efc7f51fbe47e63a18e1c9fbf00e43f987d507e6454c31387f50e861fc43ef805b21a6102c8938079020214a41148fdf23952d9e01c8b6700f144b61ef905e96cf434c205912702022d9a867c577219d0a4e37f8292a0e706041e582cf1e5b07a425480f68f470e941ea413f8c92130a08ed12d027e04743d14d31877a34c20a9c15f02a63cb492a47a397fa1e8c6e647dd9c321e6c35547859f8e1f6471486a50fa63814238816701861ddc73880e109ae136c0a883990d0a069428e8785104d1e8e6b1874980721e8c2a0825d044a1f74711874920e5201e237846b100d1d9e7e387671f9d450e1308689212911de1d486c888cf11dc233411d827e44b408e510f82da461a33cc67906753fae0af8153865e054a6f5c05b00721fcc3f887f50faa1f7c3a1915307e6453c7f58078823b37ac08e855d1a1d119e06584669bd734dc08ecdeb023a17ac7678deb249e04725b3c7d11cbe209208ec11d21ae36f208ec7f50e86047470e8dbc96c70894734411d80721fcc3ea83f322a6189c3fa87430fe21f7c5b18b671ab6047475b50899d6e356a838c2251add41368699143224d3ec62ba824b0b3d3c0e1dd86aa891f123c7cd4eb780b6453c03c8221039537ae605855d17c121a63448f028d5709fc12382ac81a7034c395455f906e21a22aec5eb221d0a0e9199118824715d4844411d807244643f987d507e60fc431387f50e861fc43ef87f910961794893914f21a615742af85470246047422a8829105e1f048678e430e7a0a0c2e586ab0911121e3f984690faa454a13dc627039737ac3f488311051052e0e580bf20e104fe09f8b99027e44b45d385eb249e113a09fc14b225a09ec09f8eb68363359c3d18045244504fe09f81b104ee121a0d8c0651e2202d4210819103623ec251dcdcf1ac615c42ef8840890f4924202c5df1b9d06c60238a3a827f34ac09f8447036210142438130836333d48268dc8827f111c82a80b91fa6011c8fc81b100ca2e5417f813f010608741258d6303d62932924cf151ac5488e92087daa3f33f4c0c88fb18eee33d27b2c00507e13ade0a58c5c84f737340a5d12d023609ec0a54a4d8a82388a51ec3a706ee0f4a13dc27b0bd60fa41ee8a3d0bea292c2a08d0e947b17ac92490c2947702848f4826e908301142a0825d10811cb62ba91d4890f3c44202820f05da08b213dc5eb04f6121c040872d146e111c2fa44878bd609ec10e8065008e0214037844f0ff21eb42438421088e0ccc05085f50462090c4e68a4d05560ac40e4864504160f041dc83c3148612a425a849d1476294451e91bf0202218443587b90e720ad40948a23019e19c618b837d05a5121e2f5844f0ff21eb410e8f1104ee092c1554405a0aa06dc77f427ba0da09ea1f6c04308e247b213dc5eb089e1fcc3ea87a321f633520a5c11b225a052a0f7c0c31f61052e69b81ef0fae1fd40a591c91bb1052e0f7814b248a09ea0a5c1ef0fae1fd40a584451e22083c1168325063a09ec2ed85ed1bc61ae47b2427b8fae1fd4767414b888a3c440d9804700ca3cac13d82890bea052c88c8dc283df0fb469b80471dfe1084050824300ca02d413b8fd3088a07bc10e92451d6d07be2fa8047248a07ba1f6cd371b7a121c2fa804707be491490a8a370fe2052c0f78231149a1fb40c88dd91bc21eec28985c309d907be51b8065010612dc52185131bb1052e92292150ff21eb4032804701221fcc1f48445036641a4788827707ba292c0a5821d041e08b4192831705560abc5288a2307760f0c0fb8e6882970fa41ee8a4b115e0f7c041827b13f6052c25284b1043219c451e8a3b149a02fc1f684051ade07bc00a4487888e415405c804700ca121c13d822d05da06da243d0c304ee111c82a80b900ca121a396c04700ca02448a8889f1dbd121e023827b043a08b4192831d064635bc02283f108d209149118eb70bb617b47b28de284f7020c5d2813684f317b48fc411ba4a631a2083c27904f61cb2060c0c100c2046c2438106a4b3202c3e8525782120bfa92ac1991e75494e62992518bd64854927c7f3249b0f7c82c524b8aea09447c5524984ee3c54687510fa21e1e8a923c16d083d49162f28de08f4f091c3d3515f89f61c8a896d15f225a2e62921cbdd008a49062a0923d84ba210c2ba923d1c193f3e0b08039023e030c7e74f5184c23d4291fc039049608942a0907ea07b2f7481e8bfe9c1b092c706523d8e6a1e5c83f829d1f1548ee2078c52a2bf457c91ccb95081e2e1a250c5070942) (ReplayFast.packedGroup 6 0x11c43bb80c3174606448ba80e0a12b3f8467a40df8a2234ca038c1f9001201c406f50898eea049a840c6871e312c5e58a8b170c29418601f80970e9e1f5c1f9874d0fe61d2c3ef8757218a41e4830844ca0e31d5c3ef90609dcb15ec7725061a056414282fc5db0895381e01f8e06a0a343d4875905d1c12082c3f48e5f207141361d485d69dcb00fc772503d9d8243c2815ce090b7e43d2608c73518213f7e0d892309edf132c21c4847908e3dba7e5c51108953ed66078411882237026ffcdff0b45008e011801b01093ebe7c48fc69f1f2b9c57282fe9ecb05dc67a4839a4b220e27acc17701353d1e324864b0e4d3cb68f38cf49bff00fc6ff4f178cba0bfa08dc257007e046c04b4f098ae217742cf459d8ae217742ce4ee5850e216642c80969dbb025c3a9874b0e6a1d5c7e590509da7432c2274eb7865e05a48d78fbc9c63030c7d7464d82e61a147a3414b8c9a06640a54deb88e22f2a6e1c2251eb2403a6bac50f09b1341e19791ae982309dc9254bdb817e46a25e2c0c9036d2e861b3833695c744543a54ae18d0a3b7251dc19113f1034e069807693f3215467a47db849221522d0c3c3039d048609081ce8167147c84040218b420084059803f21e61d4c9208d628f0b15e43dd464d82ba40b22d0c0b31b99121e43c86ac883f38c487941b1881e10545fb40b3804200fc05990f3023744b43a540b3a27e008405985eb007e046a059c021036202cc20f84870376193491285a10e93096c6ad441f807e16e4605915d0e961d3c3ef87430fae3b441f98627083e4222326cbe3089e3b0480745a19fbe113a243c5e51aea370c7f28c10883f3f946de41b1804200fc08e80210362401c1248ec50a1637621e5c123089d06c6010803f016604762f5811ba23e43ca059c0211a6e092428b8ec480d7483c2274021974201ac08e8021081a121c27f811b016610446d9902b1aa902ce5ff902b17b901ae08e84870236008420684ff1b9a02e41458447016602dc05d806b04ee06c42088d55247e477492541b197ba2b8c57085750b4204d45c78685180102ce08e84870236008420684ff1b9a02e4145844707d206440598183036243dc11783dd13f106c65ee8ae315c2490c02285411f6a04d43ed83f51f1e11a45e282cf01ed02ce6e68d8307be05b40d84021823a121c0598ba1023606ec1ef80a70042005c0188047009a02dc22383cb0f0a1ddc4248fc709c61f6c3e988430fbe1eec81e857121a636ca010cba10236008451d41b1883e360a010c11d090e02cc5d0811b088e3f4c05b80210c9a06c409e817f013a0784079837104dd19361ef8fc720be1f4a059c1911742121c08d80b3008e01343bb81b18e922f12059c11d1742121c08d80b303221ddc1e5817f013a090c1ef81b10ae21eec13f90950fa6413c7bd84d31ec90f2e669902b19f108fe197823e816706445d0811d090e046c22380b90eee02cc01c864d04ee2f6c3a48e3d02fe109c04e826f079641ec5ac85db1e290f2e0d581911da604d416783cb01e603dc0f480bf08d214241f887d30fb23814714815709aa0cac33f83888e931d246694bdb8586341a326c0b3007206443bb80b9088e06ac71a80211a0e193476981351bd605fc07a80f308d2496c1678bdb07e137ae01c83df19a6150490f464d8c9a192c59785d91aff109c71e4d07857a2cb409e8bf982fe03ca059c1910eee02e45fc80b317fa051c8f08083172a2e647698317063a3cb467a4bf98172111c0d58f111c6a2b845718bc500423ed409a817f01ea03cc234925b059e2f748308bdb83d2360c3ec850902da1a247844ba182363732420c445035a02f2243cc5d0237047408d84871082103c20a8ba1008e2f6c8984ba19082103c20a840d23c22e845edcbf920562f6a5d0c415081a47846054841882a103c42085eb088e10345d08017008e41325d0d1e10bd60f7c831854117b521062068c0b09ff011c8f04487823a046c4208d7f24ba35fc27f83df090e0a0c6ed44879afe13fc0d6852121164824683805300da09dc88c828f17420ecc1d284870a02129c0f34ddf8a1621267e38849174535fe27f9245089e1fc41ef8ff51bd6370a5b3d24f223113fe27f85b907be341c92485b91b6e016c5b34d078bd6137c0d6852121164824029827716ce113c5d0c5eb00721fcc3fa87d50e863f1c03b811903c6079c0c1817f076e336c1308ee496cf17ac01c808d0fe61fc43fa87d50fbe1d0c8a98b6707e513fe22384ff002e01348458e3504ee0fa468385ed1742411c3f987d51e9e454a683cd071bb2142c1f6824519ad341e22787f90f5a41c41554ba388e2059c26b4b8f8a4a3c5a27fc0b90516111c2dc83df171e176c2f684ff1742142c82387f30fe235fc3ea87ed016e454c0c884692466378c29287bf0ade41ec76981350cba460425f4ba181720a2c2238ba31742377c09a8fb50a4a0f440f381e9032205fc3bb8cfc89ff02e422381ad0a42422c83480531a0e13fc6de4d0780721cfc3e980771f8e04640f381e302fe2cdc59a8ee11a0d13fe0d684471c0a1f7c869848309fe140421286b9013e02840ac81830486461c6c54d7f80a600e43f987f10fea1f543ef874322a63f1c1f9807908d211bc1128eb71afd2e3e22385b9007237ac5c78dd90a1642748f683ed0ff21fd423487ad0e8635fc71a8d5b04ee)))) (q (q (ReplayFast.packedGroup 6 0x1fc1ac82f305e20a3413889fe885309f450e435996920d648d58a3086b317b45d785e5175628c43a687f3169228d428b908514420bcc1738359053e0a9c11689ec86b3279c5108429081a162c2f686970cce0d6417982e714360a7411689f286b3160434b85db06ee0d648ff87090bad199e19f82bf057a0e244f189d513a6276c31286670e361a2c4f0887710ca412251ac1b502e62d22518c1b50852026480790f6945b28242274a2188522d2403f8a210fe61d348c98afe94432d2428b844d05e60bc41468a0981220bcc17882e705ea48e45c38b7b0826496c7c749e9a0ee0aa24f3cb4916da0eec58646138492091c5784429849206d603f8afe8163103c2ae407f80fe2cec4f389e900fe02c402381b5087e10a413580a5030a184c5b88b131652220602f8f968c272d5487e8b2488530bcc17889e713d201fc058828d05ce0f4c214827d161d10a64408b50836b279c4f4807f01622d4c5aa8b65161e103c02f8f9c8163011c04782e7057e0af403284291dbe0ccc050842b1132225c77f8a3d11360d04058802116a502c685a8b5080ff27a4023808f05e20b9c15f82bd016201fc0328edf216a226444b83d311360d045b6407f96920bcc178828d01620b9c50483d300fe09f450d83bb16d901fe17882e70162279c4f481b514120f4c21f8047011e184430686070582184c15e82c3162e2c4420783bb141a226c5108a2d005e16ac03f92971461283602380a0941327a422bc047216906d612282f305e20bd459e845716260a3413e8195141209ac0da8a7894132cf417882e707a62da4440c3bb1435115e59e8047011e0bc417380651dbe42d41e98b6902070eec44d40b193d2011c4f3808f02062cf45c08b710bd615d40588b1300ca3b7c2158eff03222202058c24503d609f40ca805f0161040e12281eb05660f7c022802114122d345668b8d163e017c2078fb704fa1d643ad87570f3a1f5400a87e30fe23e2c1f883f308ae43ac8e4857f0afa189c3f5810324b128262f5855d1e2a103c13e8b1493d3279c56d89e904d6282456c8add15d200842f58ad104fa3c52504c9e715b627a41358a0916a62d9420a8021224528264f38adb13d209ac12182e705e608ac5bd81eb044a0bcc1788415004229341469299163d27a656d82e705e608ac4f386110c0e184c15e89e915b22b7412289eb140207d45068557216a0134569848108e228224f4cadb05ce0bcc11589e71f2a2d4c20a8a3513d22d94891cb0f22463e762f5918c946b42d40268a349f2b089412289ea9e9310542ae4adb96da279c56d82e705e608ac15f82bd161a0eec59d822513de0d044f84b0d85e20b9c1e982bf1e912b6e17882e707a60bcc11586110c0e0af456b8ad915b609641dd8a05252e288451885ab0aad28d659d8b530ece2c924f4c9e700422e045a98add0bd6089401b917116e1279e94a843d25220bcc17882f513ce019414681b523d228d459d8b0f04fa06544f44a35a52a4a444f380651c6e09ac51a8b0d05e60bc417382f5166e2e347ca8b1e967338049254b0d8bd64a440328053161a14ec58d8df104fa10348524b0d8a2e455251ad29113ce019494a8e3704d64a4c5918b4d16822c340208fb7247a1d7a4f3d2951c6e09ac51a89e71671271e08f89c696732cec5928b6515b217ac5aa841324e9279e94a8a351c6e09ac4f38ad7169a089401b85eb22e22d0251ac1851f39279e79382f505ce053428b82f304564a5471b82f106ee3e3c17882f5044a27cc4fb89c7078606f408f8b3913ce147c0db4a21857e0af45108a27069628d294dcadf044a2d5294acb4905e20b9c1e9929516d94a6613e89eca52b0eec5ae82f305e20b9c17a9295045627cc1128f8ea52b4a4417982f100ca0a3494a529793e607d45105295943609f458d52938a7610646f84f9d88fa3e72948c08f07c6013c76f528f88fa451a868c7f321a21fc2946c1eb248301049204f9583d601047ca528ba10a4a263f987f10ef21d5c42e528781561d5c3f89084944b1a24512528588262e1a7eec051057a0b0c019847d01f203ec08c81591fb94a0e15f82bd15b22b6c940c2c7065e287a93fc3e120b149f617982f105ce0bd47c7525b80ca496a8e2c26b23893e5e0618f96a2df00fc129809b22de1d2c0078e0522d922060b08880a4f7003488a52798c7a1852867c74b0c4e11ac86787baa4ef072403a524f9fe61fca2eec5dd07c2493c0464ff387c23fca93ac05b011a420c80a43ed8a2e0fb2939c469228d141e33f871e892b140c24a8506a4e33f84664526f8a2e459a26ec67f09b9486e90d8c2ca4db030c7e0526b8826366a120c24d048149a6081880684830cbc12052678c720b6a932c04b0832478292ec43d0aa2214a2cec83d0b3913ae2758ed6a4b70f8c0258ede95671064752481f807a2aca275c4eb0f02207a924c04b083204dc04242679892099c6a65243922e07d4490424183d60902920c2c703fd37ee0bb82c71bf6026a91fc25120fd48ee032840d1d4948ce3f08d62966f2cdc59a82fea463373c912c40f1b7d41a622290689feb0f7c7fa521fa47631728eec64f097d40ee0c681e8826304c481d5181830e27428bad075236616ba81ed03d21ad455e1278b5ca263003c0ff512da1b2025a87bc17316750df61be80f890bb065442e9156a1973f1c3ec8e290d4a) (q (ReplayFast.packedGroup 6 0x1fcc428852f04da0e0c0c08cd510d216b429d906520223532434c5db0be2358c8fa8d728a5f20b40d88d0f0b222d845ae8891098e35cc29785db23ea358a297cb5d16c2164426384c9086a056485190970b62419431a8d4d0d3e060491444c7898e132421a84430d7217c488e85b10ba61a4c29748519ade09c42ba88910f7520b622181b11a1e05644348acf10a230dc4168d6290a316440478183087235042c08679065e091c7a0482d888606c468788690b22024c12480990e961d5c45285151ae621444168191191209f405748a5914a282c21c858104e12b3e0d885211a1d21a601283e3086235648458d4d191248cc4348521221521a62c8874b0fa6431c7e38c371c7a33521f6d053089d06c64348c8907da35340d8840d088616446b18021210a43ec3f987f119aa1d343bc90f1186e058402690b501422b3c6a04869836210349458d6287db06c42dc84df1ac6103484287f316b62d7c20c8d5915a62f820d8cd63036230dc1f691e51add0fb61f681b1186e358c4348d730bda46243f9874d146921a62c084430b221ae42f886970bae174c2d682191ca90fb60d88c3702e6358c28b84431a8239dc1dd8869232635bc3a987510e9a16043d6878b0fe6073c22890850232176c2f68d730d72175c13b82a9043a01cc0458be08363358c28b81bb088616440478adf0b0206c46a083bb07da027c574843909920cbc19d8a29144e147c75a4ae99136229c57483d887db0134027804719aa2bc46a641b195be358c2c88add216a35cc026804f008e17b466a8d4d03620fb2578cbe103621d9a434c5170bd646243f9881110d12ba635c8581088617c42e985d70432164438a8e550b592b7e6b185171ade17ac8aa91890a76414c6f88c890042353256ec26b0d2e4472326c26323261d44714864c95b711a490e4ad982b205c486d8cd495af14ac2c986651f712b4e1f087bf0fe21f7c8f7852d0826434c3fa874300b61f544088517202a058426c84d70cca1154311873d0ffe11cc01c922307e521ee0b5887a95a317942284acf8486461a566c32f235e1f0c1ad4535842e14d42b44acb832a4172550c24524a5160e0b583df21923ab486790168217191429490928213042408580b688bf160c29c410f821e039c22f4a8d9c6a0ec405b4a7994f248846164a7982e205cc6124a4d82fe0cca2d0c4431e0d118e28c85a08223118c08880cc946b09248c947818f021e9479f4a3180fe2dd2516d09b23dd28863a690f3000e4162160c43d1c790ace11282b280b30b0402c8b7a94370af41618e908c27001470c432d8092389217ac4431e4501665d282c105ea0162159c0552399016693e861316ba01fc09e8a1b15fe089403f813d019e00e420a81bb05660af4124915d1b86431473e87530e9611a4005800900ae1e5c70280f71c4607e48558159060a1db43b787b10c522b2c02c832d02a9184e93e841505ce0bcc11586110c0e2cc45ae85550836089415e8aa1151a07dc1638a810c262db41358afe94370af4161804d17f1282621f8e3c93ff060c8ad486f84923b92309d0c501b6370a17acba50c2600c4024886f16360bd491c82491fc2418459542f585ea2bfa437c2f515fe092404b874d0fe621bc223923922322eaa437cf010322215459846138c260bcc173822d163601fc0328fac8c272e9417a807f057a0b0c437813901e606043098aff007e2db413e8eb690df2e9417a8aff24723f8459842f580fe011c21f90b51c7a027c050824310de103c50489ff05e92826023808f05e60b9c0328edf08563c040e8822d010521be5b58b5510de2caa17ac2f5161d27fe4ff87591f6d27fe3ce87d51f8e2c94593827d03d61026197823a85830b045d24359818645b2160cb5d06b201fc20482c115fd102621d90b51c7a2db44378b3085830b04807874b0eae3edc5c342c185822c6a17acb1110de2c2a160c35907c60b0416180910e3600bc0298ba5081249f450482491dea4a6c2098033012e1d3c3a182f488132d7438d843b07c60b041618091005e014c03f89ff159e2bd42098037044a01e439f87430fbe1fd42048483208e45c4226911915f617b42848b07035a140435c8b0893ff0b9c179822b00fe0afc85a8e3d143608944ff89f1065e2daa4ffc3e1082627fa50dd28315a527fe01b82bf13e201e43a0832f210e2c9a038c00b00e10d661ac804b24f9279e34b826c86b30d640278afe8f371e6c155486f857e0af49404359a2ae00c404b874f0e864a1417acb8716ba08947b341b58a16440203fc2f305e20b9c17a835900fe0244010886f169a2e041f1871b15d206d476f805116ca08ac59b814d044a271a0dac35910de01fc0108b810e362ba45a681b500a62e342098fe71fba2cd2437c35900fe008443789e70e362d4a4f3c1b504c60d6403f8021057a0b0c4f387f30e9a02646fb8efd012e05645698add006211f407d47b5906e1ed24f6c2711421279e2f58a2d00fd21be2f581b5201e1d343f989e710de429c228851715ad21be437807f13ce0b9c179822b036a403c3a687f30e9e1d0c3a987ad007a098c2f58b4125362b7c90882b1170a0f0c2228b910a3e38d44fb805324ed279e1ac807f00421c6c5bd486f836a403c60887528e37024492d407f963609f403f46678fe61fc43a6875710dd01fe1ac807f0cce092c1248b048ccf) (ReplayFast.packedGroup 6 0x1de0cf850b09ae203c40c8e290eae1e343fb80af039a0a7c8b2403180ee2f840188d6b0b22034c61b815f009610647d183f919aa11a40da415f806235ac0698c371a9a43243a687f30fc2411a069c52d1a1e034c6b7807717c2011c0188d6b0b22057c6a0826b014a061466a859301863de20afc0311ad614b4687851300ee2f840af92550f121e1c3c5877910be1fdc76b8c89239248ec66a452d81a635bc03b8be1006235ac2c88a4d066627fc66a859302b2142c4348d4081a701dc5f08047006235ac2c880d31a1e293419980a119aa164c0ac81830a16090c26b8d41102e203c34488431c0a217c7848f9919123f546b840d3806235ac06987f30bd64842069c0311ad601dc5f085910ef23b5c66a8fa3249a353203bc5510fe601dc6b7927f1ab101de2a887f30e9a01dc43d8c3680ef15443f987d5102200c46b58b5b16be01dc6a683df082a00e41f983f10c4e11ac9148a091a1e2b646ba8ad70f7d01de2a887f3102200c46b5850b00ee11a444384d71a820564135850480ef00c46b5850b07d215443fa87430fe620448a3913d081a15346ac805b01a635040b6807709ad034e1358505030606142c18d0e80ef00c46b585510fe6204428584d90c461fc43ef90d3090a120c8a7805b07c2034c5ad8b5f067e42043418d7300ee11cc3ff873d041314b43df4077806235ac28585510fea1d0c3f980cf006a405416d80771a1e046406d8525158612fc2f887010f7e35c42e18ac481a715443fa87430fe21f7c3f98811006235ac2c88b5b16be17942f68d711ae62b746a088831a9a142c4439147081a35641f0805b229e434c242816d09b2135c31186830f7e15f440e87eb1066200c2b08473041200d4069488788d211f426b817b19a9220e2c885e51ae217b46b98add1a8216042ed85510fe61f5440880311ad6105401c83f30a7616b4285867f23951546883855090d3135c40783599c0a0d622a8c031208e35aa298c04b1ee60fe431d85310aa1214622185d90baa1ae42fc4583a02a33522a4c26304fa3b72297c53b0b5d028e90285ac8063358c0518c370a5e2f84019920f006235c442891188a5f160c6a684190b22160c6a6804b07f23dcc428889d014630dc5b08b5d08fa3354866852f0a9241947d48ff090a3160c6a680311ae215ec0518c370b2210346b1910717c2012c1fc827f0492179423e8cd5007649bc42c910d1a1d1d8e3d682ac8b0748cc0518c37006235c45ad8b5f0b0515263a687f30e961f7c3ab80311ae211146448d631ab240ac227452f99aa028c61b90cd0e9600c46b88d6f1ab203861f09114814715242c8882d006235c42bd80a31c6e02846a6852f07be3e22051c549014621440ac8445006235c4121826b1ade09fc0708be11dfe0644874904e81c31524428826b1ade00c46b8827f0486028c0c18d0f02b216444168cd501861114037811f01c221a471a40e1823e00d42ef80531ab20f8488a90630e7e1d8c80a8acf01c121a6834844522d22a340c8828f209e0bac0a6888290a315240519069088a16444168cd50062027c199801717c2422c71a8a8d1a1e0a3c0ad811f05d605344e240a38a9200c46448d710b2220b466a8851032a343c0c1833313fe028c5f08d6f048601547c04851a032380c7cc482d830a38ea2a4c5490b2238ec02680a1048605640188d711ab20f846a088298af60cbc3c087ee8a93350466a8549191220a400b804f008e14bc8458d4d17c21f6468786a51f9d20a66a0854919121644050809f048600c46b8857b19aa35040c480c3065e48247ae916c8f8f15c42ef8f508a9316442a487d50a5e0284121879d006235c4143857b1e09164e23492291f0a35322a4c0311ae21d644338d588a5f013c0238d4d17c248a43e34221873621e479941b187c23fda0d0d1a1225500c62218b6116ba14bc4168c370b2605ac443803113b206842c08ff120ca06c4866847d19a906c62c085910ea21d3471487f309b621a47df41a18a5e06c4687882d186e05ac01889d91ade098c04c89d121fe1d4413a85091c52136c33f86851ae61ae41e781e909661c8a018c82d186e05ac297888708d2164c4168c37088616440d0874b0132457413180311ade0ffc2c088511fe106862978889110e164c1f1882d186e06c468784430b222d845ae8e050f7615bc21c81a10a7641946b7826301321d4c4218f911ae6148c6b189db0bd613342d141a188d20fa42c88b5b16be27741ff8ab51bda189c295801717c208bc66a85492116273c7388f99105232241148221073206843dc4593905a30dc29781b11a1e35341ef803f145205ac864874b0e9e1d443a687bb0fae38a43f9859308d2148409e89db03d203dc26691b513c5164e2b7859107ea136c29d867f0b2635bc43485ac9453353466a92331fc120b629781b11a1e164471e809f06663c9c00b8be11a9a422c9148c8900aa1f1c8db87d28f8f454c6b1452f8362343c221859102b220b421a84c90a5e30dc71e818319aa35040618ad306760cbc8b68a030efe1dec13787350f8e1f8c1ae8d730a461ae42f88d631452174c2eb8a2b0ab609dc224823b0016102c6ac4ad3848e3502567c53b08d2164420683eb07ee3532452c5231bcd21465b08b5d0a7641946a69233202d14be049882d086a05640d88d0f0b222d845ae824901321d2c3a8874d1c52))) (q (q (ReplayFast.packedGroup 6 0x15a41f3802e9e6f4a242284f318a2a3b02416c43d10591f761de82470fb90016131827d00093c8e13e85ba97372e6c41042fd85fa08b278ac249049631a209fc64f027d01f628a807d1f213c3e8d691649c5b083c7164f07a1b2403a760d0f31d824442782c3cf11493bd613e8e329453096c5144ee581ba0b2a76ec323064a130a0eac2ed03a90df61be80f4962341945884e2383d60a9c7114ed18866108c13586990b653afe2ba92188fb31a343498f1c8d331a4434c8f1c87db17ac1f642d78c720b5a352c0c308e23f1c3e987d91c0a1a9471490e49d6f104c8424eb38416171c3f440eb81d645fa086c10d09253ab61c990a89d530ef412c82ac8a571884332852b0bf93a6e28591368fef1fdc823484584c6383c41e88450eae1d54710800121e53a1e2098ea89cfb015401c841523a139de20787d30fae442c3fa8509216d39662229150907f20fc22548838bd6220a3cdc79b15b1184e124861322b938ee87680b696a7110c2f88f2285930ad41ca87af05911ede30e8b530f6e19523e6c6f30f990b8e0e180d90dce42a417190ac9c5f0c8474247cd861a071c3e68ab09c5b0ec492b42c98c4a0d4c1644e27809608347764e258c5a0e0c2d586030a9d387e1c08e64825704040954e1b8dfe0dd41ea487d8c6621f2700c63306360b6208ac115223537b61ba870f07a9122e080812886df040422a80db09163964094433786de0cda6e1c5e123e92e961bd869e970f15ec3f74b2988d23b3240ac6b910292c6e0ec80b6815b02b4122803095ff0a3c9044ae595b21cd43af886695230a148c54a8b907a1d5c93d8e20865b20f47178ad885870af4161832c815b02b45ca80590b1617d2308c2bf057a2a2c1a58a90815b02b42ed8611172928c67068ebf202518465728dc3006200dc8b88b86815b02b451886110c0e49742b98b87172a00c40588b7a95e72ce401847a9916a152636d88b0815b1ea458d8aff172a09f402c80058aea15240028001047a380405647a98f5228c62c58059172928863ce8f8a8f53111c2ed8ba5004237b4032871b15e628c47808e35032209dc42a8a2116521ea4701cf93244d37b65728aff172a3bf43a687f3214e2e1a6f3c1831e4d370e56f927c80fb01f48884af380421c6c5794b3984fa2ce47db4d7389f60ed408986c70c16124a6b8c39d01fe1ee2589c54d162535be3728658955f092c5574d6b87c60f9c2aa43f5807e3acc1fa4d6387ca0f8c2404d598cfa3c726a6ce8707b5350e53689f4849f093c0184d41874a0f6a69ac1490a0a0f7266ac3a90e060f6a614ccd51851307e0b38c1e9a1f1c742fc4cd582e605e46614be1874e0e945f04c8982e6331a61bc16102d630b2614cc2902e2307a608c423086616d2036c06d016d0eae27283a107552fe6798851c97d310ac8c24be180ca02d25c2c6d917092e6e75c839a9723360c5f484131aed2e361238d86970b194c43cc87907352db621f85ac955f177c13f8aae96d705b46c14b69884210942814b6582da36125b0c28d20520a3a5afc2531d6d2d760b68c4096b704f45aac16d19ba05e46204b5389ce04b25a8c6490c961c7a536cfdf14da49ac6c84b4d87c616962d2854e89a7134c268898694db3f7c5f8426984d21a245364b4980da02d2402c31110092d0e2df81ca94e31a240bd847114e10836108820c968310349394b0d82d62c3259ec1470832022a399c1eb0e6641fa2ced1150b39277604580191ec2277259dc5d1051d2cde2c4843881a7034c40c4b3588d23e12598c17120812cae84781731e6d2c9e8299110951b111c03280b9010a021c5468109232d0fbe26683ee841b083401745338a6600ba30dc65913c1170630d8654873f170436b839f0caa21e43584b2588fa44ea3c4d13101c5183e04884471c4d18260b38788840300dc03a41fb840200140fd4537805a07b430786090a6e3dba3d9c7b30c511e8671487a0963f07d4018422b85ee0ba411542b3806e0aca3ccd23f0f323832589c3e320ca4092586c03f22ba47cc80b8f690e9a2c345894b17a0ba1d8485b4b138fe642da588c58108863fc2587d10b086a3fea586d0710e9504de045808700d204da585c1911f31160e10785829613187c583ce9b20912c168e4876120352bee1f0805b082647ea57ad01b0ec24842578c43d06652ba601b82251c352b7e112803093b3150401841998332276244ec525113910162f58404947b17ac922419d83a628f2060c19d01812b7628b8d3495b309148c74ad7887e2b72569c07f168515ce02c8b9a8a7f14fc2b94331856e0cc2567c003205d2b161258f8095871d3480742b39f6e387c15945bb8186059c2dd4a29844a00cc8078dfd0e9e002c8d149e98eae1f7c82844e389c6361207ec05f0d72110c2eb85d304ee156c07e49dd80323ffa4ecced70a26056c08f901e913b0f447f6414580ca05148024887881e4182441c03f081e41e243dc065088e02e482a924890d300dc112807885670acc1128245081a41bc83f480380963c3c1fc47ff885e16b23f5c46907ed028e85080a30d8d1f962078ed08fc3012c7e647898086432a3a4c2630e91006600c8f8c8d8b05e47168df68d0717441d986c48b27098c6a14591874a0ec40f345838762480a2a8c31d0f4514b63f2886a82bf09f44f49012806300c46b14149830a456a069c7550291) (ReplayFast.packedGroup 6 0x28c2a88f25055e169c47e832512ce0c5c2ed83e30b1635e4135803118923bd464c8c3d12ca14a449f896d0c4a206e2a2881b1ecd30f6051802508561b9c36a89c11c6a242e2e885f691fb0abc1808f250b16028c48589b5120224444848e5b064e0ef437685290c4223fc45c89070a8a12ac41789050e763a8a2a8c2af063a223a157cf2507c62dec5bf80a3055e1a646bc83bd11fa16a44ac88fb1232248c69385511d1236a448a85c7125125661f18b7b16fe1a641238d7891fb028c1f18b7b16fe1a646bc83bd11fa25ac2f68d9a91fb0f8c6bc80a3086610ac3d183d50baa0e8c6d485e3065e2562157cf25014610cc21182af189a16cc61e8b0d1da20bdc11688fc9da30f8c5bd8b7f1b220074012842b00560f6c1ea8f5103ba07640ef8ed101e602dc6248ce51932058c7e242af8bb6223c7b490bf076e0f8c6c88fb51932017c13e901320ee0aba7b4c88f0bee3da42e883e31b22176c0518fb51932017c13e918b125a090c9008c109f6b00947cec42b1c693da644785f71e4a42fc5f4491382d63f12487c27d193123f648583e3004a10ac1d283a9074e23f44898be9017a171c7e746e38dc6243a792c3e71d3e15a410c88fd07c60094215827d1c6a3262740c5cd0acd38e61758e389ceb0f9c4d48e9f1211381e1928c4c9a83192c3368f1c9a4f15447448be8927310cc2158c1b063a35042ec447381b611ca496c939125926d64da89109a3f106c25b808298fb0f9c1f185558c5e1552626c4330846393c742862f0b59259e4b389b6936b2404373890e92cf26d43738966961b2c344dd89b90dce25aa42ec85d115d30f661e89a3134a1b8c4d04c3d987a26ec37789be987b1ba437289b8985f04f407c4bb197621b7c37889c09833306436f86eb138530664de86d513752ec64b886d712d92c36586896f0dc625b2586c6f10dd626fa42ec8b10dc622ca051c0a31b81114e124803f04fa4002051cdd11762028c42e8c2f1a4e0f8c68f84530866108c0b58b0d1ed2405c7038c7c90bb37440518bb108a610cc21183e31cea3134207851721ae1fcc3f888110ef21f543ab8f9d10ba306426c80210cfe16d429d8c3d008a0fca73acdd1207a3c92703c5db0a7616c40104c01805a0074012802b23391f9631d88a088a72ec46368c0108d23c941218453224a1d3c3eb87e51ba13006740815d18022ec405181871115300600e802b1cea0df40a08f25048644947408453007e1d3c3a18119227240f460044539e4a39d400e802b08a6381c234847119e20df40a08fb49c0f3a040b9824321fe145c6da4883974640740df8f9888a736d4792803f048644943a787d707e614ec70380a71d021d343f984330846145c22985db02e63e9433f85ad1105381e6e08cbd1d02381c79244a1886210ac25050298bca41e22b6c2130ad916f645585bd116939d60518d3b1b16028c73a4bb197623742813c423003a02848ca809ea04b108c00e80a0a03f24fc1a5895081d703ac44b4bb181462ec469d4e7587b2040a5d8cbb11cea17e27e6c423003a02841bb809e9ceb028c73a801d21692ec65d888ae9d2b145c79b4d2781460f8c693840f1a3d2ec62f58de317623a060518d3a9763028c03f85e517623b4473ac3d90206362a5d8c43308562ec265fc5e52429220e0108ca9110632fa5d9c21d0232020a57dc22515f52ec683d8bb28147007401280a308223a5400e80251f5a01bc0dd8081096a127425488851162228c45091bf0626040473a441187c62eba051c3e3014610445d7ca6d245510462118f251ba231b46e08333149a103c0ac81831d023412051c3e31b560f8c051806f082248aa051c01d00560094016919d007e37446078dc1081e028c2ed8f69099e3b4a051c3e7003a00947d68e9f175e37045d88dd1007e407c2198423085622bc2ea8e8b0ba617ac13b8de3014632f480082431f9a1a6485140a38866108c1f180252116028a80fc5f71ba222bc80dc5e51bc92cde0b28b369e4b0f8c6d54e819b162cde02186a49627111404884c9166d207e21d8b128cab04041898e810ca91d760b38c228a63109c298417782ee207a0cfd0bb024902ae02f819f01561d74792501588d230dc26b5011a0ce391a60ec50b1b0924ee49d817518393ffe7a08e550ba53fb62388fdc9fcf110c2e94fdda1c211627e7c27d19393f3612f8d8a9f732c4421d83fa9f3b0584617453387ce14ca548c21b0ad1107e2ef826315220a14000841e826f012c20c813689ab204428a868509a91fbe1ef87ee9e1316a438586a09c5b0c8c7164cc181b63dba60dc31d1d752c2618980d716112a2e5458f089277330460e817b183524e649d86e7127130767ce817318393e766608c268f730c4c74087b890030e9c1d280ba8f73187432b448b81fe0e543dc447388aa122c40084729687082c5a14f958e1e38ba7c7c10121553e363888e789ec716ac7b143ad875a0cda7c4c37f05a90cd61b5833493bb01244ee4f81863a0f4a776c31506e20f4a583c4191dd917ee88f809889130c4c36c810123761db43ba8e4310da12242fd86549017187c36c8b06891b18c471742e58c8e0b94405848c9ef3409c05e4f6f860a46e27b3c8631e653d86322820b1ae139ce7998e73024d3d760228ed29ea30c541b883d49e83174c10c85d6983b05c40ba8c1c9e7f10ec1fc45358a6a)) (q (ReplayFast.packedGroup 6 0x262449a88f71352251c46483930c8a082c15a83030d3b42c407f87ae8d371a042568369096a029400e8025097202247ef8903053224ba340c36901461bac49b84ab131a1a044d5920105362432340c0a30dd602941f585f3896a25f2256c369096a227c25580a5112622841f588a90b4e2402245c8f707d623ca242c30b07ce122c7b0820511563a7c4474473876a474a1b6c9ab07d626321b4c8fd01450a861f183e50c7e1202133c32712e225bc3698962814b1a7413380a51036056400e802b01f746f407d42679cb602920ebc1d713761bd44d241d78dd61bb44d040a5916212b405240f38c723502052c0a5124e028a052c0a510360da407981d701460f9c1f1896d12a2190415b8267161a25bc6d385f30c321a04372896712c61b9c4778473076a35cc27985b90ba22584363892d0c02082c2a789650a521fa46c88da31066121440e426781e625b405281d7014626fc6a086391701029640d80f301460f8c1b6896d12e21b3c4b78267014a1a6c15040a5814603cc1b6896d12e21b3c052896e84cf099c40d436d814615441b684ad814a2e021b6c0a30aa203cc3d1881b02b2075c1b689b502b20f8c1f28b1b0c6e12b4240436d83ae1a821b4c1d7014637d41b485510ce6299c5d74369814603cc6fa8bb1103605640eb83e3003a00ac4b6896b12e21b3c4b7867306d2299c49f80fb12be03743508e5706da25944e089188f4725647aa46e7829e25422a8c5510dce1b6c4e1426782b2099a052c1d71036056407980a308460f8c00e86a106fe306405287a30db6246260cc2bd0c72350421183e3003a0dfc05287a312512e0634d869c9217192c33680ad1e391a6e40d8159003a00ac07d863701e6075c051869b095a19b44ac890b12c526fe1f180ad170217a44b5469d937e206a1b4c6390ce60da434e49b588460f8c00e837f014a26d258dc159003a00ac58d4baf83ae206c0ac801d00561a6c31c8b1b81f626fa4e0c1f7199d26fe1f181590846007404f82a0936b1e8c492495992b2269c36d89a292b31bcc37089c0924f1b9c459490b8db225c240dc81b03ae028c1f186851b4d206e44588b303ae1a841c183e31036075c35083832049155e31e855692030f9c1f1862f0aad23a618380db1ce522e63188d628bcf10cc2158569874a4132133c423003a027a079c1d701460f8c00e802b0ad23f344858da704ce179c45c837106f223a40ef80f3120123a61f1801d005623a474882a091d323a447386e511c1179e1bb837b03ba092c49289270dca247a133c1d70ad2179c1bb83e31b4e3f3413388928bcf075c1f185e71b4e242c2b480a312b2092c44949599f9a0dc41bc83e3003a00ac45888b311161b3c61488b501e60c7e18f8eba921f13cc72944ad803a00ac07984ad01f5242e2b488b906ee0f8c71786311f9a00ac00e8e5b01f62406150888a917315a47e681d707c6206e44987a384ce369a2f9c3e71d0115a60eb85e707c6369c2f985690ba21e8c190881b1af2098413988929037028c211801d013e3ad4350881a8ad3075c2f388b9003a0094219842b0be60f9c71c85690bb20ea41ea831f01060f8c5f88adf111d22e61f38e9f1a4e17ca2f3c0a303ae0f8c4578da70bce366a157c911135e2c7c4a642a182d6307a0ebc2a1055e08741f1801d004a075c45c83d883af028c1f18d9b0bda0a8448583a503ae2dec5bf82af043a1a6445988af0ba222d436788b1064224041ed490b87c600942158e35121e2252480c3e3003a009445ccfad175d075e0eb83e31b5222e464c8285112922e60128f9d03af0f8c5bd8b7f05420abc10e83a505220a3c17583db03ae2b7c5f841d7803a10ac78081d71eed206e40d88b9134e1b3c4d248b98db21b944e1481b937e270436989a28dc700942158b1a8aab0f9c2e78dee85430a8444d44f1a48607c40f98946864f0c9c4e186e113490c9e37686d5134d0a8605182af05361b8c1db84f1054224b44858b0c854313c405182af05420a6c3718e5b0aaa206c37683268aab10cc21183e707c615542d643279cb60c9c45c8896864f12e419389331d0a180434148b99cb60abc10e83e3003a009445c84af095602244bb88c700e62fc245cc3e3003a00ac07c8ce51142036c44244f181460f8c15782a705421b8c00e802b183213c42a88e5b10361bb436a894f134e12ac25c80f913223a74469481b924e25342d38b1f135d1b8e05183e316fe2dec34c83bd1af113c636d84f1125115464e086d5137d13c637386db138616a44de4473814625bc4b686cf0dca25c4532896286af09fc7e742af81460abc1ab84f10aa20edc190831d08e61b8c488455181462c34703890d12021bac48844f186ae0abc79283e316f62dfc0518433003a10ac01586991af20ef423985e31b52174c3368e651f421544480893f12be0c8c27888c08aa30f8c00e802b063a0c7c47f8905117213c607c8e9c88e7243418e896a86af0f8c5bd8b7f014615441ab86990b5235e44ac83bd12310d5e2a8881b182231f405183e3055e22cc608830107ce0f944da83170646313447e896d127e246430c86cf0dca0d5c4b889631af20e1c7298e4b09e218ec117896112be01bc23948fd8dce22c240dc551055e3c942c580a30b4e23f4192831712ce30f44df89af129a187c294881a987b028c3438c3c989b233c37388c0987b) (ReplayFast.packedGroup 6 0x71444c83d306ca222a181c5c7217103ae0398327060601cc07588b50e0a0b4c44d81bb005a0074012802b233a0704733888c81030f8c04042d3805a0074012802b06c10206040841a81d70c0c45a807307c61c043828e8f01d6106c040806f005a0074012802b1162226c8ce8895110a0c347568d6f067e0d4c43588970e720c5c16980cf024903ae74780730e0200740128411010a22c444d88951d5a0cfc1aa835301d6222a181c42b004a38d4107830311690d8644d919d03922212193c707116907ce78a88928217042c1f281130926147c8af41f183e207cc44b907511510c7e26688a086130d4c1a2893c829f01040a7430387662cea17dc039227108fe123823e85cb18ac77242e38752386a164c31b1bd90ade1aa82e2855f0f845c3429988322c92149c03f07e5099636983aa84070e0c7c641df8c5a3e520aec3a9052501ce33f8072829705740a540d18f260342038c00100e10766702910e83af15c429f4169884a131a0a7c2651bf503d60b4916e81af04f4839407381ae028c039885c81af042c07a80d7063a353206bc073021603d40a7888f063e22c430c831103ae3aec1ec8315110a195c14c88630f620cfc44b88931ede0ddc06b888a83af0c4430c8ebb07b20c5419f81d7125622f432b8e6d10c624543d883771ede035c46c41d79d760bac1d48b3a80e7029403984ab033b31f425a80fa822f13c448488ff03ee23ea07dc8a9113e0fac450407381ea042c19080a300e603ec66a82c881f7042c07a807301f6045c4d38a39095e13344c841179836227c1f1801d004a12ec73040fb821603d403980fb081a31f419080a50c623aec1c940fb9c5e042a07ac10b055e03ec25580f5029e045c30685211c7d053e03988b4822f0f1c19f81dd005612ac0ef81d906421924012849f022e0bfc1018e7b1132396c0ce88ed029e236a0cec19d029e22320cec2b711ba235445b88df07320c1407f8cc10c8e1eba07ac1dd005600740ef80f50846027c2848b5504cd03ee157807308620f9421580fb05f20bc41d483a7074606741e389a712b623e428186330926253c4cd834b09c503ee157832107aa007401581d706ee3d4407d8377055e22e460084d1099a23720ebc2af204a31f460881d703023c5448f88b9099a246a0ebc073055e31f460881d71cb60e2a0ebd0251e2a075c49442c9937a1ba44d3410b8216226a157c10b1136028c45886e500e600b400e80250056467405186e504ce076444688b5029e075c44c42679802077444541d7875239ea039c0731166028c36788b0833b10cc21882fb07463562039c6a70146099c0ce81d709560abc16482e5129a029424f84b5097226644c088d107d60c144d792011cba244403989b6859312ac15e82c885cb028c368819d03ae12ac15780a51292127c25a84b9132e25f4466836d060a480472e890d136601ce039840106dd0abe4c786d11319075e0eb86d10da626820ebc9bb0dba26920cec0a3033a075c25d84b5095e234425189a51cb6263c4cc894d09c2040406d83050fa2203428c908883af31f40ce81d71301067663e80ad04ce1a9c05186d3033a267425582c9097231f44a384b50956007401580f90956262446480db12f2127c4ca82af1cea100467542af803a009410e80891ca1067605186d318fa099c19086a7086610c421183e3003a10ac01582af097612d425788c70946396c4c3899309fa251407c80db19f6139c26986851e9e23d4470819d0b690abe05186d304ce0abc172848d130d0b9605682670d4e12ac16484b90956250c00e8025006207d44828085045d0abe33180a30da6099c32180a507d60abc4bb42c98c9210cc218801d005612e43198f1d0cfa0e8c1b083d701ea21f2157c0a507d6188425c8e5b093e230c4a08975056a115415785fd0a7a00c2157c73b0eea33047c7833f03760f62133c6a70216029405182670956257c63e84b512ca0fac4ae410b814a028c1db810b0d4e1b541338551096a12ac63e8981131e0fac4d7410b821622ca0ebce5b135e02941f5898f0c62197c157410b81461bb41b4810b05920c9c0eb86830c02197c2cd42c982160da405284ab18fa0b2425a85550726127c1d985d10d06299436486010cc219dc26f84b90cbe0c0c2458395061224144c588c5130a0b944aa430987d624244d488c9132a255c172c309040e040420082b705c90c0e481897312f2230c4ba895312f60c2410386230202191c22a82b70722384a164cc7d01461bac052836d0be5042e1b480a505920c0c25584ad021612d463e83928217028c37580a5093e243c53284730cc212d463e85b90d0225f4481897312f225d44a985cd0c46115415b810b12f51a0634083eb126a0a6c484468192620a6c48244ad814a480425a839308e6180432f4393930626c41f589908607028c37680a507ce0c9c4998d730726264c323859b2402396c32f8e9f133a2514318899f056a0c0c4c3820b07d625dc25d88c70202452a164c36901461bb4164893311ea12b42cdc59b18fa26722cdc9071cb62c7c4a244ad8726028c37680a507ce480472d865f1d3e26744a28631133e0ad418189870c8a082c1f5897709761a7446342c986d202941f38681096a12b41218c7d182212ac34d8e5b1d3e12e4363859b228224bc478897b1282230c322820b060607dc07f82c88d8f))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4a0aecf5b1115049e039812702ba409c726415d82ba01cc38a88a682bb076c0938e4d00e503b6076815c83b7049c039837b03b60dcc15182b7240e099c45a42b78dfe0f62133c267115d0a8e0398713204d099e36e889701d6226443c82a283b7044c450415d8c6e358a093c15d03a6076c0dd807306f6056408988a104ce221444688af06e618dc6b180ff112e033c18281270eea21b415186cd0dba3e8433688b4854701cc05190490e1e22c20aec1d303ba01cc1bd8159022610c421587131142099c4468fa106e619cc33688971cf2226445a8503112613941a38d84804f0f9c013856682270adc03983e7005a00741f280250056044c05182e10c9619b41d4815d05ca467417388af05461bbc30a83118c5a22c2173c5b900e619b432583e707ca02b42e68615115618d43168639115222c444b88250abe3cca172c07305c20ea408990a109be0adc23480e9218222344518105033a201445842a380e60b9c15183d506f2224a170c113014601cc45a82e5115e1b5c17042e580e60f9c1f182e5061318d42d242e588d2044c17288a7014a0adc10e83e3003a009468f80fa833b067405242e5814601cc36c82e183be22c2089c2b700e600b400e802500561c4c37f87150e1e22bc45a919d11620c4430e80eb073e2e1444a8899074a2e82075c11301d50ade03983e707c600b400e80250056223c15b815d064e22d417288af0b7a0c2436687150e1e4674458861d0ca621844188eb905c222a431a8bab175a1f642a742e1864e22ac039815d116a00942158eb30fd2225417083a5052e1ac408980b6861301cc05186d71d1a22c2172c0730e2617da15bc88f00e60f9c15b80ad1d3e1c4c7b88939014622c418482e51a810c2645a8be90db23a5c37188a6856f223c01385e7063a01cc21983e7004a10ac37f90a107b6422c74b82b685cb01cc31c86350bfe0f9c74f80ad02ba3a2485785b9067e3f341bd83790d323c544918917122a235c490830704160b943da87e8859b28f42028dcc80e701cc00e80250822020c04384b1114222cc2668073082200740128083010e12dc453411389be138408988a2857f00fc80141d58c3e04aa085c083082103ae272888c804f10cc00e8027004a10ac0158f410a6a174a040c9171cd22492039c07301d6162c4598081021609d40ea410b80e603ac2c58423003a09bc0504073871603ac459808100e631f41b2407387220bb415f810b070e0b3404088b300e61c841d9872901d6162c107802508560a3405b84f307450afe04088b301d6162c1b581d5915e166444941c587ce0f8c2ab410b862e0e42075c0810866108c1bb85ad03aa03ac18b907481d7108c040843306ee22cc039838b0b5a31f439081d51be60c240ea88b3010210cc21183770b5a31f4075838b057e0b340398721076616cc121853b06de1b3410783e707c600741f2802516c23cbc1b6810b0d6a185411790ef0c7601bc2068369038a00c47118d78857f0af415f80590612360a0eac2cd010222cc039838b0866108c1bb85ad18fa1c841d9872906de1b341078025067e2d8479786b503aa0e6c1c482bf06da22c444b88851612222a1cdc3e707ca0af493c41d589e6075411641c5918224fc4b68961038a257a1bbc38b116601cc166820f010200941bb839105da0ba419283170e421ca45b084f307360e8e1b582710712060c0db439b81020e2c1cac89b054b22bc1528892872342fc166436b884600741b5809f04e10dde137837686130c2480f437788460074050837711250e2e166820f20190dde6c3859318710dbe324864b0e410db61078433004a10ac5b08f2f20f638b21b4c9b9132e23344a481c513190d964548597115d0d860108d9c86ab121c824431f89ce2d92166c081085610cc16685d7064e22cc45a8895115e22ac3688ecb10fe20d443291c3115231f44589049112e18f46b542cd81020c7c1d482cc863f02044598073063e1c2438180730d9a192c21580251c6a10c41f1802d003a00ac44a88af233a22c430c8361064e0d5445586b70b7e082c32988611062470c2b288a906ca112465d8da91cee0fba1b2c3e707ca2e7430a84cd0fc90d8621983e708560ada1aac61900e61b341f186cb064e22ac32988611062470c90288a8864f0f9c2b6431f81020b3644d8895053e22ba15bce9f0ba9020604088b2838b036c32a412b860e0b34824411387ca044c24940eb8c4a18644a54081838a04ac07586a700e600b400e802500560204391919d095e0c7a040c0eb0256226c1cb81c5010222141f1841b00de01cc366843308461c5c24e84a91162228c4508619237e0adc32a88611116033c06d8eb9112e42cc33887730b7216d42fa41c581d60f9c74f80ad03890c0e71d8e34838b1a9c21983e3003a009421588ab113e104404281c5060638b42ec88950b8e48c46d4430391561a9c1f2888d09420434451840109ce36da0e2c64f114610045c5412b81d6198c35380730d9a0f9c74f80ad086200b400e8025085600ac18e87190e3a04ac2088085115622c48ce86190ca6218475c82650606223444a85831c5a228c27e84e1173d04ae039871d0e320c7407586630d9a0f9c74f80ad07c600b400e80250056106c040806f115622c48ce8885062635bc430886b1d721ce41328303111a22541d3858311461384095839b0376) (q (ReplayFast.packedGroup 6 0x36c45b88cf0406195c45d88630f6237a2040c02b019e01cc040894b119e18e406c88e707020b6a040c2a1004e028c36d80e9004e028c15086db010103a600e80ad00e622fc07988d28103009c03980d9116a222c44b866d1c3d00ae00e80ad00e600ac458808103ee3502040c02701460a8436d88b4805722c431382a1003a009c051802500e6195c431886b0f621ce46f48629067e0efc1a8802b11be080c48e402b803a009c0398f8f1cf222ea00ec027014600940778073003a00ac075889b115e225c04086f101d222c444684ab0c5a12e44508d41110a03e417880db037a42842908b2281d701cc15e86391a82020601380a301de226c45786df1169009e012807308660f9c1f2842b0d9a1c4437e82a1004e156c2e98081061a03ac15e8639115e22d42de8397175a1f6430a86610d5a21fc43285c101d903ae01280730dfa22d404080270ab60a8401280730dfa1c443668397054a043433488af112e16f41aa4081804a01cc38688b0804f009403986fd0e22009c455402d8c924772012c073003a108c04080a1013e0e0c0778431005a0f94012842b0056226c8ce81030b523c2409588b10d9a1bec32080f1112e03ac15a90490ce60eb47f488610aa6223428188951c86228481c848511462214252885681e3020408180730846007404f80a102561bec45a80ef11360e0c78488b10d9a16a4016802b004a467431c8ec901e21a8c44288a10cc205748df4103805a00ac00e8025233a03bc44d84230142027c03988af0dea028c7a38103112e3b247c4810a820703bc44d88af0dea028c039801d0846028404f8383021a0d0408b8d8281db0714454408181de226c0778127014602047a3811300e603b41c181031b0622bc08bc5eb1b0e01643ec410381da0204081810d80e622644578fe9053e2252081c0ef024e028c0408f4700e60d0408187d9057a225a081c073022603b41c1827481db0a94040c1270146040c08980730e161bec1508081022e03bc039843107ca10ac07583ad03ce140c076810d116222d444688a10466228a075c02d003a0094015919d116222d444c80eb0442225a08bc07307020b52040c1c10542049c039811301020e04039863901461bec38580ad07ce0f9472481f105de1f6430a8f150cc2249447d8929123e24840ae91c08103070403983e707c6020418481168103044c0818127038207540f980a300e61c2c040818c84670c343db408181460cfc34b8f15010107ce081801d005630ba0eac0a300e61c2c07786371ac603b40678181065207520f8c3e7169907564588893112e223c0f881d4838301cc08983831cdd03c60788d6282bb0e5c4308eb901d61aba093c0ef02ba226c09388a682bb01cc316815c82570e0c73c41038256040c0aec267114d040e0ae811301de01cc051810307060e540e080728207028c0ae80730206070638588b08207040c0e082a50541040e077807f15a6040c6c141c181de028c7a380730fb209ca0aec12b022603bc039865102ba028c0e08ad31a821c9c2ed81f302b219fc1f383e307ca1a5c7758b3f15de2d3c124803f233d07ce095815d01460704569807303e6224c095815d0146070456980ef0ca201cc6a08e6f0e4d07ce1248aef184e1f641308d3682bb194407780730f4608cc6a086ef0de605720e0c073022603bc16980ed1d92229c44d86cd00e60c340e088a1112e2ac4446861d10c60eb43d8889906820b2c067818f07061a5c0f9412b80e618b409588b1114e028c07786f3113504ae089812b00e607de31c8896825701cc34a818f0c5a22c406780730d261a5436686350c2e03bc824812b060e218c3d88275059607dc490834f12c907de0fb8892822703bc03983e3003a00ac08982d303d20a8c36682b70c2e18dc34a86350c5a18e48048693127622dc46e88e311ce236c06d8cc31996150409542b7854603bc08982d303d22b4c039843108563504453888b116a0adc0758ef7168d0ade1f383e51dd63d6a151c8a7014603bc08981e905a601cc15086f305460c443708ad300e6350447584cf13210a8e05180730c6e099a150c0ef113508ce077896300e61e8c4d18d410de202b44d0415d815a25aa089c11301de01cc016801d004a00ac44d888b233a071c0ae826701461a5c11980ad115e2b4c2b98a1b0bd61d740b18b2c846700b4015801d004a46740ae8267014603bc44d888b038e0cfc039843107ce0f942158eeb1a82192477b88b511620e5c07587cd168e228409e82a10465099e077889b00e61bd437088af03b7242c45a415d81de226c03986950c5a028c093c6f31161044e0ae8b5b111503be0898073005a0074012802b1142076c0dd8267054603bc73f831505c6221406788b5024e0b241ea88b10d9a1c4c38a8313115e467407584891146125c44f844917f21962093c07305460c5417188b504ce044c4508127111610c41f2842b05f20e9c24a888d09260c7c45142a383b601cc08988a10c6e049c119426783b601cc08988a10c6e049c1ba823387c600741f2802b1d2212020edc073024e222c211801d013e3d6c1b383791132224c0ed826705460f6c1d2823311290a8e17786991e29099e0398113114218dc093888b0846007404f8f5b03b6350445a8375112e0cfc1f1802d07ca009401587150e1e46744588481060e033c40541db82c2) (ReplayFast.packedGroup 6 0x16c8f78079040e17940e5421f80d6435c3f9879d21fa00c4182821f15b22f2a10fd0d70fe61e7410f8ad91771087e86b87fb0f1a1fe43d687f30f3a43f40a48ad90a2e2bb45758bed02ea0eec8ac8f451e76073c111821f1ae203fc3b68128860b01ac86b82fba3f21fd2035c06b1a450ae68bb82ac836306c484f42a58d6a1c92150c443012e3b0c3a58509161d04ae0618191235101ae15c806b0255080e20c814100323b9a095c2491dde1d2c3ab82a481db40dc150408d8ea6210c706406b80d6023415c812b04062f4c20c80650096162c04882fb006200f48078ec11e621d2c284850b1c0a34cc69d8cc916161ae42808b6902223dcc29980ec85f70ae403584190b1614c42f5812b08fa391c766821d01e600c401e8e331d8209dc28588511a65080e0468bd31a6e01ac20c804b0256111c04882b900fe10ec17385811e7e3dcc23a82030bb617b42168fff1a761ad4821420380fe00c4807874d0fe64594101412b857204ac69c8c7b10ce1d645618030803b007458942f9803a389a08ac01d0229083600e820c85cf007430742e5803a3b7a164c01d0cdd075600e843881cb0074072402f803a00ba095c12b057200c41f0900f03aa1d2a095c2b900d602345e9804b012201fc20c812b0062403c3a687f31a6e2d2c8b2843b1e7e34cc7b98475088a207a08dc7f122c901ae03582b902363462150c07f206621d2035cd37011a0a8415c8bd30592346403582e705c90bbe297901685cf176c12485ed0e62431476292711a7614ec234850b0092050434b91091a6616bc2d0837d03222f6a172c12b00d700fc03542e384ee2d7a170c44703b10b2e13685b08573071461642a1838a09b401881c51a2609347ad8f5e8503179417042178b2a3f6a0abc27d02ad071669181c51c6e0b2c15c826b050107166918217038a0b2a10bcd23042e011c85a82a105950b8614290a4853714447548ef908a1055e19781a320161d643bc879d0536055a11fc57b1eea08fa16ac40f10910a0602f8ac51a6d04b609682811cbe1fa20e2c1c505920af2169cfd70fe10b2e0738c7a8593103c68c42bda2423eda15bc581056d0ae60738d2318f60a8613e8fb70eb21de43ce8d13048e0cbc15042b78be203f2040c1a301010ad62bd827f048e003e8cc8011001e3dea152cfb718f50a8e13e8fb70eb21de43ce82a1a2da0a6e007823a852b219c3b08cbe821b0f8492340e7821a085c86182771fa60644223905500ca039c79381591c6e090c05c804f052a20b485a829b054233146858f991e3e492a150c3e1209d0a6e03f8b4f24910a560738f270312039c21e8fa3042d09ee0bd8e9a81cf043410b90c304ee3f4c0c8804700fe039c85a80211a36345459f85eb049615d41f08a8d081a413c3dd917b107a13442cf40e79a2609ec00e810d042e430c023806521de1034689816d088e41547e980b9011e2834199826f0312160430781411e9608b41768325036e13dc27a84ef097e11a407385350ba6176c2f8883f0a2a34ea13dc43f0042346c125829484eb19ec19d410d821a09d410b827b1a450a56008924684f738dc69c83e10486013c21e859d0a7610641fd42759a46043469c83e104ea2a8468842759e4e056471b8243009e42d41048d12844f0cbc0f587f30fe21e443e291af03f20a6c1ad410d811a04346928d1507be2a84685410d844e01940238275081a103c0438d1d1a12087413f85e5021909d669c8267a49e4462119cad9241a32fa113cbd5179e32fc5e682218fe6086e3ce8ad8842f02345e942138cfe2db2104c57b065e1e041574105806e016c1f087f102061fc408287df0c8a47ba101cb4b162234ca0fbc3e10fe21d5c3ef8e0923de17143dd4105806e016c20983e10fe61fc43fa87570fbe1d0c704905d23de434c03c820b073a041411387c1107608242b041f39be212a489e41f18d723ffa0ced1fd04f63b4a046cd23033a02320edd0a724fe1fca046c1c507c202343f990591a6d075688a8d38838b17ac69b41c19c8a47f20cecd23033a1604018803708260364112873f0e8645c43ef87f50bb617b48f790471a76156c69986b91fcd06f611289f4833b348c0188037025647620aed13d08d210fc28285b502b21372095c5e51a71049e01c8413242a45c48fe8ed3145a1fc43fa862708e214a43ef87430a8e434c17d882f02020c3c8444117849240a2089c27f044a0436122879a821715ec13f884682070ae415d872a81f718fc18b82d881e7084c72a40f186fe41d2077c765246d03b67c38f7281d711a48b140e99c720a5206ec01d042e086c01740d988262ba2052c62f08f6458a051cbb702f22f22040c50b162d01ce85b907d081500ae8d381811c01009e142803f200100966c1840f1af900760138025010200ac450801d015a01cc31b8d410542009c3d480a2810312ac0ce402b88d2009c052802b004a020425c80d901f5020601580250102127c06e80d908d20a8401380a5014622a41c983eb0db625fa06ec027004a01cc1f2866d1d31036615080270146152400e80730c6a076a040c02b08d2009c012819d098100ae1508025096a127425b802b06160c34467402b80e600ac040863511510206150801d004e028c03983e707c6020436d85a51359020600e80ad00e635046b589b08057189c150801d004a01cc015808101ba))) (q (q (ReplayFast.packedGroup 6 0x2c46f081bd0326145428585db1bc603f46ec41bd82fe113458b87f103223fec7a18d0f03c1049e0808093087e29340394101812601cc0dd83070042049c65c8bbd0bd61774080412782fe06ec18383e908360f841848039037a17d451e8a6f242a45cc516873723fa3b4c103864508d6133c8bd81d703ee049a0dec5b9037604042f685db0bd6049c6f1904705f63762082c105216e00e473e81bc86130fb460541f1888607c2183c093141201ca182c2b7033a1a7a093c0390fe61fc408287d50eae1f7c093915307e6382487a846f16850c0e1699047089a145411491cf1a9508a62c08443056e3fec6a9873f01b107065df80d91915040622787f10fbe434c51687f50e861fcc3ea8039224e45c4080822903810bee6bf80fc833b110c0ce420982da082213cc05b1aa232748e380d8833700e45169171044a066a10fc40f08262eea109c40d20bd082e13b887483eb17ac518419d899216240ea419b8072104c8b88207033905760ae8fb6832f008465c4193881e3d7490a819313d21fc20c9c40f008a47f20a9c51302a5040e109886880ef14ec594407380d6087c03b8c6900e6087c035407f8a2e2c9a039c06b00fe040c039415d848a09f451087588207145c9458b41159640fc91a407380fe01ac0c98da70206017c28b840f02ba011486b8b1700e62c143f987f103361f543ab87df07e2382487588392385040e8c487f10eae45e470487df00be2bd428b83e1081e0574022807323da43ac29e81030c8a082c3e88807101220dc0fa917a8327065c6a7407f832601ac03f827900622e9c65c82fb10f628f217dcaf102b2019428b804723121fcc3fc87fb0ef21e743d6878d05f6361c4168d0115b23e647ea8de085f70eec8ac8bb3039d09e665c80211b4d08de0328302832701ac01881931816087e28b812387c2048c8884193832601aa10dc46924690816221842d1ded07d62bc8560837b454c1f980d913d21cfa0cbc40f2515057620790d7008a3b1a096c43b01222c4480a8ab481570eec7ab407780d601fc0968197006201dc624819308762edc7d18c2514f202ac4408c1681572c0c02584191e7e10ec7b9854b1f4e3e8c612804108d2145c00e8c6503d606f474d407780d610fc0ae807704d6283203bc047087e023c018807f015610647c28fa31ee611a429d81f5040a086c10f80772062324463b88171026096402082c70f2e1d943c4421f996a220467d421b82e205d466e42059f722c744408b3283eb011c03290ef218502ae2c08d790a2e0eec12c817503ea36ac2f88205193202ac6d182f504ee02a2102c4471fa6064479d81d90f0d07d628b85ed0d0e46243f9881104350576018806b00fe07d4102826b02922b5c28b808f0b02064c5738c0f179217b48c487f310221de40ae8ed71622300a109d08322690816035803103ea3c9c035851700fe064c573818917d610fc0478fb31622054c60141f583262fc20dec3e11dae030c275877b08061cba0cbc12d00d606f40cb8c6b1892179428b804b0832462479f87f308d207d20cbc06b0a2e00c40cb843f006201fc6d48bad08323e147d18f7308d211d47d4853b2086340c0b88bad0a2e10fc03f824503d608148c485db0bda379434685b304d63624920878f0f2a1d5c7148fb7206232ec72c8dda840b1fcc0fac811246906f628b8031032630340cbc22115a1064e75b908301b1044e2f2811282a30964163868706bd04b62c583e100d6103c0c985b90b0206f40188045040a2c0457e90fd0a2e435c3f987f90ff620443bc87d50f5a1ff43c683f307e2150c29e812d08d6305c0cb815118ca1efc2bf873d10e607d43668c371aea3fac34541f58062091428b8c6d0a4e17b41e1827915722b1c158823704da0d8c1b881f5158105464088c250a2e2c0c03f813302a231b428f86b905ea30dc81b865d0a0e13620a8c51707c217b40a841978bb617c463683c302a2319461b903482a301bc2dc84df07861de44088afd160230dc23181cd0f7e05440cb84d90cca1ee440e86b30ded081601880450b02103c109851721ae1fcc40887d507e614ec1028b6c843710fc84883328427103c2ed85f1242a1fcc3fc88110f5a43f428b8213251631dc65e81491e161a1c64842138bb6011c21f90c3141a0ccc85a8277048606247c9906c81db01fc09980ec840b19fc78541cb808e2a320dec193081e0fa40e58031176e08bc20d81bc839701ac0e5803121fa435c17d8bc88397072c0358031029210fc2dc840f0a2e435c3f987f510221f543a183f307e2387429d812d17d62ef40ba82e709b219fc3439109181d064e0c981cb808a00c20c9c1cb00d600c420790d70fe61f541f983f1043631ac87e8d03029210fc23590d70ff61e343fc87ad0fe21fcc28b812d032628346c4824324aa07642228dda832714ec408851707c2324c0c981750f7e176c90b84d8825b435c3f887df0eae103c02f8b05250e382487a812d21d5064e5d487c50a2e0f846498b2102ea0eec79d91591e8a1efc0cb81930446081489787c10a55072e03581cb007201140218be517822ed42f28cbf02921fe45eb87ad1e05072e207858b00d6435c3f987f10fea1f543ef874307e60fc429d846f043e072c18285db21ae1fcc408851707c217945dc8deb02922fb40ba87bf09b215bc10941cb839617945f241cb881e) (ReplayFast.packedGroup 6 0xf41f0850b036a459482384690bb60fdc29d8fff0d4e13a40f5840303fe03547e042a1836200c210fc5ed23e9085e075801500e6305c0188c4924ca2edc209822501b200dc39f87430fbe1fd486984830167104c00a904722e231942f681ad016631b20fbc58116a5076e12d803d0bda145489641279f060bd2075c91300e6076c02f801507c22bcc02c803118d231240758c650876012c58184192042051c7b98fb9184a14ec00f80c300822c1c12282a281d70054624804b18d210ec581805900e6049c2068f7307f2152c7d380eb18da17b4169916481d717c4292868d0d6a1c9485183cf04d901f628a91110fe601f426a853b01d5076e10b821f03b600540fb840d054229b481080a31f890a865f18fd9201d07de169844f208e176c2f681f7007a096c1508c0283ef2f8c0fb8bde842f085c10fc0310826473a10bc015176d076e0ed8005002a2ce45da41f58fe63af47d841018ebe09f43b140158126005403981f5042e0404091c40f081a0aca080c123042e07d4049801500e6103c209810117b22fcc10f843f13fe2e4412c8bc317b20f84104826717e9048e10b81f501260054039840f081a048c159c047053b478464c4123881e104c08083e117b22f0c10f8f7f0246014c285908b17dd085e0fa8093002a01cc579840f042e27fc6d34217881e04040188d79044e33920fac29d0126005403981f5087a0ccc0c1840d009e04041f08031056601048f0814719221f8402982168567478463b429d80be024c00a807303ea38dc121840d1be214ec1f0829d006201040618b3d05470874399429d814e10f41998183009e04040478cdd028e2cf400c8ea1041a08b413e832f05d2156450c41f5802a10f40498073082604041f081f517922ef46f38e3704de00c45f580c32332099c60641f5802a013c04980730826040405381f517920a740588031044e2faa14ec0c3053907d600a840d1be2017c29d81f484f711c413d429d87c22f8c5df804103d63edc02f90d4852b067440a4267858e010419782e70516156410b8a1f00a60b6c84586050c02132a113c04107c2017c10b41d79022075a0f0c51700d5075e59a92348287010410b40b18306471200ac09300e602c400a822907c2075c6d340158286099c0498073016210fc00a804f044e42d40508031048607849328c9083c301040b381e0844f00c40b380c3008209140f58afb1bce2fac0f0c2c704f2089c2274015887e030c049807307c2078402390b50142090c00a8d3d190245b4803877d0fee352a00acaa1002a411c3f88c991af20b846d4401583d6010406180150fe6113c13c8c8d200e361213cc1eb0082030c197916d058e1dfc3cb873503f20a7411d40158ef200548b68053191a422c6c241e183c22fc2133c1430186017c1f08031008209e20fbc2b717cd050e0498073028602c40fb826707c2075c080829484cf011c080843f216a028412182a30fe61fc47f982668547411c67d900718ed099e63b8d0305c233720fbc14303ee099c0808bc90566113c2ed85ed054604041f087410e7e1efc3ef856f23de156c63b8d031a0a111482b42b38fea1d0c151c0d900610a5667382299bce477a0fbc10119f6040482387f50e8607dc02d8bc883ef04045e4815d90d200c20a1c143251601aa0a1c14307da017c14082bd0202176c7db87590eae1fc4823844d0a2a3404023810107c210fc4ff8cfb0142090c3df82a30ade362c07e8cde8287050c0ed810116722f020a1c0b1020201640a1815d19ce0acc66b415d82ba17940fb844e82bb0b4c227815d006e00c20aec1010bb60a54823844d0a121454681810119f6023c0ae8205162208a20aec581087e029c080808f0b5a16c40ae826b009e0ffc31b830519f50a563f887f50eae1d0c704829d1de1050e0808bc88163024c0588072813f011c21f90b50312027a058c14307c202c402184711da611c47d781670b1e16347ee40b182022bcc2c58021016231ba10bc165018607ac197872f1e69050e0a1806f07d2078656f822f083627d20dec05f042d050e0a18021087e06f4803908b002e027c0ac802113fe04040f0804517921a945f541bd8286008421f89ff020206f41998a0d02b2090c14a82d5166e307214ac03119f63374823823303d60cbc3f88d03088e3ce20dec10118060aec5e44143837a050c5de81470a42040414a8c790eee2cdc17d429593fe0a5459b8c90852b040463b414382860a540808d01008e040421f89ff0142090c66e82a3865e0a8a0a1c101028506f608081bd060631d465b8b3713fe3612181c1010a16212463b42bb8a160b5214acfc71fae1f4a0dec081052a04040de8147057610fc67e82d50eee2cdc28482fb8322361c0c181e28577040419981831b0a2cdc67d42799f6e07ac86a41bd980a301c5e381bd05aa2b5c60441e197822cdc5eb41bd966e36120aec2d3089e176c181827882873edc0a1875921f22f020a1c1eb008a017c1f08fb702ba1d643ad87570afa15fc3ea80150fc61fc47e383f1057643ac8238ad524d10406049804d02021034039817f037a04e478989dd011600640348143045906f6206928f14d90406080809300e628240de83e103af17ac1e541bd8582369a0c9c1851a69049e169904682030404093802124a232e2080c101024e024c0398031149a109c2108139052a)) (q (ReplayFast.packedGroup 6 0x37cc0e085ab03fe16ac0a484470b023ffc6f980091b0627f44f9834513e107fe776819a83831ae433a85f1029210fc88e8a7d0dfa1bfc37c84cb14fe11e4230834114f645d418c84be8297360c2c0844707b207fc53f85a70b56052c54d8611038107fe0ff8d82831300240d8804d031106de20d8d42809b052421f82e71412013422390c31dfe41541998277051206da0e0c43f05ce1604223809120f607047ff8b111ea506de03280091b0616042238091028241b411682ed064a06dc27b84ef09ea12fc08780810ba6176c3d38d2a83ff02ac698415580f206c421f800907c205546c181ff0062099c67a420b8a9a16ac16d819a83ff10fc17380cd0012360c0188bfd19ea34ac112803700b607ac163811f1c21066e0cd89fc838310fc89e8b6d0c6e0b2434f419b93de0d2c4f8415582aa10fc1358de7141a00241f0803117fa33d469582250082016c0f5811f018647ac100415582aa10fc1738009019a062620d8a6d028a3f8a066c447012201948618eff008e0ccc1448189200e069c29b802f08ca03320aac43f001209ac506841b14da08bc540814595be2ff203cc19b00f200240aa8caf00f205540048c15029205120aac00906c2090c0aa843f009a02820aac00902a906c60048c5c80f301e40cdc243001238dc0aac245186501e6004807902a905a60048cac807300e483583f280f301bc02d800914da2b7c0b4803500f21d043ea8fc7048a35220b4c24519a505566568c5d06c2090c21f8a0d048a2f720a5c2f71caa3a2a0a2c2471b0504a621f8a0c82431de43a6816b0f7e457404c82350006055203bc26301321d447148753108601dc871411d8bd6098c2fd411b881a103c14e411788fa050407b410784be2742082cf3b077603ce0c8820b055103b62c085f10ba5038e2fe873d0eea21cc34583c308c6073407f812881bb064410582ac81b3190c3238ea680ef01dc92f40b381e62a44583408181ba14d2039c43b10a5006e2f89148802f051c3f04015818605940714009806200240398017081e005402280ed010231ac5db822501b2006c08287430906305c3fa80b2820b103c0824081820e17b40768017081e15740048073002a045c6358c6d0236305c15b808118c9046e581855d00b2401c223900518ca0f4412290470c121fc4612889d03b206046204117802a31a2083c0ed002e103c2ae8009002a066c5db8245002e48543f887571f6e005c90a87f90f5a103c0228ed301da0024039801518d6305c223806508e238d461282771c0503b61198016801300c400480ed002e103c01f811d00b20fa4743900f04b61d3c3a68ec5218a41e444387430fe6142423485ed020e303420d8ae7177a303c86b8fe1208e01ac5e48c03027a04cc0fb84c50cba40da004c01701da00c4207803f023a0164807825b0e961d3c7629079110e38143ef87d70bb617b40cb81e1081e221c76281170b02002422380651c6a09dc80390c508d2142401f8147005a40147e3850b1bba33ec44e818116be3612004c509081e32f42858cb508861ae400485d2822f32ec803850b1bb500262ad840b080e0024241910503221402083c021038103b600b840f01d700fc08b40c18f76046a00bc0c10062403c3a9873515b2005a06acc9b200e369200bc0171b520304018900f0ea61cd456c80c10062005c7438c0d201e1d343f9874b1c0a087c6f281b11bc210ec0258bab175a10647d18f3f1ee6340c2348fa908ea410c0da868d1bb6419435b867d065639c2063c74d0f3a184a062c51702e6482a060c015189200c40398017002a030463585e524ca476c5db40c18062005c00a8c1715ca31aa00ec71b0096411c20681451e7e2b6c035401b81b23e7c8694017842e005c018900f0e9a1fcc3a88e290e9638143a987350f2e03ac64c844704b63a1c01e8b7f16fa2de410f8dab003a01ac28b817323ca478c6d385db0b0203046d186b90a3e07dc7a08277245a006c5af867f19ca35e439283cd01d9030610b80170062403c3a687f301d63264743874b1c0a1d44714821f1b5600740359085081a096c8f191e502e6145c3c587530f2e2fc4032803d16fa2de490e846903d603046728049014607e4162814a8183403c3a591d50afa1d4471481731aea199490e86230f161d4c39a87970eaa1d3c12d80c50182006c40e829f0242041a00ecbf1088e2dfc5bd9005028e401c78085250cba22746d1819102b244142858f9909ae031c4e587b91489006e0f5803d04763e2c335857d1f4a135c311846d0f961f9c43b882b0d1615149464017842e03ac0188015201e1d2c3a88e051c520a8400b804b0832006c035801d01aa3cfc810846914f247c206ac419009601645d38a8c81470874153917d0111007665c8f3f0a2e086a00dc419009601649328cb9163a10ec79f90211ee611a423a8c77036a410c65a86bf088614848328b0b0a05005e15080590062403c3a88e291d0e00545de8ae71816024421d801b081a408400b80a3179201ac06a85171806135c58887ea803702442c084471fe22b9c018900f0e9a1fcc12d803d1d86411c28a8c03181e2c440b489e72211005e048858108763a1c573900f0ea238a400a902101462f2406a8c0316223ee400e83f7002e006c7d38469108214e426d85cf1f7d03562c084470876403c3a687f30e961fb43a9879704b6) (ReplayFast.packedGroup 6 0x328c807874b0eae076c43882771b6e07dc6e040619946403c3a687f30a16087c112874b0eae4114035822f1b8214944fb401d803600746d7404d803636ba00ec01d0061007e40f8072803b162c02c801f088e006c00e843f066628347e990c320aa01341358289066a38f40e28b8b1afa04c41dd832f045a0c74513401d803a052c00f80af0152403c3a88e290f161d4c39a806b0b160164037851702e6096c75780450036162c5c58b891c562e8c91a8ceb08de11ac099806103d6038a030c01b10ea07dc0c880611b81038e0b98277206e08ec5af823d060219ac2be80e28153007c057806b029602a400ec01f015e007400d806b18a6403c3a88e290b16016428b8d91171604b200ec01b003e007462940af803e006c122814b201e1d343f984471e0206448038db710aa411c675840d2425007680787510e9a38a43f98b8b1b2200746db40a9a01e1d343f987511c52096c00d80651b6e48bc8e4921d03d633ac20683eb23ee37f200fc01b1b5e007c00d806b0152328c018827d015e314c56b8dc10a3617b479b40afa01e1d2c3ab8195015d02a600d8ca30036007c0358d7d04fa02a20a9c1531b6d02a61dd8517015103b612282471a7d007e00f843f008e0284121833302b202c4526801b01da055c0d181b11a8d068e6758ca31afa3704163827d077a2b320abc01f087e011c0508243066605640588a4d00363e140398b3d08d214ec10e803119d635f402082c703f607bc3ca40ed803e051c21f80470142090c0588a4d00361494076818902ae06c40d18c9f19d23c8c6d641b19a7e33449198b368347328c6be8ceb1b6e09f413c8f0e82af055c64a4189828e10640828b3d0fc201a4033822d09263b720abcd7702ae363a0bbccad1b92068c4fc4141a28a432200fc01b1b5e006c00f8c531b2200c400d8ca303b6403c6e0874b0be214943f6814101a20f3c34b8db70e4a142c353912909d9050600d81db1b82403c3a687f30282009401f827d16bd053e6db8ceb08e205420a0c5f1007e16048238db701a20bd41718d7c8167096c2f6912c803f006c6d7858b00b2012c2c081410886051c20c80730a423cfc2a580b3027e3e9c7dc86bf003e17647508b068283162c02c801b009610ec5c5814b083201cc0828fa31e7e410c2348141201e1d343f9821f029e1a440a88dbb0be20f3c29282a482a306d4675414fa01e1d447148db70a16135c0be8d7c8297006c629414199a206d46ab41058096106423a8f3e81e70cbc0794101828e437a076c523088616042f882f50d7203b410c8591051903ce123816d06ba341c3e140efa43e311206bc17901ad037621d82db0c7e153455a40d7858e05dc0a780ef0e9d03462f886971e0903362068f7c819305ec1de86871e3202fe3e48150817b11c463940a3807a00ec6694081837a217c0018fbc80f342043e4835c80c700ec7ac4061878614640e6404d813e011c058843f019a0b9a01cd26d0061006e01c801b009a00c4004805f009e0184031404d8036244c0d840398036002401c81b108a6366a01cc01b00be1604004804d006200e4031cd8304b2404c13e81eb0eb21e7420440398012366c21f805f04d601842d880470a762ff453681450071013600d8009006201345fe8a6d239d013600485f11ba2176c00d805f008e01846c18259077a0132030c149016233d47cb8d2a809b0404809401b8296162c026800907c2006c2068063204232b467a803100c200ec8668bfd028a1d3c02d874301a20802031c01b081a052c2c5804d0b0216e40048a6d195a366c032803f0062092480781c10ea61d2c3a787511a561eb43cb8e050eca1e2c71480631ba201e467a8e47009202f410e827701020aa471983c10bde07ac83f884f0f6607e2031c1c11a5605cc28c8063009233d423890fe80f311c444140639a5605cc0328079078614640e680a301e5006e0a5858b009a0024656801b00c22ff402d8fef00610186025841900e63cfc23a81048037162c02680091b360624004858b009a366c7f08cad029600c4124900f218a1d3c234846f08d61f5c14980310a7a14ec807874b0012092401f844701ba07ac80787510f161d4c39a87ad001233d40a0804900ca01bc5ca8b99172e16042c583e1067e035c69581d902e6374405e801b04ee0df411d80bf01923f0481b806300c20c0419840d7972a2e6406b81c083b32e5c5c98d2b02e60f0c28c81cd032221d413b82a91f16088c2bf80e31f49041621d8581088e0b9c38d907b1ffe19d483284ca81af035c80240bd8d76111c04881d881031aec2238091001204141dd850f055209dc2ea82f5017a02045e28cf283b3175417a80bd178a02020a5c5f10bb6162c026800907c2052c2068cad1ba200c401e825b201e1d4c3a787510f5a1d0c3c5807903822ff4536814500b601d481080d119e907062238f01242628ea0a5c5f10bb6162c0268009195a37440a580310492403c3a9874f0ea21eb43a1878b00f249945748bfc829700246cd814b03132ff40aacfe50061052e0048d9b1fc233d422385f11ba22e6405685db009200c412d900f0ea61d2c3a887ad0f1601e48f0900501ae03760ec8d8280f334ac0b98519078603740e6404d82d201340048dcc809b01e40aa81b1029210fc1738a090b02111c0048d83009a08bc0a281891f66052c2f886bb1ffe)))) (q (q (ReplayFast.packedGroup 6 0x16dc32c86531e6618645258301144603c4529415f84ba098c6194131996a00846d140778bd605f403b410b9b9200246db410393b2498a02ec2630bbe15c41428845083e388442d8867203246442e482070ac601741d0876a81e71d44714880281d313341fa40e39aba3c1c62b40c9820a410c03940bf803636fa059c01b015300246df405781363fd43a5405580aa006c02b8d991b9602a46c2868702da02cc62d8a0919e6358423882410f42136a059c0a91b0a006c07a8dca815327fc62d803f0036372c4ff8c5b02d6092404d87530e6a2b646b0405780aa006c02b8d85015202cc6c2827f01e502ce1de8c6714121454343816d19fe35b405f84d8815336145b2825f01321d343f98dc31bb5015e02a89ff18ca015400d85ed00ae00fc2f6824922ba1d4c3a687ad10961fcc6ed857b04fe0ae456840578a2a459c0b58ce30302277a02ac05507be015c2f1810a80ab01546cd407995b230c202ac0550d9a006c05486c3240a01e2054c1f900ad01e63648e83236206ac0da80ba80af082c00d85ed015201e407485110376006c059843f1412015c6c4825901920ccc0ac80e2819303245e540578bda10541128a4302063d7451b89fb096a015c25b916b14a227344748a22816717b428880b281d335ec1de832f1456398c51940799a8a0cbc0b6824700f102a62f68511003627fc05480b39e0e31aa054c01b0a2217b46a889ff187600fc907845080ab02a402a80b31ac2361400d8dcb03d6066a059c0a900aa02cc4ff8c5a816702a402a801b1b9632ac4378d9880ab02a405980550bc61aa413f86cd003627fc6c183bd026246c40748ac882632afc23b8aba80ab02cc054801b1ace006c658843f13fe360c1de8259019233e45268bff00aa08940af40b3815202cc35485e3026207fc0fdc27f0af607ec56c41ff990a21bc61941318166178c35480a9188a325c0ff8d48816702a400d8cb118c2359c807874b0eae09f480540a98152006c05981310436321a098c01b015202cc2f0828505222872059c0091b7102a605480b3026227fc2f0851108a21fcc3fc879d0f5a084c1de86aa84272b6463f41318bc2144414291ad08a102a6059801b197617b400480a913fe04c46c040a99aa20f7c8b280c10fe61fc42b787d5042602a46a24213887e09ac0a485b119b214ec22c40b38036084c05982170432086e1108dc2843330d44378c86842f35b40ed8c668167084c05985e107be15ec06040b38036085c00d8c6b008a1444059421780123572109c01b0a2a084c2f084510fe61d3410b8c47201e352a10bc5150036084c2f084510ff2212c00d835721cd084e62581db1aa1082e00d8dce83ff15ec1438eb103f721342e541f98bc229520fbc1eb0af60a1c1268f7a83b317b40ec41f3922632b20f7c47119f107662f18dce839b274c4ea834713a103b60768c5a838336cc0e08d9e838b318c65984531b4107066308453196106f60048dc0836f00246be41b18362294a0dac4210ffd06c651983531445068e28f848e834319e40d040a5883202920cdc5e30fb9066603482f8832b05f4134416382da05ca0abc15702c633aa0b9c16b187d059e0358d2082af059c6104115822a124a099c56901a1037e09980df0a1a146469440ed984616ec60a404d809a360a06dc0ed01b5054e01f8eaa829711fc07b413395ba3742076c0ed068e0d0a076ca1f069e289a06fc51701bd039e901877109f63d02068cf41051a175a057c16b16b901861da83b10bad01367b2817b1845007635c85230e4d006e0268031003a006c5fb8061015e034456b808f0036039c02780b100d603b42c58059081a2e2c7dc40ed8a2e37042f682250786091477d40e78292039c4ff806a81cf33ac3b48d9081a3007400d8bf700c202bc0a4801b01a2013c058806b1b6e066467540d180c202bc56b801d14da106c117822513fe149c56e8a9e815f02bc00d801d17ed02be030858b00b2039c04780af003a006c068804f01da2e2c7dc840d239d03b600d80af1945039e0578061003a006c6be80d1006e10fc71b824301ce14ec6518055044a475c80940e7806e3ecc89e8df108d2103407390471d361fd456f817b0e863bc463840e7a39e3282068ca6d239e328a057c01b003a2fdc0a580af00c210fc173813304ea006c076801d045e0894068815301cd03461128a09241238dc84589f104ee082c02980d1055237c43d5840d0e8621a20a9c0610b160164047801b0a2e2e2c588832f03e62a4a0a5c01b1af904ce00e801b17ee04cc030801d003610fc1738d7d088e089413a843f011e08bc0a9806b14123c9c71b89f10416034489e89f308ba0dcc26582c9033504ce00d801d17ee02be00e80ae826309f414d412d835e1b0428040e3865e01e2030c0610099036e5008a0306822812068c341068a27bc93389fc80c3018401840a982da217a030c01d015201841f480af845e08940db406180c2052c2c58059003602bc06d85170a2a01ac04885811b222e2c6db8dc108762c442f880d10595036e048858b00b2006c2c08d91171636dc21d900f16221d443a68fb31c521fcc675922d220219fc23485ad04260fda057c14b003a02a400d850b007a364421d8225201e096c3a98ec30f2e10348108ceb02a211a41fb853b1452036c0fd40a980362fda030c01b18a6006c00e8bf700c2) (q (ReplayFast.packedGroup 6 0x1d2c3ab80bd0195009e6c1825f009a408c014804d0036401c0138fc30195009e80380dd200e32b40138dae81bb006c0e040cb9b3e032c6c6404d8052401c07a804d052214840a384df037601bc06e833f079e03bc62f8c1518c2177c14280fc81df0a44077827f01fa177c0638cae81fb2af455d8a5b0a3a0c2c41390bd0f9e37e206ec04d0052401c148827301ba317c5578c6081bb360c0be80dc81df374c0028cb081bb097c8038dcf01321d2c3ab875310861f1c65788671b61018667c8ce918e6009c670404d805214841028443200e037407a86b9009a0f3c00e88a50cb619fc093813301a204540f88061025a05645b484a31ee605dc60a8c4f01de03f20bbd0cd0ea238a426d8471029736740028c96826710d40d18f28824f15cc58c800515ed013606e80cf031a013207acdd518c60014659404d84e6360c06e8029009a375463186a1032901361398d830a42081422190070d7204542c48587009a109c025841907f23e9c2a98af704a60d22026c521200e110c35c8115086a068c2c48437034209cc6c180cf009a0814220829507a203d4794865b0e3e0b5c0e6411581a204cc0308e9281cf06a429082050886039c770865d003903d66c180cf0c0e15cc5ba84810d4629c206ec029200e037467b8c23000a31ca06ec02901ea02960248521028e10647d1847d05320ff421380dd014a07c474240f58052119c29082050886051c80381150d7203d41e781811d260b0c06d81af1e52034207ac029200e045422080490a42051c26f81bb00de2dac6c18273024e03d412a8b8c824f14841028147200e049c2c8828d05e60bac1078f76824f049c17a81d3086e0a5208ac1c51b6903d65348a57033e147206ec04906360c9480840db85a2052a007c57b04fe003a014c05f005210fc52683330306036c06e8115008e028400d802300e6062480d8d8b0b5607740d840db80be006c08a8029087e0ccc0c18a4d01ea036a0b1ccdb199a05461f08aa081eb10fc02380a10666060c0a88d851b16149407a4151848605640088828829f00246688011154105066c28d7b1b02050466f40db8012036c6ca41418a16103c86e411580be00a4076c01b087e011c05082430666060c6c18daf0412373a071c00901c5031e142857b0492031c42c8759042d00a602f802901da04160de8dd081db106421d8fa324ca051c00d8525027e04140768009182630846288c57050a16ea076c43b1f46006c60a8c61050a03b2082c04b08323cfc234843b1f46041400481511b6d04165ca843b1f4601cc2a6854b020a18542c2868d0b66090c0bb40f58bca081a014c0f5037a00a207ac02901ee017c01480f50102040490f80091842377c62841018012053a07ac0f501ef00246c840f58426006c00480b481b736e49188cef04f6360205ac03f1b6e36fc2f2850b02c6482a014c05f00523742016c25b004d00a62928147005203d41e786970e521c9432d865d005a311467081e703221f6a016cc5d028e03d400d83af01b6056401681470036079c0d390990c16124c24084bd081a4252016c01b005a327c0a08dac805b431c3a58757016a00b412182ee81eb360c0c680f5188a338412f8f6d10a903d60c68d8303c6064407a921f166e308a07acd8304be27e206dc2d90711032e4338c96817b01346c18c5d04be36bc05ad0c70e961d5c0168153017a219c0f7402da462219c65640298a4a051c01680291b9100b657c8b7716a200b409f816b0d2e11a42068d8304be054a014c029010306040804029809214940a3801b1b062dac07a808120da47840328231016a079c0d58fbb005612bc014920521320ce43928e2501b502d61e481d31e5e02d2014c04901220194172906d0a4a051c0f381ab1f7600ac32d865d045a03e4014820f0196117c71a86150d1a06d207ac0490a4a051c16181e303d222741e48f6b1eee3c4c20682fd1dc206e41078e35084210bc6cd8c5d1b06094c0a982bf08d214ec07b91b30b5902066c18b6b01ea31146c68c9704be020207acb6b1b06045460a80f5196104560a08c5c8047011c0478525028e2cf420c87e1004601a47e88114846b060c0804233879e489c03281810172111c138822d1c6a0b3c1c683850d1e0cf2111cadf154508860028c94843f00845de416982d2327a10bc0011c41017e10b805f0435085e02f8dcc81832c9c64a405f8216030402f4115898a0454261405f80be366c6d7802115e632b208ac45b0229017e10b805f043700246de4219964e328a10bc05f021603062f588ad0aea0302109c00918a5081e2858a4283ff08bc4f5405f80be37320e5d265122632ba02fc1cb00be08a45fe8c5d02761d2c3968dae83d708bc4fd41cb80be08a462e926501e30014656405f80be07ac0858daf17fa016c1f08d2b0a1e2ff40a2803101e211a423e8cf5023e05c4100874509ad03c68a3840d10d241643a0405f83d6042c07884051a562e645ca84191f0a4a3c0e5846900bd066620c8f851e4e013c04780651e561f8470a90ef041a043c5a440f183d63e14037808f07d2106471b824301e212cc24c84ab0032022c76e81990459017e6d78cf500be32b20fcc31520e90236046919283d731746d783e104c634ac7fb919280bf017c59840df81be290a0cdc11f145100360068f7a82db2ce461940f1946e284452884170a5a) (ReplayFast.packedGroup 6 0x87415883b71476079a014d1250ea61eb43a5801b07be176c9099227081a087411890c505561eec2e28a41141e13342d48a4e804f31740068cad0036009a006c00d0042366a006cc5d029603c40068cae803b276451f89d901d237fa000c00124ca00a2000c01d005a006c0308000805b00b40149265195900b6053801d0036000401480550582379c6c182910059015662e820b204636bc43387590e9a028c807809502f2334a014c01d0036000402a9007005201862f680090522287413e827f194d01663f9879d00f100a6014801d00020154803801b008e10fc0588a4d1b06091c148802d001e32c2016c02d050a178c50e402d9ace36cc1138cf8805300740008055200e006c62e81691b36009e6d78031005a373a00ec00100b217b4014801d00c2379c013406180020164014800918aa076c6ad4059805236c400e8229005200740e58c5e8053007411480290002007420c824b00f900a600085e902be27b2013c6cd0d42361c3438a52803b007410d8026803b00040138029003a01642f6806109fe401c20681311f961fcc75e86851f6101862f685150d0a01840fa844a80c3048c64a40598012029c28a80c0803b17b400e4029804e086c013802901ed01260538009044100a60148021004e487c00483ed182500a60138021000b00240028ca2804f373400085e9004e363434285751f62475441e4027800217a4081400d88a636c2000c029004e000400680491bce0b0404781470a423e1420c8b3d0fc211d407d8df1027e08447e884c300c2162c02c822d103e13e42b540619b161a840048cf11abe28946e2404980520004006852300c608a2006c00d037a009a006c0290002011c0139007046a003400d843f149a0284148824300c2012403b8c95191a082464e406180120174214400d8052401c0138001008e01840068049046a137c04480d5192a04346464089801231c459b8c8e80ef31dc59b8609079e3242024c11b1945003601380290002051c2918047200e002403b800d009202a41428281143a014c2c882971f5901260138009028e00a4803840d017a022c1428a1d0b220a5a006c00900ee003402440778bd636f2024c009003a0fb46c9401d8206086a006c147081a440c045821100ce003491c8b70801b148c1028b8f1dc206bc78b801c8003009c014800d00360004024804b0012401c0a3841918b232a46e3802b1abd012680380090036371c62c8d9710de32a2000c029004e00342c580590002106421d804b07f6152c79f8523028e04fc7d386b70d1a1c7c392865d07923dac3f04001804e0004109402b850a17948078e330e9608743ab808900a63882000c029004e0024291800d0036401c0158049000201762f28dbe8093002464a80eb194d0006004844f0fe61fc43a6875700920a1414090190cce00040c8825f012a056474983cf02e5012600490c91b2900ae01480270012003400d9007017a031c651400d804e086c0138029005600248038c130017092c2ba827d158a002c006402b804e012404d8029001217ac803806f028e001458a8ca918e201dc8668c8f00561d2c1e78ca71c0a44547cc88cb078a25a2015d0cd02f214840a38419027e098c80384430d7200ac1e788a50cfe1a540798133084a2da47a0919b01ce3e6a024c09b004e01240048ced1b26315489f8fe08093009c01490070092002406540498052009c04d9007001201241e7815718a6002413180a501321d4c3a5874d0f5a212c3f98ca30eae00242f5844f01a22dbc5b9805d1b2903461ef91152449029613180090bd622940ab867f01321d4c3a888431c52168c08e84db07d63642024c00918a617ac131802b831a2d5479040198272012420c847d0532080c00c802b01f1026e01380290136029406881810a420a6472d811681a3086c29185eb030211f4138824b156e29ac2678ab8814b029401380091b8a009c05280290012401c065cc59000a32a2052c0290136009c00480cb18aa04e42918181079e07940d7819100120b0c80380db1b263294052913f02d628f4868844e8197026c06580290272148c0c083cf03ca06bc01380090586036c62180a507be487c1418c568197026c01481390a4606041e781e5035e009c16180db014a05ac13185eb0012239404c811d0e96445405ed2311b29029629183cf1e8e401c22186b90266034204dc0270436009c004809b005202f461f800904c21a2480380a518262a2c62b40bd804e002404d80771af9026e013809b001230fc6c38263001217ac0b98d77004a17ea04dc0270436009c09c82130d1209842f580491de605f45088a530ea238a42fd84db081a11a400c808b1f1203e2030c523027205fc0f483cf0099009e01380ed00c1018e023843f0142023c0a3807308322cf400c85ab041a3f4476c822c80c337440138229004e08d46c18d9b07be491c6e6404d808e05fc137809c804f31740b5804d003600a480380271966031c6eb4027804e013401490070a461a5c1e78b510e4a1adc03080c917063f1458c4061805201348038cad0036373c030874b0eae219c6d74061a18e403c6a44027809a00a40138d830036401c030804b00e6106429d8f3f08d2018c051825f01361d2c3ab80bd10ce321406b8c72817b028c67480d71aa9018e0518d6701ae33e2030cd8304be006c803806100c6))) (q (q (ReplayFast.packedGroup 6 0x452090c0650512385a08ec64b00121c6c025841907f2108411b411b8d4e037416681fb0061045e0ec801b0bd2031208ac15b01350026005800880074574001803d205a019a05ccee31f61005e05c8445035a148c14580168053178c0144113858e00c2088c17b1c61002e005807710ce1d643ce80e6821f0004041400b80160372086c01b01b9040e7e480788203016c100407380aa054403940fd844a00dc3a1879303fa21a207dc24900663fe48ae80131c1503e608f83c3165503de4e98e6b13c103d65cd80c68017006c00580c481e719e413a81d481e3176c2f4805e81530004054402b8aea00aa077c765203903b60c58f5b13ad03ae0b780e281d33ff416d863f2279039e56c8030809301bc0244007800e0512051c00701450396003875c81c7001c64440df800e374a06ec0071b9d036e0038b9481b3001c6c140d7800e318206ac00718bd03460038d2e819f001c61540cd800e318a065c00719e903260038b44818f001c28e40c5800e3732060c0071ac902fe0038db0817b001c6ea40b5800e34b2059c00719ed02c60038c5a815f001c69440a9800e2fea053c0071b3502960038d168143001c679409d800e33e204dc007184502660038b2e811f001c6634089800e372a041c00717f902060038d2a80ff001c5cc407d800e33a203cc0071aa901de0038dae80e7001c627406b800e2f42034c0071a91019e0038d6080c7001c6b4405d800e343202cc00719a501560038c32809b001c6b34047800e2d5a00ec00716b100460038c5c801332b4003c009000e0f7c55080308013002405f821b000e008400e800100d6002428b8218800f03dc003801b001236f400e8011000247940354011803a084c0cc80091946011c0088006808f01fc023801c800f002400e804d03320074003805d0002078407140078012007402a85e50002078403584510fe60314003812080ab013400e8199003a00040f0805915a10136054804d00020072026c1e100d6013400485e500aa3c1c6414055803a304c56881d70fe501362f28e9500d5011e000806a803b007402380550b160132023c0470012364400480550bd6162c56f82290062059c01b80630a761e62031c43d001201542f58df11f661034675811f22663b3a030c22f044501560048bf7001236f400d80091b7e044c018404d9e2a09c456f81fe80932b7c0f540479fbe011c1f6804c808f011c0248c0a809b011c10f80498092105402383ed043501260248f49006101260cb8047803a02cc20a83df16cd00be1078f78805b17d402f402b84ae3ba2012c53b1d7d008e6f884b1227900760048bf6803309440184017825e4532008c01b0435003e2bd8241049a1cd400887bc801b009c29380de800b11140328091087e06cc7888333013e0a3c7978f4b042a0392000c00d001e000400c8de70425000600080050bea009c006800f002e148c34b83cf009602b40a38419027e032435b87230cba015200bc01700320004002800d0bb64994004804b028e106400e850b1b72355c0158ca0802f00340008017000b0064004801b0e920004013800d001e379c02585db000a0194223823304e238d4780815713a209dc0e88f0d0839001600c801b001236f40028018803b0024783916719a100666d7800d001e379c62e800d24ca07ca007c00f24ca003200bd0230be9003e000800d001e005c00c80730b4e38dc1094019802e003c00080270a4a003420c8147009617d4109808f087a37c401180551c6e06747b186b907a23cf200bc00f001a000400b80730b4e38dc62e4017801a477c0078c15189e05b462f400f801a000401380ad012610640a38525027e005c00c806900ce3b8481d400d801a007401680250036011c85a843f005e0284121800f1af100be0048d94804b00740128065008e023c00081470106009c2fa82350a4a02e47e990c304de08b4806809d0cba05fc76d860303da00bc088810f097d00b600e8025008e0034010801b087e42d4504833301420564121900709fe103401681411b0a142c86e8162805b2cdc0a78d02804b009407b800c804b0004013801d008e00342ed802d003610fc85a8a4d0092010c2388ed307be489411f802480930f7c88b8077001206dc66881f719dd00b600e804d0002003401385db046a00b402184711da60f7c89f9247004900b60048cea803b003407b802d243e0004013801d200e008400d800d0bb601246128fc70fae1fd484e8c64809314940a39007037601bc0679227010208c46358c650bb642743f8850b01b21b341ef8afd015e1eec41f87850aee11ac237881d0ede218c092865314ba297c2e1870114c100b600e8021003600340008027005a401c080402da00e002404080b4803b003400e802d0012310a016c00d003a002464a802d003a031c6d4402d801a00740048c95001a007400d80491b4d007600e821300190076006801d00360024651800910de36fa00ec3dd0002009c2ed80090a4a086c3a4801c801b00b4076800c805b00b46cd404d8002009c11a804c80ab02140458069045900b60008027001a011c11a8d8304de02740bf8cf502f637344ec86891fd900a635481fa804f17e400d85f6801b0034013801b1b3e36341f08aa11a91009e62e800d003600042fb8525004e051c00082490036176c89287530f5a373c0148f2d019a) (ReplayFast.packedGroup 6 0x19c21e8fb308fa4a3c2068039000f06140c9824300d20204001805b000e1d040ae400780d20204001806f000e01c4033843d1f6614ec028805b07c21e440188037159e1cca01cc0d9048e01c4033843d00ae00e4034808101b20eec001806f1f66007c11780071c8209bc53e8a8714fe0d2c0fc8a7a80e3029c010800500cf004403480810006019c0aa80a680cf01a40408067000501b600080830066002c0788ee880d301a405380010106008450480311fca0042035c021014d01a603482c1002101a6000808300cf0f8403380c51fee04ea033c05b204200c42068fee807300e4079400990020022032c1090011018e8b4800880c341a400440218042002202cce350011015e223800880a70194004404f81760022026c0b70011011e1ec80ab01d901064ed8041138901160198044808727144e581c7139101060e489d680730244004402fa0b63ec200bc257008100564ed8a2f06f6291a005c009002e06b4222800b00da3d34904400b8016009c00b80dd200e001c00b81ad0a4214045b49007010600bc01c849b027a129401f8015228e03142028a6d00c100e60ac81ad0a42078a017c1ad0a4214042488fab09922da493090070072002c22281bb09be011c021822b0ad600ba023c5e30bbe018c05e80151f920332021ca77154e298c55680431556387c5478047018e03d44118a9510ca0cdc82482e91c9e2aa2023c6d90dc22aa454c862d1749010e36982652226031a005c00b00730bc400b81ad088a01b457f402f805e0bfa005c0390a461b3480381ad0376137c0238043000e08bc20d8a6d154a29d454f8a9d018e208c41088650f062ac416e82df0015010e0d68523002e010c21d811b16d1010e8038047008606b42919261088a0134252914c809b13148a383f7023214ec0418011145200c2023c043035a148c9308445094e4532021c1ad0a464984222914d035a148c28086bd088a49840368134807300e424d81ad0a464984222914c8073422c29181ad0a021af400b91832411005e0468017004b007c1144017802e00fc01c908a802f005c046843b0b7206b426f8521027a009200bc011003603148038083006645743a9884304c6023406d8fb300fe14ec7c88017020901062ba8ae0807f05ac072402584e23c54012403980a601dc00883e10072032a012c0010376001c1178a731506296407f8025018e208475c878322c2002c544839914fa0e3c73d40258d9a045c0138a84803b03ec06e40159c7a003a009c445001100160078a0901020074002806f07760cbc00f80a7003a0cfc117800713e2398c20d8fdf152d003e00d801f003a0094065800f014e034402e816507be010c12082c7049a050c3cf87650f2600540388469002601aa007c0cb0036007c00e800f00d201341ef8110801f032c00e8041058e00040418225001e0d643c74025837600fc00fc009033200740128a09003e10fc0128fb30a764084206801b003a091c01880fd0f3e039c06e40258012066400e833f01d208bc00389ef0226032a00fc00500d5007600e804f216a036200ec0d913fe052401f8080801f09348d24003800a036404180090006115c010809e8007003c001807301ad000e0b08083004a11a400e8003003e135a001c80f103238143aa8002803f003c28780891f92019a00ec161001e020c0128469003a029c86391f30eaa48c41578102803b020c0b0802508fa028c04a874b0e9e1d443b28e290106009423a847d00121c6c222800f08d2024491a801d0132027403e80e1003e02ca022c0d32439003e041800900360084053800f0332004200eced5037e4072007c00f0106002400d8021014e009423e80ca801f020c01290cd0e9e1d943a88e29007611a480e908d037e3b52002c083000a003c0048247003a029c010801b00f20824026401d88fa0092007c005077601640b88047003a0cfc0dd8097031e01544eb810700122f8478d82431f0204dc04580a7081a479a002c083067e015c0528005012609b2002c0090376009423e80a70042006c022817508d2003c06b80052462412c04440a58012009423e80a7004204a400880a502ea3f22052c009004a11f4053810d0041015e04181bb012e015c00840978012025c04fc199014d025e0dd83e9007d015e041825902ea0cfc02b818f04da274202bc02508d200240328ab31d4a029c2068152807f029c02b8009019600fc23881610042006c04f80a501ad00fe01f808280af015c0418009014e008404f8161012e026c8638755055e01f204bc0570106029c0b085b9002611a404b80a58086431c76a91010e9e06fc0774097814e015c04180090042027c0084057814e01bc065803f9fbe1d9a005c00b034900960128009011a004e04b8011002605ac7e480dc8027025c008804d0af60094000824902d600fc51a87530e961cd470c80130f7500fe052803f00ad025e00480970182008422b80d901be0ad402640df812e03740608ad90f4a15ec3f740c1804a029a04bc0250012023600d8021014d00f60bc80e2804b0024025811d1f0a3b3420c853b07f23cfc210842701be04842eb85db1e2a14ec000802500ba03040468054804b3c54008803d012e1d4c42180250189037e78a8123006200f404b80df0ea5048e78a812300a9037e39a923d15b2037a091c0d701aa0cb4707411581d6)) (q (ReplayFast.packedGroup 5 0x342348471014e10ec56f807500f6016c20683f70a76066c03c402180120412006c009020a0024006801300ae00b2006c00d000206ec0108007030d00360048021004a017c01f800d00461c5c382871100120004010800307720f0444489c50c3627944f1811f10c201f40348eb902762b8c859400d8002000c1dd80070376003403289cf00de089432e831901ed0096004800100060eec00381bb076e018428f803f030e0104037800d063219744e789d316c62782011c001076e010c0e180408003000400bc00500210006000807f219a1d2c00d80c5002b1cb403b400180020202006c065064601ba004c6cd004e005c004800b002a00340188027002a005c00d80090046002c366800d142e00940bc89d11416077450286d50d89009603886a900e5003600d800c8047005c004800b000e003c02440158012002c00b801b000e003c366824f0049003601c8e830bee47fa004c0170036001c00786cd0052486c28c83c3022a002429389db145e063c23b801514921b4400640098026061c02389d7067e002401183150642273c4e98e6d13c100a60038017001e009c003803f2301005e010801701aa01f4015804f005202d2015c01700fa008406a803b004e00646fb874b0e9e043c44880bf01860d3402d91d504721cba00bc0210d0a005c03482630c9a019c2ba806c802f17a40108007005600bc067803b007a005a017c6850bd205c428c80030786047c01781ce80571a142f4802100160064015850d0d8a00fc028402b8016022405880350055015607d807080931b3400d80248053146407c402780521b3408b80270091014606a80b10bd202e478c40298052001600280208053000c02982430052002c03180870256019a014c00304e2006c08780af01a200a402e4031942e1b6437086d3142628140ef8a14804b033405880d700520152004c00907b5008e0048050804300840538023004a0202011c0c5012201fc001808515be00d401080a7138e008c29d800315be00c491e80770e8e0402048c003011f047c03f401980320312043c003019d00de0058013138a00dc4eb4083810e38b4041406f80de0532042c06f045d020e0428082810f021c041408d8832020a025c04b0105014e0298082808f06ec023408b837603aa01fc007007d02160298084810f014c0434089801602a203fc007019501f600380b280e7001c0504071800e0272034c0070135019e003808e80a30c741ed404f800602d201cca072362013a01bc0091e35007e00180808003000400e8082800f01dc0388067087a3ecc23e928f081a001c0338071003e00dc1f080d9018a450c06e403780e2) (ReplayFast.packedGroup 3 0x12001c007800b002200040018013000a03340b0800c802702440004011801e002c00f800f0016020404780070116003c0058093004200360c3800d13ae003c030800b000e00dc4e283cd00dd003e009801b000e003c0088003021e019c0688087243637dc3a9873515b20172008c013000e003c008801300360072009c0190026005c77e80c5002a1d2a009c009005a01ac029805700be02b402c804d0096000c087808d0192020a006c007001a003c010802300260092011c00d000e003c0088001001a006c00180550002000c01180450215008e0008003023e423c3a787430066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26263 : (runProg 6 (evenMask 217) (s26263,get4 s26263 0) p26263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h24 h38 h39 h46 h52 h72 h77 h82 h85 h99 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s26263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,(R (R Z4800 u8 8) u72 72),Z909,Z909⟩,⟨Z1773,(R Z6862 u104 104),Z1773,Z1773⟩,(R u121 Z2931 121)⟩,⟨⟨Z187,Z3891,Z187,Z187⟩,⟨(R u24 Z1154 24),Z5317,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2168 u110 110),(R Z7085 u82 82),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3160⟩,⟨⟨(R u27 Z522 27),Z4272,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,(R (R Z6087 u52 52) u116 116),Z1394,Z1394⟩,⟨Z2431,(R (R Z7287 u52 52) u116 116),Z2431,Z2431⟩,Z3295⟩,⟨⟨Z709,Z4584,Z709,Z709⟩,⟨Z1545,Z6558,Z1545,Z1545⟩,⟨(R u101 Z2729 101),(R Z7703 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z995 24),(R (R Z4827 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1889 101),(R Z6908 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z296 u72 72),(R (R Z4016 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u24 Z1212 24),Z5376,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u108 Z2256 108),(R Z7140 u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3208 u110 110)⟩,⟨⟨Z577,Z4348,Z577,Z577⟩,⟨(R u91 Z1427 91),Z6163,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2468 108),(R (R Z7453 u99 99) u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3312⟩,⟨⟨(R u13 Z735 13),Z4660,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u27 Z1572 27),Z6678,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2778 u38 38),(R Z7747 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4884 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1957 u104 104) u110 110),(R (R Z6988 u52 52) u116 116),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5591,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2273 108),Z7191,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3257⟩,⟨⟨(R u108 Z606 108),Z4432,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1501,(R Z6314 u99 99),Z1501,Z1501⟩,⟨Z2560,(R (R (R Z7518 u52 52) u82 82) u116 116),Z2560,Z2560⟩,Z3352⟩,⟨⟨Z787,Z4728,Z787,Z787⟩,⟨(R u24 Z1623 24),(R Z6750 u82 82),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2815,(R (R (R Z7793 u52 52) u99 99) u116 116),Z2815,Z2815⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1110 24),Z5041,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2102 121),(R Z7014 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3105⟩,⟨⟨Z481,Z4164,Z481,Z481⟩,⟨(R u27 Z1371 27),(R Z5998 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2388,(R Z7249 u104 104),Z2388,Z2388⟩,Z3274⟩,⟨⟨(R u46 (R u13 Z675 13) 46),Z4524,(R u46 (R u13 Z675 13) 46),(R u46 (R u13 Z675 13) 46)⟩,⟨Z1527,(R (R (R Z6388 u52 52) u82 82) u116 116),Z1527,Z1527⟩,⟨(R Z2616 u52 52),(R (R Z7541 u82 82) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3390⟩,⟨⟨(R Z824 u72 72),(R (R Z4765 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6802 u52 52) u82 82) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2867,(R (R Z7849 u52 52) u116 116),Z2867,Z2867⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z951 27),(R (R Z4804 u8 8) u72 72),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1787 u39 39),Z6877,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u121 Z2939 121)⟩,⟨⟨Z191,(R (R Z3979 u8 8) u72 72),Z191,Z191⟩,⟨Z1193,Z5326,Z1193,Z1193⟩,⟨(R Z2193 u44 44),(R (R (R Z7091 u52 52) u82 82) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u91 Z544 91),Z4292,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),Z6098,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,(R Z7401 u82 82),Z2435,Z2435⟩,Z3300⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4600,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1549,(R (R (R Z6587 u52 52) u99 99) u116 116),Z1549,Z1549⟩,⟨(R u101 Z2740 101),(R (R Z7728 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1006 24),(R (R Z4842 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1893 101),Z6936,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4028 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5412,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u108 Z2260 108),(R Z7144 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3219⟩,⟨⟨(R Z589 u44 44),Z4368,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1446,Z6194,Z1446,Z1446⟩,⟨(R u57 Z2490 57),(R Z7463 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3316⟩,⟨⟨Z757,Z4676,Z757,Z757⟩,⟨(R u91 Z1586 91),(R (R Z6693 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2794,(R (R Z7764 u52 52) u116 116),Z2794,Z2794⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R (R Z4888 u8 8) u72 72),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨Z2028,(R (R Z6997 u52 52) u116 116),Z2028,Z2028⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z5749,Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R (R Z7198 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3262⟩,⟨⟨(R u108 Z610 108),Z4456,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1506,(R (R Z6334 u52 52) u116 116),Z1506,Z1506⟩,⟨(R Z2565 u52 52),(R (R Z7523 u82 82) u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3359⟩,⟨⟨Z796,(R (R Z4740 u8 8) u72 72),Z796,Z796⟩,⟨Z1642,(R (R Z6760 u52 52) u116 116),Z1642,Z1642⟩,⟨(R Z2829 u39 39),(R (R (R Z7808 u52 52) u104 104) u116 116),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1115,Z5095,Z1115,Z1115⟩,⟨Z2117,(R (R Z7031 u52 52) u116 116),Z2117,Z2117⟩,(R u57 Z3118 57)⟩,⟨⟨Z496,Z4184,Z496,Z496⟩,⟨(R u91 Z1379 91),Z6018,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z7257 u99 99) u104 104),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3278⟩,⟨⟨(R u13 Z679 13),Z4539,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1533,Z6494,Z1533,Z1533⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z7545 u82 82) u104 104),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3420⟩,⟨⟨(R Z829 u72 72),(R (R Z4770 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1712,Z6829,Z1712,Z1712⟩,(R u24 Z2874 24),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3743,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z970 91),(R (R Z4809 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1822,Z6881,Z1822,Z1822⟩,(R u121 Z2943 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3991 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5352,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2203 108),(R (R Z7124 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3193⟩,⟨⟨(R u91 Z554 91),Z4308,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),Z6126,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,(R Z7408 u82 82),Z2443,Z2443⟩,Z3304⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨(R u27 Z1554 27),(R Z6598 u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2757,(R (R (R Z7737 u52 52) u99 99) u116 116),Z2757,Z2757⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3784,Z35,Z35⟩,⟨(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R Z4853 u8 8) u72 72),(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R (R Z1041 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1898 101),(R (R Z6950 u82 82) u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4040 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5431,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u108 Z2264 108),(R Z7150 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3236⟩,⟨⟨Z593,Z4388,Z593,Z593⟩,⟨(R u21 (R u13 Z1461 13) 21),(R (R Z6218 u52 52) u116 116),(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨(R u121 Z2519 121),(R Z7467 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3322⟩,⟨⟨Z768,Z4692,Z768,Z768⟩,⟨(R u91 Z1596 91),(R (R Z6700 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2802,(R (R Z7773 u99 99) u104 104),Z2802,Z2802⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1102 21),(R (R Z4898 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z7004 u99 99),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,Z3052⟩,⟨⟨Z462,Z4116,Z462,Z462⟩,⟨Z1352,Z5958,Z1352,Z1352⟩,⟨(R u46 Z2345 46),(R (R Z7206 u82 82) u99 99),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3266⟩,⟨⟨(R (R u13 (R Z640 u5 5) 13) u45 45),Z4472,(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R u13 (R Z640 u5 5) 13) u45 45)⟩,⟨Z1512,(R Z6358 u82 82),Z1512,Z1512⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7529 u82 82),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3376⟩,⟨⟨Z804,(R (R Z4753 u8 8) u72 72),Z804,Z804⟩,⟨Z1651,(R Z6785 u104 104),Z1651,Z1651⟩,⟨Z2841,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2841,Z2841⟩,Z3620⟩⟩,⟨⟨⟨Z149,Z3868,Z149,Z149⟩,⟨(R (R (R Z1144 u82 82) u85 85) u88 88),Z5163,(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨(R u46 Z2135 46),(R Z7044 u99 99),(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R u121 Z3137 121)⟩,⟨⟨Z504,Z4216,Z504,Z504⟩,⟨(R u91 Z1383 91),Z6058,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2414,(R Z7264 u99 99),Z2414,Z2414⟩,Z3282⟩,⟨⟨(R u46 Z684 46),Z4552,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1537,(R Z6534 u99 99),Z1537,Z1537⟩,⟨(R u37 Z2703 37),(R (R (R Z7562 u52 52) u82 82) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3434⟩,⟨⟨Z894,(R (R Z4787 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1734 u38 38),(R (R Z6844 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2887,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z4814 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1859 108),Z6900,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4004 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1202 24),Z5369,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2252 108),(R (R Z7133 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3202⟩,⟨⟨Z565,Z4328,Z565,Z565⟩,⟨(R u91 Z1423 91),(R Z6138 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2451 46),(R (R Z7449 u52 52) u116 116),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3308⟩,⟨⟨(R u13 Z728 13),Z4644,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨(R u27 Z1565 27),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2768,(R Z7743 u104 104),Z2768,Z2768⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3791,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1060 21),(R (R Z4867 u8 8) u72 72),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1904 101),(R Z6956 u82 82),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z349 u72 72),Z4060,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5490,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2268 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3245⟩,⟨⟨Z602,Z4412,Z602,Z602⟩,⟨(R Z1496 u77 77),Z6230,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2537,(R (R Z7484 u52 52) u116 116),Z2537,Z2537⟩,Z3337⟩,⟨⟨(R Z776 u77 77),Z4712,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u24 Z1614 24),Z6729,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2806,(R Z7789 u99 99),Z2806,Z2806⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3839,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1106 24),Z4937,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z2086 u45 45),(R Z7008 u99 99),(R Z2086 u45 45),(R Z2086 u45 45)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z472,Z4136,Z472,Z472⟩,⟨(R Z1357 u82 82),(R Z5974 u82 82),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),(R Z7213 u82 82),(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3270⟩,⟨⟨Z671,Z4500,Z671,Z671⟩,⟨Z1519,(R (R Z6372 u82 82) u104 104),Z1519,Z1519⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R (R Z7535 u52 52) u82 82) u99 99) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3384⟩,⟨⟨Z813,(R (R Z4759 u8 8) u72 72),Z813,Z813⟩,⟨(R Z1656 u88 88),(R Z6796 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2858,(R (R Z7843 u52 52) u116 116),Z2858,Z2858⟩,Z3637⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3880,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5208,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2152,Z7050,Z2152,Z2152⟩,(R u121 Z3149 121)⟩,⟨⟨Z509,Z4252,Z509,Z509⟩,⟨(R u91 Z1388 91),(R Z6072 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2426,(R Z7270 u104 104),Z2426,Z2426⟩,Z3291⟩,⟨⟨(R u46 Z689 46),Z4568,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1541,(R (R Z6553 u52 52) u116 116),Z1541,Z1541⟩,⟨(R u37 Z2714 37),(R (R Z7693 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3443⟩,⟨⟨Z904,(R (R Z4793 u8 8) u72 72),Z904,Z904⟩,⟨Z1760,(R Z6854 u99 99),Z1760,Z1760⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R (R Z4801 u8 8) u72 72),Z936,Z936⟩,⟨Z1774,(R (R Z6874 u52 52) u116 116),Z1774,Z1774⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z188 u72 72),(R (R Z3975 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1157 24),Z5320,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2170,(R (R Z7086 u82 82) u99 99),Z2170,Z2170⟩,(R u46 Z3168 46)⟩,⟨⟨(R u27 Z528 27),Z4276,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1395 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2432,(R (R Z7288 u52 52) u116 116),Z2432,Z2432⟩,Z3297⟩,⟨⟨Z711,Z4588,Z711,Z711⟩,⟨Z1546,(R (R Z6570 u99 99) u104 104),Z1546,Z1546⟩,⟨(R u101 Z2732 101),(R (R (R Z7708 u52 52) u104 104) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1000 24),(R (R Z4834 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1890 101),(R Z6909 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z297 u72 72),(R (R Z4020 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u24 Z1214 24),Z5378,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u108 Z2257 108),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3209 u110 110)⟩,⟨⟨Z582,Z4352,Z582,Z582⟩,⟨(R u91 Z1428 91),Z6174,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2471,(R (R (R Z7457 u52 52) u99 99) u116 116),Z2471,Z2471⟩,Z3313⟩,⟨⟨(R u13 Z739 13),Z4664,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u91 Z1580 91),Z6680,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2779 u38 38),(R (R Z7759 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z4885 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1998 101),(R Z6992 u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4084,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5634,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2274 108),Z7192,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3258⟩,⟨⟨(R u108 Z607 108),Z4436,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1502,(R Z6318 u104 104),Z1502,Z1502⟩,⟨Z2561,(R Z7519 u82 82),Z2561,Z2561⟩,Z3353⟩,⟨⟨Z789,Z4732,Z789,Z789⟩,⟨(R u24 Z1626 24),Z6754,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2817,(R Z7794 u99 99),Z2817,Z2817⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1111 24),Z5084,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u121 Z2106 121),(R Z7015 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3106 57)⟩,⟨⟨Z484,Z4168,Z484,Z484⟩,⟨(R u27 Z1372 27),(R Z6000 u104 104),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2389,Z7252,Z2389,Z2389⟩,Z3275⟩,⟨⟨(R u13 Z676 13),Z4528,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1528,(R Z6389 u82 82),Z1528,Z1528⟩,⟨(R Z2618 u52 52),(R (R (R (R Z7542 u52 52) u82 82) u104 104) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3412⟩,⟨⟨(R Z825 u72 72),(R (R Z4766 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6803 u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u24 Z2868 24),(R (R Z7850 u52 52) u116 116),(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),(R (R Z4806 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1788 u39 39),(R (R Z6878 u52 52) u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z192 u72 72),(R (R Z3980 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1194,Z5341,Z1194,Z1194⟩,⟨(R Z2194 u44 44),(R Z7092 u82 82),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3180⟩,⟨⟨(R u91 Z546 91),Z4296,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1400 27),Z6102,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2437 46),(R (R Z7402 u82 82) u99 99),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3301⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4604,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1551,(R (R (R Z6588 u52 52) u99 99) u116 116),Z1551,Z1551⟩,⟨Z2753,(R (R Z7729 u52 52) u116 116),Z2753,Z2753⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1036 u82 82) u88 88),(R (R Z4845 u8 8) u72 72),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u101 Z1894 101),(R Z6938 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4032 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5413,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u108 Z2261 108),(R Z7147 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3225⟩,⟨⟨(R Z590 u44 44),Z4372,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1447,(R Z6198 u99 99),Z1447,Z1447⟩,⟨(R u57 Z2493 57),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3317⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨(R u91 Z1590 91),(R (R Z6694 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2797,(R (R Z7765 u52 52) u116 116),Z2797,Z2797⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R (R Z4890 u8 8) u72 72),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R (R Z2032 u38 38) u39 39),Z6999,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z441 65),Z4107,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z5939 u52 52) u116 116),Z1330,Z1330⟩,⟨(R (R Z2325 u77 77) u110 110),Z7199,(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3263⟩,⟨⟨(R u108 Z611 108),Z4460,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1507,(R (R Z6336 u52 52) u116 116),Z1507,Z1507⟩,⟨Z2573,(R Z7526 u82 82),Z2573,Z2573⟩,Z3372⟩,⟨⟨(R Z799 u8 8),(R (R Z4744 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1644,Z6762,Z1644,Z1644⟩,⟨(R Z2830 u39 39),(R Z7810 u104 104),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,Z5098,Z1141,Z1141⟩,⟨(R u46 Z2122 46),(R (R Z7032 u52 52) u116 116),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u57 Z3123 57)⟩,⟨⟨Z497,Z4188,Z497,Z497⟩,⟨(R u91 Z1380 91),Z6021,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R (R Z7261 u52 52) u99 99) u116 116),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3279⟩,⟨⟨(R u46 (R u13 Z680 13) 46),Z4540,(R u46 (R u13 Z680 13) 46),(R u46 (R u13 Z680 13) 46)⟩,⟨Z1534,(R Z6498 u99 99),Z1534,Z1534⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R (R Z7557 u52 52) u82 82) u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3425⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4784 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1726,(R (R Z6835 u52 52) u116 116),Z1726,Z1726⟩,(R u24 Z2875 24),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3745,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),(R (R Z4810 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1825,(R Z6892 u99 99),Z1825,Z1825⟩,(R u121 Z2944 121)⟩,⟨⟨Z247,(R (R Z3992 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1198 u85 85) u88 88),Z5356,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2222 u99 99),Z7126,(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3195⟩,⟨⟨(R u91 Z557 91),Z4312,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),Z6130,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2444,(R (R Z7440 u52 52) u116 116),Z2444,Z2444⟩,Z3305⟩,⟨⟨(R u13 Z725 13),Z4624,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨(R u27 Z1558 27),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2758,(R Z7738 u99 99),Z2758,Z2758⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1044 21),(R (R Z4855 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1899 101),(R (R Z6951 u82 82) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z343,(R (R Z4044 u8 8) u72 72),Z343,Z343⟩,⟨Z1254,Z5441,Z1254,Z1254⟩,⟨(R u108 Z2265 108),(R Z7151 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3237⟩,⟨⟨(R u108 Z595 108),Z4396,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u21 (R u13 Z1467 13) 21),(R (R Z6220 u52 52) u116 116),(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u121 Z2523 121),(R (R Z7479 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3325⟩,⟨⟨Z770,Z4696,Z770,Z770⟩,⟨(R u91 Z1597 91),Z6712,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2803,(R (R Z7774 u99 99) u104 104),Z2803,Z2803⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨(R u21 Z1103 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R (R Z7005 u52 52) u99 99) u116 116),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z463,Z4120,Z463,Z463⟩,⟨(R Z1354 u82 82),Z5962,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u46 Z2348 46),(R (R Z7207 u82 82) u104 104),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3267⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u45 45),Z4476,(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R u13 (R Z642 u5 5) 13) u45 45)⟩,⟨Z1513,(R Z6362 u82 82),Z1513,Z1513⟩,⟨(R (R Z2590 u82 82) u116 116),(R Z7530 u82 82),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3378⟩,⟨⟨Z806,(R (R Z4755 u8 8) u72 72),Z806,Z806⟩,⟨(R Z1653 u88 88),(R (R Z6789 u52 52) u116 116),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2853,(R Z7815 u104 104),Z2853,Z2853⟩,Z3632⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,⟨(R (R Z1145 u85 85) u88 88),Z5193,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2141 u44 44),(R Z7045 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z506,Z4220,Z506,Z506⟩,⟨(R u91 Z1384 91),Z6062,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2418,(R Z7267 u104 104),Z2418,Z2418⟩,Z3283⟩,⟨⟨(R u46 Z686 46),Z4556,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1538,(R Z6535 u99 99),Z1538,Z1538⟩,⟨(R u37 Z2708 37),(R (R (R Z7563 u52 52) u82 82) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3437⟩,⟨⟨Z896,(R (R Z4788 u8 8) u72 72),Z896,Z896⟩,⟨(R Z1735 u38 38),Z6845,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z2907 u88 88) u116 116),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R (R Z4815 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6902,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4008 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u24 Z1206 24),Z5371,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2253 108),Z7134,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3205 u110 110)⟩,⟨⟨Z566,Z4336,Z566,Z566⟩,⟨(R u91 Z1424 91),(R (R Z6154 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2455,Z7450,Z2455,Z2455⟩,Z3309⟩,⟨⟨Z729,Z4648,Z729,Z729⟩,⟨(R u27 Z1566 27),(R Z6618 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2771,(R (R (R Z7744 u52 52) u104 104) u116 116),Z2771,Z2771⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3792,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4872 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1937 101),(R Z6957 u82 82),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z350 u72 72),Z4064,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5538,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2269 108),(R (R Z7168 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3246⟩,⟨⟨Z603,Z4416,Z603,Z603⟩,⟨(R (R Z1498 u77 77) u85 85),(R Z6294 u82 82),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2541,(R (R Z7485 u52 52) u116 116),Z2541,Z2541⟩,Z3339⟩,⟨⟨Z777,Z4716,Z777,Z777⟩,⟨(R u24 Z1620 24),Z6738,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2807,(R Z7790 u99 99),Z2807,Z2807⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3840,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1107 24),Z4975,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u121 Z2093 121),(R Z7011 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u108 Z3090 108)⟩,⟨⟨Z475,Z4140,Z475,Z475⟩,⟨(R Z1358 u82 82),Z5986,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),(R Z7239 u99 99),(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3271⟩,⟨⟨(R u13 Z672 13),Z4512,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1521,(R (R (R Z6385 u52 52) u82 82) u116 116),Z1521,Z1521⟩,⟨Z2594,(R (R Z7536 u82 82) u99 99),Z2594,Z2594⟩,Z3385⟩,⟨⟨Z815,(R (R Z4761 u8 8) u72 72),Z815,Z815⟩,⟨(R Z1657 u88 88),(R (R Z6797 u82 82) u99 99),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2859,(R (R Z7844 u52 52) u116 116),Z2859,Z2859⟩,Z3639⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3881,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5314,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u108 Z2157 108),(R (R Z7078 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z510,Z4256,Z510,Z510⟩,⟨(R u91 Z1389 91),Z6082,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R (R Z7283 u52 52) u116 116),Z2427,Z2427⟩,Z3292⟩,⟨⟨(R u46 Z690 46),Z4572,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1542,(R (R Z6554 u52 52) u116 116),Z1542,Z1542⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7695,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3445⟩,⟨⟨Z905,(R (R Z4795 u8 8) u72 72),Z905,Z905⟩,⟨Z1761,(R Z6858 u104 104),Z1761,Z1761⟩,(R u57 Z2917 57),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),(R (R Z4802 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1785,Z6875,Z1785,Z1785⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z189 u72 72),(R (R Z3976 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1158 24),Z5323,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2181,(R (R Z7087 u82 82) u104 104),Z2181,Z2181⟩,(R u46 Z3172 46)⟩,⟨⟨(R u27 Z531 27),Z4280,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z6090,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2433,(R (R Z7289 u52 52) u116 116),Z2433,Z2433⟩,Z3298⟩,⟨⟨Z714,Z4592,Z714,Z714⟩,⟨Z1547,(R Z6582 u99 99),Z1547,Z1547⟩,⟨(R u101 Z2734 101),(R (R Z7723 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1001 24),(R (R Z4836 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1891 101),(R (R Z6913 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z298,(R (R Z4022 u8 8) u72 72),Z298,Z298⟩,⟨(R u24 Z1216 24),Z5379,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u108 Z2258 108),(R Z7142 u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3210 u110 110)⟩,⟨⟨(R Z587 u44 44),Z4360,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1429 91),(R Z6178 u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2480 108),(R Z7459 u99 99),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3314⟩,⟨⟨Z749,Z4668,Z749,Z749⟩,⟨(R u91 Z1584 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2790,Z7760,Z2790,Z2790⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u21 Z1096 21) 24),(R (R Z4886 u8 8) u72 72),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u101 Z1999 101),(R Z6993 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u1 Z415 1),Z4088,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,Z5637,Z1307,Z1307⟩,⟨(R u108 Z2275 108),(R Z7193 u99 99),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3259⟩,⟨⟨Z608,Z4444,Z608,Z608⟩,⟨Z1504,(R Z6320 u104 104),Z1504,Z1504⟩,⟨(R Z2562 u52 52),(R Z7520 u82 82),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3355⟩,⟨⟨Z790,(R (R Z4733 u8 8) u72 72),Z790,Z790⟩,⟨Z1629,(R Z6756 u104 104),Z1629,Z1629⟩,⟨Z2819,(R Z7795 u99 99),Z2819,Z2819⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,Z5089,Z1112,Z1112⟩,⟨(R u121 Z2109 121),(R (R Z7027 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3110 57)⟩,⟨⟨Z486,Z4175,Z486,Z486⟩,⟨(R u27 Z1377 27),(R (R Z6014 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,(R (R Z7253 u52 52) u116 116),Z2392,Z2392⟩,Z3276⟩,⟨⟨(R u13 Z677 13),Z4532,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1529,(R Z6390 u82 82),Z1529,Z1529⟩,⟨(R Z2619 u52 52),(R (R Z7543 u82 82) u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3415⟩,⟨⟨Z826,(R (R Z4767 u8 8) u72 72),Z826,Z826⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6804 u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u24 Z2869 24),(R (R Z7851 u52 52) u116 116),(R u24 Z2869 24),(R u24 Z2869 24)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3724,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z964 91),(R (R Z4807 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1818,(R (R Z6879 u52 52) u116 116),Z1818,Z1818⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z193 u72 72),(R (R Z3984 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5342,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2195 u44 44),Z7118,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3186⟩,⟨⟨(R u91 Z548 91),Z4300,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),Z6110,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2438 46),(R (R Z7403 u82 82) u104 104),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3302⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4608,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1552,(R Z6590 u99 99),Z1552,Z1552⟩,⟨Z2754,(R (R Z7733 u99 99) u104 104),Z2754,Z2754⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R Z4849 u8 8) u72 72),(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R (R Z1037 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1895 101),(R (R Z6942 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4035 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5414,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u108 Z2262 108),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3233⟩,⟨⟨(R Z591 u44 44),Z4380,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u13 Z1450 13),(R Z6202 u104 104),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R u57 Z2499 57),(R Z7465 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3319⟩,⟨⟨Z759,Z4684,Z759,Z759⟩,⟨(R u91 Z1591 91),(R (R Z6696 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2800,(R (R Z7771 u99 99) u104 104),Z2800,Z2800⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1100 21),(R (R Z4894 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z7000,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z455 u77 77),Z4108,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1331,Z5943,Z1331,Z1331⟩,⟨(R u46 Z2341 46),(R Z7204 u82 82),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3264⟩,⟨⟨Z612,Z4464,Z612,Z612⟩,⟨Z1510,Z6338,Z1510,Z1510⟩,⟨Z2584,(R (R (R Z7527 u52 52) u82 82) u116 116),Z2584,Z2584⟩,Z3373⟩,⟨⟨(R Z801 u8 8),(R (R Z4747 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1645,(R Z6779 u82 82),Z1645,Z1645⟩,⟨Z2837,(R (R (R Z7812 u52 52) u104 104) u116 116),Z2837,Z2837⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z5100,(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨(R u46 Z2124 46),(R (R Z7033 u52 52) u116 116),(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u121 Z3132 121)⟩,⟨⟨Z498,Z4204,Z498,Z498⟩,⟨(R u91 Z1381 91),Z6023,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z7262 u99 99),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3280⟩,⟨⟨(R u46 (R u13 Z681 13) 46),Z4544,(R u46 (R u13 Z681 13) 46),(R u46 (R u13 Z681 13) 46)⟩,⟨Z1535,(R (R Z6518 u52 52) u116 116),Z1535,Z1535⟩,⟨(R Z2646 u99 99),(R Z7559 u82 82),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3432⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z4785 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1732,Z6837,Z1732,Z1732⟩,(R u24 Z2879 24),Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z973 91),(R (R Z4811 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1831,(R Z6893 u104 104),Z1831,Z1831⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z3996 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1199 u88 88),Z5359,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2250 108),(R Z7128 u99 99),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3197⟩,⟨⟨(R u91 Z558 91),Z4316,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),(R Z6134 u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2449 46),(R Z7444 u99 99),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3306⟩,⟨⟨(R u13 Z726 13),Z4628,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨(R u27 Z1559 27),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2762,(R Z7739 u99 99),Z2762,Z2762⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1051 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1901 101),(R Z6954 u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z347 u72 72),(R (R Z4048 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5452,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2266 108),(R (R Z7163 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3239⟩,⟨⟨(R u108 Z598 108),Z4400,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1494 u77 77) u85 85),Z6222,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u121 Z2529 121),Z7482,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3326⟩,⟨⟨(R Z771 u77 77),Z4700,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u91 Z1598 91),(R Z6717 u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2804,(R (R Z7775 u99 99) u104 104),Z2804,Z2804⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3835,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1104 21),(R (R Z4900 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u57 Z2067 57),(R Z7006 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3074 u52 52)⟩,⟨⟨Z469,Z4124,Z469,Z469⟩,⟨(R Z1355 u82 82),Z5963,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R (R (R Z7211 u52 52) u82 82) u116 116),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3268⟩,⟨⟨(R (R u13 (R Z643 u5 5) 13) u45 45),Z4480,(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R u13 (R Z643 u5 5) 13) u45 45)⟩,⟨Z1516,(R (R Z6366 u82 82) u99 99),Z1516,Z1516⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R (R Z7531 u82 82) u99 99) u104 104),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3380⟩,⟨⟨Z807,(R (R Z4756 u8 8) u72 72),Z807,Z807⟩,⟨(R Z1654 u88 88),Z6791,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2855,(R Z7816 u104 104),Z2855,Z2855⟩,Z3633⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3875,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1147 u82 82) u88 88),Z5198,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R u108 Z2145 108),Z7048,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z507,Z4228,Z507,Z507⟩,⟨(R u91 Z1385 91),(R Z6066 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2421,(R (R (R Z7268 u52 52) u104 104) u116 116),Z2421,Z2421⟩,Z3284⟩,⟨⟨(R u46 Z687 46),Z4560,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1539,(R Z6538 u104 104),Z1539,Z1539⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7564 u82 82),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3439⟩,⟨⟨Z898,(R (R Z4789 u8 8) u72 72),Z898,Z898⟩,⟨(R Z1737 u38 38),Z6846,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R (R Z4822 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1883 37),Z6906,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z294 u72 72),(R (R Z4010 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1208 24),Z5373,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u108 Z2254 108),Z7135,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3206⟩,⟨⟨Z570,Z4340,Z570,Z570⟩,⟨(R u91 Z1425 91),(R (R Z6156 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2460 u44 44),Z7451,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3310⟩,⟨⟨Z731,Z4652,Z731,Z731⟩,⟨(R u27 Z1570 27),(R Z6622 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2776 u38 38),(R Z7745 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4879 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1938 101),(R Z6958 u82 82),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z352,Z4068,Z352,Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5568,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2271 108),(R (R Z7169 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3247⟩,⟨⟨(R u108 Z604 108),Z4424,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1499 u77 77) u85 85),Z6310,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2551,(R Z7512 u82 82),Z2551,Z2551⟩,Z3341⟩,⟨⟨Z783,Z4720,Z783,Z783⟩,⟨(R u24 Z1621 24),(R (R Z6744 u52 52) u116 116),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2811,(R (R (R Z7791 u52 52) u99 99) u116 116),Z2811,Z2811⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3841,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1108 24),Z5037,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2096 121),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u108 Z3097 108)⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,⟨(R u27 Z1363 27),Z5990,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z7244 u52 52) u116 116),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3272⟩,⟨⟨(R u13 Z673 13),Z4516,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1524,(R (R (R Z6386 u52 52) u82 82) u116 116),Z1524,Z1524⟩,⟨Z2606,(R (R Z7537 u82 82) u99 99),Z2606,Z2606⟩,Z3386⟩,⟨⟨Z819,(R (R Z4762 u8 8) u72 72),Z819,Z819⟩,⟨(R Z1658 u88 88),(R (R Z6798 u82 82) u104 104),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2862,(R (R Z7845 u52 52) u116 116),Z2862,Z2862⟩,Z3641⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3882,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5315,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u108 Z2158 108),Z7081,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3155⟩,⟨⟨Z511,Z4260,Z511,Z511⟩,⟨(R u91 Z1390 91),(R (R Z6085 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,Z7284,Z2429,Z2429⟩,Z3293⟩,⟨⟨(R u46 Z691 46),Z4576,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1543,(R (R Z6555 u52 52) u116 116),Z1543,Z1543⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R (R Z7701 u52 52) u99 99) u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3446⟩,⟨⟨Z906,(R (R Z4797 u8 8) u72 72),Z906,Z906⟩,⟨Z1762,(R (R (R Z6859 u52 52) u104 104) u116 116),Z1762,Z1762⟩,(R u57 Z2929 57),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z945 27),(R (R Z4803 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1786 u39 39),Z6876,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z190 u72 72),(R (R Z3978 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1164 21),Z5325,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2188,(R Z7090 u82 82),Z2188,Z2188⟩,(R u46 Z3174 46)⟩,⟨⟨Z534,Z4288,Z534,Z534⟩,⟨(R u27 Z1398 27),Z6094,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2434,Z7291,Z2434,Z2434⟩,Z3299⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4596,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1548,(R (R (R Z6586 u52 52) u99 99) u116 116),Z1548,Z1548⟩,⟨(R u101 Z2738 101),(R (R Z7727 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,(R (R Z4838 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u101 Z1892 101),Z6935,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z300,(R (R Z4024 u8 8) u72 72),Z300,Z300⟩,⟨(R u24 Z1219 24),Z5399,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 Z2259 108),(R Z7143 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3211⟩,⟨⟨(R Z588 u44 44),Z4364,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1430 91),Z6190,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z7460 u99 99),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3315⟩,⟨⟨Z755,Z4672,Z755,Z755⟩,⟨(R u91 Z1585 91),(R (R Z6692 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2792,(R (R Z7763 u52 52) u116 116),Z2792,Z2792⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),(R (R Z4887 u8 8) u72 72),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u101 Z2000 101),Z6996,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4096,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1324,Z5734,Z1324,Z1324⟩,⟨(R u101 Z2313 101),(R Z7194 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3260⟩,⟨⟨(R u108 Z609 108),Z4448,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1505,Z6332,Z1505,Z1505⟩,⟨(R Z2563 u52 52),(R (R Z7522 u82 82) u99 99),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3357⟩,⟨⟨Z793,(R (R Z4735 u8 8) u72 72),Z793,Z793⟩,⟨Z1635,Z6759,Z1635,Z1635⟩,⟨Z2824,(R Z7796 u99 99),Z2824,Z2824⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5090,Z1114,Z1114⟩,⟨Z2112,Z7029,Z2112,Z2112⟩,(R u57 Z3112 57)⟩,⟨⟨Z492,Z4180,Z492,Z492⟩,⟨(R u91 Z1378 91),(R (R Z6016 u52 52) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2401,Z7254,Z2401,Z2401⟩,Z3277⟩,⟨⟨(R u46 (R u13 Z678 13) 46),Z4536,(R u46 (R u13 Z678 13) 46),(R u46 (R u13 Z678 13) 46)⟩,⟨Z1530,(R Z6391 u82 82),Z1530,Z1530⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z7544 u82 82) u104 104),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3417⟩,⟨⟨(R Z828 u72 72),(R (R Z4768 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6805 u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2873,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3742,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),(R (R Z4808 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1819,(R (R Z6880 u52 52) u116 116),Z1819,Z1819⟩,(R u121 Z2942 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3988 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5348,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2197 108),(R Z7119 u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3188⟩,⟨⟨(R u91 Z550 91),Z4304,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),(R Z6114 u82 82),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2439 46),(R (R (R Z7407 u52 52) u82 82) u116 116),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3303⟩,⟨⟨(R Z723 u110 110),Z4616,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1553,(R Z6592 u99 99),Z1553,Z1553⟩,⟨Z2755,(R Z7736 u99 99),Z2755,Z2755⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1038 u82 82) u88 88) u116 116),(R (R Z4852 u8 8) u72 72),(R (R (R Z1038 u82 82) u88 88) u116 116),(R (R (R Z1038 u82 82) u88 88) u116 116)⟩,⟨(R u101 Z1896 101),Z6945,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4036 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5427,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 Z2263 108),(R Z7149 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3234⟩,⟨⟨Z592,Z4384,Z592,Z592⟩,⟨(R u21 (R u13 Z1455 13) 21),(R Z6204 u104 104),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u121 Z2516 121),(R Z7466 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3321⟩,⟨⟨Z760,Z4688,Z760,Z760⟩,⟨(R u91 Z1592 91),(R (R Z6698 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2801,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),Z2801,Z2801⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1101 21),(R (R Z4896 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R Z7001 u99 99) u104 104),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z459,Z4112,Z459,Z459⟩,⟨Z1345,Z5954,Z1345,Z1345⟩,⟨(R u46 Z2342 46),(R Z7205 u82 82),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3265⟩,⟨⟨(R u13 Z621 13),Z4468,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1511,Z6340,Z1511,Z1511⟩,⟨(R Z2588 u116 116),(R Z7528 u82 82),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3375⟩,⟨⟨(R Z803 u8 8),(R (R Z4752 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1648,Z6783,Z1648,Z1648⟩,⟨Z2839,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2839,Z2839⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R (R (R Z1143 u82 82) u85 85) u88 88),Z5153,(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨(R u46 Z2134 46),(R Z7039 u82 82),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u121 Z3136 121)⟩,⟨⟨Z501,Z4212,Z501,Z501⟩,⟨(R u91 Z1382 91),Z6044,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2412,(R Z7263 u99 99),Z2412,Z2412⟩,Z3281⟩,⟨⟨Z682,Z4548,Z682,Z682⟩,⟨Z1536,(R Z6533 u99 99),Z1536,Z1536⟩,⟨Z2700,(R (R (R Z7561 u52 52) u82 82) u116 116),Z2700,Z2700⟩,Z3433⟩,⟨⟨Z887,(R (R Z4786 u8 8) u72 72),Z887,Z887⟩,⟨(R Z1733 u38 38),Z6843,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R Z2880 u52 52),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),(R (R Z4812 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6897 u52 52) u116 116),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z2946⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4000 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1200 u85 85),Z5363,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2251 108),(R Z7129 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3199⟩,⟨⟨Z560,Z4320,Z560,Z560⟩,⟨(R u91 Z1422 91),(R Z6136 u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2450 46),(R Z7445 u104 104),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3307⟩,⟨⟨(R u13 Z727 13),Z4636,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨(R u27 Z1560 27),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2764,(R Z7740 u99 99),Z2764,Z2764⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1057 21),(R (R Z4864 u8 8) u72 72),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1903 101),(R (R (R Z6955 u52 52) u82 82) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z348 u72 72),Z4052,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5477,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2267 108),Z7164,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3240⟩,⟨⟨(R u108 Z600 108),Z4408,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1495 u85 85),Z6224,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2532 121),(R (R Z7483 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3327⟩,⟨⟨(R Z773 u77 77),Z4704,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1606,(R (R Z6727 u52 52) u116 116),Z1606,Z1606⟩,⟨Z2805,(R (R (R Z7787 u52 52) u99 99) u116 116),Z2805,Z2805⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3837,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1105 21),Z4906,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u57 Z2074 57),(R Z7007 u99 99),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z471,Z4132,Z471,Z471⟩,⟨Z1356,Z5970,Z1356,Z1356⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),(R Z7212 u82 82),(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3269⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),Z4492,(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨Z1518,(R (R Z6370 u82 82) u104 104),Z1518,Z1518⟩,⟨(R Z2592 u82 82),(R (R Z7534 u82 82) u99 99),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3382⟩,⟨⟨Z809,(R (R Z4757 u8 8) u72 72),Z809,Z809⟩,⟨Z1655,(R Z6795 u82 82),Z1655,Z1655⟩,⟨Z2856,(R Z7817 u104 104),Z2856,Z2856⟩,Z3635⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3876,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1148,Z5204,Z1148,Z1148⟩,⟨(R u108 Z2147 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z508,Z4232,Z508,Z508⟩,⟨(R u91 Z1387 91),(R Z6070 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2424,(R Z7269 u104 104),Z2424,Z2424⟩,Z3289⟩,⟨⟨Z688,Z4564,Z688,Z688⟩,⟨Z1540,(R Z6540 u104 104),Z1540,Z1540⟩,⟨(R u37 Z2712 37),(R Z7688 u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3441⟩,⟨⟨Z901,(R (R Z4792 u8 8) u72 72),Z901,Z901⟩,⟨Z1759,(R (R (R Z6852 u52 52) u99 99) u116 116),Z1759,Z1759⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3757,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z990 24),(R (R Z4826 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45),Z6907,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z295 u72 72),(R (R Z4012 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u24 Z1210 24),Z5375,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u108 Z2255 108),(R (R Z7137 u99 99) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3207 u110 110)⟩,⟨⟨Z576,Z4344,Z576,Z576⟩,⟨(R u91 Z1426 91),Z6158,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2467 108),Z7452,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3311⟩,⟨⟨Z733,Z4656,Z733,Z733⟩,⟨(R u27 Z1571 27),(R (R Z6676 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2777 u38 38),(R Z7746 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4883 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1941 101),(R Z6983 u99 99),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5583,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2272 108),Z7171,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3251⟩,⟨⟨Z605,Z4428,Z605,Z605⟩,⟨Z1500,Z6312,Z1500,Z1500⟩,⟨Z2558,(R (R Z7513 u82 82) u99 99),Z2558,Z2558⟩,Z3351⟩,⟨⟨Z784,Z4724,Z784,Z784⟩,⟨Z1622,Z6745,Z1622,Z1622⟩,⟨Z2813,(R (R (R Z7792 u52 52) u99 99) u116 116),Z2813,Z2813⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1109 24),Z5039,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u121 Z2100 121),(R Z7013 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3100 u116 116)⟩,⟨⟨Z480,Z4160,Z480,Z480⟩,⟨(R u27 Z1365 27),(R Z5994 u99 99),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2382,Z7246,Z2382,Z2382⟩,Z3273⟩,⟨⟨(R u13 Z674 13),Z4520,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1526,(R (R (R Z6387 u52 52) u82 82) u116 116),Z1526,Z1526⟩,⟨Z2613,(R (R Z7538 u82 82) u99 99),Z2613,Z2613⟩,Z3388⟩,⟨⟨Z822,(R (R Z4764 u8 8) u72 72),Z822,Z822⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6801 u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u24 Z2863 24),Z7847,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3642⟩⟩,⟨⟨⟨Z177,Z3883,Z177,Z177⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5316,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u108 Z2159 108),(R Z7084 u82 82),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3158⟩,⟨⟨(R u27 Z518 27),Z4264,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),(R (R Z6086 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,Z7285,Z2430,Z2430⟩,Z3294⟩,⟨⟨Z708,Z4580,Z708,Z708⟩,⟨Z1544,(R (R Z6556 u52 52) u116 116),Z1544,Z1544⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7702 u99 99),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3447⟩,⟨⟨Z908,(R (R Z4799 u8 8) u72 72),Z908,Z908⟩,⟨Z1763,(R Z6861 u104 104),Z1763,Z1763⟩,(R u121 Z2930 121),Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26263 ok26263)
