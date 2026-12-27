import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 1135024766928781398) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925339) (lf 98415820718094) (lf 1925339) (lf 1925339)) (node (lf 2056403) (lf 8117306070738196004896) (lf 2056403) (lf 2056403))) (node (node (lf 7379454317793767399556) (lf 1134990678310223896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12953460911) (lf 1008911879311720512) (lf 12953460911) (lf 12953460911)) (node (lf 15101255833) (lf 135804584968272) (lf 15101255833) (lf 15101255833)) (node (lf 139105067180253) (lf 107764756545596) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 828750302635278472) (lf 954870334661230632) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 1116994972639232058) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 990866693402886152) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326223) (lf 129749620490310) (lf 3326223) (lf 3326223))) (node (node (lf 106113677910173) (lf 1026927929907249210) (lf 106113677910173) (lf 106113677910173)) (node (lf 96716463925156082222497824) (lf 9371954901322555981888) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13208400242012120989734) (lf 120952453644300) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3195211))) (node (node (node (lf 1597579) (lf 107214464483380) (lf 1597579) (lf 1597579)) (node (lf 101716705222821) (lf 1117018065000661092) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989263) (lf 11006271524) (lf 6375989263) (lf 6375989263)) (node (lf 16712114405) (lf 8707745996286051516448) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842271574581174410) (lf 109964250284104) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1482805) (lf 1144050654458658936) (lf 1482805) (lf 1482805)) (node (lf 1117010369560772760) (lf 74772159496200) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70927023595583) (lf 15972810822) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 121508719763613) (lf 878300895061114926) (lf 121508719763613) (lf 121508719763613)) (node (lf 4094124085) (lf 1008923974744932438) (lf 4094124085) (lf 4094124085)) (node (lf 70925010329633) (lf 846761396367736844) (lf 70925010329633) (lf 70925010329633)) (lf 3326241)) (node (node (lf 123708011454617) (lf 1026926277485690944) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194036617376) (lf 9372063005305799114848) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1117019166727536808) (lf 1071986461069115404) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 126453502009446) (lf 13221568645) (lf 13221568645)) (node (lf 4093943821) (lf 85772108693528) (lf 4093943821) (lf 4093943821)) (node (lf 8043744303020015894674) (lf 1466438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 8117360116132747804708) (lf 2023639) (lf 2023639))) (node (node (lf 5704458259) (lf 756691608145297438) (lf 5704458259) (lf 5704458259)) (node (lf 1515687) (lf 864778000343236638) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 7231862342004387381256) (lf 14832853147) (lf 14832853147)) (node (lf 70927023611969) (lf 882802288686039088) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 52228882882575) (lf 1116999921649516590) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971869) (lf 1144052854287220860) (lf 139100905971869) (lf 139100905971869)) (node (lf 8634112179769926238370) (lf 90164651393036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473717)) (node (node (lf 3557105701) (lf 1026930679290298440) (lf 3557105701) (lf 3557105701)) (node (lf 8412670172895966150788) (lf 78068748238860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1135037413930598604) (lf 129751902421006) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3457383))) (node (node (node (lf 40134926082057) (lf 810731505138958360) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221903) (lf 900806796556959774) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 882808889044140092) (lf 1761367) (lf 1761367)) (node (lf 17114833147) (lf 990882084149657636) (lf 17114833147) (lf 17114833147))) (node (node (lf 1253401) (lf 1116979578335592478) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 837765198671986734) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 8117360100739585015816) (lf 123709890928797) (lf 123709890928797)) (node (lf 3514795) (lf 882808889648119868) (lf 3514795) (lf 3514795))) (node (node (lf 7010483411371519295630) (lf 1026927929504596020) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 9372062974519473537064) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 1048588) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 2751782947) (lf 1035944471856726100) (lf 2751782947) (lf 2751782947)) (node (lf 13490495625) (lf 16576462860) (lf 13490495625) (lf 13490495625)) (node (lf 1007733) (lf 8191345238716696985614) (lf 1007733) (lf 1007733)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572548526104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 1026943873429831776) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832738501) (lf 98415821193230) (lf 14832738501) (lf 14832738501)) (node (lf 2007157) (lf 10737991712) (lf 2007157) (lf 2007157))) (node (node (lf 1171595) (lf 86871888715806) (lf 1171595) (lf 1171595)) (node (lf 11879653521) (lf 1008916277358231624) (lf 11879653521) (lf 11879653521)) (node (lf 16711950549) (lf 999920075568562268) (lf 16711950549) (lf 16711950549)) (node (lf 139104664527037) (lf 129754989428796) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10404368998033136959498) (lf 1008913530189774888) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94905178124558541550665754) (lf 963875883843240000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194702) (lf 738668406630367244) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3375385) (lf 1071978764487606342) (lf 3375385) (lf 3375385))) (node (node (lf 123705863954585) (lf 1135009370007896122) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268019740704) (lf 8412670170690432434248) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1108016365720846502) (lf 8590508044) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 107215269789760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1117019160754192486) (lf 12416524453) (lf 12416524453)) (node (lf 16040714383) (lf 98417297113124) (lf 16040714383) (lf 16040714383)) (node (lf 16980549845) (lf 103365099356196) (lf 16980549845) (lf 16980549845))) (node (node (lf 97317584773263) (lf 117660831678550) (lf 97317584773263) (lf 97317584773263)) (node (lf 846777897163571364) (lf 1134992878205894680) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376104027) (lf 1071931485486940168) (lf 6376104027) (lf 6376104027)) (node (lf 115457101795695841518534718) (lf 15838576720) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990895282853224602) (lf 878307492130979886) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311925) (lf 1026943870812586080) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010214945) (lf 990876586591076364) (lf 70925010214945) (lf 70925010214945)) (lf 3408169)) (node (node (lf 8265006124671624773784) (lf 1116998270033264704) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1614019) (lf 98415417589768) (lf 1614019) (lf 1614019)) (node (lf 13355992209000642732130) (lf 87970459942926) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3277149))) (node (node (node (lf 1006706695) (lf 136352529252472) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 98966516662324) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 974928) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693419988264583224) (lf 846766894597242916) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1243039680132481042) (lf 878300893987373086) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 1466535) (lf 1134993977985957918) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 8781388844198808289288) (lf 14698569883) (lf 14698569883)) (node (lf 70926620958785) (lf 96762392526896) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88521357615247) (lf 837768496066019380) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135012671898730652) (lf 7379535391378320605224) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 64328745918533) (lf 1062939679260966924) (lf 64328745918533) (lf 64328745918533)) (lf 3424567)) (node (node (lf 99517145063587) (lf 1117002671837872200) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 98416625664012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538450182222) (lf 792711604440793102) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 878307490654584856) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176731410598) (lf 900812294115098664) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12618104422856248672278) (lf 107764152664132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114816699) (lf 90168544067620) (lf 17114816699) (lf 17114816699))) (node (node (lf 2214797321) (lf 1144021518340046878) (lf 2214797321) (lf 2214797321)) (node (lf 8120705081) (lf 1026916383021891630) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 8781496930589865377800) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211529) (lf 107760730030148) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843072142) (lf 1116999922052169780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 9371846805035894243374) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 990888681219162124) (lf 16443547813) (lf 16443547813)) (lf 3227973)) (node (node (lf 6912598055) (lf 1135023663659057236) (lf 6912598055) (lf 6912598055)) (node (lf 12175328519692063621130) (lf 120954265763852) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1007699) (lf 10335420442) (lf 1007699) (lf 1007699)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 86871083409438) (lf 1335429) (lf 1335429)) (node (lf 10920724715757726105608) (lf 1117015865977405536) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436465223) (lf 98416626024474) (lf 5436465223) (lf 5436465223)) (node (lf 8121131061) (lf 129753110380576) (lf 8121131061) (lf 8121131061))) (node (node (lf 25840603750407) (lf 95667981738030) (lf 25840603750407) (lf 25840603750407)) (node (lf 434227) (lf 1144031962760986710) (lf 434227) (lf 434227)) (node (lf 16711852185) (lf 693629111150673928) (lf 16711852185) (lf 16711852185)) (node (lf 1139548161054703804) (lf 120959433146436) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6862900449933387776138) (lf 1035935127954047016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261234) (lf 1008916278163537992) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918370892693662) (lf 78070023307276) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162395) (lf 1071977664975962192) (lf 3162395) (lf 3162395))) (node (node (lf 88521223381137) (lf 900825487919087680) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691323553) (lf 9298167929425630068808) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892521) (lf 130849266335756) (lf 1892521) (lf 1892521)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 116557897359444) (lf 2483101701) (lf 2483101701)) (node (lf 12416524425) (lf 1144040758518464614) (lf 12416524425) (lf 12416524425)) (node (lf 184724396580942) (lf 1112511164757819428) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443416757) (lf 120957285662756) (lf 16443416757) (lf 16443416757))) (node (node (lf 96767761850510) (lf 125357413072996) (lf 96767761850510) (lf 96767761850510)) (node (lf 1098981675319574692) (lf 9298023787849274884120) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8255168603) (lf 8707502788712033533960) (lf 8255168603) (lf 8255168603)) (node (lf 1148555360443678910) (lf 129757136912476) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18144022454295) (lf 963865987097739310) (lf 18144022454295) (lf 18144022454295)) (node (lf 106115557187765) (lf 1144037461124431968) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101304993) (lf 792721498568917004) (lf 15101304993) (lf 15101304993)) (lf 3522857)) (node (node (lf 10699552943005363372067) (lf 1144019867797536832) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 55531042054213) (lf 806234502379896840) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943843) (lf 738668409583337486) (lf 16040943843) (lf 16040943843)) (lf 3514795))) (node (node (node (lf 4764917767) (lf 139651064135806) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060943) (lf 116558702706772) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804051) (lf 14899634270) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 882795692287361060) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 900806796221415454) (lf 5838675991) (lf 5838675991)) (node (lf 2023615) (lf 864783497901375528) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 9127378952) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14167680481138641207360) (lf 1062946276331094064) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 105014166282383) (lf 900827139937992756) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592303) (lf 9371810772940340330536) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382426148) (lf 12616957964) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3359035)) (node (node (lf 125906229436549) (lf 1144024265844047944) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 135800692178956) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718383) (lf 7231970431693979353102) (lf 17114718383) (lf 17114718383)) (lf 3342701))) (node (node (node (lf 110511187435657) (lf 954870333587488792) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450033) (lf 1144006673993547816) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 12013142086) (lf 14967038103) (lf 14967038103)) (node (lf 70926889558125) (lf 103365904662576) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345598984) (lf 878300894658461736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526453) (lf 1144009973333737518) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 74772159971336) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195149) (lf 107760730112068) (lf 3195149) (lf 3195149))) (node (node (lf 53328528793625) (lf 1144021519816441908) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 9371846811632964010042) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 1062952873400696844) (lf 134705543946405) (lf 134705543946405)) (lf 3211591)) (node (node (lf 15503532199) (lf 1008923973604081750) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 122053777408012) (lf 1925325) (lf 1925325)) (node (lf 2056437) (lf 8191147086930162090010) (lf 2056437) (lf 2056437)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 107213659177000) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 1144037463741677664) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989319) (lf 16577200160) (lf 6375989319) (lf 6375989319)) (node (lf 7852564565) (lf 792721500716531744) (lf 7852564565) (lf 7852564565))) (node (node (lf 96217938927759) (lf 107214867234874) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482931) (lf 1144037460319125600) (lf 1482931) (lf 1482931)) (node (lf 16711753881) (lf 792708304429219848) (lf 16711753881) (lf 16711753881)) (node (lf 2089087) (lf 655430) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539877081226) (lf 1135014319756378152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 1008922875233304660) (lf 1548349) (lf 1548349)) (node (lf 70925010329693) (lf 1071934784021839884) (lf 70925010329693) (lf 70925010329693)) (node (lf 3440927) (lf 999920072146010204) (lf 3440927) (lf 3440927))) (node (node (lf 123705863938193) (lf 963875882702389312) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 9372062992111659581512) (lf 106115288670369) (lf 106115288670369)) (node (lf 16711983273) (lf 120954869743628) (lf 16711983273) (lf 16711983273)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 123154967126112) (lf 4630618117) (lf 4630618117)) (node (lf 7315267621) (lf 1144050654123114616) (lf 7315267621) (lf 7315267621)) (node (lf 6107619411) (lf 12616958003) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 6936768495413189017636) (lf 974935) (lf 974935))) (node (node (lf 221203) (lf 138548935221372) (lf 221203) (lf 221203)) (node (lf 516119) (lf 9371954879332323426328) (lf 516119) (lf 516119)) (node (lf 104576584825608357357961242) (lf 8707583853505326350344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70927023841377) (lf 130856782774366) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 34636831121423) (lf 1026927929101942830) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021021) (lf 1144039660147687524) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778806307) (lf 11006148620) (lf 6778806307) (lf 6778806307)) (lf 3457327)) (node (node (lf 1351717) (lf 963880284506996808) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 74771488727048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389501029) (lf 107761669537806) (lf 8389501029) (lf 8389501029)) (lf 3539301))) (node (node (node (lf 11208302727) (lf 756688309610414104) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567662002214) (lf 126454307356774) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 15973376110) (lf 16443482325) (lf 16443482325)) (node (lf 8389615675) (lf 990882084149575716) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546515) (lf 963877533244899358) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 1026913084487008296) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1567320846489067604) (lf 129751499767816) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 3326211) (lf 8781641067768174051376) (lf 3326211) (lf 3326211))) (node (node (lf 105014032031887) (lf 963877534721294388) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 9150593959243499175976) (lf 4228341791) (lf 4228341791)) (node (lf 15369789637) (lf 14764703756) (lf 15369789637) (lf 15369789637)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 1008922874092453972) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1477224663142154248) (lf 103366105989132) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040960177) (lf 8781532962685419290638) (lf 16040960177) (lf 16040960177)) (lf 3359091))) (node (node (node (lf 7379382255801213173892) (lf 1026927927625547800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362477609) (lf 1144009972528431150) (lf 4362477609) (lf 4362477609)) (node (lf 16711868629) (lf 122057803939910) (lf 16711868629) (lf 16711868629)) (node (lf 70926889361469) (lf 120958090969136) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 101715631349897) (lf 878307491728326696) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 900822190525055034) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 74775381196808) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326221) (lf 999906878006476868) (lf 3326221) (lf 3326221))) (node (node (lf 1297089473536073758) (lf 954870335869190202) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 70922862567473) (lf 9298059838636526469184) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029808136231) (lf 1062957271447273484) (lf 61029808136231) (lf 61029808136231)) (lf 3375433)) (node (node (lf 15503581351) (lf 1035945571368353878) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 130853897093132) (lf 1925327) (lf 1925327)) (node (lf 2056439) (lf 8191345245313766752282) (lf 2056439) (lf 2056439)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 1144031962425442390) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794187) (lf 990890333842407438) (lf 1794187) (lf 1794187)) (node (lf 2056371) (lf 96767761055776) (lf 2056371) (lf 2056371))) (node (node (lf 106507) (lf 1135014318682636312) (lf 106507) (lf 106507)) (node (lf 11879702673) (lf 1116998270368809024) (lf 11879702673) (lf 11879702673)) (node (lf 14430052505) (lf 129754385449040) (lf 14430052505) (lf 14430052505)) (node (lf 139105067180221) (lf 12617039932) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269787) (lf 963862688562855976) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 1135009371148746810) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 8781713103371979554824) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195157) (lf 130849266335814) (lf 3195157) (lf 3195157))) (node (node (lf 123705863954589) (lf 1035930178205564986) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241712) (lf 9298276011418640646208) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911075) (lf 122052099489804) (lf 16040911075) (lf 16040911075)) (lf 3260747))) (node (node (node (lf 1335443) (lf 102264246198330) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 1135032463510175844) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731087) (lf 12013830180) (lf 7449731087) (lf 7449731087)) (node (lf 16712114389) (lf 87966299504672) (lf 16712114389) (lf 16712114389))) (node (node (lf 7600842271574514024582) (lf 116558702665812) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93091568025198314593337380) (lf 1144052853481914492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253129368) (lf 990866690986311688) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 69827243663455) (lf 1048646) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 103364831715482) (lf 837765197531136046) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723570860085) (lf 1117010365802020950) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313297) (lf 882790193923571724) (lf 70925010313297) (lf 70925010313297)) (lf 3457315)) (node (node (lf 123708011454609) (lf 1026927930309902400) (lf 123708011454609) (lf 123708011454609)) (node (lf 869298094524989600) (lf 9372081019704308629600) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7449976939) (lf 129750962896908) (lf 7449976939) (lf 7449976939)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 126456924602470) (lf 13221798021) (lf 13221798021)) (node (lf 7315365925) (lf 86871888756766) (lf 7315365925) (lf 7315365925)) (node (lf 1744981) (lf 2023494) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8707655926492527198244) (lf 2039929) (lf 2039929))) (node (node (lf 5704687641) (lf 878294296917508126) (lf 5704687641) (lf 5704687641)) (node (lf 1515671) (lf 963857192145567774) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 738665110377365512) (lf 14967070931) (lf 14967070931)) (node (lf 70926889590881) (lf 882802289357127728) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 86441664369572614550798358) (lf 1135002772938129454) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 864795044787683484) (lf 8265042151815214858270) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876069) (lf 90165322481676) (lf 1876069) (lf 1876069)) (lf 3522869)) (node (node (lf 6778331173) (lf 1035937874786959432) (lf 6778331173) (lf 6778331173)) (node (lf 56630687899719) (lf 98415820259340) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 130851414065166) (lf 1957999) (lf 1957999)) (lf 3506535))) (node (node (node (lf 9740205143286557491204) (lf 878300893584719896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384938639) (lf 963857191340261406) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232641470535) (lf 1071960073394044988) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980598971) (lf 999889283538616356) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214797335) (lf 1116999920575774750) (lf 2214797335) (lf 2214797335)) (node (lf 8120639541) (lf 954858788983832622) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 8707655911099364409352) (lf 139103322218653) (lf 139103322218653)) (node (lf 3547567) (lf 990899676335620164) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 1035926879670681652) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575599) (lf 9372080988917983051816) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 882802288551657484) (lf 15906676933) (lf 15906676933)) (lf 3522881)) (node (node (lf 3154452519) (lf 1035944475614822484) (lf 3154452519) (lf 3154452519)) (node (lf 1646729) (lf 12013142028) (lf 1646729) (lf 1646729)) (node (lf 958563) (lf 8781650056275731136526) (lf 958563) (lf 958563)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 107212585435160) (lf 1106053) (lf 1106053)) (node (lf 89462576903014139050622984) (lf 1035951068926492768) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15906480325) (lf 10335182874) (lf 15906480325) (lf 15906480325)) (node (lf 8389599349) (lf 10738073632) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269899) (lf 107212988186654) (lf 1269899) (lf 1269899)) (node (lf 12953460881) (lf 1026930675867746376) (lf 12953460881) (lf 12953460881)) (node (lf 15101239449) (lf 1112511168515915868) (lf 15101239449) (lf 15101239449)) (node (lf 139104664395965) (lf 12617515068) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10404369013426299748362) (lf 1026913083346157608) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105016045559963) (lf 1116998271174115392) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 9529573388) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424537) (lf 122054381387846) (lf 3424537) (lf 3424537))) (node (node (lf 106113677910161) (lf 1135014320964337722) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228420168508112928) (lf 9371900862525073948744) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1892581) (lf 120952453726220) (lf 1892581) (lf 1892581)) (lf 3244369))) (node (node (node (lf 1089541) (lf 109960827043851) (lf 1089541) (lf 1089541)) (node (lf 11342749833) (lf 1117019164512288870) (lf 11342749833) (lf 11342749833)) (node (lf 1513262256791076936) (lf 98417297195044) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549813) (lf 107763145932836) (lf 16980549813) (lf 16980549813))) (node (node (lf 97317584773257) (lf 123155772432480) (lf 97317584773257) (lf 97317584773257)) (node (lf 9002857885867424759972) (lf 1144000077460652056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869907) (lf 74775380721672) (lf 6241869907) (lf 6241869907)) (node (lf 140204578824415) (lf 15972810832) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 120958896808090) (lf 900815592314437678) (lf 120958896808090) (lf 120958896808090)) (node (lf 8389140541) (lf 1035951070067343456) (lf 8389140541) (lf 8389140541)) (node (lf 15101321437) (lf 1062934181702746124) (lf 15101321437) (lf 15101321437)) (lf 3424553)) (node (node (lf 8265006124671624773776) (lf 1116999922857476160) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1728707) (lf 74774776741896) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235)) (lf 3342685))) (node (node (node (lf 4764803079) (lf 138548129915004) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 102265051545658) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241820741) (lf 2023504) (lf 6241820741) (lf 6241820741)) (node (lf 1693423836756623416) (lf 846766895268331556) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1243039680132431876) (lf 837756401438113822) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 1466519) (lf 1144001177240715294) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 738665114269679624) (lf 16846119067) (lf 16846119067)) (node (lf 14167680482238421467232) (lf 990888681219342384) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 105014166282395) (lf 864790093830291508) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135011022429913244) (lf 7379562412976084877352) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 59930162274341) (lf 1071946878649925644) (lf 59930162274341) (lf 59930162274341)) (lf 3473719)) (node (node (lf 125906229436579) (lf 1135017066589290568) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 87964353036300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503584176538449985582) (lf 792711605111881742) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3195245))) (node (node (node (lf 84122371432581) (lf 900803497686532120) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071953480082833550) (lf 954855489643642920) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12618104419007622332438) (lf 135802840023108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9372081034554964132026) (lf 8191345250811324891172) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3825475609) (lf 783718703467708456) (lf 3825475609) (lf 3825475609)) (node (lf 3825541145) (lf 1035923582276649006) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 882780298453483528) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3227913) (lf 990899676335702084) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 1135006071473012788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 8412724199592309817390) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 1062946276330831884) (lf 15369543845) (lf 15369543845)) (lf 3260741)) (node (node (lf 11342766243) (lf 1135023667417153620) (lf 11342766243) (lf 11342766243)) (node (lf 1695949) (lf 135804450734092) (lf 1695949) (lf 1695949)) (node (lf 811091) (lf 129752707727386) (lf 811091) (lf 811091)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 107212988088350) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145800) (lf 1135030260728823904) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6376005711) (lf 990890334647713818) (lf 6376005711) (lf 6376005711)) (node (lf 8389566565) (lf 130852622024736) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961593097067773902854) (lf 98966516621364) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 483379) (lf 1035951069262037088) (lf 483379) (lf 483379)) (node (lf 16711950537) (lf 720650709317550088) (lf 16711950537) (lf 16711950537)) (node (lf 1139548161054572732) (lf 129755526299716) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8043492070650799079562) (lf 1116985075893731368) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 1117002669220626504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371950412022486253726) (lf 990869989521211404) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195163) (lf 120954869743696) (lf 3195163) (lf 3195163))) (node (node (lf 106113677893785) (lf 900827140743299136) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171377) (lf 9371954905720602493000) (lf 106115557171377) (lf 106115557171377)) (node (lf 2040037) (lf 999920069864292364) (lf 2040037) (lf 2040037)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 116561319952468) (lf 4630585349) (lf 4630585349)) (node (lf 6789194545579406164104) (lf 1144040762276560998) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 184724396580936) (lf 1062947929356861476) (lf 184724396580936) (lf 184724396580936)) (node (lf 991351) (lf 122056797306916) (lf 991351) (lf 991351))) (node (node (lf 792721505079378056) (lf 126454307315814) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 516153) (lf 9371810764144247308312) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 6051252706886319079432) (lf 6376087579) (lf 6376087579)) (node (lf 1148555360443547838) (lf 130856648556636) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 18144022454287) (lf 1008901983371526190) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187741) (lf 1035953269090599012) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958095008) (lf 882793492458504204) (lf 123709958095008) (lf 123709958095008)) (lf 3359023)) (node (node (lf 11208532131) (lf 1144021520621748288) (lf 11208532131) (lf 11208532131)) (node (lf 11953868501719538221060) (lf 1112479277041090568) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846282987) (lf 8117306060842591354894) (lf 16846282987) (lf 16846282987)) (lf 3375461))) (node (node (node (lf 4765048839) (lf 85772108652568) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 117658214334550) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916741) (lf 16577708126) (lf 14295916741) (lf 14295916741)) (node (lf 8523849851) (lf 8117450188125295378468) (lf 8523849851) (lf 8523849851))) (node (node (lf 5838725143) (lf 954849991749959710) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 954855490448949288) (lf 1368215) (lf 1368215)) (node (lf 1567305453124927572) (lf 9127460872) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 3162371) (lf 1071953475720052784) (lf 3162371) (lf 3162371))) (node (node (lf 122606352326799) (lf 954862086377865268) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592287) (lf 8265042157312772997160) (lf 4362592287) (lf 4362592287)) (node (lf 13134604253569890156580) (lf 13153894412) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391803)) (node (node (lf 810740302977712260) (lf 1144024269602144328) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 40136939708425) (lf 1466380) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 882783596988366862) (lf 140203773452463) (lf 140203773452463)) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 963853892469833752) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719401) (lf 864786795630952494) (lf 3288719401) (lf 3288719401)) (node (lf 1108007568553951382) (lf 7986610246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558109) (lf 107763951239216) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 88520954929289) (lf 837761898996252712) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622761) (lf 837768497206870068) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 999873890375745544) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8191345268403510935620) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293663) (lf 864793392365174842) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 7822320312737077985344) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 107756837699596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227975)) (node (node (lf 11745419427) (lf 1008923977362178134) (lf 11745419427) (lf 11745419427)) (node (lf 1679499) (lf 135804584968204) (lf 1679499) (lf 1679499)) (node (lf 2007267) (lf 7231970438291049119770) (lf 2007267) (lf 2007267)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 95667176431662) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 1035953267949748324) (lf 11342766245) (lf 11342766245)) (node (lf 7449731143) (lf 792721498770374688) (lf 7449731143) (lf 7449731143)) (node (lf 7852564533) (lf 8117360113933724549152) (lf 7852564533) (lf 7852564533))) (node (node (lf 6420178585566483398790) (lf 105563586388032) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1532083) (lf 1144039659342381156) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227720) (lf 846751500762972168) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70927023825007) (lf 14764703814) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 103914654638235) (lf 1144006673658003496) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 1026937273742819412) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 78073915621388) (lf 53332690051105) (lf 53332690051105)) (node (lf 3490079) (lf 1062970466929311836) (lf 3490079) (lf 3490079))) (node (node (lf 123708011454621) (lf 963877535526600768) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305118384) (lf 9372081006510169096264) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2040009) (lf 1062971565098647564) (lf 2040009) (lf 2040009)) (lf 3473751))) (node (node (node (lf 565253) (lf 123158389719136) (lf 565253) (lf 565253)) (node (lf 4094042125) (lf 1144050657881211000) (lf 4094042125) (lf 4094042125)) (node (lf 14698586323) (lf 12617932860) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 7231916400593078714404) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 138551552606332) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 9372080980121890029592) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 90169080578056) (lf 14967087323) (lf 14967087323)) (node (lf 70927023841345) (lf 15838740588) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52229017165839) (lf 1035923581135798318) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138589) (lf 1135033560404557926) (lf 106115557138589) (lf 106115557138589)) (node (lf 7181492323) (lf 792723697592205324) (lf 7181492323) (lf 7181492323)) (lf 3375413)) (node (node (lf 2751766563) (lf 1008916277022687304) (lf 2751766563) (lf 2751766563)) (node (lf 7822338331541218279556) (lf 98415418064904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1639378441399517284) (lf 9530032142) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359079))) (node (node (node (lf 10134610055) (lf 878294296514854936) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 136349912006776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416773) (lf 1112496871911751728) (lf 16443416773) (lf 16443416773)) (node (lf 8523833435) (lf 999889283538534436) (lf 8523833435) (lf 8523833435))) (node (node (lf 14429642899) (lf 1008893187278503966) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 1116985077034582056) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 9127854088) (lf 121510733455517) (lf 121510733455517)) (node (lf 3416479) (lf 8707863098672456384560) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076303) (lf 1008905281906409524) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 9298167911833444024360) (lf 8523341883) (lf 8523341883)) (node (lf 15369789605) (lf 14898937868) (lf 15369789605) (lf 15369789605)) (lf 3195197)) (node (node (lf 1026919682161262724) (lf 1008922877850550356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1477224663142137864) (lf 107764152565772) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1958065) (lf 882783600880680974) (lf 1958065) (lf 1958065)) (lf 3391859))) (node (node (node (lf 7379454313395251101828) (lf 1035911486507892760) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751783081) (lf 900818891184865332) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150809) (lf 129754385449030) (lf 14430150809) (lf 14430150809)) (node (lf 114852675792889672658419772) (lf 122057602613296) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805780617) (lf 900812293779554344) (lf 10805780617) (lf 10805780617)) (node (lf 12953526425) (lf 954865386053599290) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451415) (lf 999873890375827464) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 8781713136357328388164) (lf 3162383) (lf 3162383))) (node (node (lf 1297089473536073752) (lf 963872584167505978) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 70922862567457) (lf 9371846814931498893376) (lf 70922862567457) (lf 70922862567457)) (node (lf 13208400242012121219142) (lf 1071964470836232204) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408201)) (node (node (lf 15503515783) (lf 1117010364661170262) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 12013535244) (lf 1695883) (lf 1695883)) (node (lf 2023651) (lf 90170691190816) (lf 2023651) (lf 2023651)) (lf 3539325))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 26940786647049) (lf 1144031966183538774) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925259) (lf 999897533097164814) (lf 1925259) (lf 1925259)) (node (lf 1859763) (lf 103364830920736) (lf 1859763) (lf 1859763))) (node (node (lf 122891) (lf 1143997877564981272) (lf 122891) (lf 122891)) (node (lf 106114751733905) (lf 1135012668878323776) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711868569) (lf 135805658841168) (lf 16711868569) (lf 16711868569)) (node (lf 139105067049149) (lf 12617121852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 50029859659795) (lf 963877533915988008) (lf 50029859659795) (lf 50029859659795)) (node (lf 1531963) (lf 1144016570403504186) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 693632409685573644) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227925) (lf 8590590022) (lf 3227925) (lf 3227925))) (node (node (lf 88521357598865) (lf 1116994971498381370) (lf 88521357598865) (lf 88521357598865)) (node (lf 96718788228421268288241696) (lf 9372062987713613070400) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15504007335) (lf 129749620408332) (lf 15504007335) (lf 15504007335)) (lf 3342667))) (node (node (node (lf 1597587) (lf 107214867136570) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 1144039659006836836) (lf 11879653541) (lf 11879653541)) (node (lf 16040845519) (lf 846775147242684452) (lf 16040845519) (lf 16040845519)) (node (lf 16712114357) (lf 1071944679627030560) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520417992841) (lf 116561320050772) (lf 88520417992841) (lf 88520417992841)) (node (lf 103916265447589) (lf 864776900563173400) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867118911640) (lf 999873890375270408) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 115457138711704186634747966) (lf 14764703824) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120957017759898) (lf 878304193596047406) (lf 120957017759898) (lf 120957017759898)) (node (lf 8389107771) (lf 1135024764311535702) (lf 8389107771) (lf 8389107771)) (node (lf 53332555735073) (lf 84667093172236) (lf 53332555735073) (lf 53332555735073)) (lf 3522851)) (node (node (lf 7084274890716363292816) (lf 1035933476740448320) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 565315) (lf 9372081032898448162936) (lf 565315) (lf 565315)) (node (lf 7449960547) (lf 130850474541068) (lf 7449960547) (lf 7449960547)) (lf 3178845))) (node (node (node (lf 107763146489989) (lf 136349106503691) (lf 107763146489989) (lf 107763146489989)) (node (lf 7315169293) (lf 92369446895656) (lf 7315169293) (lf 7315169293)) (node (lf 51132995625029) (lf 655411) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756623476) (lf 8781442902787499622436) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1243022086067339268) (lf 783713205909569566) (lf 1243022086067339268) (lf 1243022086067339268)) (node (lf 2023609) (lf 1008893188419354654) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 8117306057544056471560) (lf 16846151899) (lf 16846151899)) (node (lf 70926889590849) (lf 8117450194722365145136) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 86441664369572614550765582) (lf 1135014320159031342) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1135012671898730676) (lf 9371846796239801221150) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 59930162520133) (lf 990882084149297164) (lf 59930162520133) (lf 59930162520133)) (lf 3359031)) (node (node (lf 55528894308389) (lf 1035937878545055816) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848834) (lf 78073311641612) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 61030076833839) (lf 9530507278) (lf 61030076833839) (lf 61030076833839)) (lf 3539303))) (node (node (node (lf 9740205152082650513412) (lf 837753102903230488) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458745999) (lf 1008893187614048286) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232641372183) (lf 107764152582212) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114816747) (lf 1062939679261327396) (lf 17114816747) (lf 17114816747))) (node (node (lf 1677910025) (lf 1134993976845107230) (lf 1677910025) (lf 1677910025)) (node (lf 4362543145) (lf 963865988238589998) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 7231970428395444469768) (lf 139103053717661) (lf 139103053717661)) (node (lf 3383707) (lf 999906875724578884) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 1035935128759353396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 9150422825756193669166) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 96761721257996) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 6912548903) (lf 1117009265149542484) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 120952453488652) (lf 745551) (lf 745551)) (node (lf 958547) (lf 6493992588950267789338) (lf 958547) (lf 958547)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 10470162571) (lf 1138821) (lf 1138821)) (node (lf 10920724719606218145828) (lf 1035951072684589152) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15906611405) (lf 12013748250) (lf 15906611405) (lf 15906611405)) (node (lf 8121131109) (lf 120957017227296) (lf 8121131109) (lf 8121131109))) (node (node (lf 147335430619140) (lf 92369446854696) (lf 147335430619140) (lf 147335430619140)) (node (lf 864788446912512144) (lf 1144024266179592264) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16711852233) (lf 135804585246814) (lf 16711852233) (lf 16711852233)) (node (lf 139104127525053) (lf 13153910852) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102815008792731) (lf 1026927928699289640) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 1135012669683630144) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194654) (lf 792711602964119564) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3473689) (lf 999920069864292432) (lf 3473689) (lf 3473689))) (node (node (lf 123705863954577) (lf 1144016569262653498) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691421873) (lf 9371909869724328706120) (lf 106115691421873) (lf 106115691421873)) (node (lf 2040039) (lf 122052099571724) (lf 2040039) (lf 2040039)) (lf 3260753))) (node (node (node (lf 872488965) (lf 109960827592776) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 1135033559263707238) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513262256791076936) (lf 135800692539428) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443547861) (lf 11006427172) (lf 16443547861) (lf 16443547861))) (node (node (lf 87970662170760) (lf 123158389817440) (lf 87970662170760) (lf 87970662170760)) (node (lf 1098981675520925874) (lf 9150395792063801491480) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255152219) (lf 6051171642093026263048) (lf 8255152219) (lf 8255152219)) (node (lf 140203773386943) (lf 1048656) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120958896832669) (lf 900827139535339566) (lf 120958896832669) (lf 120958896832669)) (node (lf 8389107765) (lf 1117015863360159840) (lf 8389107765) (lf 8389107765)) (node (lf 123710025212065) (lf 738678302235164684) (lf 123710025212065) (lf 123710025212065)) (lf 3457321)) (node (node (lf 8265006124671624741008) (lf 1135012668542779456) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1859779) (lf 135798812934152) (lf 1859779) (lf 1859779)) (node (lf 15906726115) (lf 6493992582353198022670) (lf 15906726115) (lf 15906726115)) (lf 3162463))) (node (node (node (lf 1543626759) (lf 138551552508028) (lf 1543626759) (lf 1543626759)) (node (lf 34637904994319) (lf 105563586428992) (lf 34637904994319) (lf 34637904994319)) (node (lf 7852433477) (lf 14764703795) (lf 7852433477) (lf 7852433477)) (node (lf 2040053) (lf 8117414159328276348964) (lf 2040053) (lf 2040053))) (node (node (lf 1243039680132481028) (lf 864777999202385950) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 1564839) (lf 783718704608559144) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 103363220307976) (lf 1810525) (lf 1810525)) (node (lf 14167680482238421467200) (lf 990888681219424304) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 122606352326811) (lf 878307492533633076) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 8265006128515753967656) (lf 1564735) (lf 1564735)) (node (lf 64328208785445) (lf 90168543707148) (lf 64328208785445) (lf 64328208785445)) (lf 3506487)) (node (node (lf 99517145063557) (lf 1135017070347386952) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821735768159698950) (lf 87968916439052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114718439) (lf 8117360104038119899150) (lf 17114718439) (lf 17114718439)) (lf 3244397))) (node (node (node (lf 92919001325701) (lf 900827138058944536) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176731410574) (lf 1026913083681701928) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12618104422856248573974) (lf 1112511166905303108) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 8707854084876131860516) (lf 2072701) (lf 2072701))) (node (node (lf 3825410057) (lf 878297596123529256) (lf 3825410057) (lf 3825410057)) (node (lf 8120639529) (lf 1116988375569465390) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 8117450172732132589576) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3326217) (lf 999906875724660804) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1135014320561684532) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 9371846808334429126708) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 1071953475719790604) (lf 134706081079461) (lf 134706081079461)) (lf 3342661)) (node (node (lf 11745435815) (lf 1144030862913814612) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 122052099334156) (lf 1679555) (lf 1679555)) (node (lf 111830139851395718072385586) (lf 130852219371546) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 92368640737291) (lf 1138823) (lf 1138823)) (node (lf 10920724719606218129416) (lf 1135030264486920288) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7449747535) (lf 10737836064) (lf 7449747535) (lf 7449747535)) (node (lf 8389566549) (lf 10738466848) (lf 8389566549) (lf 8389566549))) (node (node (lf 9961593105863866925062) (lf 107214464581684) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 417827) (lf 1117015862554853472) (lf 417827) (lf 417827)) (node (lf 15101141145) (lf 738665108095467528) (lf 15101141145) (lf 15101141145)) (node (lf 1139548160517701820) (lf 130855037943876) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8043618172539944263818) (lf 1116999921246863400) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 1135017067730141256) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 999877188910170124) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 1062971565098647632) (lf 3277083) (lf 3277083))) (node (node (lf 123705863938201) (lf 954868683447631936) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557171361) (lf 9371972920119112007752) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876169) (lf 1062970465587003404) (lf 1876169) (lf 1876169)) (lf 3359063))) (node (node (node (lf 106501) (lf 117657408987222) (lf 106501) (lf 106501)) (node (lf 4094042149) (lf 1135043454868357240) (lf 4094042149) (lf 4094042149)) (node (lf 1728595) (lf 11811577904) (lf 1728595) (lf 1728595)) (node (lf 1040503) (lf 129753378816036) (lf 1040503) (lf 1040503))) (node (node (lf 96767761850504) (lf 136349911965816) (lf 96767761850504) (lf 96767761850504)) (node (lf 466983) (lf 9371846792941266337816) (lf 466983) (lf 466983)) (node (lf 6107586587) (lf 87970057289736) (lf 6107586587) (lf 6107586587)) (node (lf 1148553160883421374) (lf 14764998748) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 52229017165851) (lf 1008913530592428078) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472891) (lf 1117018062383415396) (lf 139101174472891) (lf 139101174472891)) (node (lf 1859683) (lf 1062937480237678604) (lf 1859683) (lf 1859683)) (lf 3408175)) (node (node (lf 15235063971) (lf 954873085252239432) (lf 15235063971) (lf 15235063971)) (node (lf 11953940559313576148996) (lf 12013600776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 8707601871202370748430) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 9597689991) (lf 107212853936152) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585039) (lf 123155772473440) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510330785989) (lf 15839158380) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615723) (lf 8707745998485074772004) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893331) (lf 954870333990141982) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 963862689703706664) (lf 2023591) (lf 2023591)) (node (lf 1567320846489067610) (lf 120955406614536) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3195139) (lf 8191345257408394657840) (lf 3195139) (lf 3195139))) (node (node (lf 122608365609119) (lf 954870335466537012) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523358271) (lf 9371846801737359360040) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418382180388) (lf 573452) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3440955)) (node (node (lf 1026919682362613922) (lf 963886877818667092) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 44535120453641) (lf 2023436) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372022478413690945710) (lf 8117450176030667472910) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3309935))) (node (node (node (lf 110512261243017) (lf 1008913529116033048) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477615) (lf 1116988374764159022) (lf 4362477615) (lf 4362477615)) (node (lf 15101255893) (lf 16576544838) (lf 15101255893) (lf 15101255893)) (node (lf 70926889492573) (lf 11811733552) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10805780631) (lf 878304193193394216) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 864790094971142196) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 1062924286098456584) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 8707854102468317904964) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293657) (lf 878307492936286266) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 990899676335603724) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 15503515811) (lf 1026938372113596502) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 129754385448972) (lf 1695939) (lf 1695939)) (node (lf 2007251) (lf 84667764621338) (lf 2007251) (lf 2007251)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 107214061830190) (lf 1204363) (lf 1204363)) (node (lf 97318121824393) (lf 1035953271707844708) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181903) (lf 1112496870838009888) (lf 5302181903) (lf 5302181903)) (node (lf 7852433461) (lf 7231970441589584003104) (lf 7852433461) (lf 7852433461))) (node (node (lf 7600770206283894702214) (lf 107215269888064) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466531) (lf 1144040758854008934) (lf 1466531) (lf 1466531)) (node (lf 1008923978503880856) (lf 882780298318807048) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023726687) (lf 14898937926) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121506840682651) (lf 1144021519011135528) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362575931) (lf 1117009266290393172) (lf 4362575931) (lf 4362575931)) (node (lf 70925010329681) (lf 738675003700232204) (lf 70925010329681) (lf 70925010329681)) (lf 3244321)) (node (node (lf 106113677861009) (lf 1008911878976176192) (lf 106113677861009) (lf 106113677861009)) (node (lf 869299194305118368) (lf 9150621006130030886998) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2039977) (lf 1071978764487606284) (lf 2039977) (lf 2039977)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 125353990381668) (lf 4630814725) (lf 4630814725)) (node (lf 7315365937) (lf 1144052853146370172) (lf 7315365937) (lf 7315365937)) (node (lf 14295916691) (lf 13154803780) (lf 14295916691) (lf 14295916691)) (node (lf 2089207) (lf 792723699068698660) (lf 2089207) (lf 2089207))) (node (node (lf 14161240211) (lf 139648446849150) (lf 14161240211) (lf 14161240211)) (node (lf 1515699) (lf 756691609286148126) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 6493992579054663139336) (lf 14832853203) (lf 14832853203)) (node (lf 70927023808609) (lf 7231970450385677025328) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 17044242358287) (lf 1035935128356700206) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472885) (lf 1135043456009207928) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913024035) (lf 846766893925957644) (lf 6913024035) (lf 6913024035)) (lf 3391797)) (node (node (lf 55528088969251) (lf 1008916280780783688) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412634141899923931268) (lf 98415418146824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980484331) (lf 9530114062) (lf 16980484331) (lf 16980484331)) (lf 3408231))) (node (node (node (lf 11208351879) (lf 783709907374686232) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 138548935262332) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206597) (lf 96762392371248) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523833403) (lf 1062939679261245476) (lf 8523833403) (lf 8523833403))) (node (node (lf 14429708439) (lf 1008913529518686238) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 1134999475544096808) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766813) (lf 792708305905909768) (lf 139103053766813) (lf 139103053766813)) (node (lf 3449251) (lf 882808885755805756) (lf 3449251) (lf 3449251))) (node (node (lf 122606218043535) (lf 1008913530995081268) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 9371954888128416448552) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681061) (lf 15838576652) (lf 130307497681061) (lf 130307497681061)) (lf 3350935)) (node (node (lf 1026919682362613892) (lf 1026937272601968724) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646789) (lf 135802839924748) (lf 1646789) (lf 1646789)) (node (lf 1941681) (lf 999877188910628878) (lf 1941681) (lf 1941681)) (lf 3473779))) (node (node (node (lf 7379454317793297612932) (lf 1116976279800709144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702697) (lf 1144013271063314484) (lf 11879702697) (lf 11879702697)) (node (lf 15101255881) (lf 130853897093190) (lf 15101255881) (lf 15101255881)) (node (lf 114852675792889672658288700) (lf 129754184122416) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416458905) (lf 900827139132686376) (lf 12416458905) (lf 12416458905)) (node (lf 16711688377) (lf 1008908581582143546) (lf 16711688377) (lf 16711688377)) (node (lf 52232909938719) (lf 1062924286098538504) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211535) (lf 120952453726278) (lf 3211535) (lf 3211535))) (node (node (lf 88521357631641) (lf 1008908580441292858) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862534689) (lf 9150593972437638709312) (lf 70922862534689) (lf 70922862534689)) (node (lf 13208400242012121219110) (lf 107760730013708) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490121)) (node (node (lf 8486285992611741450374) (lf 1117010368419266646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 12013649934) (lf 1794243) (lf 1794243)) (node (lf 2023635) (lf 6493992592248802672672) (lf 2023635) (lf 2023635)) (lf 3359103))))) (node (node (node (node (node (lf 155655) (lf 3309953) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 1026943869671735392) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478226382986) (lf 1071955127135223822) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9224480056518695862450) (lf 107762877497376) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 221195) (lf 1144021517937393688) (lf 221195) (lf 221195)) (node (lf 12953460905) (lf 1144019868133081152) (lf 12953460905) (lf 12953460905)) (node (lf 15101239497) (lf 16576938064) (lf 15101239497) (lf 15101239497)) (node (lf 139104664527069) (lf 122058407919676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10404224882845061103626) (lf 1008898684836642856) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11585104751533025091634) (lf 900825489059938368) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202699579551) (lf 720654007852449804) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277077) (lf 120954869743686) (lf 3277077) (lf 3277077))) (node (node (lf 106113677910169) (lf 1116999922454822970) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288176160) (lf 9372081002112122585152) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 130849266253836) (lf 16040911015) (lf 16040911015)) (lf 3178833))) (node (node (node (lf 1597603) (lf 105562781081664) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 1144039662764933220) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972559) (lf 1112496871106445348) (lf 14966972559) (lf 14966972559)) (node (lf 16980549861) (lf 96768029491236) (lf 16980549861) (lf 16980549861))) (node (node (lf 97316511015049) (lf 117658214293590) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702859460773) (lf 1008892088639291416) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 1062924286097981448) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634616894) (lf 14898937936) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990895282853224602) (lf 864786795295408174) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362575925) (lf 1144031963566293078) (lf 4362575925) (lf 4362575925)) (node (lf 70925010313249) (lf 84667764260876) (lf 70925010313249) (lf 70925010313249)) (lf 3375401)) (node (node (lf 8264866511433774596240) (lf 1035935129564659776) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 581699) (lf 74770213339144) (lf 581699) (lf 581699)) (node (lf 8255299691) (lf 6493947546356924235790) (lf 8255299691) (lf 8255299691)) (lf 3195229))) (node (node (node (lf 1105927) (lf 136349106659448) (lf 1105927) (lf 1105927)) (node (lf 7315365901) (lf 95667981778990) (lf 7315365901) (lf 7315365901)) (node (lf 5704933445) (lf 1466448) (lf 5704933445) (lf 5704933445)) (node (lf 13872528070710259515448) (lf 7231970443788607258660) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1243039678253383684) (lf 810734803673841694) (lf 1243039678253383684) (lf 1243039678253383684)) (node (lf 1564851) (lf 1116979579476443166) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 8707601867903835865096) (lf 14967070875) (lf 14967070875)) (node (lf 70926889394241) (lf 8707746005082144538672) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88521357615255) (lf 1144021519413788718) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401697948) (lf 7084360464600666636328) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 55531981545509) (lf 999889283538255884) (lf 55531981545509) (lf 55531981545509)) (lf 3408183)) (node (node (lf 6778429477) (lf 1117002668079775816) (lf 6778429477) (lf 6778429477)) (node (lf 98530627489893313900199942) (lf 135799215603724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291503) (lf 7231916388498450808846) (lf 69826438291503) (lf 69826438291503)) (lf 3441003))) (node (node (node (lf 84122371432583) (lf 864774700667502616) (lf 84122371432583) (lf 84122371432583)) (node (lf 855780697969049742) (lf 1144001176435408926) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12618104422856248672326) (lf 135802839941188) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114816731) (lf 1071946878650286116) (lf 17114816731) (lf 17114816731))) (node (node (lf 18143619768329) (lf 1135014319085289502) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362543129) (lf 1008901984512376878) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 8117414143935113560072) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3178761) (lf 1062957271447289924) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104910) (lf 1116991672963498036) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 8265042160611307880494) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 96762392346636) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 6912532515) (lf 1117009268907638868) (lf 6912532515) (lf 6912532515)) (node (lf 876623) (lf 120958292295692) (lf 876623) (lf 876623)) (node (lf 1007715) (lf 738675006653104154) (lf 1007715) (lf 1007715)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 13087506576) (lf 1204357) (lf 1204357)) (node (lf 10920688686960707141640) (lf 1117015862219309152) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1695823) (lf 882803943590625306) (lf 1695823) (lf 1695823)) (node (lf 8121131093) (lf 122056528871456) (lf 8121131093) (lf 8121131093))) (node (node (lf 1171471) (lf 107213659275304) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1008923973939626070) (lf 1466419) (lf 1466419)) (node (lf 14295834777) (lf 639585914816921608) (lf 14295834777) (lf 14295834777)) (node (lf 1139548161054703836) (lf 13153992772) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 120407194837147) (lf 1035920282600914984) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221082) (lf 1144019868938387520) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161129118) (lf 882783596853706764) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490073) (lf 1062970465587003472) (lf 3490073) (lf 3490073))) (node (node (lf 123708011454623) (lf 1144021520219095098) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 8412724213885960978504) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892553) (lf 129749620490252) (lf 1892553) (lf 1892553)) (lf 3293521))) (node (node (node (lf 73733) (lf 109964250185800) (lf 73733) (lf 73733)) (node (lf 11879653513) (lf 1135033563021803622) (lf 11879653513) (lf 11879653513)) (node (lf 184723389923400) (lf 1112510065246175268) (lf 184723389923400) (lf 184723389923400)) (node (lf 16443547829) (lf 11006509092) (lf 16443547829) (lf 16443547829))) (node (node (lf 96766755192968) (lf 125354795688036) (lf 96766755192968) (lf 96766755192968)) (node (lf 1098979476296319140) (lf 8265006119719660945432) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 78074452492296) (lf 6241869851) (lf 6241869851)) (node (lf 1148555360443678942) (lf 122060555403356) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1302559) (lf 954870335063883822) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696767540) (lf 1135030261869674592) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15101321377) (lf 10737680396) (lf 15101321377) (lf 15101321377)) (lf 3506473)) (node (node (lf 8265006124671490523280) (lf 1135014321366990912) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1613893) (lf 806229004821676040) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 738668408912248846) (lf 16846266603) (lf 16846266603)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 139647641542782) (lf 4764852231) (lf 4764852231)) (node (lf 61027123601455) (lf 109961632940104) (lf 61027123601455) (lf 61027123601455)) (node (lf 12544308438262509879364) (lf 14765416540) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039993) (lf 8707709969688055742500) (lf 2039993) (lf 2039993))) (node (node (lf 2080579607) (lf 878307491057238046) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 837761900137103400) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 107761266884616) (lf 68725987057749) (lf 68725987057749)) (node (lf 14167680482238421270592) (lf 999895880608383024) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 88521357582479) (lf 900818890849321012) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 9298023796645367906344) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426180) (lf 11811553292) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3522871)) (node (node (lf 125906229469349) (lf 1144024264971190283) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 98417296834572) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 8191147080333092323342) (lf 16040911023) (lf 16040911023)) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 954846693215076376) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176664227982) (lf 1134999474738790440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967038163) (lf 1112519962998456388) (lf 14967038163) (lf 14967038163)) (node (lf 70926889607277) (lf 1062939680603734052) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 31338296188937) (lf 810740301231980584) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639513) (lf 1135002774078980142) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 882780302345797640) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3178765) (lf 1071964470836330564) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749209) (lf 1144013270727770164) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 8265006138411358617658) (lf 12819226783) (lf 12819226783)) (node (lf 130307497435301) (lf 882808885621522444) (lf 130307497435301) (lf 130307497435301)) (lf 3162439)) (node (node (lf 11342766215) (lf 1144030866671910996) (lf 11342766215) (lf 11342766215)) (node (lf 1794253) (lf 122057803939852) (lf 1794253) (lf 1794253)) (node (lf 2023669) (lf 792718202181648410) (lf 2023669) (lf 2023669)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 92368641548328) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 1144037459983581280) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465167) (lf 12013797408) (lf 5436465167) (lf 5436465167)) (node (lf 8389566517) (lf 792721500045443104) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961593105864873598986) (lf 102265051504698) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 417811) (lf 1135030261064368224) (lf 417811) (lf 417811)) (node (lf 16711950489) (lf 9126903816) (lf 16711950489) (lf 16711950489)) (node (lf 1139544861982818492) (lf 13154385988) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8043618171440365453450) (lf 1134999474403246120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 1144024266984898632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051153) (lf 1062927584632881164) (lf 53332690051153) (lf 53332690051153)) (node (lf 3359007) (lf 1071978764487606352) (lf 3359007) (lf 3359007))) (node (node (lf 106113677893777) (lf 954870336271843392) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557105825) (lf 9371981927318366765128) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876137) (lf 1071977664975962124) (lf 1876137) (lf 1876137)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 117660831580246) (lf 2483134469) (lf 2483134469)) (node (lf 3288637453) (lf 1135043458626453624) (lf 3288637453) (lf 3288637453)) (node (lf 5839167571) (lf 12013928496) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 130852890460196) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 136352529350776) (lf 1204243) (lf 1204243)) (node (lf 466967) (lf 9298167903037351002136) (lf 466967) (lf 466967)) (node (lf 8255135771) (lf 6493974564656153624584) (lf 8255135771) (lf 8255135771)) (node (lf 70927023841401) (lf 129757271130206) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18144022421519) (lf 1026916381881040942) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399665309) (lf 1135032460892930148) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 87969520418828) (lf 6913040483) (lf 6913040483)) (lf 3440943)) (node (node (lf 1017911383462019235) (lf 963880280748900424) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953940565910645915652) (lf 882803942382665736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742821) (lf 103363622961166) (lf 7315742821) (lf 7315742821)) (lf 3457381))) (node (node (node (lf 10134560903) (lf 711652313336627224) (lf 10134560903) (lf 10134560903)) (node (lf 11142112670088899641358) (lf 125354795728996) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832804037) (lf 15972810803) (lf 14832804037) (lf 14832804037)) (node (lf 8389615707) (lf 90165322760228) (lf 8389615707) (lf 8389615707))) (node (node (lf 10671562903) (lf 963857191004717086) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 1008898685977493544) (lf 2023575) (lf 2023575)) (node (lf 1567320846287716436) (lf 122054918258696) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3227907) (lf 8707854091473201627184) (lf 3227907) (lf 3227907))) (node (node (lf 87421577519247) (lf 963869285632622644) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 8412724196293774934056) (lf 4228341807) (lf 4228341807)) (node (lf 15906676963) (lf 655372) (lf 15906676963) (lf 15906676963)) (lf 3473723)) (node (node (lf 1026913085091496068) (lf 963886881576763476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535120437257) (lf 98418102239244) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958125) (lf 8707745986390446866446) (lf 1958125) (lf 1958125)) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 1026904287253135384) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737416622121) (lf 1135002773273673774) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150857) (lf 120958292295750) (lf 14430150857) (lf 14430150857)) (node (lf 70926889492541) (lf 11811815472) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10268893321) (lf 864783496760524840) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 864793393506025530) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 1071931485487415304) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293453) (lf 990899678751719492) (lf 3293453) (lf 3293453))) (node (node (lf 1297089471455674392) (lf 900827140340645946) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 35738221944865) (lf 9150485886046581620800) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808365639) (lf 999906875724562444) (lf 61029808365639) (lf 61029808365639)) (lf 3342663)) (node (node (lf 11745419399) (lf 1026938375871692886) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 135805524606988) (lf 1794255) (lf 1794255)) (node (lf 2007219) (lf 1062934181703106586) (lf 2007219) (lf 2007219)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 98965711314996) (lf 1335435) (lf 1335435)) (node (lf 11342766217) (lf 1117018061242564708) (lf 11342766217) (lf 11342766217)) (node (lf 7449862223) (lf 98417028759584) (lf 7449862223) (lf 7449862223)) (node (lf 16980582645) (lf 882793493264105504) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842263877932630150) (lf 109961632899144) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466515) (lf 1135043455203901560) (lf 1466515) (lf 1466515)) (node (lf 1117015867253227672) (lf 74771488407560) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023726655) (lf 15838576710) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 121508719730843) (lf 810743599766863918) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 1135023664799907924) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332689952801) (lf 10334978060) (lf 53332689952801) (lf 53332689952801)) (lf 3277089)) (node (node (lf 123705863905425) (lf 1008913531800387648) (lf 123705863905425) (lf 123705863905425)) (node (lf 869299194305052832) (lf 9298276029010826690656) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1646761) (lf 122054381387788) (lf 1646761) (lf 1646761)) (lf 3539287))) (node (node (node (lf 11074084997) (lf 125357412974692) (lf 11074084997) (lf 11074084997)) (node (lf 7315267597) (lf 1144052856904466556) (lf 7315267597) (lf 7315267597)) (node (lf 14430134419) (lf 16577495108) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 792723699739787300) (lf 2023655) (lf 2023655))) (node (node (lf 945853788618670227) (lf 139651064234110) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564857) (lf 783713207050420254) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 6936714436824497684488) (lf 16846135515) (lf 16846135515)) (node (lf 70927023808577) (lf 8707709976285125509168) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 52228882915343) (lf 1116988374428614702) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472861) (lf 1144050655263965304) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 882795691481792524) (lf 15504023779) (lf 15504023779)) (lf 3424565)) (node (node (lf 3557072931) (lf 1026930675532202056) (lf 3557072931) (lf 3557072931)) (node (lf 8412670170696942895236) (lf 98415418540040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980484325) (lf 120955809267726) (lf 16980484325) (lf 16980484325)) (lf 3424615))) (node (node (node (lf 1122313) (lf 878297595049787416) (lf 1122313) (lf 1122313)) (node (lf 105015240155279) (lf 139648446890110) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098999269653364932) (lf 96765009854512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8255135803) (lf 1071946878650204196) (lf 8255135803) (lf 8255135803))) (node (node (lf 7895918115861830975622) (lf 1026927928028200990) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 1144006674798854184) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 792708306576998408) (lf 139103322218709) (lf 139103322218709)) (node (lf 3482023) (lf 8117450201319434911804) (lf 3482023) (lf 3482023))) (node (node (lf 122608365592719) (lf 1026919680415924276) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 9298275998224501112872) (lf 8523341855) (lf 8523341855)) (node (lf 125909316706469) (lf 15972810764) (lf 125909316706469) (lf 125909316706469)) (lf 3408193)) (node (node (lf 1368103) (lf 1026937276360065108) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 12013060108) (lf 13490495625) (lf 13490495625)) (node (lf 15973843120) (lf 1062927584633339918) (lf 15973843120) (lf 15973843120)) (lf 3539315))) (node (node (node (lf 7379454317793767399558) (lf 1116999920173121560) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751783057) (lf 900825488254632000) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950551) (lf 12013535302) (lf 16711950551) (lf 16711950551)) (node (lf 114852565098911132447113276) (lf 11812208688) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416393353) (lf 954855489308098600) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 1026922980091658298) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 8191345235418162102280) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244303) (lf 122052099571782) (lf 3244303) (lf 3244303))) (node (node (lf 88521357631633) (lf 1008913531397734458) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862469153) (lf 9298167925027583557696) (lf 70922862469153) (lf 70922862469153)) (node (lf 13208400238163494748198) (lf 5369282572) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162443)) (node (node (lf 1384489) (lf 1135024763170685014) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 882803942785318926) (lf 1925315) (lf 1925315)) (node (lf 2056419) (lf 738678305187987488) (lf 2056419) (lf 2056419)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p27795 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17741f98021001a23ec2c58a2912060eec2b584571215278614d863d0cd2181a485c90b1d5238bc1228d569217244c4858d391aba356412181c10cea35444b38a35068222d2485c90b13ab38b41228e9e92170f3c00a800d07860f544fd8f6d08f601f2481c3cf002a00347478e8d07aa0f0c667884713f602ac03e84811c0e14a450748fb879e244c1f98021003e00341de8a1f03ae070c71543db87e6008400685930b1a166c1de83db121e242c47d89d5090a12444818f7d11fd275647d8015001a01f44a789b7936e3a3c4e5c3d31d3126de1eb83d51d19253e6698ccf0efb0f4466843db802a3ddc2cd83f3001a00842c983bd04e2078c4a783db00fa334c6678cd107a221ac17582130e5a1b7c38689cb13761df4294847901e203444db49cb811211fc4db80d101e205b4056882c8efb253c00680150b360f6c03e8cd307e600842c983bd199e33441e8864d093a26ec4e5851d08de335a397c31901160c543488661063a26321edc94f03c6166c2c683f3001a00842c983bd0bba19341388403003a121424884970882272c4ea8cc105ca084c39387290e561cbc37286db0dba1b843ca87bb0f261d843be83db13c2286c4ee89f5140e18dc21b83c30a3a119a4f0cceb13c227e45058619076210dc291844e99d70d4431b85371e3e15fc2e383c313e2280c363852913fe0e0433083190d2133064d289a113323df44ca49d5802a0fcc0068021077a0a2c03d8cea93970084202801f0b1a164c2a0859b0c76272a4a7c1e30b3616340108405003e164c2a083f3001a0ef42ee864d0c9e18ec201801d129e27542428491092e110466089cb9376272c4c8828b1ee1272e36386c11396274433086b11f230b1c3034cc180be330441a883110823df441e4cc184e2100c1f98089003e003414580ad03ae05b40c884e9055e3e3c66082df05ca252a660c1e3198208327c7c1c30382257a728c1c313413306393872b0dca1b743dd87611ca226944d089990c6e14dc6604e5186a20e0418c82a90d2e0c9c195896a93ab0fcc0068021077a09c400f886b10ee21ec4ea85370c6e0a2c0eb886703860b9410687270dca1eec2bf83d507a639424a7c05f03c609c4044801f001a0bac030882d137e0a2c05681d7132205b40e18351041a1cac36e876107020c64193894f05570a641554f8d9e1a0f5c77942af85320aba7c5c3c307623b024eac06110110f6e1ec83db13aa0f0c50d83b113c127564fa83b113a93e267138e7d048a353a7c3c2471ce13e161ab8f838cb20c1e14983069e5b19a47964f77811200540068f770b1e163442380af1efe01f27c0c3e300f53dde7c18089002a00347c08f8507e6008400a800d00ee211c42085930b360ef441e882d19a20f0c41a84791eee20c27c0c3f3004200540068f7f108e164c2cd848509220ef47c04f8387e60224010800d00be02bc42388170b2616342cd83bd107a2104416806110121214248883510623df61e183b11d1909b6044826d0b863df42e785d11f06017c05788171f0e211c404859b00c220b27c3c08900be02bc420884f08060fec1f98021001a3e1c4238593090a124424b83bd0a1220b441e8835106220e427a83c307623b927c3c08900be02bc2cd88469f073e0c7c38f7f108d3e1e0448015001a211c7c2c0af07c601f27c1c089002a00342c9859b1f0601f40578817107a210431b8089015e079478f87bb0dca1c9c7c282eb10113e160e182109f0700541f9800d00420ef424284911efe3e0603d882d19d720f4420883510620ec41e18cea9eff022405780fb01613df62ed826c9ef7070c1064f798f761ffc3934f778762333a136c08904d63ddc13682830b1a211a7bbc08904d60a0c4238f718b3620b2136c08904d63dc41364f758ffe1e527b9c6610d613dc61418593108d09b61e782710b420a0c1408841001a007c0eb83cf002a01ec13688169edf32847b6cf6d197532866508c9d07a2327a7b6c24519b109b60f2863707e60f3c0068021077a20f441382e503860834393826d0a6e1b9441a87bb19830f0c2bf426d88f21214418880907620184660426b84d60b341364f699ed2031a7b5c1b303f93da63b587078fa61c1a2fcc4c10225051e0a58147022e0a6c18885f905b10aa614c82a88d2f1a5c2f88694862b0a6c3318314968f0ba41718b4687470a6c187439f87460afc1cf4f6786ce1aca3e6c7cd0ed31f843b44f65859a0e6a236c63908d93d8e51c8a0f0d8226a239cc7d70e71036614f80d91e5d035606b80d50a16100c0144f618112027a7afc6f51ebb1f4c3d44f5b874a152c01e83b49eb309447a94f57807a08141e98f55809601927a9c08501293d46117807a9e9f0bec1d04f4d88d23d2e2f687971e931fe43ed476f8fe21dba7a3c2bb0e763d163ff87449e87088c03d4f4181d205da79fc04f01293cf6115807a9e770dcc3308f309e731bbc79bc7f10df503ce07982d88e231fc438842b98e261fcc37e42b7856e0ae41c24f35869e0a4c18e83069e6710dc2344f318c7a14143594f2f8c7e07c416c4f2d86da0c5a795c36d0cd20c4a794c42901450e261a981730711174e31e85d31e4f07e42c44f258a6e1542791c2dd0522071c19382a2973b18dc31c8b9c96cb0d3c1a88b649e430b7418d83829e3f14dc2be4f1d84ea29d2322c6330c892ab616e82e71559) (q (ReplayFast.packedGroup 6 0x21641398de5051620226f2c8590116022400f800d07420bc40b581d310c2215c0e08dad1bfa04cc6f24fd3834620227e8c2bb0e8a3f3e3728fcd8fc619227e5c1a310193f1606880cf11ad3f06308864893ff034406789ff0bce23927d7c6291063175c347473382e61ccc7dd8831142f26c43648a16906305cc39981671062198429a8907133a23fc4ad862b0d260d044554fa18ec23dde3f487e691ff0c9c7cf453582e6059c04586c911ee14d44a58f9f06320c8418a89728a6b0bb4330863d0c66100c1fd82990c561a3c2da85bf1ca2268430686490fca1b6c3da85510a6a14dc30389a50b9a1ac435788db86e611bc2854733906205cc46d87331eee1b0c47f833b11713dde0b987331f4620c446d83191f420cec4554a139eee285c35b8a129eef1b0c35e8a3c99af02241408f8e9313007c00a85cd0ba207f247fcfa311b60c647d0473382e620c446d8319067e0cf419a88ff12c61ccc7cf894892c722ac35e88bc8e6718f41b386610d623e7c2e182ed0c6617342e88963123e0794139835704b21ccc39b86e50dba1f8c3df86490bc615f247fc1731062236c47dc33f1119236e46d86c30d7a23ec45e8367117218f434b86611f8123ee045812a91b7236c47f88aa91b70e7c1458838906305cc32188fb093e0fcc20184e709d2022c41881231eee0c6419f8faf0d922622418c3f3080613a441886bd11fe3eea418c08b07e6100c2738cd7062a05b427486331062241c4ec8a1712fa0bb430785e711b60d647e2899d04f20c741c087610dba1f9c3244fc587e6100c27488ff832e20e2418c6c911fe17c4330888513623ec40cb883091ff007c00688ff0d0e3f142df81d713120ac614c82b09f8b022c18a8fb1032e3f0c7d888319062030c40f48ff81160c54348862b1312065c47f8fc390b22184725886491ff3ee4477c8ef018623fa7dcc81f1046392e1908f9e9313265443380c3129523ee0b9808908b2392c0b6898902423e9c342868d1f7206a40d78fbb11f61b2447b8867136218f41b985e70d6226642e685d101a2269449381e504e61c3402f85db015d3eee35e86bf13393ee618c801f001a0cf41cb81d302e63ee435e8faf9f5e241a7dccf89011222341398f9f12de247c7c7c5d104d526267e18fb11eda3f1436186bd1312245c272888c9313007c00681d313123e3c7dc8e28931326247d04f6d81160a6c7b64fb98116139418a8fbb11252626045896b147a0c841b383a313113e3e0e08f8f1f7225ba7e4c6610d213f1e145880c9f8b241c4be895b06423e8427288aa9f87059c27281a911561af436489b10c7a19841b986911f83175c3584fbf842619247dec72d0fae1faa7d8c29905e20ab2725cfb101160fcc201812309da007c0068e4b05320ac415681d705e222ac35e86c913623ee63308fb78b7e1a42725c08b07e6100c09184ed1156007c00681d301160c5409186bd0d923edc7dc8e4b11353ee6330896f1f763e7a725c39f01160c5409186911f7207046fd85291c963eee19088969f7325bc2ec863d06ce1ac27dbc08b024622327d8cfa709ca22347d8833d1f6b22ac364889a9f670abc2ad81d69f630c647d64faf9f3e256a7d6cf9f11253eae6fd8e111f5309146974fa78632100c1f984ed02ce3e8c7d2c33b1f413e8e48386c3122d3e867cf895b0d8625aa7cfc2ed0c660a4430881c11f3b19241518f9b99821f920b3c16714261b144ce41678d861b244d6416382c60b3c0b349cb8c7a272a7ccc5ff0d1d179e1b985e69f2f18ac3494f958332211a3b1c6e30ec53e4e14580b09efb0d9c1d04f7788060fcc045812502460d042734f7181120644056470b8fd21c2a7b6c361061d3d2e0dc82ae8bcf022c04480dd0bcd3cb6178863105320cf41564ceb8f361f063eb87c08fb31b943ec85ec99af100c1f9812109d133063fc873c82d70b0c15f808b01120584297816a946b19a43594a0f8dca1d1415d472b8fd21caa4fcc7ff0f7509b600f80150d621acc2e885cd08e209b24f8c2bb1e8a1c224f2cf4b1e65272e1b3866101aa1aca4ddc33f02511c36175821301e21cb43eb870c929f27c450583c31375035620183fb01160224010801f002a003428580d5030e058249fc62f055d24de04581249263125c423491381f601f2485c3d1177523ee0bf88aa87b7037c16c426d83fa0b620b9cf7704da0f6c2ed817291c30a64156487d8dc21c3a1edc271127e23ac2ee85930b1a166c49d881b05160f6c172892687b724dc29b88eb03ca18dc49583f3001a00841de801f002a075c0e1820d0e4e1b943dd857f078624c4242807d10ba01847b741739eee09c4045808907b6244c0f18173138e0f8c2ca8a1f108e0a2c05689a902da070c1728351041a1cac36e876107020c64195831d146a0c544c245e78a0e05aa0b9c5dd1226005400683cf11f60ebc43e858b1452240c4a7807d00f618dc0f1827101160a2c4d482e506a2084c393872b0dca1b743a887bb0ec205cc4fd83c30b0215fc2e385e714723cd44c2872f85363cb20b9c9a904e219042408a0f1ec61b1c3608a350cc2189c357872f0a0e0e040b988e092070f5c4e5487d91f60f3c489801f002a00342d08a1f0c7e0ec44f288470516075c0e1890300fa21f40308cba920726a420183fb08f6122c5078f630d8e28d433086af0d620dcc28548fb879e) (ReplayFast.packedGroup 6 0x1d0c0b986dd02ce00747d1808b032604a418c8fa484db18f420183fb0be217dc359826d0a151d0e0b986dd02ce284c1b3801d05f6100c1f984ed03263e9c1ce46dd803a05cc0458015001a122c24a86dd032a0494271874310b2218440b805f00f63dfc141827111023efc0f189270d8a250a440c60b0c1e27a240bcf711fa51d0e045812301121d0c056881f011202b4045812306323e7c40b4861922e1b1447b4743802a003403d8f7f0e860c64145834510c21afc3628a3d10e70db46fe48619f3e23da3a1c96b0d8a0a2c4a546e38dc61d0a42ec3c308d51e4e31e86610d5d1cce4f686bf13291c363fc87928dbb223400e8481092a122c0b9863305da1b74451889f114e183c32487e30dca1e54386819f10191c3621b86330e1a0f0c459863f0e6622240698f3309e613fc45e86610b9a1aba399c08b0112058c06b850502c222f41b286bf11351c36045808908d6119c06984f302c6222236ec01d02e61b740d0819f1fa51b7645c86c50d6e22f444d82fb06ce3f1c1d0401d82e61ccc00e86dd0e1a217435f86b7135a22e4045819b024a2164270896b018627a242ec70d05de18cc045891b147a1b1430589b110ba121c23a89d11406018406886490fda1b8438780f102da22f4270812490bb27b4061896f117a2166045819b0676048a386c8810d6e221236ec1730dba1c3442b886110b22174432c3191f3d21767b68fc28e1b1ccc36e87e71f961ccc36e87e70e1a017c04480ad10191f9e271819b0fcd1c3636e88570e661b740b982ef0e1a219442e801d10e605ac1b2839d06323eb447d487388060fec44980c31146137c23a85130a6521960b6819b031e03c406788888e1b05cc17786330e1e1b843f6870d0e8b183c324470d8dba1ccc38687451146217627187e690af0a6419e82f1103718ac15647458e1a05cc36e873309be1d143f3c08b13751d16796870f0dc21fb417786330e2f3f04449470d8e661b7400e81730e1e1b843f687090dca1e5417786330e1a19240c786330bca1824308871712a60cf47d8471788ea3cb47e288c712ae13fc234470d93da1c5c796861112dd1b7600e873302e61b7438686bf0e891c5e31987168e8b213c0cc88bc8e1b1ccc36e853102da05cc43388f70e1a265404581450256226a38bc70f0dc21fb4324414581860512386c2ef0c66121c23a89911332018406880f10e121c3c37286e10f2a1fb432485e50c1a11ac4d083c31fa91b7600e873302e61b74045812511361a5604581250d291b76271889b0d2b1afc45e401d8e6605cc00e870c828b226c1a0894a803b198431e801d02da14c42978f670d661abc1a6836d06e60dc42e185cd1f5e1a5441881450c56234c06188c68d2b18cc42c886710ba21bc43d82ed03c609dc30786490fc61f9c37286dd0f761d8478f838110ee0c642df8696828b14c47d780cf106218ac477862b0c120bbc48f81450d2a0d0c0cc8fb8828b0a44304808b0d1204ac0a2401d8cc20074304860d0c1e184438b86930d1e16fc4af8341115d1c5e27184df114500761ed86610c7a007429584e30d660d341b68371111a214c4448897019e0a4c0a2c2ed0c6622440f18fd0803b00741ed86610c7a18cc46b834d06da0dc446286af09e6140c40d885911ee23cc47588c105de3f14149816f1f9e1c5c3a281450576094c709481b8cc218f446b88c50d5e140c1b8836d069a00741ed863305da219432487e30dca1d1440d885710ba21cc0f180d30575206e330863d0d5e140c1ed8fc510352316356853290370bb41b8834d07b618cc04486490fc61fb437286e10e8a1c3c15d81e3124e23140b780f100be02b440d4865852625cc43288cb02de305246bc01d07b6198431e86331bfa1ac435985c30b9a1744279850313120bbc7e2890f11ae0a44149891f12e6248c465862b04ee05bc34785d91835243e045808911ee23cc47588c1121e0a4c1a7816f03d20aec3a286e50e1203c402f80ad051f0494406401d87b6198431e863301120d9c7b38cd71bfa1ac4279852b0a06170c2e6898905de3f144ff801d11e623ac487829306ae07a415d87490dba1cdc12c82710162205a00ec63d1ece140c66b83671bfa13cc35885cd13123f1417785c311ae0a3c148801d05e2247a46bc63311ae24ec4c181e306ae3f4246bc63303ca19243f186e50e8a1e543dd82bb0afa17ac234897b06b2235a48fc633123e25240f1835705263f42516c7ff0fc527fe304860d0c221a4c347833d0b7e257a4c4c63310b2215c42e886510e60bb40f183570526034c15d87450e9a1b9437087e30f3a19242f284688e1b262438648e58c663f32386c7330112394448b8881135a09e4472870d00be212c056819911711c3651689ff0e1923960b6816f07b62392516c08903be07940f18a2d12863e3e2e6837104dd3946399817301121b1430588f71fae394413882731f1e249a7ebc08900be209c05681991135394617686330c921fac36f872d1f7e08540f28e511fab162c4d24fbf85da18cc7df4fd390961b144134de58fae1cb24c4c73313123f4c66b881a93131ccc0b98de513123f4e0d180891f2526261b38dfd05de18cc42588230c160c9432c8357060e3f3c3a843db811602242828162803b18f400e80150d621acc13689890a0a0f6a6fec08b053619a418b4de586ce1ccc66b885d1fa6))) (q (q (ReplayFast.packedGroup 6 0x1a4e29786410cc21acc3c982cf08e617d44184435803e119c240864102d60074437860f0bca219c35f88850cc2140c3598793059e173443d8473086a17d43f2868f0b2e1b6c2da88770f6a0ec429b854e8bcb1f9c4294467879e05ac00e859d094215ec406846702da24da2bdc2891efd119e1e7816b003a1674250801f0116119c0ca812488cf00740b5859d079e128417f801f08060fec233828703420e841b383650a26229c45e888909fe383a233c3cf02d600742ce84a10c66007c2bd8999132a183c2c889a50c920f0c3f686e10f3a10dc04580890e2e119c46684f30312058a2bdc16b003a007c35f84350fc61b942bd88bd1e7622222bdc7950c66228c45387170b220f0c45944358c660ab433086490c121834307868f0b7e2772156c6330e8a27b20b5c01d0b3a007c314848b09be121c23a816b0b2e10d40cc8853003e05ac00e859d0c52122c26f848708ea165c21a8199113e05ac00f801d0b3a18a424584df090e11d40b68597055a10d40c68fc5011202bc02f81a30a5e17944fd89a9143e18e417380f10e121b943ca87bb0b2228a41e185370af611b42e1869d0f2628e22f2c16d05de03c4384870f0dca1b843ca87ed0c66164432485e50c1a286c42e89f4886b0fcc0068021077a211c4168835101220f431982ef01a2183432487e30dca1e5422f843508d60f0c2c88840855b007c00e862909be05ac297859d050e0a2443086610dbe1e4a0b5c01f09be14cc00f8475090e137c2458629003a167404484f30b2e206c0b5866110e63cec34983190bba02c4423883d106a204440488230c661834068835905de19243f186e50ea21e54156830682d7007400f847507f61674201851302d6207c143828910c3209c42386bf109d207e04480b1108e213c35f826d104d206e1f9800d00420fec2028597077a167420180890d1e198428985910bce177c2ea836f02e5179e1438225045e206c2f389910d7e271a40dc5e713a1205e16781008aaf155c303471781a610dc23546dd8c7a140c35982cf08e5179e4db8f6e8bc703ec03c45358522184438b431588a2181a156c5e908d109b61b283a082e707b4133401f803a167413683190b3e007c30486290c5612940b9833f0a6a22d414382ff0b2e0d9c1d0819d103e20f414881c70e2d05ce00f8629003a16742cf84a502e6176c7bf85e682e700742ce801f0c520ab42f7862b04da1a2c30485f101161ac40b9812510c105ce156836d062a0a4c2cf84a50b2e0c642f182891072211c0b986c91342071c4a545e3855a178c1b6831505260b3417f82330dba06e445a817382e61c5e31982e31f39007e0108405003e00742cb85910a82167438b82c505f20bcc15688d310351c5e00e859f0b3a1c5c168863d0c820ab425182870742067440b4717803a16741368717055a0cfc29a4817902e211a38bc8cb0042101400f801d0b2e16442a0859f0b3a09b420183f3002a0034330881b0bb6175c469868f067e0d9c0ed84e9074211440b68607059208cc02f80fb00f2062c44488b510a618cc17780cf01e21c3c37087ed0e2d206e33086b110363e42469c089003a09bc3308021080a007c2cb85910a82167c2ce826d0bb6175c34788d309ca11444f0834291a7007c00684a51efe20e40ed88270d923c747c448cb8042101400f801d0b2e16442a0859d04da100c1f98299067a0d0415686610c0e206c2eb868f08a213a240dc66108060fec3c988db0d6109be1b885d103da09ba136c01d04da0a64179881a862b26144b986c912f909b600e859d01160c5400e801f001a09b4330853f118e076c46988d70d9225f44ad88cb140d235e006801f03b625cc4a589a1038e0c8471448d3801a007c0ed898512ce26a450f88cb8636071c71448c78c4e3eda457c59703b52186455889b0d9222d236ec1910bcf211c41c86c9104d178e07d84a5093e01cc2f381ac8a7f0be41b38287073509b6136801d055a0a1c1cf85350326167c252453592c622d2156c8611ec509b6045826d09ca04aa136c26d003a167445a426d84da19844b1426d8c523ed43488963003a0be431e83670d6217641cd417392b61b244a5401d82e6216429f86c904da007444d808b0245059e17a82ac803b059c0b986dd04da2184330863d0a7e1b2447b801d08060fcc00f800d10ca252c14c862b05ea0d0429a84e908a23ecc303426d82e614fc42c81670dba007413688570d7a246c2f1886512dd2206319860f1e661924396ca2d0f2909b617d836704da0cfc1ce426d85f6100c1f9863d13960d9c330847b0bce1ac41d0826d09d21b7e2ec868e8bc7022c18a86bd003e003417d839d06ce246c4b7898d064207040e98e288a7f1b740b9853f0bc6059c42b853e8bc7241c4ad88651eda392c4be453f82e61b7448382ed02ce00743198861133a18f4330888104f214fc32487eb0dbe1cb410685e311fe256a2f1c1b905ea225a29fc2ed0c66178c304860d0c1e184450389d912b616fc23d848f05320bd444b868f0372114410686070e4e14fc3728a0b129e1eec2bf48598dba007442c88ae9183083415d8f450e4d22be41c81911155225e31582ae910302240ef81e503c6282c7c7893290b305cc3648859003a209c0c8889a90c33eec50b4859803a064c0ce880c902f20e435e884e82cf1b740b981670e8722ac36188b882cf) (ReplayFast.packedGroup 6 0x2d1a08ac08b022904460458110822f022c08b41198116046204dc0890135254e0448f288147022405146af8c7a1aba4a7c2e915590c5e14d83168d6318f435841138116044a220c3ab08810eee1d483ba8d6b18f435a40bf853e02fa4a5c63f1e4d162631f85889293186c7914541875a15021dcc3a907710f061d483c0877f0ea41df43bd87520ef20dbc29d036d028604480a0813b022404e44738c8211ca04fc429013d250e3198b9c927714c441348cd897e2332413c409104d24de1f583f709d124ce12e8f6a926302a404481490bf206ac00b80bb07220e6404d892b84ba0b623eac7af0fa9249e2ac85670c0d248e20483a908ae0f0248fc69d0b951eee21384bb0a5a1eea48dc0ab01030f8c0404095809e02141d386e90dfa1dc40318065012602541e380d106ba078c460490f80ae243a48bc457093923ee04188fa921f016416c49078b46172a460c7e700c60bac46048ff9ef20832479c3d1007223cc21748fb805a23ea376c75d0dd923ee47988ee91ef1184070849c91e71e24378808c91df0f5421748eb848a38a2040c0fb045e01fe03f800b0101236e313869091af0ea4204845700860eea469c04b0fcd077615d85ed1e921d1a0eac1dd0022075204fc08900ba098c04f48d182ae0b62466c4bd0c0d212e425841908363c5a465c23105b11d3e15d87650e9d1c4e3f98712918b187c34848bd807e08ac0ee4555875210241f080410aa922d611f8d5091671ba4378c7f30de1229e1d5840691370ea402183bc91273b7c33a8ee091130a6c79547d3933e26cc35e89aa8f531ea43e9876a910b2d7c5ad86bd16c521ee5438a810d7a2a0a43bc52709a90c4e14d831290e715ac0ec47bf8fd21efa40dc81b082221cc74247db8fb617b238dc7b10e3521ce40d8411047a08ec6c7486f89a621ae3d387888e071fcc38148678e3e05ea430c0cb0e0b1f8438247998fd21e6242ec1ed04d10c4614d83108e431d7439048598b6616c4303481f8112207a429c00b0032075a427c3a900820f7c1de484b908e3c0c20f8efe908f10542098f0890831ab4287483d8cc60c4241ac3ad0c0d1d6e3f9875a9063146426a482d85f20e6a37cc75d0df1209e22b84e88e3f1f4c38f47a78fe61e9a411c4bb0a1d207e05080a300aa02d240dce83047a3a7a408c08900aa029404e480d8c8218f428948098c8218f428447fd824206ba3f3c02d00c91c563e987148f9f010403e426784ce17523e5c29f053a00a23ddc1530a150ab601c82ac8f2b020c01a808c8f0b053c0a882d88ecf079478f47518f5e1f3a288c043077d143628883f70a191d161fc84010a151d0e31e836d14691ace31e86b28e7f198c348473d80820f7c1df41678532059a147c29b051d1cce24481a88e1f018c37dc6fb0fe21b9a384c58703f91bae3c283e88db715ec3c44695885a0fee37c875d0f210c3e29884ec851f0dac187401d803a0a3c0d181971cfe1d0c45a859d10b10a3e00e828f03362032147c84b1cfe007441c828f0d720bf44278367073620340908e770a4639e21edc7e10dd50a3e42386c3107105ce3a188b4803b00747014163945a1ff206ac7f30f95007673f80d502da058c00e884a82c7022405840d582e605b404480b110720a3c06a880902e20f6c34a40d582c61c24147817302da19b420183f30116035423d84e70249035620183fb01aa0d9c284416382da022c04481630db61a52384c08902da02c4406428f82e602240b680b11072209c3638e7e82e705cc36d816d0a560224058828e8dcb120428946e18382389a0b9c1730d29119e1b382fd07410c26149830882e705b4044817307b602c441343db81160224233417382da022473f86bb02e60f6c058884e82e705cc34a46df8ffe1ff20b9ce7f0d8a04bc0b68089016224c40b9469582da022434a46db8116022436d8df10266373a36dc08b011204d409d8da68d2b02c44084693896604fc084464b859e0e822f3c19b073d17960cb839e8af71fcc3b3455588ae0eea233c36507420b0c0b042bf8e221bba156c08d076609be37c875d0ed905ce408816f101105163f4873e80e71ffc3a8401f8c66192a00ec01d0112007c2ce814502e605b429782bf08ce0a240cf80af00be01cc4e382ad132221ac2cb86330d7e0ba406789bf13a203c413787930b9a1c2449585c313861b940f487bb1e3d119e0a2882d0b3e007215fc1a30b3e20b20b9c089003a05ac00f82bf02e510d60698880857f14ac147c08b051d0ab64c889c711a21afc79d89d082e7007c29984e3011205cc00e4145803e007404481450a62138c0b9c80d02d70a240584145803a167400f814502d624dc45a416b9f2a22d20a2c01d003e051417782e905c605ac0b987e7050e0e7c19e889282d705ac0b9c8670af6209a0b5c1a10bc905160b5801f086a05143f388571126030c4514145803e119c320808b028a049444d86950cc2140c35988c50f25051621a816b003a05cc4ca860f0c66165c4d083b10c921f9436d87b50b22269429b854f0b6a051434b4173803e14bc233816b001a0fcc01083cf0776007435f86930e660ab43f286db0e7a1ed415f81730b2e28920b9c60f079e167420283fb01120ec42c88a310a6e153c2da85e70bbe05cc2ea42bf8d7e0b3c15f860f0c8211cc2fa86010d1e165c2da8a2507623c8c2aa8f4b12dd)) (q (ReplayFast.packedGroup 6 0x18c41574e39848e091471c4e439c9e3afc1208e429c9f08ec11b8e4e9eff3f9c6b8cd71046a352233ec6531efe19f47f8c7a310013fbe20b842e9fdb1b6c2174feb80760eca7f4c42f00763eea7f3c23f047208f469e4b9d8c222e723fdc6e30ff53f96208842e9fc700c47f0c04900c93f7e487807c9fbb168c20a87489183012446086ee9fb704bc2854fd98f2a3d7e7af84d29faf3f0c1e88fd58f1215ec4c24fd38952104c3a544f1809e0f22275c4eb07de13c27e7cf5d09b13f3608e85f89f97013c1e34fc7898e0534285484b895e212a7e2c3fb08611f9e01680490fe2024c3f3806306ba033c13981e30fbd3f0e1e88ee09f83012c1e34fbb8db60eca7dcc03901193ede2148f609f6b07941084fb38b26075a7d7c60d0c893eb60308fbe9f4f131c08a41f380521f2c0f982d89f4b033c0b880f09f470f442164f9d875210242034f958cc21a3a7c8c6110c913e3e0cd833b07393dfe32986a49ef30dc42e8895e9ee7173435a4f7186a60e127b7c34102cd3db63c5842e9ecf105c21787011ea520c625488309ec712ec21284069eb3145c2154f4b8ee61f6a7a4c52308553d163df87990afa17ac23447458e8a14241b986b09e871e2c1ed89ba9e7f1e2c3ed47bd8f7a1d9a799cde50e813ca61068f290aa13cb60548153035924c608e89309e5708347928f298f421ca2793c6f1011926ee01789ba9e471bb421640f581fa03d416c4f2191821b9a78fc4af09a50fa61f48f5d09a13c7621381530139117622889a088ab16bc2d6845d08aa181a380c7010f213c5e3a487869e131e1c79b87f89dc3149421646ed8dda1e4276fc04b116700b445947738ee61e2a728c3fb0119392e43584d89c5312bc3a547f382a61fca4b9c15312e527a64f484689c1f108409d80969bfb131c0b443138cc60c4a495c92b02bb057404e4df1898a101a6e7c04f083a024a6d3c3e300fd258e1f0896299af108c7ac4c1b8cea149c26c4b9d85c6191a5afc2d304d1042605c8108968f19a41b686b0930b00ec4c24a9395122a3c1e18a92955b14ac2734a3d81c201f2465c21f119528e607f80f705b128d637887949463107c3a4492b813a24ac7b04a2d8762268a514c15d02be0b62495c36f1255289601f8055014e3d0a4b7c4430a37146c4b74a1f8de2201a50dc3bb077a156422d4a17839600a2509c56b0a21042609a84b3021122ce45989ba9417099440f4a0780b6017416c48d182b22342501c5dd016127ee312864f055501e603c89fb00f927fe3a7879f08d21edc25584d293f708bc05849f5803207624f6ca0f0e4e084a4f4c74f0f3d2776210813b01252766237844093a3013c20e89cb8266271e04989c39e7202324dfc0e9148126964d2808c937703a403148418a321342137c26f108126de04687078e0e1bd24d8c461088612824b1c40b12c523be01f88ee935b072401449a982a6109c408409f814a10a404f878510211ffe21487fe934b09bc1da49a18b5e16b4303469381721a4a4cec8cd0c0e16bc20349998752102c203489b8816226a4cac02303ad226e2b7889a8993132430348a78d0e1a0446688a70c0d22ce459808c9323112c1564923808615bc491498d8896031a4c4c0a500aa0f842f149638ac6258a4c2c44b0765260e021856f0781155e2b085568eff15443d7877e92fb027402d82d892f70f741de48058846201238ac71507d125ce213850e88b7114c22d860692df12a426940f381f203ca3b6c76d0df202324b5c56503ad23ee3b786e691df08ac03b48c19e6e024a425c0b90211211e1e983b2837f032c0df86d8900b01247ac455b836a156a3dec7ad0f791d66297850a8ae31d64402455f8abe15c4303414182821d3a420c44b076d20f6257810b8172042a403c02d01191ffe05482611ec11fe602480928ab7156c3fbc5830a811fce0548261085202823f8c0491ea51fa6115807c8fc319a41b68310845b09444b3421d843a08b416c47df805a23020a3c08b028d0ab604182ac8fbb104447d47db882223ba3ebc42510811c5e31c87168d27021c34947678c6e1d9a3e3c6371e3d15fe31b857e8b0318dc2c0457d8c6e15f21d9c3a507650ede1d283b6876b0e941da44698c7211a23dbc6391e65191e31986468c9318cc324446b8c7211aa353c6350d4d1aa631a86a88d4b18d435243cd874e0f32083c087020d042e043810a878b0e9c1e243cb874e0f2a1e4c3a7079104260438108812f021404b42a385220a8a049c08501250f1e1d383c68f6b0d3c790408d810602323d8c29b10791d96425875d8822211a36ac7650da91d663b287588e631d9439847258fd21c9236cc75d0db11c063ae87008e971fcc3a540098fe600223cec7b10f3906c63eb81b08f5f1f5c3db47ad8ff21f6a3a6c7f90e991e8e3fc87f68f431fe43da47538ff21d4a25cc7ff09711e0e3d788068daf1f8436b47738fc21dca3a4c7f10e911b4e3f886d28f031fc43d645ed8fbe17b23bfc7dd0bd916a63e385a889731e8425c474d8f4612e21f4c78307d11d2e3c083e88e931dfc1f442bb8e9a0aea3a3c74b05751c963a482ba8e471d1c15d41b18e4606c236ac7250361002636a80088db31b6400446d78dae0022369c6d30011259e20e80851e7d258e02083bc8e7b0ea439e495f8c7a3dca288c3a90a21256e31e8f668bf3022c2fc495785da) (ReplayFast.packedGroup 6 0x1c4c02a90e508523d84115803f00aa0f8c03e842900760ed42a18a0b03b20a6440f4a0b845600fc02a83e300fa10a414e881f9416207c68f81091ab542661f19098a1cf1a64483436986d209a2264c42702b6132408c4c71977a0f4c638415f84ca057c4a9481f884e439c40f826504c628e2873c22b00aa057c04c90dd1471439686f8d56a1c7021c257905921c33f743c350df87a23552505c055007e01f411580551416098c86ec5871ed5282e07f8a3911a2282a38ac08709661c5408447238ea61c8a86dc44b0a3543662608114989b021c626468ba1ae13a434588cca1af13b427584591199285e0e88a16932b003c4ca50b980aa42e20aec05b02b943060ad8953002e0462818c40d2062170284ec0a904be054404d499d881a2672824c41b1f813f16857908698af104c626c4b30e9130e611090c0986b109c02a80a7125530562928c1498430a7c14d8116982b147c2948f1898170f4421749b787a23f92430c11d029217e4264c017013901de1138076861f132c264417182e20c3c2ee8c34861f08dc2b28c2082e305c42ee8c38857f147c824417182e23134206868d02421704200830e82e33134206868d0b8231142d58861182a315c60582bf136e1e5420a81711f892186346840d213a110c43050d587de434e20085c0a1a31e248254c39986a08ec61c50cf9eba20c2866c40d0d1a13ba865c62b11c143267e2808ca18f109c0a980a0a18b004c01381d2857f0a5c1498039057e041a861c4270145430615281d4a17f0fac1fc85c0855718bc155497d8f0a25f285ec64101ba0b6285dc2f120bd247e20f891e883310643c346db8db63d621fdc3fb20b142e60538f6094370f7450d43498f260d227e1c4111f853d2620a8f489f370b8c7cd50b78c1a192271cc23f1c7123ae12388ea9f1f0bc47c74991874a264236ac2950da906c614a81b08d4b0d94352507585c641d2278c41d09e1418e1ad90629f230b8c7c849d98986276285ac42702be0dc40514fa186763e82839c33d20e5393e17a8e4e9edf18ac7b7455b8b62156a551caa1150e1b1455150b3a15e10ba858c8e103a942be36d83b4a14f1bbc0464c4da14e3132430c039052e0a444308fb88a03148434e8500a15b1a3484e50ab845601fa836c03f20d942a625d852d09d1429e01c829705221e54225886084df00e41378794a14b148c218486190c21bca156c3a505591b6620b83a5010a0a5c14a804907ae00cc21786d90f2126de14b8291006a26da851c04b1fed42867ea8ee0a13f10441ea902e955b12ec556509d8982047c277414b82360c2c0a58110a13712a47ec47ab8f561be43ca5099947201f22f1c055014a178a7a8c04107c23d427bbcf770ea9425e1e88f5a9eb3104c7ac50878826421a84ac407106b0eac41a43e587ca10b2849c04b13754246018908f840a0b4a20cc3a7095210643a4508d8982047449d508b8ac640d280bc4d308263d7480b50898ac60ee24c1c40b13053c2620b8f091dc1421e28f842c946312a45184fb780aa029c7db46a5830e404a2b8c35b0cba0c1c2b886a49f3741d47cd8b9ca10b11c428543498d6a1d0c1b38348a0fb184c83e508389ee40a20b3c63102cd42062dc867aa0ff071c151507d8b721964192867aa0f71974183401f85d2007a3facf750fe941e60308212a0ef078c10650758c220a8a839c2f120e318ac155506f848a38ba836c22303ad41ae1b886b4a0d3194c35348c1882e2304403506799820a8a832c7a30fc928d651a8788a0c71974353506185e618bc0e782aea0bf0d941ce4fb185ee238239bc7250e6e09627d0c6311f6126de4db80c491733e841c048a39146133c45c4839907620e4014505d9f961e1a82dc68b0c0d1086291904e827f108409f50598a4a10c2829c3ff0ba90b4e02583d520a508ce1698232a0a7414c3ed42a985ea0aa2435c86b09a93c5e78b842a809b013409b8092a0af10bc50fca1f0f113ede1308fb6a0ab105c024842f20a71bb40325051946a1bf22b6c3970ff915762b6855d0c0d413e7e28794a09b028c0c68f60a097145c824c4130861411e02083bea08b10544c286db1e91410e14983590e9d41060f2857f8a6e15fa81fc1390ff140f620a84309f9710747e5477f8b46169c3bf503b83ae07540da82a70c0d40e601983d7076540de01c83b2a06b0f7422b90009f971dbc79b804f1f96024c2308fdaa06702a412f825d01ea1e140d65031881a10042de84eea05f012c1e4502d8cda16ea815c3b30f52134215fc2bf011940a606987b69d7f00d475f502780de0bfc0804ebf811a104475f4f6d8092105c03183db1ed940963f78648a0470124459482d850a20b2791cf2300c5408602583d300c5407e11281d4a03b083480dcfbd0c914066145839ea02f1e3421646958d2a023280ac53703b9404e17d839ca0230f6c3c58432a01f0a0c051500d8c92402e3d087e493eb002c4fa5009882a10ba40bc2fb102e0e72803c40900820f02802c41d1f95400e20b842c827f04fc3fc500188120ee27ffca4f14a20ec452b4ffd8a0a3fee1b986b483e30b340f883a1051601ea7fcc55f00860f027fac2471ff13c860248f2100c937ae68f82471bd53dfe7fa8f7e9ff3090471a4ff787ae00cc031470f80921c3c7a94ff5847e390a7f9c787085d3afe3788789085d269601c89a49c9f)))) (q (q (ReplayFast.packedGroup 6 0x33a2146c1ab1462091c0548c51051a3a947428c4718962ec2146c69d0b4600e428e842b0f121e3c2bd87d50f060ed448f85b904921b3c1ba828c98a302a47578c5118a63a1c5d8c531072e339c2b680fd206528c60548f1d02a614bc21390c70016006402e886104be074c14c839981ea25f41cc8f2c9173176c75547758eea246c0d58083074a091445c85a3176238cc51887871e9238ba5d8c24501523c740a9852f218e0174430825f11d60e5c5d847758eea22e612285db1cce397c3ee8cae8eeb170c3ba87650b4605b41388039048a091c719869d1c5e10ac28e87890f1e15ec3ea8783076a247c2a485b90d9e1b2c1a882e9117219223bac91b035602a429790c704921dd25d8c1ad01ea30ac5d887dd18511dd62138153048a38c465d87751c5933a601c902a8f9b1f346224ce7872e0a32215c51d0855333686786f487d3107c1f44cc992363342657c91b19911df62b985a0835706ac657891b0efa334a657c90303550fa633a85a301060e9428c84a914620fa43e483b11889318e48d8cba9893447412283d71c5d31162d185ba8fbf438480441ab988a06ac3ef8f270f121f6c6dd4c458fbe36f20d5c7df035602ac65747df8fbe287e01c8ce68fbf06ac055827119a6176c12280391d56311462487df0119270e01c89c28e1f14c47fb41ab848a287c0d5891b222d06ae50f891b03561c3c6668c6319b533364c88f128e1f287c48d81ab0bb6089401c870f072e0a346668ce79ca23fba666c249007233342118cd31387270c3f84ccd93223c42387c5db048e3a146318ce9208a339a0d5c5db044a00e42988ccd072e04842b6828d03560924097870f082e3fbc38080968e1f09240708eab08461c3c6694ccd848e3a146318ccc943f176c6de891b1b8632bc50f9008a22f38bc1228cbb18c700e488c8417048e091401c911704920a342ed83971fde1b643c4878f0f0e1e2c2bd87d51e6e0f6c1da87e70b6e444c63147df8846012437786f31e6e0f6c0498f530fbe018a88ec2451975446e2db83b4861f0c3c08c4fbb9f7610ba88cc1ff20a9445e0248f668fbf033c1ae82530fbd4456273831588b20c5243bc67510ed444e31a86370b91027e20a8fec80ef01540528077013d2fce1f18be081f32fcc07c8e76a20b047486c433586c20cd43d840f9a20a08fc07c41b183ce06c2181c64f060544461e988d2a1df43bc031510f86fe05ea886c3ad036a00a22d3c2ef0c9112c62d384b10e91441e2608118a20b2fcc75450f58de21e2415f4bf397e60f4487a8e749cbb08fc72e50f581f208fc5f983d11d3d3fde09084ea9cbb08dc72e4fe78f123c9e01c8f269e7b0bc416c4bf381f22fcc79e4fcd882a28d42174f3d9cea38d62088c4d810623ca5f9c0f9047e2fcc74f4bf58a5210ca5f9cebf01f12f8601f8f3c971308dc71a45e3807e178a49bc41f1899241e213815301451dd620d87bb0976118428790490d321dd43ea890681f303e46ab47a9930a1ea4257844b09a52186320863d0a19196e336844309d503e632d80f907a236146b283d707a20ebc650805501f61fa440dc2391a81169608e893710c103e66a780f90b4a104440d8789086636042918d88903710442bd89851b01169607c842f0f1215ec4c28d5888e3012c2d240f981f2196c298847100b601745f984150822104c40d8d831b0e2f845ef812102a612ec3eb82d901ea2e225f9c047085e1e2c1ed8ff701c21e242bd903908861e1c3b785311aaa3f043bfc4610bf9169601985a488e31dfc20a84111b0e104c208840f0a62360c0a987bb0976203405184710fae098c40d8bdf01ea0b640908b89872a06a23bfc5311aaa10bc3c4857b2072110c3c583db0f0e1dbc7e090a308c21b6e07085fd893a166c24f45a585a63f041e490a301a243d20d7c5a50efd053e0a48fcc81f3053c64b4077807e03e403b414f829e196c4d48bf5220a06bc2fe86da835f2f3c5f781af17cd17f61d785ef0bf617f45f58bd108be15cc225854b07c62e2236dc65b01f602941f1807f0462441a0d7c6db1eb5069e1b1839a829f2fd48828fe7220a196c29880fb17ea029409081a7035e0e540a7815101f602944d483af07c601fc10f8bf3221a17dc3028bcf17f615cc2a5851d171d443610f83e3119642f4885c63b09452fce5f98bef0f092fd632d8bf5135244266cd8d951ae3145c20988fe97eb441432d8d710a6203ec5fa8bf7014a04840d78395220f027c2ef51058cb623be052805501f623ba881c36304d144062d1841b0e9143fe2d1841b0e9543f63ce8468a1f70d9c35a465b8cb6355a87ccfed1eb523fe7ea842a81df1d9c0f280ef11fd3f3e4c2844b1f9e1daa87bc46f0c0d43d63db8ceb0ecd43ce28f8eb8a1d3012c8744a0b810e282a878c55b0c0d43be06086d2a1db1f043f550eb810e315a32dcd2f0cb6439464b90eb0fb610cc2948d88a1d71e2c1ed90931aa923964fc88e4a1d33d0c3ed4f258c322d7e79287c713f21eca32dcbd50cb6355a3f4c03f07c61fa2505c4af1fb927961678b5e817702ec01446479f7a191a40fc299053a076232dc65b1ab9089e113821905b1196e8728d550822302c3c4857b1eb634e440f8d2e80a30f241e285c9000a01447ee865b09f6279240fc81f045600fc02a83e300fa177c131826517a628e240fc5df1aaa104460587890af6) (q (ReplayFast.packedGroup 6 0x39407181790ad63a3a0bcc3cf1d1e010c20483bc81c7038c07480e500a22f443ca86f70de61d44382817903ba0d7c2a1856b1dd61df4778435f879e00b4747832f844a010c1df8443019a0a840ea41dd80a23aa20bcc3cf17a2014444d8e8e81cb3b7c071ce0b00a330d43c683d117a2106c05380e519261bb42ee8ca70b4600ec0538bab174e08941e8841b074e40243c4878f0f0e1e443ad857b0faa1e0c39083b3076a113422385430a8a01442ba8579195614a40538bab174e214c0ea893305421c5464d837b0cee05e40bd832f0d9e0d7c07180eb0cba077238ac0a717522eb461c88d119221c546528427125628a480748d1987223442fc40518ede168c20d83a700a11bb605390a1194503963c683d100961bb40724bcd87b61e2c5fa8d9881cb1e345e88c35037209c42ee80e51a6924ae213892a81cb2f2c5e6803307a2402416987890f1e1e1c3c5857b0f061dbc1ed9039076a427c82490a3089a111c2a2857901da039410687270e6234dc7ba87d90fde11a4337869b0c9214743654c359a821e366778c3517a2106c0538c51193a010c2b585dd194e370c1e783bd077e10242218ca31956149433a84d91eba1e3482c4dc3814e32742ee8ca70ad6010c1ee8d4d077e328c2218cab0a4a3d2433a8e4a98a33144677cd2f186b2f4461a89bb19dd3406292904e99df106c05387950de21e2412f8cef1a9a34046d7c525207930d63ee8c349a9b15ac81a4d418106106c4794d1d87a23b7a61ac0a719692f465e88c351c5d32ce2a1902c986b029c61a841b1966325401a808d0de21e2412f8cca986b0f540258c350dda34b261ac3d51dbe37ea5e8cbd1186a314469782450bba3842628c3d500961bb261acd570bba36ba5e8c5dd17a130ce00789d897a3029c64b8245014e3362545caad13b236c2512c40b07ba42224ddc3d51dbd1bb64dd86ed20112626263815b02251f2e1e98ede8efb19d462245c9814e334a27dc2ed04190f164d08cae82af01044c440a7814e01547a88157000a30fa0abc0a700aa3d440ab80051f6e3a520abc00500aa02240ab8c3d075f0ea402087ca84bf14a4218415d9c5605661228d5282af246c0ab8005014e01547a88d5282af029c02a8f5102ae0014747415780aa029c11783e300fe03fc61a8415000a3d4470387950de21e2421882bf0a523be2002cc511f6e30cc0ab8005075e352a0abc3cf144a0ebc5454005923630cc1d7800518a2350a002cdc3000a029c02a822f1f01001661983af014e004401f8d2d17a22f3c002824904be055c6a3842702ba30d410e877c82af168c843878f0faa247c6a64005875e2f3c5e88d2d082a168c1d28055014e3d8404d84271a82351c38a90871a3a1e3c3c3815902ae1f543b7821d07c601fc51c81fd0aea17241e483c509f600147ee4c33923608bc619409f813e3d6a619cc33075e029c6f1842702ba42e412e825f07c601fc07f8bd49bc70ebc6ab83af1b863d6c3b4878b1a5e421c6ad4dc3875e36de2ee8d5c97ab2f545e982d8976300fc5d84c33875e4392545cd4307a235023bec0ff1b4d181620a84131b3906960a481a48bf70344440440f9fce3f0a1d7c3e3014e08bc512877d018a0ebc207825d04be177403f85fb14720a642fb8605186615cc5458a69038a29ea207c5dd014e01547b0840f144a020c6d788f313a936c6342905a8efb17746d845fb8c7618fc2f785fb0ef936c61e78a251b5e0f444ea4dafa0de3aa267bc1c50a6923ae4758cf699f737f408b4cf79fea3a22110c221042e0b62674c2411d11339e1da83b30a86110c8184cc988223e8a62bc1f303ee0b6250fc5dd143d111630c8445035d287e0628ea9143e315a0f0c1bd03c1051e0a381128a7310546f141e183c214e47944caf8d1a10342e04c57818a3702629cf370fe106d63469030818b1d940da8c51018a314c1238e8498a703141238a1f1b6d06d647580c5836a1d940628c5187c628925d8c299053a074a518c42702b602720dac2450eca03147db8e371f9a38ba062ca310eca088c01f80391762287c6258c4713221e544d28ea50de6150c382885303ae07544ca87e9036606d415082a701c2426446680c5017237a408f830b022d2ec66de8ebf1b7528c65d88a30989326447304bb1848a287c7174a31848a1e543788789146128d637887891fdd28c66d88fe51b5d1ffe14c8f3c8bf3047c4ca85f88ecb1ffc66987650ffe3b7c74c47658eca1ffe3ff808319a2104447948b980ba43723ffc7ff0fba3a8c51a8bf48fff053c3ee8e088eeb3f9c8044765829e382a1f4c69910f61afc3608a948357336c1eb8eac829f246c0a741a5823606920a7c14f19b63ab43ee8ea2829f06ac45c81ab029e246c1eb83d10bb633da0d5c14f03561d9411287ff0eea0fa23feccfb07a63bfa1f4c1ab0152091c6238e851d4e312c1cb8ce707d2097412f8ea501ea14c43fe47ff87a20f5c6644775923631c41ccc0a9218e097c297815310c23c7402e842707311d960a7891b189116de0f2828d85da40720a7c775044a06ac01c8083074a28c414688b9029e16dc209842b0f1215ec88d8fd28b6f176c75c414f835628c41238c51035600e404183a5082610ac3c487870af60ed42a185b7132a214c62b87ff1bda053c759428d83561dd41128a310b861d941468675208a3a9c28c84a90896) (ReplayFast.packedGroup 6 0x1a4c15c813e90b3012c602456f90b215ba62cc0b900763da481b4c5581a23d32628c4591559313e03f807b00b228e2603c3a91be2286a4a9c3f1180d099613289529883078c1398f7a87170bcc838436f83da0dba0c7c365031e05a21c3c3591f050ace1c582b3070d23ae4758d509877421c38089dc9873277438082be97ab00c41028f5492671afc5ea416f85ce05ba10bc217126522e610d88b8986b0d6c83d41b18a7a06c260fc047183d30a61308c82812b107404a41f183f607c240fc81f207511262248b5e835b0e440d64c23808215ac11583bf03aa059c3e7408b8822022c1164c218ad61cf247bc45711ed305627b8e8698270fbc2854c11874e4402607c3e321553036018820500c930261028fe2980f16cc50d4c0588220f547914c0386fe3a2a5c4c23f1711300614c82f30f092ffe2e883710d612ff63138f990ae52fd6007801700f52fbe71c8e4297bf0064008807a97af08dc11f8e6c84fb09f442e436f86de42f25eac6b70d7a2dfa5e8cd73009e343a3b6c0390eda0eda5e4ce931ac608e469f4bc3805e43ba5dfc0f9015d2eee0548050946300e41d28083095e1d2485344c99462056c264805d06d202825dac15b0a1d2ec602a90c2975f04cc6e74bab819e2e9e821902482df05bc7b84af585463ccc10847bd8c6e14dc3de4241848208ec11b8e4684833af41208e3a95e72e9c579831d15e92e9e193832115ed2a1635b8a8494170fa454c490f8b5a15022b7c3a908123d8a113c56f0086075a05dc03f03ae0bcc113890f01752676293910e81b710fc06d80be9257011c63448739e96427a3b2c36706c219aa347c2610b6a011c2fbc6030bee0a6c14c83971416048434783448593010c112887284c3267461e8c550bba0982002c005143d09861648c550eca159401d82608ecb00ec4958ba917ae2f7c8478bce84c30a640ea81ff04c22ed2165c11d0ec90b2662a82c9058e0af41658bd512560a6445e4a3581f60f8c24e4a29814e03e2505c29b05320e5c1a149bf87ba226a4cec99d18aa102c2b1897a853f0a6c14f8149023604424cecc55021e010c2ee892b986e08dc61148b38a2e426a023c2c9058e0af41658bd5008e22cc468c23f18a923060368069005122ce02388b3021e08ec61d48b385920b1c15e82cb17aa011c11b8c23116630f401c8fb90de61bc43b48789118240241da8c590a8616ac6578985189d23064598c3d05320f5c45e8bb49167010c45948bd8aca22f22eccf370f0e302a207c4111fad0ebe1ea90e884c30b4c6204047986e098402383af17f90fee79c8fb8875f3104087813b18aa09145da8877184504ee1ea8a35100d02b61fd808c81173cdc3c39058808f305c1308c3705920b1c15e82cb008e2f545fe808b10ee308c01b89d11881022e09988c11769011e61b8c1704c2011c04583af0276049460980ad12c6303c2078c1082771e543788789025e0a6c14f8119098e04ec601904b180904ee20b813b1a0232221d7c12f05360a7c5e18bc9027604642638bee8117022c087c2c7057a0b2c1648bd48117022c60682c705960a6c14f81111bfa3082045c7950de21e2414d829f024a022c08c84c70bb20ebc20b8c150861022e04587950de21e243778f37058e0b2c0b4810f11a216ac21289990f2a1bc43c4892b18062ffc7e18c0092571e543778f37082e373c6808c7691a30ebc6e78c40875f301c20a83ae808f30dc1308c1705360a7c606808b0982046409785d911a230f40238bc3180e1e5420a86f10f120ebe12f8c08808f0b1c16482bd05962f5420b879511821bbc79b8093008e0ebc5da48d198820f4449583d11b9e1bf479b86f111a124ae50f8bc291a31e1c3ca90030a522fea056c2cb057a02b408089bf175d22ce14e82990ade076a439c29d053221ca43bc2231761098660b8c371256282c45983cf11a20f545ef8c7904c231dc81a88d70ac630a41228c7a84c32f7c0168525100e1bcc37a87050e3e3d744ce8c7b065e31f41308a2910ee31fa514c29b094e12bc8608c10933b0a6c14f8a25088603a47a080c709a604bc05c84a702323042459ca2917562f7c3ca80e911661bd4023871f174e31f41308953025e26740bb4ba7865e177463d4a29814e2ea45dd84110d2a14a45df4a0b986e029c5148ba714162eae87488d09417282c5ef4ba794522edc5ed8edf18c928a64858bb707aa3192485c3d71215282e4688d1d188126762948c7e925730dc46882c9058e0af41658bd521ea201a468c0a717691a5601a86948993131c264476589823082062c3d701890cbe197876500a2355446884150b461e5468086f70de21d443c4842f04be0f3c783878d8812115c3c68aac91a310543ca86f10f12097c15f8f0a8f1b32cc800432f80a2029c67880511afe1d941ee80510f2a1bcc38286f70ea200bc074878d1dfa3c143be8543048a0cbc72b478d9a9a091472b47658f1a01443b28415014e327c3ca86f10f12097c67c47658f1a105402887651ae61e54378878904be3ba23b2c0a707ae1d946aa478d80a23a623adca0b0f0d1d16652871594623242376c3d101890fde1fb84ee8b93027c6ae43f9814e33521afc4511339038e1ed8f3e80a301440718d5683bb056c0514179879e235a071c05101c61722072c3f90a5611bc3a240e381c601443e58e0a81c701442e48bd100a2))) (q (q (ReplayFast.packedGroup 6 0x228c1138ae305162b241b183a095c70d9485e850902c92b2605880670145161603a833d05320cec0228c9f1146089c2c24abf91560aba06dc0db017e10f424d4a51845622ae4298be0844f06840ce8187071e03cc113889e9147011464f8075067a0cec56281a1033a061c1c782270ffe227e31d864114c63234372c43b14b5161686a90bf0dca0d942c246e585ea177445045858dca14ca022c5dd05ea0b34022819d074110ee52a86c314b904461f683ff0b810116166889f008a38e42eb80750676393c0da82f50742061c19e88a1055e17d42f886250d62089c239811086bf017404e4227a17e2994869850e8223143452e8a5119662952022c2f5059a01d419e83a1030e175c19d88a1113e0b5485f833101c20a8414c800f0016003401580110026044404e804503720a9c113803f04d607f42c68585114611ec1af844308be180421d86b10a16298c4558abf0e0e35da55fc707194a36346c18d9f0a4631e2383c7950e0e0332455cdf91b263bcc6778c589147175c1358a47116a3502022c2f5059a0e8472780fb0089227e44f806d039a393c022ca250089227e44f821b1c9d227e10f859f00ea227c19d81b5077e07fc7488d5900723a9474d82d319a922860d083a0913f01d416688a1033a227a450c28705ea0e8244fc33d0676068417f44cf966e2c6c2678b28880b0fcc1f681ea844310141ff81ea80eb088403a82f51ec9048e55f8ae106b2048a401c89f114200a2188c3f520a501d642b8074855729443078a5a8137015404d42a996321b0c58e41678c1a186458e4163914622aa091cae3157e2b845788aef15d22b9c30c84f90d7241a40b1880315da1e64841848515c901d603a8123165a0d9464f822106220aac57f82a91522059c644861909d62bf456484cf1cf12b265818b411592058c59e8e7b090a1432154c31100ea048c1108c9f15fe059c644823b152213ac57e8d59099e0aa452e41638d7a058a57fc571073e3a2c0ce88e194ba297c35b8a5a916b09cc522457185ea189447042ab80ea048c63f8c9f04420c445908e710556164c57482730b3a2b62155ce7105ea0aac57f8ae916722cdc59a82730d6e15c456c85c70b222cca155c2ab116a15947444b2180ea048c18882f51bfa2c8272bc60f0c2a2cf2725cfbd1c8f0bb40f182109c8716e47494da785da3102672c2731ae532ce2678cb3167f1b0c35c8b3e996702f478c4b139d0a33941ea8edc95932cbc56484f916812bf657e8325165d1e8e3d18b13163a2cd459e8aed076216e41398ec68f47191417687eb0fca37943d1821103c62ba4570907d15dd29ae6f2821080eb2cb41b28221062201d41f78a6b0229326e115899480eb088403a8a6b83260e7a323ca6d14d60ec4534407584422a445968365193e088403a80bd055306741cf40bd94aa290c27c8a5e80eb01d41888b2d06ca045408882f511c218bc3128167017a132c168829905523fe442b8fa704420e7c0ce8fff14b6295452e86c31df1058e322816320c501d61888b2d06ca120c08a82f511c218942608857193e059c03a8647020101d617a88e10c5e01d4721464786ca06840ce8a5114aa191c52e4a9183420e7a1fbc3eb07ed299e03785a094cb0fac1f7850e94c729945488a6709ea298a548c4f709f22a42596c2f5165931fe17a8363165b326c3ff4b238be606da569c18706ca0592563c19d158b0bd408041f786c607dc3ff4a8f830e32ca323c50d158631fc26786468feb1af45a0467f965a2cbc35b8b308443369c54782710622059c17a82990552238442b81b90bde1824312862f1c8e12540808391030e120c07a822103be2b145698b3d158e2c8c59a8b2d160216e432c9083064a133c3fa867e95a70a345678add15ae0c943618e8a958b2c6458e8ad3163e1b0c5624e4787c62a3a6d3cda70247064c0914da7951e0bd46d382f511c218bc2f782a906220a641c8818703260884721c111132a0aa271cc1b303ad37f631788e09be30fb41fe84e89bc7067403881009b870bd46d3c3e302012a3e17a8a8f11c135ce0f1828c9a8329145288a4714b634760f184fb05da183c80d4cfb8c762be631f85a0951f17bc315862f05160c440b382f505320aa4547851114ae347457c8cfb0bba33e46a94d1d8bba3a242dc8a5c99f72c841d88c8995f60c9458f4a8f83260404111803f189e2fd41b28c8894cb2a6454784ff14c9224e67d88931d1133ee33c86771de933e61238e9299df3e3467f4af9962a0c9457c4cb386ca2c9a64fc63d06ce1ffa323c6c31e31082e1768647041507e61b1863f03f21ffa593cb2702c1326e2f788e099271cf40804c89825a441c0914c838d6e2d7263fc50d15862c041928e86964f33ec0884b21966e0c9457f4acb864a23aa562c4fb0c163ef43224ac395862b1459084ff16612b1627c84f7164d2b0e5628ac309ea2b2a12ec05d04ba026a188c2f506c223842f8831085ff297452a84cf14a107be02e809a83d707bc0f5423385fe409c03782328e6b1d4c39a4c7d81f6369a63dc5d104d116ce2d9840682ef1c840bb48318cea20c23a4c0851e6e1d2404984a71fb5277679c89dc98f30f4c7ea8cc883d707ac0144c778cca1aba634c44b1fb1319628c8fd8986b17c42ff8572980b035c28281648e03373c3808cc88d031a042de868721291a4e0398c348573) (ReplayFast.packedGroup 6 0x2b0c6ad402381b201d419d8023067a29742dc8a56817b0e3473f406f9f1208e469c402381b2008c022807500de068419d833d05fe3ac2037c0d900de02f4011804500ea0cec198833d06ea0bd407082a10202324c0c781cc81b3059c17a819d020201ac81380bd008a01d419d8331067a088424b80d9090a07241b2836706c614340918ac3036a3b6a110c16705ea0674649806f0046011403a833b06620cf41ba80e10542073669a8d951af2112c01d8b1b019a073438285150e3a05ea0e4c63b0c4a07243ff416785ea06740808c93204e02f4011804500ea0cec198833d02ce125c06c848505ea0e841b383650a1a0d8c1fb85b9099e08845ab8b6b04e639e21fbcb3705ea0e841b383650a1a0d8c2c68123163e2c545928b3b036a3e2a110ceb51c1a1484757416785ea0674080805f1926409c05e8023008a01d419d8331067a16840fc828b1efa08840b342a98c8a089e34987e282cf089c0b385b9165e2cf45a08add0d7a070c3d1422795b22cd459b8ae90c16078c1398fbe84430a2c0ce88a10a660d945d880b0843302d451480b080df0864037819d008a0bd407082a11926088401a870708963a4a110c0e1054208fc1458e730896087601a8706843301bc01180451d6208fc1458e7880df0bd403781a1020201d419e833b00de068428a80bd008a0dd40709047006a297452b8fff011a16e437a88671c4107c61b28363013507be3f2864880df01d419d833d05fe01ba0e6cb1f15f62c74154907d20ca3eba037c075008a008c05e81cd1d62091411f806f06760cf417a81ef14b610ec77b41ef8a22324c1cb8e4083d71fac3f287af0e1a154c2f5844e839b02f403a833b1ffd01be05e8023008a01d419d833d05ea18940378497039a0bfc08082af072e14447ff8ef5047e3b120e6c06f158d06de0ce810080df02f403780d98c4a18ec03a82f505320e3410e87ff039a0362037c6250c7602f4022807506760cc419e82f5092e1214157803f031e01bc71c8c9f0ffe0d941b1850d1586048c73d81b584e6089a0c7c62501b30bd452882ae817b02f41f18075072e2b1205ec2f51bc6120c24a802300ea0cec19e82ff017a327c6e18187071e14345318c8b0ffd02f617a82cd074201d419e833b00461254241818701f6011417f80bd01b2063c0f782630bbd036621285de817b01d419d80450046125424180d9067a0bfc166818701f60b541af818f0a1a142c33384c30d620a6405e82a721e1063e16683cf05ea03840c78a630d660d242f882af0436161c2e888531ed5063e67f8d931e1a37840168f6c81e7017c08040d99b8612541e78023008a01d419d833d01c2067407d82ff19c23b3401783dd1d8a03e47b68dcc817b2f5c6ca82391a8901b620183fd0051008e0c784c109762b4c1fe8075067a0cec011848b01e603641fb84970432125403685a103f202f402a80a2817b0bd403a80230342125424b833d0676122c06c80f3031e0ff410c806d07ee130425d8ad30b4207e405e82af0be6182425f895b200e017c2668045036e01ac0da81df059a0e841388404836b07e431f833d063206d20dbc2f500ea008c0d08495092e0cf419d848b01b203cc0c783fd043201b41fb84c109762b4c2d081f9017a0abc2f986090c7e12fc4ad9007099a011418c81f1036b1ffc1a6838d04421622036c2f500da08ac0f588c116460aba0c7c0d90046068403a833b06620bd40da81150a56063a0dac0230a5601d419e802309160cec27780d9200e017c0228495092e06dc138838d045e1684145863f036a1ffc30481df080b296c7df8a6f14da191c721422795be2b7456c8abd15aa16e427f8eb6836f008c56980d900ea0cf419d81a109160fdc17a81b7074201541b180a2836f008c0d0807501b202c41f6833d0676122c0799007099a011418c82f5092a125c52883a1055e0b341a6836706c617d430485f3017e06dc46085df0443170c0d980b104423e245e482730c8d088653c8a7714ea1adc33e418f86ca1a9c0c74219898212f405f41cd80d6072671c82ae836b0bd424a8abe83672e247c440f387e6100c27740d9804606845624023808a01d419d8331067a0bd414c84eb1c9e008c08084510922123c23d819d030e0e3c88280bf01b207240e68f2f01e60b5411084050a82435a06cc38f06760cf406c80f3993e1ffc286889e81b3214c1cb81b301b207e42d040d98e12177a011c07506760cf42758e4f007e008c05dc2191c71008e03a833b067a0a6464f8023033a061c1c780f300d3218444f402380ea0cec19e84eb1c9e00fc2288491091e008c20183fd098212fc05f8069044d008e03a833b067a13ac17a848f0922114422b847b193e393c0228331053213b41f583f307da0fc4284866b036a045c08a8023132a0d940b4906d0176409c06c80f918da31ac6338c1d0a3e2a4a0dac03f00ea02fc0da822795f2207a0dac3ed07e601a601f8069135902f642988ab01463e4a022c07506760cf486a8045036a103424584ec808b161405e829905ea01d419e83310676011464f88a3044e435485f811506ca42f428481690d4f029c1d040bd8b0a0a6417a8075067a0cc419d8045193e228c11390d5217e0c645718ae5148602f452e8a4b14ae297c52a865906b2184c35c90811fe21a9a572c075067a011464f858505320bd485f90d50676)) (q (ReplayFast.packedGroup 6 0x7e5bd8b930d92007a078cb9917262dec3648b9d16f62e4c58b87ef0ec62e640788ab5064e1b24174816110ee0e2415983830f6a2da45a2816d069a2dc406b810c82c32e641748611064e1f9466082a30fde1d8c0788ab50d9209c40b0816d151a0b240e08b5482c33dc41c28b45069a0d441a7817d01ae2da45b8810d821a058404c8a8c81e30c9c30886c905d22e740ba87e50fda1fbc660887d0ec60a8c15982b701e208145aa89490b2e2e521b5c32b17360c745b88b1703f304341b581f890ef0d441c1486f85162a32433c27320ed210622b84ea90470f7c3e747ff832e062c56147cd8c720aec3ce846c8f47281c051476b80c21c3206dc1c500c2036a39fc855112a1cf606188a48e6f030c44a471d911e22540e288b08e1b186c0e28af48e0f18dc0f480448df706747a746eb807a3eea372c40b077519361a881e305ca27b224ec4a5093a193487b46b381ae2b4a353c2371aa51a4e1288e9483671a4c0d98d5c8d2706cc037468f8b3a1292345c64122151a261b6831688a3435c34584511b611a0e49390348cfb2e845d186c51701191e18c873f15e519163418689106917de25486751081113e1028031089d17d620883d51dc117ce0f485c70f8d13460f1827704190f963b587691eba1e2c1f284d08b57145c2548f168b0b131c08945718a2e12a480b452d8a2e413a290c41707ae3fb2283c56b07ba1442267c86f086110f611f8e11087a08dc2b28dfa887b08ec11b843d1c1a385470584cf0bae384a267c52308ab1054827443d887a381465785ab1c26020c704841b11e6382a21ecc171bf6381460c843d1c0d113e0248fe10df6335a21fc3e111ad024e82a8f67085e3db410082070f0e3cdc049835d019e1cda21ec98308aa32ba21dc29106a63d1c1fb4405959202d2201c60f086e1eb21fbc61706520a8a1f9c2f70c4a42c44fd438d898a14221acc3411f2d0c4e2708532860f034407842ff867642ea164c23303723e6a155c6251f610aa6086828e853b189417b82ae84170cec2b841f986720c4a0f8c4152149072e0e5807483a3168c21186ea8397311c61b8047029e2f4a0dbc4430e79043e090893a817b02f40db8c36817b02f4468810e836f177461481b7039617dc0238c2b048a2f8a0e5c1cb048a091c61241cb979e090c5ec41b7853a0a6443b85db0bba0b241128c2903a607540158543036e2ef45d48bb7029e011a0dbcc470d1e06dc5fc8bdb17f62f641eb83b50cee1f320dbc0c51879063e213852d02a6208a0b9c47b0775036e0f28af4817f0f5c82a40bd8b6a01d61308c4680db2144035c6bf1091019e283837301ba1acc3008472808b0d740678a0e802b0bd400e81b7003a0bd400a810080472a5454b86b71531005603a8015017a0114011847b06760cf4372806680d33ddc324406785fe3ad2011c02305ea24fc0dc906100ea061c022833b06620cf452e8a5b149629145298a430c1618cc176829301a60d643248ce50fc6291c50781f903ca296200ac01d017a0114011862f00ea0cec198833d05ea13ac72781cb03a20404247819d030e0e3c88280db002a01b40b180be802b441406d81d1039e005400d80690ffe01ac0ef81b900ce297452d8a450c160a3200ec0fb003902fe27683f3142d01ee7398071847e354a00ec2f500ea0aa401181d1031e02f419d8331067a0a64038847b091e00740f8807b17ea2a3c02c8c9f0a1a2b0c05f838d113e313a05fc3a106c639ec033c8b5148d007617a8075055201c401181d10396063c05e862f06760cf40e68067017e01b40b18a17111a224414582730039058e1d583a907da13b422f40bf866218bc19d8299087a02fc15582d106ca436408a845f0996157a038c2f500ea0aa405e804500460cec19e820b039a01c424d82ab06ca0e3418384eb02c605cc75a430780ce02c45648bb107ea11cc21f8a1685570a2c1d0420b8552008c0e8818f017a011414c820b06c60f8c24d8641189d082e03a82a90372063c02f80bd008a0cec19e820a83e3029c0f883a08417291c5228a5d0556296c52a827303c61b0c10542a980460bd449f41f78cd620d2034c63d00d102f60119061017903ce2b285de817b0bd40d081c900ea0cec0fb8acd00ea0cf419d8aef06622b8432c804515da182c0d0831905ea06d43f18073017a09c41d0834d060d02f60d0807506760114576833d15de182c17a80bd01e63efa05ec33d06762bbc0ef81e5193e2bac578863f0d6e02f43ff41f78916011403a833b06620cf417a81f684ff01cc7c242219cae182c58f41f7863208845228a5d0556296c0fb8a4a8443068418c828b07420d341b3827f04e62b6c56e8acf15be088430582a884ff39fc1108b3d16022b6c7c281e30eae1ce412b808f01610886110822795ba1adc56f422184422c0c58f8b411cae089c0da42218c161adc58281f7836a3ddc7c241f38fc606d20e6c36304fe0e820e4c36305020e820dac2ed0c91063e830802282cf0d5c18341239ab239e406cc2371c6101ae1b181f703e501162c98023804612440118e4f00ea0bd40228397071a040405d8223091e2be43ff40458046110c022807506760cf4070806b09160a8452b8a5d14b629542dc86c3043a368a05dc03f017501ae03a819d0046409c72782f5020201ac71c848b08f6110c070826d0542087464f850d0676) (ReplayFast.packedGroup 6 0x39ca340c5950b26205a2b0c7631399153e2b085650026006c2ca807d068a0bd4157438b871628fc3608a1487171b1c35d8a1886231b1c3648a368553231451b86c914290a6e01380130aca07620a3c729028e0a6c18882a90a9e12242ce838b1211153e340854f0e0f167448046818c760a6432289fb0aca16741f9454f8b3a23c41c58909092e030c42d438b8d823de448e42a98536051c7bc870706220a6c0a385dd0b6a1ca41fe83ed075a0ea401083f5017a175c4a5854f122a28ac51d859f0d82272450887b10d02191415483c313fa120423a887f13ce030c4b48f970716198c11588a1130d1ec61d4864118ce0f0c4fe454f85d21afc5138a330c1a14dc806854e8e0f16fc14d43118536051c188872911f216747bc89ab0b6a26cc35e85bf0b3e16444cf89a31326269c30685370a9e1ecc3d089f90fca1c1a3d5c2ef216d1c1e3068649056a0bbc2bf8869078612044cd429b8f560a6a349ca3b0d7628da154c3a91d820de476e429b828e0c442da8729075a23e448c888d116a1b1c2e989091222175c2cd85931ffa41ac47e890d118613cc28186130a6e24142a783c301a61ecc7ba846c828f0c442ee87290752006c1fa814711f223b41548919116a1b1c48485d71ffa0a6a154c7290bba0c440a388f9055218ec1d480bd0b7e19141f98e81064e23c2154c8ed11f20ea400d83f5111a245436486bf1212247479d85d70537028c10d428f9eea40a20a3c3110e52051c147892905361674448429b8e520a6c4a3863d017a191214dc6bf0b3a2502147c14706221774147829b075218f447a429b87520a6c4d980bd0bae164432289a70b8e31ba14dc3a9017a191413a8c5a851f0c442ee87290752006c1fa85d70b3a086c0518229048228dc36486bf142a3ff451f42418e52231436286bb1ffa28ea114c729135e26ac35b86c313663ff44cf41478bba051c120421b9b721a4c73941478622177443b85650452086c115872907fa006c1fa80250536167438380a31ec20aa4147814701690a6e14d83ff07da0eb4013801300420fd43d8866305a2229c7cb81da90ef0c442ee8229043608ac1d480bd0b3e21dc0578829104a20bc450c31d162521de1d4801b07ea028c7b080b5187e1e12383c0af11410c4618887070f57165c088470786220be42ee870707360ea43d588f48e0f177400d83f505a20b1c1b1836706ca191405185d70b22090411580af07522074421887710a109061d48240862317741d683a9004e004c38388f3017a175c2df890d03ae41cc47881c71c76309c322839b059a162418848f5987a1912479c7070bba0b1415e82f10c8a0ea486282408e0f177439483ad1232175c47989150d6e1b0c48e890906ce1ac47fe8669118623d4149893f05820b6c17d82f10b12216c47889111f221f8c383826911d924fe7be819b111d23ce1ff83ed11a3164c2e048c58d8a1b1c50848c190fe1b14434436f80360fd47b0818b01450c4648883a900360fd41b1836706ca23b448e83110146171c1b748b592321aec48e48a38c7a198441a43f785ba0fda2eac3ff07ea0b2417c81c90ba914fe29f82c9032e0d2a120c2411ade358c11a8d3e9143213442486c51051227e4e489cd0d6e274a448c2b312512236437891890fb16640e948778b8e3a52433c867145d21be47c86c51229219e51586c5134d205e4c989c90d8a27323b2c3ff07fa0bf43b2839c8f6b0ea467683a91dd60f5477147ab875230fa3b1c06111051ca67518d6107523a5c71a8eac80f3004c00d80788d4b28b44cb4521863a0c944d74471863a0c844a642d586420cb44c5426787fe0fd431f82d105aa18f4133424d806641540a0c203041200cc29083b3076a013c20b87db0db221cc7b387870f1618dc3b3824d1e6e1dbc1ed84710f8a05043fc464b808a1c9c106441d883a3132181c0f5060516ce2138089098a16ca215c2c30c95053608d814d1f4d0e26209842a870b1eac26b4383862a27621b7c6931bb10dae31d849a86a327743ca434d8cc22312164c2f9050e3df215bc33d05e20a040d342b3928a1b144a04285898e109c5da427b86ca0d8c050417d8c1e19220b0c2eb216d03c62ce80f0821b0d8c13d83a081e30bf4086816101e22ad45aa82eb0b2607242c68b9516d22e5c0e18c4102fa14dc3948b9b0f42184c2dc855082df185c0e0816f054505f619f8b1682df3ccc433416190de0e7a086ca8d032e2c5a078c10d01e22db41058b1681e3124424b8b9317162c5c0b0833f090a1a948098817073e2e345a2836306c208bc31c80f121062da45b88b550f3e078c16f904282c30bf45cd816105be2d5454682850c96409a0b0c1610b262e520b0cb8b02c216745aa41618c3a07140b7805f02c207942c68b9682df187417e84850202125c5c680d71726205c5a2831921060a8c371879e82c307141968af4821b067454640f1819e034c55a84851719007e0868b9901e22db400f87e300e62dec5c986c902de05845cd8e8b162e0cdc5b8834f1f0505be1958b9b02c33dbc58b410d9732007c3f7876316f62e4c36482e9021a2d540b0827906d60e245a24161821a2d545c98b7b156a05d45cc801f0fde1d8c3648279056504365c98b7b156a05d45cc80f116da007c3f7876305321b2417482f3021a0e140b78351168a2da41b784a2821b0c6419590cb1735))))) (q (q (q (ReplayFast.packedGroup 6 0xeb4013801307560c6c29081eb10aa23cc098814709c6173c31e8661017a36c446381da828f06e415484e1218a165c2c88867028e1ee43d086e30fca073c4b483f7146d073e3628f9112d9051e0a386c513d6288c29b860f0aa5051e5108a370c261662098c14710aa009c00981310c5e075a0a3c14707521ca4479831b0a4207ac33b8e9310aa073c15986c50b722882098c14707521ca44798159063614840f586771d2621540dc83ad07562234172872f0b1604c443386c50cde079434989e104f2261c106872700e63cd2397c0270026075a348c027002621f40ed46778e52138c1a0862b1f92173a30dc6490fca33044a445cf8b9e286435f8a108b9f1b243608a3a8b6f242436489148ad3277c0618878868b28243648a2083d705640a38729075a0ea41a281eb0ae6224c313862f135626bc4a68e930b2e19dc7cf88f883d70d1429084cd0636056439483ad0756268c05e8569135e138c272899f132e18642e788f90b3a26ac35e89b30c7a36c42db894d1f22071c0f545cf82b2268c2b489af028e0ea474980bd068a148418d83ad0756173c3978db10f62309a2e7c34502b215a44d7831b0a42138c4cf85b7129a07142e745b782b2051c394862b13f61a444d586610d7a26ca2b4c1470752390a1a2c31b068a15a418c81591346051c1d48e930e5e253430d85b70e5626aa397c3410b7226ba2b4c159068a268c0a383a90ad2390c4d745b7934606e40138013129a076483a85910e82269c3d785998a6e154a2b4c3450a42133418d815909c613944cf899702b2268c30c81b9028e1ca42b489ab0d7a26cc0f586611f221a44315894c8ad3009c009859d055607621a2c521063605640a38729068a15a427186270d22267c33089b30d7a164c4d5456982b226bc0a38729075a0ea41d58e930cee19c476e8c610ad21a042cb85930b1623e44d589a70d6e1b0c17681e5078626cc4cf899b13c2019c240889512e90d1618d8521023e05640a3872907521cdc4d78345039e23e403d827103720ea4749872b0b1619c44d585b7134d0d164d78729004e004c1a281d30b3226ac35b872f13651cde1d48341104a01ea290c31b02b2051c01380130a421d844d7869706821cdc45781d28e6f05643b089af028e1a5c1a0894d07522ff439b89a28ec30ea439481470f6a222c0ac87611126268c2ce81c311f11d861d48729028e1ed43b081591d2621bc2cb85b9134521be0ac872913561b0c4cf86b71366051c1d4866d1d2616e44d186810b16269c1e78159028e0ea41d58575078616844cd8c350db91ed639481470ec20ea43368159075a009c00983ab0e5626ac31986b70c161b0c74989b3133e19d43da81d710de1a042b4858b05da27844d3897503ca0f0c4cd8067090222564678bab10d11ed62cf822b0f6a264a395c02700262252290c72b0a41222e72a86751ca51d861d48ee70cea3b8a395c3a90e52051c74986751d21148618d8147004e004c290869706821cac45788548e57148418d81470d2e009c1a083a90026074c0ae452191162154159c729146e1afc51f83a902620c441598275044a39ca188c3710ba209f2098c1b90e5228dc35f8a3f0c7a0ba43198159017a0c4450a83ad004e004c1d5891903ae074c13c862f106a27842c586511316219c149834f0a42079410687270e5601cc50787610612059c1c08891026217447fe88e690ab051c42a48f5875a0ea40e081c312da288c3178572813b006c1fa809d1ec217447fe48c58c46117a454c0c313d5224e1d683a91125222e0138013111622562c9859d03ad222e0a383ad07520a7444588938c4215ca445c88b14461cdc4b6488b8636051c34b8341004e004c30f834d03b621561d4815c8e6f0ea40e38e2a869b0eb41d485730b32431218dc159028e1ca444e831b069a22dc39b86c70d8222ec45f861f1f291cde39b8895069a22dc009829d028e0ea4013807b0e7b08947d94737915a0d3445b831b07520eac39b8855111622ec30f845f0e79222e150834d116e0c6c0ac889d028e1ca41d683a9075619b435d8893117e0d1c4f086230e791cde1a68497116d0d3618d8159113a051c39482e90d8a1b2435f88bb115a22fc7ca8f3b0c5218ac44588a5112a030c42a834d0a6613cc281843511510d36456819f101d0c6e0ac889d0e520ff41d683a90756006c1fa8025118a0d3445b86c90d7e22b445f84df0c7a3de479d8661017a22940518113111636c441a88890c56226444a831b1be63744061813310aa203c0cf8e1c869b056444e88c5028e1ca41d683ab0c761cdc45686c1117e02f46d8834c8e6f056444e88c50c760eb41d483ab09be125c45288550a6224ac6d882ab0e6d231639483fd07da13b445d84ef0d8a122445b48a1838e14d20aec15d1d25209611290c484ff242449a895d02de28520acc14711e623141d48e9304e20a2c14082871092206440e88a102ba056417681e306324314106833d06621c9c426827f104923ce0a383a91d26009c009859d1f660572462c3a900f522d628287429143354c67c8e8080f701ec749487790ee228450c86b71429228635e86c3147d21de51b8a3b0d7228423b1c1a3101d1a9e314845e828f1d8c0a381ff056a0ea435385cf875238aa15ac027002625aa10ac3ad0b9e252a107c215056a083a3d8c1c1038625823b1c3a90bba) (q (ReplayFast.packedGroup 6 0xb34160828b0567068c1d0427d94460ec42c789cc84ef069c51b8611036a1fac6f282e303823ed20d3c59b0b26069c511869902620ff4009801b07ea27341d889eb056616342ce849108f22854517891900fa1584500850909ea0f0c67941a78b2602f413b86990e521ae40d38a0904fa125c2c98961091215a20d3c59b0e521ae434c863507fa004c00d83f5034e083415989db092211e443a859d13e614242c6890900fa0344506806105d60f0c0f29041177233cc3e286a10e9d0ace05e82770d3209f424b848912aa0acc0e287068567122423f89d70b261c1c43880270026006c0ff806103b201f466183c30b1a278a106c9bd091226d20d3c7290d7202f413b82fd0d3204c41d889bd0b1a16744e288fd04fa25440d3847f1371069e0e282df03ca1ca435c8131076226f43098653086e069c371873101860a8c106886d063209c4548427d8c760ffc1fe8625106a19ac19882aa834f14dc31a87c50bda17cc1488293125a25444bb82810662069a13bc69900ce04c439482b30912265c13ac5930926268c0acc3b11325019e098872906ea019c34c86bb0566056424984890b2605d64e6816993d60ec4511406780ce28fc394816906ea28dc17481751446183413a88e504b109d60338a3f0e5205a41548375146e0ba40ba8a2304ea205c23e8a010c1a18cc7fe8b4711ce262c1a9829301a63f44394816b0b3e223213aca3702621ca41d889eb216e1f8c3f789f91eea09647fe88e7168e262c13a8475140109d631980d32086096e39483ad03be162443381e90786224423684f320d509662e185d10b9a2244433821383d21f1a0bac1750e520dd40b48067147e162c43382a9146e0ba42ca8597111a05ac40b83710ba22ffc35a8ffd0cd213cc28188e7131628041a982930786034c3e641758e520dd40b48067147e28dc2ca8597111a05ac40b8131112209dc1748175042613441eb83d3037223d42ee8ec882eb0ba4393873100e61fbc32483ad075617843048f3513c2262a0b5c1e503c6219c10a889082d3164c0338a23026205a450a8493139a0ec424489ea82d3019c51f858d145e288c09883ad075616742cd8919139a0ec44f584910c46220c4f081751316079431b834f0526124444182e700c211e450080d113e20c1a04ec62302d5019e39483ad0d8e027403381690716174c5ff8593141a17c43348a090b3a25fc484831f05ca07942cd89bd0b32124443a80610e1a25740b5c2f70e560aba0b4c067013a04c42448593092608540c1847f06e217445ff8ffd0d6a194433484f3092e16740b4816706a6095c48089e310e2275c0b5897884af0ec44868a1d10f227dc4c0816b85ca079406883c305261f320b4c8fd136a270443689b912ee271417281e50c2a034431c843705260d3c80a4067813a04c40b48067091216740b584930b26060a0b5c13108fe22d47fe85cf0ca2125c24985930b8605ac47e89b5138226e44bb85cd0c2a10dc14982418f7a27120b5c5cd032a0ec449c890d143a21e44fb816b13010656497890113c621c44eb897902d709dc31b806101a205aa0c1c9d3144e0ec44f740678e521b1c1c5893500ce27cc2ce890905ca078c13b858d0b26166c5068a09137a16641e184910afe21d43e2873120f105a604e87290d8e05a449a88dd0b3a242413b872907160eb41d5858d0b3628344de86370b321244311887513c2033c030897f02d70a4c3264169813a167404e84890b26124c098858d02d2277c49c88df1382243450e847f04ea0b940f189f701a610dc1e1846b092e1e6c43c8de520f105a630985b902d20ec40b5416991fa24b40b489c482d724bc48089e302d309d417281e303863caa0b3c8df0762235204ec7290d8a0dd400d83f5116e0aa40ac809d11c6060c0b389870cd21d0c1b68bff0a061ac444880a313fa1734069886703d20dd40ac836d0cd21b143f08317066e046c4b482dd087621240e0816b1119059e04e872905520dd43628659063e05a4460819502ce0df417282dd111a25a48308a21022216e470841678e5209041548195060a0dd40ac818302ce1ca40ac837506e204c41ff83ed0622223413c8849050609ac4f2826901f239c416085c10a9e04020b3c2410526238c1a98375075a224413a81670eaa1d5c3a987390ebe0e0412b81df03d2162443342578e4a04dc12b424191c60d4c0ac83750b8617342e88867112207a413a81670e6a09620b4c29306ea1ca436282a902b2060c04e88e306a60b9c06781690e4a09042e685d110ce07a4448424183be1ca41d6858910ce07a40f28891111a0dc413e41838e520eb431b863910ce27f42e685890a060b3435a41698e521b1404e88e3063e0d4c3aa8f82813b1ca40ac82a906ea1b141b98183048222d428280671ee6170c2e8898713fa219c4a1889116ca0a4c32c831f03d2027443f82e701a20aec3a7879d02d20c4c4f3416981a21b141ba8615086e17b4235853707861a04510409d8e520dd415481590a0a0dcc7b9886703d2062406b810302d20c24047809d0eae409c39c888d04ee096a0c4c373031230122e7c3731e61166609889db0b26154e1d88a088a430ea41d5831b8c62117a159c38b136626bc35c899e83d7173c3e941db85e60aba0e7c3fd004a045c45a811282b31a4c36286bf147d051e31e8661017a20d2098c1590e52) (ReplayFast.packedGroup 6 0x164c05e863b02620eb42f88623030612744ad40df85c201a417e80db0392164c05e863b026a167441a858d0eca0c6408180df02de24e2081c91d1efa0406145881881bf0b84030870d013b078c0f2893c80d304d40338131075a0eac4d9809d129a01a42c9858d0256268c4d3886905c2037c1d889970c4627842ce897511f20c8c0f2876a81bf019c03480df07fa0fb44c9848d09ce047206fc06900ce12244cb8275026101a6033809d129a1ca44d586c3133e01a44cd848108ea0402034c72900ce04d44d9809d129a185c4d582e30d86267c06f874312ea0c8c32c8145022608a40c485d1020622441ab80690611044e0a2806713561ca404e894d0c2e0b8c361899f0226205c09888cf0916265c1d889a30b16219c1e187170e5a19220a2c72900ce036c04e894d13561b0c4cf80df022626c44cb853309c22272089c495090e040643480c3132d037e033872913561b0c4cf809d129a185c09a89b309e6140c282899b119e037c4348101102e019c0618487132d040603389ab05220b8c080897502261e743f68f908227019c4d580d30c6604d44d9846d0786269c5d585cd04b504060698067135618cc394813513660eb41d5866913c22d1c5ff85c30b9a2244433835d03d21d1c15d87c10f3a1f1c3db89a30c5a265a06fc067026a26cc39489ab0d86267c281899b0a0a233c06984f3013a2534171848b1102265a04ec06701b61ca404e89ab0c161b0c4cf889d00ce26ac3948135136604044cb80df102e11f44cd81130be218bc2e789a3119e034c24a886905de05f444087e309e627e412c86ae822726ac40b847d133618cc14c863d075a0eac41a89e10ca225d414986810b3e163c4d1888d10ce14dc176840303dd037e033810101be265a080c3a90756138418d40df80ce26ac3948299026a26cc31e8131075a0eac1d889a30b1618bc2cb8867106a2784446897505da05ac0da87eb1bca037c43482f5055e06e46728fb5051a24a402f82710ba2279408040df8e52165c446816b00ce26ac1768633075201845d58211119e06e411485d71869027603381310b26166c04e81591345036e03380df113a019c06f81450b26268c09880db013a044a0acc159132d036e033814501be253406d811c8257164c4d181310922265c1d88499132504762c989a30262064c089c9970762166c4c940db80ce037c0a281130b26268c3098135136616344d383fd07da139c090811d0922123444488690b3a264c4ba82e111f20c8c06d411380ce037c18882e501bf09dc0a2813507fa0eac1fa80df059e0b1c1b3836506c209f41c78a19131e23a4287862508e625c450283231829037e06f814505fa0e6c0a280df0b260444095833b0225064e1d483ab118904ae0a280df0b26044409582fd004e004c1a586250b3a075c157412b834e044e34881b281bf04c413881cb072e0e440a282fd0c7604d41fe83ed004e004c00d80250b260a04143811103ae0fcc0898193030207342c687e103fa046416c80df08f2139c09541cd92e20cb44754193839a1f8445f4113828a164c1cb8027050e004c0eb81110722061c0c983fd004a044c1d181cd91d60c9444c414580ce073439481450d86267c1728311833220a2172c0671139073639481450d86073413bc19b0ec5073601380130036009445681971071069e1b082f106620e6a0a2c067135621240cb88b6826b019c3948699034e21dc0e686b713560b9413b87290d6e0c1409a839f066622da09ac7290d6e261c182842b12d20c8c1ad86170522194c31a83ab026a25041b18215039228ac16082db05f20bec1888269122a21fc39d85c303ca1b7c3548a0f09e6034423989fc826b1ca435b8987060a25a4191835b0c2e194c1fe80251f0a1d543a9814510020c441d0836511c604640e985910baa28ac2e38e130d5204d46f641d392d2009c009891503a609cc370431185b60be415181c112290b960d380670e52073435b89ab0d3202f443b802700260b9417b898706220cec7c785e704fa0a1c317811103ae2b2a188c7290d6e22da182c28b10910bde178836106620e72172c7290d6e09de0cd88b6839b1ca40d3869910ee019c4d782770e52069c34c887700ce26bc0e682e506760bdc2f342e586221ca40d3869900ce26bc0e682f1039221dc18282e507fa0fb400d83f5004a13bc299847d0a260d9482f83a106620a2c7b08b268623019c4d782f708550c1617289eb00ce26bc0e68729034e1a6405e88770262227c1d88a230c5e09f47c788ba85cb019c4d782e505ef0a2c42642e58d321ca40d380bd00ce26bc0e6863104fa21dc1788277074109f61ff83fd05a20d840fb41cd834e28dc03389af0e521a6443b896d05c6073417c8591145e165c51190b70fc627e42f98945021a09de0cd88ba839b24640e689eb034e25b4394869910ee09dc2438919144628dc17185a1216e08543f589451bca369a13bc1cd13d6069c51b896d0c220b8c14887290d3221dc2c58595145e227c0f28635091611d4324888314021f8c06883c313f2283c34f8580839b069c51b896d0c220b8c03389af0e521a6443b813104fa28bc32487e313f20b9448c81e505ee165444f827707a61584426858105f606840e685c712890bde2d084950186220a172c729034e1a6409885970b3e288c1d8889e84fb04c42c5827c85bb))) (q (q (ReplayFast.packedGroup 6 0xb7c4b4862b116e0d0486582b105e6075a16fc72905821afc089806910a2203c410866109c60d6216bc3c319e10b2e14c862b0c0d0b2636487288227044c39442a386aa0d3c4c74281875a0ea42df85728227044c1518829050220ea151c0690c3e0a8c41d42c1822620a2151c113105201a43608287828e2142140c6c9109109fe4cd84f51365085e10b891c84fb0ea41d5845e8227044c40742778c3e228a13ac3a90756137c353425b867e0ffc1f683ad00420fd416888a70259044e0348229022620ca114c6290425088631488a284270ea41d584e508bd08467ba87b682b3232421a89588227088403481590226170c03486610c7a0eb41d580bd0b9a181c42186270c3e18ac41f884910421d9c8768f9082b321442218229107604c41108069075a0ea412c884905da084c31385bf0ae616542c581b9105e210c0ac81e50fc61fac4fc8de504220f4c03085811016171c17d81a103922072109c443045220ec098883f0206084c40e825b0be6163c421425b8426207422182591092088441f87c50e62369a109c06905020d8c15b82131042030c40542598262164c2498102845304c439486bd1092164c2cd81028443110c40c85970262167c0814217842e13e4461421789e613d406e890483e70f4c0f9421383423d3a0fbc0f91ac507ce1e88cde83df39dc1288dbc81bb0eac06e847283a7371c1e88dca839b0ea471f8e3d07a238ea0dad00b0aa1019e0338015135d04d600a8135147d069e27b8a04832706e447a40e5897a03920c4c621069905f6019902082df190c110416b80720ed20b2c18105fd056630781b4828b0c947c2405d80ba085a095c2631171044e1b3895e802b19b400a4095805a0252072c60101c904461f08c22821b105412f410182da0cba06fc41f0961036e1d390fe81af0b2c4984069909a0056034872901be005406d828b01ad036e03480db0e52037c00a887705923df4178839f06320b6c160836718f604040c4891482031b0c13f40d7804e004c00d802510921b0c41c4015802a125409a80db00d2040400a80d7073e22fc19d8971110e121c095410181b601a406f8015020205647be82f1059204340e98940821b01a406d80df002a04040ac8f7d05e20b2416d860b00d2036c1cf8319002a163c2ca86490222044c3f187e50bbe27e466085c3021a244410988ec821b1ec43b382a312c90406164827105160a044248819103a16543058d73038620fa06bc28b10a1011607c80b2802b037c03480db026a04c405e801505f20a1c1648591021a0e8451d8a33128e0d941b0827d0c66182c0f488e9131e165c0c1863112e20b8c5d5817c802b037c03480db028a00542c580d7122a2444080860b0c660d9c1d483ab1efa10ac1cf815905b60bec17888ed10b623c40f482910c921f8c02288c3018614142e7890102ca17c4447811f08bd035e06b89c905da20bc1458f7d073e05641788319125a05bc4a840d78b160d9c31e80bd0262009c00d816b05f612040e48f7d03fa09c414582d901ae2124305848b013a064c7ba81f283273efc1e9883710261c5c419416b8b1605ac43f82eb060a3df41cf815905e20c640c4c94102de25a20b5c60b05da05ac0f181891efa0e7c0c982731f59064e18c82f102de218a0c4c27105163eb4405416b8c1605ac138828110be24f40f28fac82d73df41cf82f1063205647cf892082b33df4160836718f500560a280df00d2036c09a87291476227c48e801512e205644a3828110ca0e7a0acc135028a1ca406f889f123a00544b88a3b05da182c03480db03c6056417d816b073a0c640b7416b85da18cc1b2836111d2263c2408a05036a034c82187ee82b324740f180130036221c03e8fad04e202d44284015826a037c51d860b017a01a406d83ff07fa0bc417b862f039219ac13e8947106a0e840f182d704e200547d68886828b02f406f806901b604d40988729028a28ec0c18a27113e247430581590392251c0f1816b12e218c4245827d110e0e841388fac82d707140b5817d8916221a0b5c7ab00c2392a0acca271476247417d82f1110e25c43d58061038a1fac2d08de5042a391c4a3414581be01a406d814502b2004c00d806901b6037c0a282fb00fa02d41cf8319028a0bc44248819107e33dc410415980d20bc416d828b05020e4c3f08819103a208416a816e828b07247be828b1092206441f881d0c16070c67240df80d2036c09a813105fa037c24485930926060c7be828b020504763d8890d038e23c2089c939121a044c4b04103907e20bc1d8883281e3154c4ed40df80d2036c09a80df020604740788499091a221c095c0c313dd047617e8f7d0516166c417410381be01a417e85930b3a04ac081859b023904ae2cd88fc81bf01a417e80db0b260f3c06f811d1efa0b240818100823b164c05e863b00d2036c09a813107fe0ff40c189710c460bdc0fb410383fe01a406d872907fa0fb40138013003600941b38f7d073a0a2c08881d71072208441f833b038616e47d584ed0a4e39b206fc3cf00d20bf406d81c90b2604d409880df08860ec40c1893906ce0b241ce811d1219037e1e7806905fa036c0e48593026a04c406f8491030624bc1b382c9073a047448040df80d20bf406d81c9017a18ec09a81030b3a20d406f876510be216c08ec31902270b7c0b74103879e) (ReplayFast.packedGroup 6 0x13cc12b89df120206540e18279050607320c4c22900f105a62c9806a818706240b4806b060201e41ff83ed11a2030c19f825b0739082e3fe83d107ae33ca0b4c079053205a40c4c29d050105a60358491002a18ec03683ad0756030c10586070312187c0b4429d83c601aa14cc06b0922005403c806d0c0617c414088a300ce05a41058188850301ac24b849100f2164c13ec1350e5201b4034818301e21b043528275867e4062120c61707ee1fec33d4079817a0a0403582750c3e01e431d83ad0756181c14c8685031201ac30f806d04fa090214cc069203209d4140806b0c3e01e4036859d0b26191c013801303b23a141e8871d1c910a0603582750c3e01e431d806d075a009c00983ab0532181c32282810cc616742df81d915e6047474283d11c910a6639481cb0186307c1bf889c850318ec32285dd073d09d60358069022f04d4033828b08cd01e6035807900d2045c0228013004e1cf414e411780d2177405a41038d82060a03cc06b00da040c51480790922164c1204113802a22ea081c06b055601ac31d829907fe0fb432288d081870af4163810280d701ac06181350c4e1ca42df82810b2e044c34b8117033e099e1a090c48227044c298806b018604d42df8267043201a2133c0c3026a044c271872900d20a2c0cfc8bf116e1afc44e411380d6030c09a86270b7e0a0405e872900d207ac14580f301f2099c08941178d2e0cf4862411381861ca40f5813500d20eb41d5819f1b620e7c0ce84a280d7030c0358275039101ae08b8113022e01a4035819d050f01a414580b480d701ac143862907520eac22f868b09460a1c061819f80d20ff41d683ab07ea02f41458db1073e062c287847305860b3c1cd411780d60a1c08b862907520eac0cf82a900d1045e0618275022e07260f58728822f09d4143806b0c520eb41d580bd0c0e198c061806907fa0fd401282b108f608a40ce82fb0a12045c359828b03921012158c27500d60a1c31483ad075602f4061806907fa0ea4009801b07ea01f422f84a31b6220b416783650a1e11ca13ac06b04ea0a1a154c63f14ce1a2a0d3c2a91432069c47442a98552237427a88d8855313e427f89f28513289c4fb84ff11bd01ae061813500d61ca213bc3b113ad01ae13b80bd0186060c035806d00d20eb435f86bd0d4a03c414582dd0226068c2ef8589073e1684118864505a20aca143c0c3026909de03680c3030601ac03482770d4a0a2c39486bd01e2068c2eb821884ef1afc3944259921631c2119c23307a60f4467e423399ea0f5c780420d875a0eac165419f89be117a061c069017a067c14580150186085451b820d12da0bc47be819711750836034828b06ce1bec00a80bd042a220c1d683ab02c6278431688a882c70a84034801505aa14fc7cf89188187067c00a806905160d9c37d806d0186220c51b8a2305de1eac1d8860d0fca27ac660816312da41fc18c85e51175058e034828b07fa0bc47d086311efa068c0b140c380d2067c14583670df602f403688a3044218ac035833504b208341d882e301860b7a106c95513be071c1908534833f02f4036820d00ce228c11082150c5601ac3528277033e255445089de833f01b413b862b00d20ec416f8535018606e4171819f023a0a2411942778c5609dc1d8832712a909de19382de84b325e41d88980848322941d888b0841b02f4106821500cd0836120806d017a268c1d8820d132d090605e806d0e520aa445182210c4e0d141d889db0d92279a10ac62711450836110806683c702f4120406d817a078c036820d042a090613b8066842b01b40f18993137a0b244e4420d932626f44e986c10e51078e036806903c6083410a83670df602f445186290c3e129210ac20d03c601b44de89d3017a1ca435e89c90c7616742c98857004e004c0ec82150c8a06ca10ac069004e004c00d80250bca200a106c28b00d1078e00a89cc8207072c13883a080db040c47e81e313920bb400a89cd00da270430686490fd637944e488fd1382369c49682150b41078e47e8069017a14541d680130756006c31d84970b2611fc106801510da01f44e089b90c32273417580d10c7210dc30f88a30c0e274c328866312ee0a4c1ad811313260904141892d03c61c8c79a4241802a273431d80bd075a0eac30f86070cc625dc120864504f20c747384241802a273431d80bd075a0eac30f86070cc625dc14986510b2627042ef85c30b1a0902089c0690516068c05a4103820616744e441038b2201a414480bd002a273403689c10206264c0d182f9073e17541d085df05a21912081c60d002a273439480bd05d21afc32489d30fca228c660862b12922542036c069017a189c2df87291146274c35f89930516068c10c406b8206279a034c11304b201ac41980bd00d218a445182c100da1ca212cc48904b1040e4e483b1144101ae22181310562044c143849700d6040a143c2b102260b9423f828700d6110c16081310e5220fc0c183b10d7e2722143c11300d20eac33086dc80d70b04394806b00d2189c14342e58562110c089825909410b8e43683b110f10ac616081130926125415882e705d221fa158c06905620b8c313883e85c70b0439482e30d7e165451042e3817a01a44518595144d0b7e313862b12c10ac630c82c10562030c30d887e8563150c03480270026)) (q (ReplayFast.packedGroup 6 0x4244704843d018603340648d4d1a5903261ea80c9087a34cc3ed80f905a61e1c6838f37045a0502066ce03019a424470440cd9c12033470480c301ce10f44918d2c81cf16d4064804b08220f543ed887305a61e3c3c3878b0c6e080c10487d50ede0f6c7e0806301a210f45e58d3321663eec06e85370c3210dc05781af0aa21ecc69b891f049e283a06ed0b31e4a3eea061ce0901860334708823f1a5d030e70480c3212203361ea8ebf1a61030e70480c307aa0f7444d8ebf1a5902ce01980b28187030c064c0331c0d030e7038e091c1a02ce20883d508963eea057c41107aa26dc8598fbb10e61e1c3c586190a6e07943b783db0aa22d7c824817d0f66034410840938092105c018809281470144704409d852a0a5c36940998c62076a03cc6bb0d7e2a7a03ac1f31d920f5c66e4003819a000c064406d9ca20432014c01303ea07ec014406b87aa2f52034c05903f9019e1948240808b029c760402787aa3282012c4111f963fca010c64106d5004e0098130802b013c61c401380260054033401b882233243b983c8802b005400d8013004228dc246801301850086009801b0c8601ac2cf848f1232220c0108595144605843f587af1bca163c51781e50a6e14840098919144618344b681c50a6a13ec11e85508043006c22c864300260ff401083ed09da3e844b683ad07561ca443b89e102c5008600d8489090e01aa00dc01b002601a414580150042164c2cd81748043005400983ff07da01ac51b859f0b2a17042ef85d1123227ac4a281930c1e339200dc135002701b400d8025002601143944013802601a419f80f0802700840368013004a006c39481eb07c60a1a010c59b00d9004e03a80251be2040c012801b00da01a41ff83fd07da0eb4013801300420fd424684770a1201e40c58857034e02f42cf8595051607645df88a7023a30c203cc0250036072203ac025003601b4034872900ea067424c81ea80eb01b40818025003601d40d48729079e19b403480270026167c2ca828b015e0dbc0eb82b7023a044c06e40758e5201a40c580458b3607aa012c06d0036011401288570926067c394402580361ca403684e300d2066424980450c56084c1fe83f508fa14cc2898165004a13cc1a08697092a14541f1859f0b1e177415a80b320e2026416d80751ce201e404e80a306f626ac434899b0c1e3efc07388808147386465b8e1b18f2385a03cc91d0146245203ac07500f22474051c6bf11f101e613c8273125101d64d5827912290116036851500360f3c336806907fa0fd403a819909c6040c249848708fa1ca4299851303f2028c18c833f004a02f42cf858f0b2a099c08e80790c8a0114141811712d2261c51d8941122a28844fe8a2b0522187432e85c7086e1ef208bc535129a1afc4b840a380d2049c34b815b0bba02ca03ccfcf185d01d60368495090e1cfa012c9ef13ce1afc4cb401b80ea18f4330820d00da01a41fe83ed017a167c2ca859b1ef220d411090c50e520474304802500361a5c3f084e901e201e405140f18516179203cc07908e224946728986814739247428e351a79006e0128f790c7a1984106806d0b3e165408e8729218a02f42cd83cf075a0eac18c8db1014638bc1fe801b07ea14a4291851d1cd639647008907136e41746d940a392ba24247cf8a10804b18f4330820d00da167c2ca811d0e52431405e859b0d320f3c336806907fa0eb41d580250a2a3cec23e80a3063236c4078833f0672066408c8533092a13cc0a38117129e255c4d541479cc21ea46f3411788661e243c7857b0f061b2c7f5853502b103c628a87290d32073c06e84330f1e1e0c36783750d120d0a051c3f51ef2006c79d80a30c7a1984106806d0b3e165408e90c500ea0f3c03486970fc2138c078828b143e2bcc69e40f1a18a06ca03cc5b711f101d62ee806d0b3e01d42da822104c218f4330820d053601e40e5823717c501d62da80f100ea0852078c0f10c7a1984106811c81e318f4330820d053616d434c806d079e19b403483ff07da0eb401083f500f219144538729020603c47308e3f1d0a112c1bc88a50bca265a078c03b01e2393472c8cc51c820de4208804b085e3eec169878f0f0e1e2c10487830ede0f6c36686cf1f82018c28e85fa822703c472c8ebf1a89040e1f1806c81e3112c4c2852307c903766248d4280f30984615406d822e01ac03c806d00d2051c06e852f0912063423f820b0b26059c0c1828909fe09da06ec06b0c3e18ec05e88350cc601b40a381ab00f2040c036820b0356044c03c806b00d216742c9858d01ba062c0d3847902ce060c27c80f081bb03740d48485034d03760b68069030a03740b4887513e625fc506890914320184175863901a20c1c149835b03ca27c20b4c51d042e09fc3608887140a28cc03082d6820701ac036806907fa0fd41c6850f08f2062c2c98102828f01ac009801b028e167403e414781f601e208bc06b0186187c0a3411380d6164c394807900d206640bf8191032e01ac061861f00da0ff4009801b07ea044c03e82591146143c10581a708f2040e07881030d49044e2ce806a8187019c03c8069032e044a03cc06b00d2045c03c806904ea01ac0f1806b0b3a16340b4802700f2004c0eb806d00d6187c061863b00d20eb41d580bd0c0e198c0c486a504fa0a8c23f84e30a66) (ReplayFast.packedGroup 6 0x260c65483cf0886014477080b50f121e9c78f803d8992324200ac005034e3562009c1751aa50036002806f031200f4009800500de062401e800d033a102422b855507ba0eec0158193194a0054647419d9aee2f4461c8d0e801b00140378189007a011c25d84250a5620246a9840908ae0f7481a83bb0ace003c00689d90add004e00280131aa615541ee8c970812115c1dd802b032708540c940138852011c25d852b1012354c204845707ba40d400983bb0ab21a0c0078382807b00f40ce85b507a2170c66487890f0e15ec3b79097038a34240278c3b0e0240146a3812f08c212ec212852b0a150716664878b07b61e1c3b787890af628a407c8c95038709c4077403d807a06762948d60807b06742e1803d03c6070c0e285d71a2d04de0588136838b175c51441c38bae329a0cec5d71a9106260378005031206740e181cb039a0714023804f1872168c6a9855507ba32943c6852b0ea2076c3c7810c839b06740e181cb039a354a0edc4090b46115c2aa83dd206a00842a185590ace2334273866d0b761d443c787db195507362aa8239039a01441d78c8e839734fc2aa81ca838735ec2aa83af195106761e8819d013e34e20cec1411a9506266ae806f042e06740378005009e0f4461d81db1b4235246cd8189026204d42958ca71ad60f8c1178da30a52070c5a941db809e0f4461d8d5b03b6084c098818907a2023c64b85dd016214ac1f18e7f0a522a22109c03d0a5236920edcd4b0262177469d419d83b60014037819d1a7208846d08d171af2366c02885550a3e35ac65383d5042508860378217a116354a109c04b036d08468458d7a83b7342c0fe800500de34e40ce821303b6001410880511a9d084e002806f033a34e41e884110dd6302c3c487130426001210ac5290a3e367a109c443081a356c0848d1f046a42b46a842119952367428f81e2833b067469c420b92c635ea0cec19d0416083668b908b1a1d082e29584bb084e2024044804703f636846bc80510812115c1ee90351ad60eec2ac8235001e2a2c744419d87a2011c295819d0416345c1f18d1b0a52280c544420b8112109c0fd8a28833b011c0ce8089084e07ec0fec1f51b4107ee29584bb03f3202420681f8833b3464647819d021a346a0fcc16701cb10340eb80e4815f00cc05782d281cf04c42d1841107a240243c787d52226027c01986d901cd04de1cf8a7e807b0f440278c3b007a1c04664801b026e1e243c3857b1e6e1dbc1d983b512ce40142a381e90f6e33ac2be41f580a203e209ac41107a204d20f9c1951cfe0dec73841eb8976109c0b341e38062064a0ebc68718a1039607289a0839314a474b41b7a02230320c4c19d0fb504e6019819280df06240e481390bb601ba0d5c6750386311209cc00503ae07246ac8d39035604e464b85251abe40f43c487a701aa35843be8c1b0a8606da0ebc1d71a15076e0538d4e83af073c0e4818903ad07664b7904683af029c03741cf800a35640d38c96835706ac6a941cd875e32620e5c3af192907260c48d5c8357152c0d541398bea1e1c79b89670ede427c0f4863707aa10447e0878b07b61e243d38f09026e04e40278c3b010a14941d380311fc2027410389fe838b1f6c1ea804f187600c40428411074e1e1c3c58f370ede02741ed8967009a40fc84f8fc11fc218dc0f482070e9e1f143cf84690bd610e4608857c837b32c40288d0281df0f44025803310b2427c03280ef0769039e02790090f0e3d9c79b80e71b9d06262ee818883570f447e1803d215d069e1ea804b1e8617d20cfc0330191067602583d11e8506561bb8c028313175c0c4419381d221620c4c1750312258c6a9418982ea1044002818920b202d40c4878b07b6064c64c83d52125064e3c487a70a4a064c1e783d5193a32a42058563144a022c1de8443191e002c78f851b0e89064e3c583db0f121e9c292819300d6327465483dd0816158c512808b15120ef42218c8f0a66002c78f87148327424c64a4189994635146b483d5179a01aa0c1c5291cfd05d6002840f1ab1049e0438e288223214c08840059c1234bc09380050822155470684211c29056629190c8819b168c027808508220e9c80481591ece16ac3c4878704aa036c79b876f0956373c06683c68027004c2d941698026315a0b3c013080d05961f0856b14a1058e24885a082c30f845f040a387be226a002c0051a5e058c3768e06800b381c0518d2f02c2177465c83d10009058e6978161887a380a0acc75b201104c620b8130828f09447b3414187a2104487c4135807a42ca098c5d90459049e0518cb4823b112c37540c387ba245a051c0a31f52030a081c03100960e9c3c3809d0f0e040c3b78637213d045e3b783db1f82018c1ee88f6818738442ee80c2822700c43c487870f1615ec1ed83b5076601940de8bc282070214018804b08220f541d387890f0e1e2c79b876f07b6259c6e7909f1f8201940f4835d01a6081c392874f0e321f142be853b0e963f4c25781428147028c2ed80c281473824025841107aa0e9c0518e13201221cc3c3878b0c6e3cdc1ed8d2f010600b404e87e71b51028e06180a31c2503c628b869481cf21cc0f483d505a63db4175864a819b034c0a187190f3211a2064c41107aa42cc7dd89b710e60b4c29b86190f1607941ed8f2905d605f2061ce031c12)))) (q (q (ReplayFast.packedGroup 6 0x30c2b682431add044e6878531018503c605e8398815b01ac01b800d1236325a01bce35015a26ec01b80ad1c5603c40ee8e3081e3155465d40ad806e02b4035800518c61044035827107aa1e54016804f01060e9c37786f10ede02748178637012902b6056806b017a001401b80f11b560e6471940f1800a02f40898c6307aa10440788e308227045c08984091766048c81a8531048e156465f813182421142089c3d50225048e8458cc6822700b4089411780be029c0ba40ad9c5600de091813b026201ac08b8037082209140ac8005015a091466a89631d6105662ee819c826301ac2ee82451d25048e3ee8117024601ac09880370822029c09ac15919b504c61fc806a8247045c6df8037082205646e24117822e01ac1228123027604c4845855519b104c62ee815c824700140918131211615544dd8cd88263175c0ae4123800a048c8458555137606f2091c5dd1df601446eb4117822e04762ee806a822f01ac08b815d006e0914204811d0226336208ec0ab045e01041f08a6900fe0eec0e08e4f14f5045e1e78117017a14c481a84570ace156401088cd127604841228ce8822f0f540e54113809614c420888070dde045c379406b80d604c4091800d1a7604d408e8d0d1a76013c04283d108220e9c4db86eb0f0e110c3b7900508c206cc0898c98836714c451a413580d604c40918d3b001a04d408ecd6908220f4408e41359a760f4420889b70dd61e1c3c584430ede0f6c0fe8c991f82428c23080e10a6217f2098c131024634e2098c131024606cc2eb8d5e826301ac11c8123026204d4848854303e2071c64b800d07a2342c05283e318fa29ec118821f055e225c2f790bf180220420fec0a50a6203ec1f1868f18f907c607c8d16824738d4035c06b0246353a0eccfd321a1048e035820b0246084c7228ed9006e10440ec412380d6084c0f8812303fa3902091c06b042600dc091808d002b1bc43c4801483e301ac71381f100d6258c1228e7c842701ac10b82130fba32f2109c21703e201ac1098005211609144dd8ce2842707c40358212842f15540f8c06b1ce5073e2da85de8327064c0f88ef91352376a0e2c9630bbd01ae03582371c5601ac1058e37047e07142aa908b0fba331a0e2c411038a00144dd81cf12c62e220e7c035015a33120e2c1c50822055c3ee81ce838b1f740e289631b6a39b41168f370f0e07c473741c5995a06de828822c82eb1554656406b9aa601ac69c800d041605d42aa8239038a0f5402581b7042e113c230820d0f76422c6cd851d1b4507168458ca682eb42442aa8ca880d7354c0358d3921220034081c157192d01ae69c820b0472040c6cb8d951a2608b44b186ff19460f6c03541039a7200340b6820b038a040c8488c8e8207013c081822d028e3cdc1ea878703e232aa081c10302e9085e208806b11f63f020e4c6f10f1207242184213986e0f7422b90350ab2159c845853100422334413812117dd082e2eb81b28307060c86441dd8a4a07720fec411197a00b40ec41fb92c6055c68b41e9987200120f3c41103c7108473f41dd8822413a0e2c9631ab904f628b84a9010a104421681a70f121e1c3d381c50caa1352093c3ef0986249c427410387aa013c0428411074e3024018820502061ba43738f211eb23cdc3b781c31ea640bc7e0813d024e092c29d81c50afa17a487e87c283b7116c24e41d982b239fa0e7ccc5006a056466541cd8952145c435904a8397246c66741c39e6e1dbc0e141bb8b0616c42a04009837600220d8c1132011036e0f9839f16950346848802f009602e40438411074e1f6c3c487870f1621cc004876f07b63f0403180d101b5064e0c98dd481b714f40f38087074e06c436a879b0f8a15f42d180db126e12d423441c59e6e1dbc4b384f1049614ec2be87bf0b51070e6e7896709e240141ae81e901a6050c7a28718834f10647ac419d923633620c9c9a91de500f6019887305a6081401e417780de36846bc8d6b0262345a0b2c39f03e629fa0b0c21121e604e2095c42703b9004e21381fa8007003400280031ab2073c00985db02ca02c4208805502c204ac2b583e1208e08ac01f8525008e208c070849109160aa484c905904ca1e44097817683130f446a9417b81f2354a06ec3e3189d000e0068005000603746ac85251abe40f43c487a70116010c2b583e1077e110c60d8d6081170ebc64b4003801a05ec6ae8003000a06240c98d5f0bba022c6a74193881e343a0c4cd971a2635d409885dd1ad100560f88e7e800700342088005000635642928189002a069c0c9903d0f121e9c6ad856b192e0f840ec41938a4a3674654856b09520f848238443099d0626006801302f726fc6ae41759b42082c65440dd9ab2103c6a9406f83fa35e2033c1c301f100f601983d508220b4c0f280dc800700146ac85250006003420883a7002a357c871903d0f1e1f541d78005020215ac0218427007a0f8442780550456411c03e83ef08f6347c0ad8bb10a260924873403d884e02d401e40158b6a00540fa8d52802b14940dc8d7b1f8603e451487890f0e1e2c1388ca90af61dbc1ed80ee800700346ac8013002a010c0028525037215ac0378da1194e01441f08055045635ac823807d207a110c07087890f221e9c3818721133a05ec26984d9000612b4033406f8a4a109c20889631136) (q (ReplayFast.packedGroup 6 0xdc6a9403d83ee3432013c02707aa10443ed87870ede3f04230878b07b61e242bd8037005e00142988065007a16d407c803700f500f600080370bae01da01bc0ad005f3564017806b006d00be01780370012010c4df856b07ba141c1de84431a9e35641f783eb00020f542e1803d0fb61e243c387a701a235842fb81c2807b00042e18005027a366c2978024806f356401e8189006d00f61ee80090ad6010c0028c97045603ec429807c806f104421787890af626146a9402f9a1600dc2da80f91aa600dc01383d5000200242ad85c3000a1044021856b07ba141c1de83ef007a2fac5f28be71ad2116c3ed802f01a2194402e878f0f0e21cc1698d291b261e0c3b7857503fe05247e085a108c6366432184890a3a2e3c5a187bd09fe19c4365403d9a9e21cc2ba87db0f1e1e0c00483dd0ad600bc16981ff0b42190c6b085230cea09e43684037804e000400485c3006e343468b89bf007a343a01bc02707aa00040028009006e01ac6ac407783e235e2035c0b31aa500de130855b008626fc2b583dd0a0e0ef45fb8d950886116c1f7805d0ae2366a013cd0b0002002400280370b6a040c013405d8a5e1aac4b940378002001400480370bae009a01bc9bf03f6329a013c0f917b62f7403b8c9c8003357c01b80050012032405e8001004e01741e783d511ae246c650405d80ba40243c583db0f0e1e242bd80091a9a14c448d8c9700d6039c6a9406b8ede10447e0846100cb024c687405d801235346bc82710372246c0cf8ca6804f001401b80c9017a00046ae800512360194013805d00d6344c0738d7480d740243c4857b019a26146874065800a246c0048225019e00242b5804307ba0ef41f585070b46001420883a720121e243c387130ede017402588731f8215d423085a109120194061806b0e923f1c0978d1310963412061cd15019a364a032c0c31a15017665180cd191d0006000805d015a10442d180a7004e40243c787d522261e2c1ed87870ede1e242bd8001074e14c41cc806510e63f042bb80d5010e24dc3ef8d7717da10e425b80332072428c859861918a903560538027201214c43c583db0f1215ec5dd80d52072428c22180e10b4a15b46f58d2081ab2f7406b8d2280cb029c5d68ca501ae019202ec0010012029c13881b9194e02b40cf8d78800335742088009044a035402e8bbb014e09c40dc83a70732325c43985791ab635642d181d9000220ac40a8d532166166c2a4828d1089035605380cf87aa325a02ec5a3177640243c480090ad6010c0538225074e0f742838399077a20ac67d83eb019e21cc2ba805d0b421224327849112fa1e140d640cf99463f4c65240c9806e177a057cfe9088606ca056cd4d0011027e08d830d022902761f085e280d70f742978c13077900de6af803700d617740c48d0b009e051c6a7406b937e002201bc0370bba01ac04e8d6d0b6a00f4108409d80d600dc1ea9009001235341ea84110f121e1c3c5857b0ede0f6c7e084611aa600142988093a072428c22186da80d7357c01b8093001216d40dc80af00d5024e01b85b500d600cc1ea8009037210443ed80b310e603241698fbb21661e3c3c38be517d215dc2bc82090c321f543b785511f821ecc23284630fb2283c0d786a3049e172a035c009137e354a01bc0370009019649b8c90806f325c4778008806332a40538d18801b35a42aa8d628013002401b8d38801301ac01b80ad00121774006814102e900361ea85c880130024049800c8013003400480ad010a13cc018804b07aa10441d380e300c6019410382010fb621cc3c487870c6e3cdc3b7809d12ce373c7e082550b8a033c3a5843913d10036004806b006e003404f80bd0732057204fc009015a01ac01b800d013e177401883d5017a0e6468b900905a61e2406a8112813f002405683d5006e003403580bd0732083468785a320120f743c480d50f190026004809f012702b40358271010a00c402583d5074e21cc3ed86370f0e0274049400980d6177404f8085015a00c402583d5006e00340b68411074e045c6cd8bed17e21f7c8048f6720aa1e243c3825504a6081c79b876f1b9e3f0406982bb0e36050c0828008822f027c05680c3810a0f5420883a710e61f6c3c38f370ede259c6e78fc10b8a13dc27e8f16813f02b41ea803700d6030c08e809f027635c408b409f8bba0f5404f9108823b030c03581590bba01ac01b811d027602b41ea81230a3a33243c4857b1eb605d62ed8da0823b047405683d5013e00dc006806b00960e9c5fb853101ae34ac04381b082b3030c056806b006e05640aec5db1a3105661ea809f0bba345a061c06b0bba030a08bc5db1b2d030e01b8d5d00d600dc06181170bb6365c6ce8da50cea073208bc0c3015a00c40358037022e003209dc5db1b39048e2ed8da4822f0f5420885db0fb636946bd8d9d0f0e14743b788591f82038429884570efd030e0568037001a01ac06183d5082240243c3876f1f821e2406a803105a6044c05481171b2606ac6cf41178b4640243c383a721d61e2406a8117035635d469483dd029220ac53084fd0fbd045e6be8d9907ba20ac0d341139a3606ac68940c380d600dc00680ad009600c41ea90090f160f6c03180e108221e1c3b78fc108c2044c054804b00620f54804878b07b6018c07084110f0e1dbc7e084610a62) (ReplayFast.packedGroup 6 0x40708e9a80f7148c03d40e181c204440aa40e182aa00046dd8417209e148c070415582aa355c052805517e600220aacd5702a200242b2822b07c602ba0a8c23f1d51051e08d82371cc905060008d651d9637242918140828709146d68141882e413a09ec4a918c904ee0658323095e02e4425883d09ae031c065838705c21d543858fa48273105c29c4137800239d205fc033017d04d60008d10824f000474d4123882614b208ec23f1aad046e11c823f1a8501b601c806c822f31dc357866702cd044e0008d64822300046aa410580023a72081c00119a103be0008e8c81cf0004760409b814a1ad48358151013503960008ea081c7432c0ea40e180023a8a006c00d1ce9035e06b8ea281b73a140008e8281af000475640d58322066424f40b188de02c2068c197019f068c03340cd898a049a058c42701610176262805c806f104401b40c9881a075a061c1a30ffd02ce04281d08163054c3ac40af807e22ac4298913016102b60028e22813b3a0c73a823b1aa9024e6c1851d1afd022e44286b90d862d8203ec87b07d2282c3648aa080f7145c6cf407980f214642918ece80f33b5428e8ecc80ef2c3c58686b7161501c65518079150a2a0a037c32506562dba035c88519062d62033c67f167e1fd459e40658cfa24cc5cf86bb16f901660aa86ad0a19014e0298b4c80af2b743638ad680a72d6c35d8b5c808f19e459740378826105c6ee40278cc60c3a00dc1550fad0056223844d0f5900360008e76801308dc71740038c0217c422f400180021f7400d8009002a000c006817919a9006e00a8001082200d409a40038036000c00a8cce803b05a43d1401b8fba000200ac01d0036002400e8223000200541f0856b208e214c80f84430f9e0a84070821c802b007400080150dda10440e48794803b009c004856b008e001400e8411000200dc3ca4047845603ec42987e8805344340148588804f005400480010822011c027841d003a30dc62d8035011a271c378812f0f12015c76280271f0e03ec29880530049009e013800480af079c000405382420e3c0d4404780120004208800d079e00740e985e3006a060c00240378de21e24013c25f1cfd007600a823f0001006e48d8004802b000400d801d002a002401b843f0822246c00280351a0201b478d4015802a0074004843f004d0056023801d0036000476b80150f29011e00d8001036e10440048001006e00747588dc11a0202740024037803a009e0018e92803b17744b180270002000c01a808d0dde1bc479b8789006e39cc004801b045a40241e7801c806f000401a801b000a01b473f8001003600d4002806d011a1bc43c486ef1e6e000c2e18261045a0afc6ed808900263be2013c5dd0012028c00d8001004e00140018035011a1bbc37887891d223cdc739801b045a412c0c9402780021e543788789136e3a4400087950de21e246d7401b8036155401340318ad608ac08840278002006c01384111d621e543788789214a3aea013c0a300110096115803f07c603ec3f48fdf00b20e5415283028037000c7498003003500762f18db88037175c74a400d9d7e0002001ce35000300240018d4d0002022c012803700be0034004822307c6062413880010036013c61c8085003a000c2668009037210441d390090fbe3d9c3c38f370ede2ebc026900509e210e42e384690f361e5c6f2874d041e197c5aa8b4716910036012800900be000c266822b07c6009c1e880710019009e000816d0036023c058804f006e30e400481b9082240240a38a690f0e358c1078f370ede3fa43938dcf051e4012012cdb70036023c00e8003000205b40238009016205dc02b83e304d60e7c0f9816514e60f4410d401b803602b4001401b9a16009400d8d530b6a0074000816d001206e41e881f501f23674013851f0062421a00dcd53003a00040b6806f004a000c00d805102c2009a00dc01d000205b403782150272325c000816d008e000c004856507a200740dc803f04560f8c02a807d00ae07cc1cf80db16ea125c24585a116ee2dcc2ba82ed0c1e192400d87eb00a629aa02bc3e30aca08ac67d840d0d1a22f465780bb21aa265415385af0b5a0f1418a85890882139c23f85a0807b10348564025804a000c295803d1a1e015c004822504e2007468c83d120121e3c3c18bc1178a00040dc841100763fa41d790b3089a111c647854507c6346c2948a8916a60a0c1078b670e4e34742dc87d90d361b2a02bc01d039d00f60128d530b6a00040b681f5006f00746af4025803a000c000816d008e00240128d1b178e345c68785290aca03941e88139195e177464781f307c604da012c52b09760224037842703f1007600180ad0312009400e8001009e30ec6ad401d803a354a018c7890f0e1e2c2bd876f07b6019a00ec001004a085400e8271082210bc3c3876f0f160f6c3c4857b0bae170c0008009037203bc64b8a291a15007601285d7007a354c2eb800102da03e410c80011a2a346c1bf8001001200ec1d78fc5191e0f8c5f98c0f0a8608ac53f8057003a27d2012c189084a00942ed85d702f6342a012c003097614ac012402f8aba32ba001c00102da000a013c0510061000601385db0001009e6a780010b86009c01b802f07a20932017c005005e009c01b89b70f0e0f443b7900508c210440578c96806f))) (q (q (ReplayFast.packedGroup 6 0x1fe01c800500d2048c3e5823f028d01a60478903143d00e609a811b000a03740c485db004a044c2ed81c70f2a1bbc79b85db1b9e04bc4b380bd0492013c1a8803913a20524034823f026d01a63ca86f51eba009410c80690456049c2258c1b048a02fa034c425098e20341f1807f17ea2f7c07f80f70b0a046403482d9061604b20a4c23f0291037600285db03120094089802504321e543778f3701ba071e11f80fa81bb0f8c02789671b9e0d4412480bd025e048421284bb0a56218484287d71196037403f8bdf00161c2451c41c5804a044a034c58700d1039601280e4825304a452641c3847e00120e0c24701b502a614f80a88163130c05841bd87ba076a0dbc23f0311027e265809e83673c9c3b841b18312053c08d4001800207ba0d7c00120dd06b60008d90835700046c741a9800231ca0d3c0011c4906960008d26833f0004643419d800232120c9c001190106260008ea88307000478a417b80023b420bcc00107b105de0008ed282eb000476641698002317a0b3c00118b905960008d8a82c30004787415d800236320acc0011dd9055e0008e1e82ab0004635415180023bba0a5c0011e2105260008ece828f000470c41438002312a0a0c0011bd104fe0008de6827300046fa4137800237ba09ac00119a5049e0008ea48247000474c412180023a9a089c0011c1504460008dbc821f0004755410d80023c0a082c0011dfd040e0008d7e8203000477e40fb80023b22077c00118e9039e0008f0481cb000466f40e18002398a06fc0011c7d02fe0008e68810300046ff407b800238ba036c0011cc101160008d42806f0004733401b800230aa00ac001185900166ab8001800a175c07281110002005400d811080030054000806d1d4500160008e9f008a00dc514800500f5006e00d8794808b044411f804480371bc43c48001003604347744045800a000400d8037008a374a002c111047e04dc0888081029e001401c8001082e3a8c29490c8802b005400240ab8b76196c1db4081803603ba00ac0370036005405580370036020400a401b8036175c0008e9f022208fc05f8136813b299404e40bf8bb6006e01b8555024e02fc00280371236006a05fc0e5082a14948278110813b143c28684c3098a038201bc0011aaa027401b823f017d03160308a40817f000474f80bf137e027401b800101be355205fc0ef013b0004668809d017e0274062827101f201ea062c00119a200046aa80010bae3a841eb8774817f0f5c20b8fef017e1e1c1398c52813b04dc2ee809c80270224009409d800200dc74f8001018a355201bc037026d024e09090a8806f00dc081407988ae102450d8c330d0500de2ed80ef00f2024c09380372116353400089d4806f049c8458037000a00046c281011b0d00de0938d5f017a00dc20a84090b4614c422b903507ba150c2ac856700422334273866d0b761f243b78d5507aa3f0423085930935024e03c8093024e0274000908b1d3d027600081111d42168c1ee878d0fa21be4403409380f2049c049800101ce36ec04e80fb1a9a00041228e5a81f701240f480bd01f6235c1e7905681f714c422b800107ba40d401085590ace23340878245048e3922073c001024e039c8458dde81cf024c0938049020a039c1a8800481cf4234000908b057237da049c127026a01240008d871b0630e4002908d1a4a04fc79b8787207a024c6c440e180863fe42af8477077903361ee8927077101e603c81368137157c40f4079813601e2054c397015205240d2825d01ea427400b814a8137044400084550a463a8a03cc5db01c900de0008d84804b00542aa801b804a006c018c1131acd006e01b801507c2258c01880bd00f208ac2b58cfb019a006c2ef40798136009403c409b9aae009601b89a9004a038473b8025806e00544b180310136177c115856b017a0f8467d80cd003714bc00d80248137055400a800112c6397203cc01512c601e201bc01501f600dc11587e90ad6214a01bc09b002a055c4b18037022600544b18157013600dc03cc0011036361201bc037024639fc07380790285048e0ac904f0002148c28b8f0a8137355c00a896301363b441228e3e813700544b1809a81cf3b5c2968eda806300c40ab8014806300c40e28014806300542aa80310bae39fc0a08e711da2091c6b34031802a258c0188f7e815f039c7614015802a04dc057411d895e3d7c7dc40e180023724765841703c502be73b8015802a03bc7478015802a04446ab8015802a01540528bf301c102762098138802b02bc0708015017a000411f809d1d3e310c090868d117a159481882a708ba32ba057cdbd024600e407080151d563a64116823b023a1bf4742857b02421a3467383cf04561594057411d823a3aa2091c5d702a1046e0778e8e81c300240888d570013002406fc001046e38b204dc11b028e363a03dc0011b7500560aa801500f60004771407b802a03844d481551aa600040918ee4802b038407c85d71352055403d8055014a026c1d280fb0fd231f41f1859d0b2e05646c08be917ca364c6cb8d991a8a0f4434e8389139e2e545cc8ab50f121e1c2a6854705de15ec06f86491fd600543f24159800208dc72c407b81c203e40aa81591352175c03d860521be23fa0acc15501c203e42eb89a90eba0004225904f1166148c78540e182aa) (ReplayFast.packedGroup 6 0x12ec21380891f3a02f40588457155a001c1e0809311b5004e0028013003203c40ba4019803a005c4d487bb08c203c40bb80fb015e01d400c401d817a0e6407240138026049a00cc1b32091004e1388031002e02f40094011802e26a40c78135002205940a58101005a006401b808c8033063c01981530a5e00440b28861017a109c04e80d8802300cc00b852f12e6131405e815310c202c407885df0aae2994286846108020a144d48135084e022400c809d180e033401580110886116c4878575003a015408181a5008a0e9c025841b010e02e41e687710eee1c0c0df4055894e023437a8f5d09ae19b486a40198066054c00b852f01e2177c2da850d08c226a409a8055021a06b40a8804b005a08dc04686ef0de61dbc1ed87690031015600289a9026a00b40468123006f1bbc3b789a9026a054c297850d08c2071c824403381e2003200ec037046e06b200cc03307a641241e588d307660ed40f28448802f02f429780190d56054c4308055003a02c400b401982a6218402a801d12e613142618017802e006202ac5d70fe600c607c811a803b1fcc2eb80f9003a046a013c027006100760a980b100ba02f4297886102be241c13180f5003a286c5ff8a64803b14bc4308011124e06ec0de401780b6002c00b81530a5e218421380fd00aa02f400e40558a5e1ab402c8a65090605ca00cc0190016249c4a987f70379009601286c70d822d8a021c56b008625ea020c3d3132100fe06b8519024200a62138000804b2d4435c8b4e801f001400781350002029c004800c801f001409a8001008204d4051811b000a01cc00784430eda150c15683cf007e0004044805501fe00a40124073800a04d400085d70083029c013403d8eda046a01ac035000900ee04481ea804b08ac0b187e8801f01040008079001e01cc00d8004801f003c0028025023e010408d808f00023ee4377871114521a34206814102122ab409040258082046c0938001014e0014007802500aa28a401d8125007a044c7dc86f51eba436c03d8085024100f60398237000900ee002854304de049a007c00500e6003c00dc23b01b5003e020811b0002029c01281130002029c01e8127007601547dc86f30dea1c147ae81411322436c1e7812102b604ac2638989022a003c05b830b0036217451e403d800228a401d803d028100ee040803b011e3ee437787110212048201dc081000228a4048812700be00ea048c4bb2199023e00080a7038901ce0398000810b056c09584c701760da407f81188103010408d40798bae28a408d40318062070c0d540419842000402080a700f20f7c37285de80f30004053820a800300040884073814e003201dc0b9095e00ec2258795023a0e1437786f30dea1c443828f5d0276042a034c6c71725018e20085ad0b5e16f488a404f8a6204c2026c081015a051c7ab815680730f4c1da40018002001201ac23b0019009e0db800c803700d44c6400781922682000c1670002006c08d81490245000607b810f000202140894001801a177400d811b0312091c01c87950de600040278189048a001c3828035011e009c2a4804d143e03ea026c3b102f2031c065877b01d6419a013c0390f2a1bdc3a88001009e06241d286f9016609bc379876902d600d41db8447000e108c3778f37009a1e0438881790ef201cc7ba846b01ae311432b80270122051408385010971009e04b8e0f026612e2000c3510242062421187950dde3cdc7a9808f018200e43ca86f70ea21bcc3b484230dde3cdc7a98035138e04bc12285a3004e1bd47ae808f048e036c000813500f608bc06b806304de049c295811f0155018e2a183b10bf2306c09340498c6e18e41e681a8804f108c0138140807301a407b80850f2a1bbc79b803901d2069c40281468073006c03487950dde3cdc01c86f307b6012402f803500c601d402487950de60f6c00d80690dde3cdc01c817d01ee335c086403980722014057406980d2006c08d4027806a272a00dc0270036258c09a402781ee009c03c8095006e08dc0bb4095804e003402480be80f3006c042889b079e408c08940278bba006e0c4816707ba006c04287950dee1bd43a88f5d0226035c60d877d0886150c06e401b8312049c2aa8d4d223a10241ee84570776003c81a85670ab202146a680f7006a012412280370102006c00a842306a2271c070812f026601e45568027027d021604285dd012a0622042c095010a059c0a78049013e026c05fd05119ad027e11b800c813705ec4df80de812b091c0b38085029e108c3ca86ef1e6e1fe409780db0de61c1411f80bd07ba00d40068143035e284c021856b044a407c221845301360a8404f80cb01720502042c08502360254047814f00be02fc0b3842302f609444e14095811e053c02f80bf0129021609181670846053c04780850dfe1fc408d83d30183287c0004085874e16d40b3814f009200d404283db0ed2046c0be83d3222240dc07680c102d21b5a0e3c3d3023505a60a489a5055a18640f04039807205420b3c0f7021d053e09a891b004905261fd822c826f036c0c48247000904b621384c8803b022400e40ff8aca326a07bc5d70312001411f85db0019037628881ae817f053c1198a1e80ff035c3d288308073175c08d81890072001403f814f012b048c1e9823f048a05a40b38f270129)) (q (ReplayFast.packedGroup 6 0xe01480130016065c0d180030032019a001c59d0005002e01480150016004c0188007001f001400e801e8017000c2cb859d0b3e001c01385d7001e004c2058a25137e0ef40088099001600840cc804f068e07b402a4015804e000c2cb90be801b08fc006400f8002005c0078013001a036c299837903322c3433c823b02c9003e0148003000e003c3a1859d0041003e06d800d001e08ec000800702ba14640b2400f801a036c1bc806f16fd000e01380010006102c009802900620034003800f002a08140218a2500da011407084430279003e01485d70006001c00786b50d5e0b342ff858907ba158c2d040038002004c0148007001e00942eb801b002a43ec35a86af059e1804001847301aa2b6c56e86c515a100560148013001e00540cc822715b5006e00d8029001e004c015802d032e008a016c029001e004c06780768057000400d802b0c66004c0148031001a080c1048007004a175c0078b4721f63fec35a86af059e1804001847301aa2bdc5848ac102de034c5d3402b8002004c0148007004a175c007802b21f61ad43578b0b059e18040018191033211cc2fe402b8052003c00980d10052003c0098b0b00470664010401b84f20032007c013001e008c0c5801a8047004c0078029006206140c6817f0b36008c015806100ae2b42015caa9154a1b1c5534023962a2c1c3638b10801f003c00cc017004e175c63b80190046007a00cc40b0ac61702007c00f002f001c014400f802603dc007804b0092166c00c8017003e00ac5128022805712443994023801e001400ec01d09521464634811a803b056402081048033000409381210026003c02581970046146400c804701b5006607b81210a32003c2c680bd0092164c00481b90026012c0cb80230c9e16d431d838f217e019401c81df16622cbc5948b2b0d3a19cc5af4017802606440cc801d0032005a014c00f0096004a011c0010026068c299401b85fa01d200cc06100322de400d8b7a803300645c886c11735006635d8068802b022c03540138026001c01385d7001a00540148a5f004608ec11b802b01b6004c1c7814f003e02f4016863b0b3a166c00c81a1030e03d452a803f00b500b652d88e10a6a215c524402b802a00a452f800d149a09e435f802f148900a60098007004e175c1a4803a802b004c00380270bae0054004802902421a74087400980120012014c013000e009c2eb81b9005201443c98059217d00a601a80db001a2a1c02f859d00e22a841a0853514f9008e0ae869d0359005601d8013000e009c2eb90fb0336060419f801500b601cc0164015803e009c01f90bf0b26008a009c001003e009c2eb800d0226149c1bf80130a662954540801521f6008c17e805d0b2642fa009c0010052004c092802b149a0c6402e805305e20bf45228a491f3e296a017c59d14b5007e000812680371ae45ba4015867e00da000c027001e0004298800d000a10f400080052116046c28a800d01d21e543e586f501ce1c7c8874001801e006c31e863b05a20b140008033009601f40cf400180360054491863d0c760b1400085d7033a03bc0c9819f00b2055434e83d3005e00f4010801f0d1a038a01ec001032618f432080c2805f006c0008015124603bc0aa83d30bae06740c9819f0d3a003431e863b0c8216d403e8a6300f6061c0c08aaa802b006c002800d046e005200dc005001a006c017868d09d6110c420800f0236001448182ac805f0014007803d098212f425f80bd00c6000426e84db2116046c7dc86ef0de61c441ed803b0e1e00bc02687cb020a042409c403d817a018c03c845708860034002823b01b632bc2a1803c80f31034273800d000a1a3400d4001817a103400084bb0a5601e4031401f8b3e167400f407b951a16542c7859b0b3e2a6c54e8aa114e218342bb85a7040a06d202ec05d0065014e02e805280bf09e4538404b80be012a018c031026900ae0b6802a80c70fc403140098012003203cc0291011014e17c803280a33fec835802c807700d406d402580a2046a00ec02500a5004e00e8012806b007401a400180760002013c01d004d013600e804c80eb00741364073803a440a008c011022d01963d1800080bb09ec000405b86be000202cc01d01e5015600e836880a3000400e80f8809f4134000404b803a02d2024c01d0bbd00e600e8268806f00741cf4033803a0e82006c01d001900c60528000805b02840004017802e00b455d86c7156500b635c86c1156100ae00e839f032a04a2010c06500421b0c35e86c9170d008601086c10d8e2e92010cb830d722e1200ec5db003a17740c4401d805a00ac0918141003a00142da81b1000a007405e83dd006214c42048457206a00842ac804f038100c625980050106043c0938c1100fd00b600e8007024100ae000801d0bba04dc0a180a8803b176c087800100a2048a00cca4f018a291200bcab9156e1aec5574013825a0002008c0890001001e0008005002e043c078800d002e001c4d4813501e2004c0188011168e08ec06d814d023600b40b88123011a050420d8a3107ce1bcc3b486ef0ede00b40258039046e211c0248444802703c421380110026199404484c51332009a009c017002203c431e80bd0d6242d40058a1b0816009a003c0110c7a005c21380890026049c25d8f9d0cca1ac485a800b0812) (ReplayFast.packedGroup 1 0x1ae001400680010052002400380030cda05840c18ccd0f2900260098029000e00c400489bf001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27795 : (runProg 6 (evenMask 217) (s27795,get4 s27795 0) p27795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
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
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h14 h21 h22 h38 h52 h56 h70 h74 h85 h99 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,Z4644,Z992,Z992⟩,⟨(R u101 Z1901 101),(R Z6134 u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2940 121),Z7405,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z193,Z4114,Z193,Z193⟩,⟨(R u120 Z1236 120),(R Z4852 u8 8),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2256 108),(R Z6612 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3192,(R (R Z7578 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R Z612 u74 74),Z4280,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1430 91),(R Z5135 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,(R Z6873 u128 128),Z2407,Z2407⟩,⟨Z3390,(R (R Z7773 u99 99) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z806,Z4492,Z806,Z806⟩,⟨Z1627,Z5737,Z1627,Z1627⟩,⟨(R Z2619 u52 52),(R (R Z7003 u70 70) u99 99),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4000 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1026,Z4684,Z1026,Z1026⟩,⟨(R u37 Z1973 37),(R (R Z6349 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2974 121),Z7450,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z350,(R Z4152 u14 14),Z350,Z350⟩,⟨Z1307,(R Z4902 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2273 108),(R (R Z6723 u70 70) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3221,(R (R (R Z7603 u21 21) u85 85) u99 99),Z3221,Z3221⟩⟩,⟨⟨Z713,Z4372,Z713,Z713⟩,⟨(R u22 Z1505 22),(R Z5165 u14 14),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2445,(R Z6921 u70 70),Z2445,Z2445⟩,Z3475⟩,⟨⟨Z822,Z4530,Z822,Z822⟩,⟨(R Z1657 u128 128),Z5851,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2697 116),(R Z7034 u70 70),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4030 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1112 22),(R (R Z4733 u8 8) u14 14),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2112,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7506,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z463 10),Z4190,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1380 91),(R Z5062 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z6796,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3274,(R Z7643 u99 99),Z3274,Z3274⟩⟩,⟨⟨Z742,Z4412,Z742,Z742⟩,⟨Z1545,(R Z5192 u14 14),Z1545,Z1545⟩,⟨Z2537,(R (R Z6950 u70 70) u99 99),Z2537,Z2537⟩,Z3568⟩,⟨⟨(R u22 Z894 22),Z4568,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1763,(R Z6029 u70 70),Z1763,Z1763⟩,⟨(R Z2804 u86 86),(R (R Z7104 u21 21) u85 85),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3789⟩⟩,⟨⟨⟨Z161,Z4070,Z161,Z161⟩,⟨Z1184,(R Z4774 u8 8),Z1184,Z1184⟩,⟨Z2170,Z6495,Z2170,Z2170⟩,⟨(R u121 Z3132 121),(R Z7540 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z565,Z4242,Z565,Z565⟩,⟨(R u27 Z1397 27),(R Z5103 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,Z6823,Z2368,Z2368⟩,⟨Z3337,(R Z7696 u128 128),Z3337,Z3337⟩⟩,⟨⟨Z771,Z4448,Z771,Z771⟩,⟨(R u91 Z1580 91),Z5416,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2578 116),(R (R (R (R Z6970 u21 21) u70 70) u85 85) u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3616⟩,⟨⟨(R u27 Z938 27),Z4602,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u116 Z1860 116),(R (R Z6068 u70 70) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2915 57),Z7158,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3974 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,Z4652,Z1006,Z1006⟩,⟨(R u101 Z1936 101),(R Z6166 u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2946,(R (R (R Z7414 u21 21) u85 85) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4122 u14 14),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u120 Z1246 120),(R Z4861 u8 8),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u108 Z2261 108),Z6654,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3202,(R (R Z7585 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R Z640 u14 14),Z4288,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1470,(R Z5140 u14 14),Z1470,Z1470⟩,⟨Z2429,(R Z6887 u70 70),Z2429,Z2429⟩,⟨Z3432,(R Z7789 u99 99),Z3432,Z3432⟩⟩,⟨⟨Z810,Z4506,Z810,Z810⟩,⟨Z1631,Z5755,Z1631,Z1631⟩,⟨(R Z2646 u99 99),(R (R (R Z7008 u70 70) u99 99) u128 128),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4008 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1030 116),Z4698,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z2000 101),(R Z6366 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2978 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z387,(R Z4160 u14 14),Z387,Z387⟩,⟨(R Z1354 u74 74),(R Z4919 u14 14),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2278 37),(R Z6729 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3237,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z721 u70 70),Z4380,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1513,(R Z5172 u14 14),Z1513,Z1513⟩,⟨Z2455,(R Z6926 u70 70),Z2455,Z2455⟩,Z3509⟩,⟨⟨Z826,Z4542,Z826,Z826⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5954 u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2722 u21 21),(R (R Z7069 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4040 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z4755 u8 8) u14 14),Z1148,Z1148⟩,⟨Z2134,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2134,Z2134⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7513 u99 99),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R (R u10 Z482 10) u14 14),Z4204,(R (R u10 Z482 10) u14 14),(R (R u10 Z482 10) u14 14)⟩,⟨(R u91 Z1384 91),(R Z5071 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),Z6804,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3283,(R (R Z7652 u99 99) u104 104),Z3283,Z3283⟩⟩,⟨⟨Z752,Z4422,Z752,Z752⟩,⟨(R Z1550 u86 86),Z5353,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2558,(R Z6956 u70 70),Z2558,Z2558⟩,Z3575⟩,⟨⟨Z911,Z4580,Z911,Z911⟩,⟨Z1788,(R Z6038 u70 70),Z1788,Z1788⟩,⟨(R Z2827 u56 56),(R Z7109 u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3810⟩⟩,⟨⟨⟨Z175,Z4080,Z175,Z175⟩,⟨(R Z1196 u85 85),(R Z4789 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2193 u44 44),(R Z6538 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3144 121),(R (R Z7545 u104 104) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4252,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1401 27),(R Z5109 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,Z6837,Z2377,Z2377⟩,⟨Z3352,(R (R Z7740 u99 99) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z775,Z4460,Z775,Z775⟩,⟨(R u91 Z1590 91),Z5550,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2582 116),(R Z6976 u70 70),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3635⟩,⟨⟨(R u27 Z954 27),Z4614,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6079 u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2924 57),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1013 u52 52),Z4664,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1959 37),(R Z6258 u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2950 57),(R (R Z7420 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z317,(R Z4134 u14 14),Z317,Z317⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4882 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2265 108),(R Z6715 u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3206 u128 128),(R (R Z7591 u21 21) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z665,Z4296,Z665,Z665⟩,⟨(R Z1495 u85 85),(R Z5150 u14 14),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2433,(R (R Z6892 u70 70) u99 99),Z2433,Z2433⟩,⟨Z3441,(R Z7806 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z814,Z4514,Z814,Z814⟩,⟨Z1640,Z5772,Z1640,Z1640⟩,⟨(R u120 (R u116 Z2680 116) 120),(R (R Z7014 u70 70) u104 104),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4014 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1035 116),Z4706,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6384,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2982 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z4168 u14 14),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R Z1358 u74 74),Z5010,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2290 37),Z6745,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3259 u128 128),(R (R Z7620 u21 21) u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z725,Z4390,Z725,Z725⟩,⟨Z1527,(R Z5177 u14 14),Z1527,Z1527⟩,⟨(R u108 Z2474 108),(R Z6934 u70 70),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3515⟩,⟨⟨(R Z852 u21 21),Z4550,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1726,Z5974,Z1726,Z1726⟩,⟨(R u101 Z2738 101),(R Z7087 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4048 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1158,(R (R Z4759 u8 8) u14 14),Z1158,Z1158⟩,⟨(R u108 Z2144 108),(R (R Z6430 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3105,(R Z7523 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z522 27),Z4214,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1389 91),(R Z5077 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),(R (R (R Z6809 u21 21) u85 85) u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3290 u56 56),(R Z7664 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z758,Z4432,Z758,Z758⟩,⟨(R u27 Z1558 27),Z5372,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2563 u52 52),(R (R (R Z6960 u21 21) u70 70) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3589⟩,⟨⟨Z929,Z4586,Z929,Z929⟩,⟨Z1819,(R Z6048 u70 70),Z1819,Z1819⟩,⟨(R u120 Z2841 120),Z7118,(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3817⟩⟩,⟨⟨⟨Z185,Z4088,Z185,Z185⟩,⟨Z1201,(R Z4798 u8 8),Z1201,Z1201⟩,⟨(R u108 Z2203 108),(R (R Z6570 u99 99) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3169,(R (R Z7567 u21 21) u85 85),Z3169,Z3169⟩⟩,⟨⟨(R Z590 u44 44),Z4264,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1421 91),(R Z5114 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,(R (R Z6848 u99 99) u104 104),Z2381,Z2381⟩,⟨Z3373,(R (R Z7747 u104 104) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z784,Z4468,Z784,Z784⟩,⟨(R u91 Z1597 91),Z5671,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2587,(R Z6989 u70 70),Z2587,Z2587⟩,Z3644⟩,⟨⟨(R u91 Z971 91),Z4622,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),(R Z6083 u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2931 121),Z7338,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3988 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,Z4672,Z1018,Z1018⟩,⟨(R u37 Z1969 37),(R (R Z6300 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2954 57),(R Z7426 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z334,(R Z4144 u14 14),Z334,Z334⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4888 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2269 108),(R Z6719 u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3211,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z670,Z4308,Z670,Z670⟩,⟨Z1500,(R Z5158 u14 14),Z1500,Z1500⟩,⟨Z2438,(R Z6899 u70 70),Z2438,Z2438⟩,⟨Z3463,(R Z7836 u128 128),Z3463,Z3463⟩⟩,⟨⟨Z818,Z4522,Z818,Z818⟩,⟨Z1649,Z5787,Z1649,Z1649⟩,⟨(R u116 Z2688 116),(R (R Z7026 u70 70) u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4022 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1108 22),Z4726,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u57 Z2076 57),(R (R Z6405 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7501,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4182 u14 14),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1372 27),Z5041,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2299,Z6790,Z2299,Z2299⟩,⟨Z3267,(R (R Z7625 u21 21) u85 85),Z3267,Z3267⟩⟩,⟨⟨Z732,Z4400,Z732,Z732⟩,⟨Z1536,(R Z5182 u14 14),Z1536,Z1536⟩,⟨(R u57 Z2497 57),(R (R (R Z6946 u21 21) u70 70) u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3540⟩,⟨⟨Z883,Z4560,Z883,Z883⟩,⟨Z1759,(R Z5993 u99 99),Z1759,Z1759⟩,⟨(R u22 Z2771 22),(R (R Z7097 u21 21) u85 85),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1170 u21 21),(R (R Z4763 u8 8) u14 14),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2155 108),(R (R Z6442 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3112 57),(R Z7533 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4224,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),(R Z5082 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z6815 u21 21) u85 85),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3327,Z7676,Z3327,Z3327⟩⟩,⟨⟨Z764,Z4440,Z764,Z764⟩,⟨(R u27 Z1565 27),Z5400,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2570 116),(R (R (R Z6965 u21 21) u70 70) u85 85),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3596⟩,⟨⟨Z933,Z4594,Z933,Z933⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6058 u70 70),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u120 Z2889 120),Z7135,(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3833⟩⟩,⟨⟨⟨Z189,Z4100,Z189,Z189⟩,⟨(R u22 Z1212 22),(R Z4825 u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u108 Z2252 108),(R Z6582 u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3174,(R (R Z7572 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z608,Z4272,Z608,Z608⟩,⟨(R u91 Z1425 91),(R Z5128 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,(R (R Z6855 u99 99) u128 128),Z2392,Z2392⟩,⟨Z3380,(R Z7762 u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4480,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1621,Z5715,Z1621,Z1621⟩,⟨Z2613,(R Z6998 u70 70),Z2613,Z2613⟩,Z3652⟩,⟨⟨(R u91 Z980 91),Z4630,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R Z6094 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2935 121),Z7383,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z995,Z4646,Z995,Z995⟩,⟨(R u101 Z1902 101),Z6146,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2941 121),(R (R Z7411 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4116,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u120 Z1237 120),(R Z4856 u8 8),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u108 Z2258 108),(R Z6618 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3193,(R (R (R Z7579 u21 21) u85 85) u99 99),Z3193,Z3193⟩⟩,⟨⟨Z618,Z4282,Z618,Z618⟩,⟨Z1446,(R Z5136 u14 14),Z1446,Z1446⟩,⟨Z2414,Z6881,Z2414,Z2414⟩,⟨Z3413,(R (R Z7774 u99 99) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z807,Z4494,Z807,Z807⟩,⟨Z1628,Z5750,Z1628,Z1628⟩,⟨(R u116 Z2621 116),(R (R Z7004 u70 70) u99 99),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4002 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z4688,Z1027,Z1027⟩,⟨(R u37 Z1974 37),(R (R Z6350 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2975 121),(R (R Z7453 u99 99) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z352,(R Z4154 u14 14),Z352,Z352⟩,⟨Z1329,(R Z4903 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2274 108),(R Z6725 u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3225,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),Z3225,Z3225⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4374,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1507,(R Z5169 u14 14),Z1507,Z1507⟩,⟨Z2449,(R Z6922 u70 70),Z2449,Z2449⟩,Z3483⟩,⟨⟨Z823,Z4532,Z823,Z823⟩,⟨(R Z1658 u128 128),Z5852,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u37 Z2703 37),(R (R Z7035 u70 70) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4032 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1113 22),(R (R Z4751 u8 8) u14 14),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2117,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2117,Z2117⟩,⟨Z3052,Z7509,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z475 10),Z4192,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1381 91),(R Z5065 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),(R Z6797 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3276,(R Z7644 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z747,Z4414,Z747,Z747⟩,⟨(R Z1547 u86 86),Z5270,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2541,(R (R Z6951 u70 70) u104 104),Z2541,Z2541⟩,Z3570⟩,⟨⟨(R u22 Z896 22),Z4570,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1773,(R Z6030 u70 70),Z1773,Z1773⟩,⟨Z2806,(R (R Z7105 u21 21) u85 85),Z2806,Z2806⟩,Z3791⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4072,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1193,(R Z4776 u8 8),Z1193,Z1193⟩,⟨Z2181,Z6527,Z2181,Z2181⟩,⟨(R u121 Z3138 121),(R Z7541 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z566 10),Z4244,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u27 Z1398 27),(R Z5106 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z6826,Z2371,Z2371⟩,⟨Z3339,(R Z7735 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z772,Z4450,Z772,Z772⟩,⟨(R u91 Z1584 91),Z5417,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2579 116),(R Z6972 u70 70),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3619⟩,⟨⟨(R u27 Z941 27),Z4604,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6070 u70 70) u104 104),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2916 57),Z7165,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1010,Z4654,Z1010,Z1010⟩,⟨(R u101 Z1937 101),(R (R Z6241 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2947 57),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4124 u14 14),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u120 Z1247 120),(R Z4862 u8 8),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u108 Z2262 108),Z6656,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3203,(R (R (R Z7587 u21 21) u85 85) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z643 u14 14),Z4290,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1476,(R Z5145 u14 14),Z1476,Z1476⟩,⟨Z2430,(R (R (R Z6888 u21 21) u70 70) u85 85),Z2430,Z2430⟩,⟨Z3434,(R (R Z7790 u99 99) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z811,Z4508,Z811,Z811⟩,⟨Z1632,Z5760,Z1632,Z1632⟩,⟨(R u120 (R u116 Z2674 116) 120),(R (R Z7010 u70 70) u104 104),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R Z4009 u8 8),Z35,Z35⟩,⟨(R u116 Z1031 116),Z4700,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6370 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2979 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z396,(R Z4162 u14 14),Z396,Z396⟩,⟨Z1355,(R Z4920 u14 14),Z1355,Z1355⟩,⟨(R u37 Z2281 37),(R (R Z6730 u70 70) u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3251,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3251,Z3251⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4382,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u22 Z1515 22),(R Z5173 u14 14),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u108 Z2462 108),(R Z6929 u70 70),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3510⟩,⟨⟨Z827,Z4544,Z827,Z827⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5955 u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2729 101),(R (R Z7082 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4042 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R (R Z4756 u8 8) u14 14),Z1154,Z1154⟩,⟨(R u10 Z2135 10),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7514 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z4206,(R (R u10 Z484 10) u14 14),(R (R u10 Z484 10) u14 14)⟩,⟨(R u91 Z1385 91),(R Z5072 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R Z6805 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3285 u56 56),(R Z7654 u99 99),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z753,Z4426,Z753,Z753⟩,⟨(R Z1551 u86 86),Z5363,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2560,(R Z6957 u70 70),Z2560,Z2560⟩,Z3577⟩,⟨⟨Z918,Z4582,Z918,Z918⟩,⟨Z1789,(R Z6041 u70 70),Z1789,Z1789⟩,⟨(R Z2830 u56 56),(R Z7110 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3811⟩⟩,⟨⟨⟨Z178,Z4082,Z178,Z178⟩,⟨(R Z1197 u85 85),(R Z4790 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2194 u44 44),(R Z6540 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3155,Z7552,Z3155,Z3155⟩⟩,⟨⟨(R u10 Z577 10),Z4258,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u27 Z1402 27),(R Z5110 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,(R Z6839 u99 99),Z2378,Z2378⟩,⟨Z3353,(R Z7742 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z776,Z4462,Z776,Z776⟩,⟨(R u91 Z1591 91),Z5566,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2583 116),(R Z6979 u70 70),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3637⟩,⟨⟨(R u91 Z964 91),Z4616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1889 101),(R Z6080 u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2926 57),(R (R Z7329 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3984 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u52 52),Z4666,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1960 37),Z6270,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2951 57),(R (R Z7421 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4138 u14 14),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4884 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2266 108),(R Z6716 u70 70),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3207 u128 128),(R (R Z7594 u21 21) u85 85),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z666,Z4302,Z666,Z666⟩,⟨Z1496,(R Z5154 u14 14),Z1496,Z1496⟩,⟨Z2434,(R Z6895 u70 70),Z2434,Z2434⟩,⟨Z3443,(R (R Z7807 u104 104) u128 128),Z3443,Z3443⟩⟩,⟨⟨Z815,Z4516,Z815,Z815⟩,⟨Z1643,Z5773,Z1643,Z1643⟩,⟨(R u120 (R u116 Z2684 116) 120),(R Z7022 u70 70),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4016 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1036,Z4708,Z1036,Z1036⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6390,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7496 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z404 u104 104),(R Z4170 u14 14),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u27 Z1363 27),Z5011,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),Z6779,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3260 u128 128),(R (R Z7621 u21 21) u85 85),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z726,Z4394,Z726,Z726⟩,⟨Z1529,(R Z5178 u14 14),Z1529,Z1529⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6936 u70 70),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3536⟩,⟨⟨(R u65 Z859 65),Z4552,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1734 u38 38),Z5976,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2740 101),Z7089,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4050 u14 14),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z4760 u8 8) u14 14),Z1167,Z1167⟩,⟨(R u108 Z2145 108),(R (R Z6432 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3106 57),Z7525,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4218,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),(R Z5079 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R (R Z6810 u21 21) u85 85) u104 104),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3317,(R Z7665 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z759,Z4434,Z759,Z759⟩,⟨(R u27 Z1559 27),Z5375,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2565 u52 52),(R (R (R Z6961 u21 21) u70 70) u85 85),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3591⟩,⟨⟨(R Z930 u86 86),Z4588,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1822,(R (R (R Z6050 u21 21) u70 70) u85 85),Z1822,Z1822⟩,⟨Z2850,(R Z7128 u99 99),Z2850,Z2850⟩,Z3823⟩⟩,⟨⟨⟨Z186,Z4090,Z186,Z186⟩,⟨(R u22 Z1202 22),(R Z4815 u8 8),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R Z2222 u99 99),(R (R Z6571 u99 99) u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3170,(R (R Z7568 u21 21) u85 85),Z3170,Z3170⟩⟩,⟨⟨Z596,Z4266,Z596,Z596⟩,⟨(R u91 Z1422 91),(R Z5115 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,(R Z6851 u99 99),Z2382,Z2382⟩,⟨Z3375,Z7754,Z3375,Z3375⟩⟩,⟨⟨Z787,Z4470,Z787,Z787⟩,⟨(R u91 Z1598 91),Z5708,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2592,(R (R Z6992 u70 70) u99 99),Z2592,Z2592⟩,Z3645⟩,⟨⟨(R u91 Z973 91),Z4624,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1893 101),(R Z6084 u70 70),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2932 121),Z7343,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3994 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1019 116),Z4674,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1970 37),Z6301,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2955 57),Z7428,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z347,(R Z4146 u14 14),Z347,Z347⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4893 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2270 108),(R Z6720 u70 70),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3213,(R (R (R Z7599 u21 21) u85 85) u99 99),Z3213,Z3213⟩⟩,⟨⟨Z700,Z4310,Z700,Z700⟩,⟨Z1501,(R Z5159 u14 14),Z1501,Z1501⟩,⟨Z2439,(R (R Z6900 u70 70) u128 128),Z2439,Z2439⟩,⟨Z3465,(R Z7841 u128 128),Z3465,Z3465⟩⟩,⟨⟨Z819,Z4524,Z819,Z819⟩,⟨(R Z1654 u128 128),Z5788,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2690 116) 120),(R Z7028 u70 70),(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩,Z3721⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4024 u8 8),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u22 Z1109 22),Z4728,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u121 Z2096 121),(R (R Z6406 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7502,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4184 u14 14),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),Z5056,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),(R (R Z6793 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3268,(R (R (R Z7631 u21 21) u85 85) u128 128),Z3268,Z3268⟩⟩,⟨⟨Z733,Z4402,Z733,Z733⟩,⟨Z1538,(R Z5185 u14 14),Z1538,Z1538⟩,⟨(R u57 Z2499 57),(R Z6947 u70 70),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3563⟩,⟨⟨(R u22 Z884 22),Z4562,(R u22 Z884 22),(R u22 Z884 22)⟩,⟨Z1760,(R Z5994 u99 99),Z1760,Z1760⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7098 u21 21) u85 85) u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1173,(R (R Z4765 u8 8) u14 14),Z1173,Z1173⟩,⟨(R u108 Z2157 108),Z6456,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z3117 57),(R Z7534 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4226,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,(R Z5085 u14 14),Z1394,Z1394⟩,⟨Z2362,(R (R (R Z6817 u21 21) u85 85) u128 128),Z2362,Z2362⟩,⟨Z3331,Z7679,Z3331,Z3331⟩⟩,⟨⟨Z765,Z4442,Z765,Z765⟩,⟨(R u27 Z1566 27),Z5401,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2571 116),(R (R (R Z6966 u21 21) u70 70) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3599⟩,⟨⟨(R Z934 u86 86),Z4596,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6062 u70 70),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2892 116) 120),(R Z7136 u128 128),(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩,Z3835⟩⟩,⟨⟨⟨Z190,Z4102,Z190,Z190⟩,⟨Z1232,(R Z4828 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2253 108),(R Z6590 u99 99),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3180,(R (R Z7573 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u108 Z609 108),Z4274,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1426 91),(R Z5129 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2394,(R Z6858 u104 104),Z2394,Z2394⟩,⟨Z3382,Z7766,Z3382,Z3382⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4482,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1622,Z5716,Z1622,Z1622⟩,⟨(R Z2615 u52 52),(R Z6999 u70 70),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3653⟩,⟨⟨(R u91 Z982 91),Z4638,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),(R (R Z6098 u70 70) u128 128),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2936 121),(R (R Z7398 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1001,Z4648,Z1001,Z1001⟩,⟨(R u101 Z1903 101),Z6150,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2943 121),(R (R Z7412 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4118,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1244,(R Z4857 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2259 108),(R Z6624 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3194,(R (R (R Z7580 u21 21) u85 85) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z631,Z4284,Z631,Z631⟩,⟨Z1447,(R Z5137 u14 14),Z1447,Z1447⟩,⟨Z2418,(R Z6885 u70 70),Z2418,Z2418⟩,⟨Z3415,(R (R (R Z7775 u99 99) u104 104) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z808,Z4502,Z808,Z808⟩,⟨Z1629,Z5751,Z1629,Z1629⟩,⟨(R u116 Z2624 116),(R (R Z7006 u70 70) u99 99),(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4004 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1028 116),Z4690,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1998 101),Z6358,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2976 121),(R Z7466 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z384,(R Z4156 u14 14),Z384,Z384⟩,⟨Z1344,(R Z4910 u14 14),Z1344,Z1344⟩,⟨(R u108 Z2275 108),(R Z6726 u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3233,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4376,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u22 Z1509 22),(R Z5170 u14 14),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2450,(R (R Z6923 u70 70) u99 99),Z2450,Z2450⟩,Z3486⟩,⟨⟨Z824,Z4534,Z824,Z824⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5872,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2712 37),(R (R Z7036 u70 70) u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),(R Z4037 u8 8),(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R u22 Z1114 22),(R (R Z4752 u8 8) u14 14),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2122,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2122,Z2122⟩,⟨(R (R Z3073 u44 44) u52 52),Z7510,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R (R u10 Z480 10) u14 14),Z4198,(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,⟨(R u91 Z1382 91),(R Z5066 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),Z6800,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3277,Z7646,Z3277,Z3277⟩⟩,⟨⟨Z749,Z4416,Z749,Z749⟩,⟨(R Z1548 u86 86),Z5276,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2547,(R Z6953 u70 70),Z2547,Z2547⟩,Z3572⟩,⟨⟨Z898,Z4572,Z898,Z898⟩,⟨Z1786,(R Z6031 u70 70),Z1786,Z1786⟩,⟨Z2819,(R (R (R Z7106 u21 21) u85 85) u128 128),Z2819,Z2819⟩,Z3792⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4074,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1194,(R Z4777 u8 8),Z1194,Z1194⟩,⟨Z2188,(R Z6534 u99 99),Z2188,Z2188⟩,⟨(R u121 Z3142 121),(R Z7543 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u10 Z567 10),Z4246,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1399 27),(R Z5107 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,Z6829,Z2374,Z2374⟩,⟨Z3341,(R Z7736 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z773,Z4452,Z773,Z773⟩,⟨(R u91 Z1585 91),Z5529,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2580 116),(R (R Z6973 u70 70) u99 99),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3620⟩,⟨⟨(R u27 Z945 27),Z4610,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R Z6077 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2917 57),Z7308,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3978 u8 8) u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1011 u52 52),Z4656,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1939 101),(R (R Z6242 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2948 57),(R (R Z7417 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4126 u14 14),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R Z1248 u86 86),(R Z4867 u8 8),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2263 108),(R Z6688 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3204,(R (R (R Z7588 u21 21) u85 85) u99 99),Z3204,Z3204⟩⟩,⟨⟨Z647,Z4292,Z647,Z647⟩,⟨Z1483,(R Z5146 u14 14),Z1483,Z1483⟩,⟨Z2431,(R Z6889 u70 70),Z2431,Z2431⟩,⟨Z3436,(R Z7803 u104 104),Z3436,Z3436⟩⟩,⟨⟨Z812,Z4510,Z812,Z812⟩,⟨Z1634,Z5767,Z1634,Z1634⟩,⟨(R u120 (R u116 Z2678 116) 120),(R (R Z7011 u70 70) u104 104),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4010 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z4702,Z1032,Z1032⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6372 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2980 121),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4164 u14 14),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1356 u74 74),Z4988,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2284 37),Z6734,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3257,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4384,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u22 Z1518 22),(R Z5175 u14 14),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2465,(R Z6932 u70 70),Z2465,Z2465⟩,Z3512⟩,⟨⟨Z828,Z4546,Z828,Z828⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5956 u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2732 101),Z7083,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4044 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1156,(R (R Z4757 u8 8) u14 14),Z1156,Z1156⟩,⟨(R u10 Z2137 10),(R (R Z6425 u21 21) u85 85),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7516,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R (R u10 Z485 10) u14 14),Z4210,(R (R u10 Z485 10) u14 14),(R (R u10 Z485 10) u14 14)⟩,⟨(R u91 Z1387 91),(R Z5074 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,(R (R Z6807 u21 21) u85 85),Z2329,Z2329⟩,⟨(R Z3286 u56 56),(R Z7661 u104 104),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z754,Z4428,Z754,Z754⟩,⟨Z1553,Z5366,Z1553,Z1553⟩,⟨Z2561,(R (R Z6958 u70 70) u128 128),Z2561,Z2561⟩,Z3578⟩,⟨⟨Z923,Z4584,Z923,Z923⟩,⟨Z1791,(R Z6043 u70 70),Z1791,Z1791⟩,⟨(R u120 Z2837 120),Z7112,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3813⟩⟩,⟨⟨⟨Z181,Z4084,Z181,Z181⟩,⟨(R Z1198 u85 85),(R Z4793 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2195 u44 44),Z6552,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3158,Z7554,Z3158,Z3158⟩⟩,⟨⟨(R u10 Z579 10),Z4260,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u27 Z1403 27),(R Z5112 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,Z6842,Z2379,Z2379⟩,⟨Z3359,(R Z7743 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z777,Z4464,Z777,Z777⟩,⟨(R u91 Z1592 91),Z5616,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,(R Z6980 u70 70),Z2585,Z2585⟩,Z3641⟩,⟨⟨(R u91 Z967 91),Z4618,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),(R Z6081 u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2929 57),(R (R Z7330 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3985 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1015 u52 52),Z4668,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 Z1961 37),(R (R Z6297 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2952 57),(R (R (R Z7422 u21 21) u85 85) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4140 u14 14),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4886 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2267 108),(R Z6717 u70 70),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3208 u128 128),(R (R Z7595 u21 21) u85 85),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z668,Z4304,Z668,Z668⟩,⟨(R Z1498 u85 85),(R Z5155 u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2435,(R Z6896 u70 70),Z2435,Z2435⟩,⟨Z3446,(R Z7809 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z816,Z4518,Z816,Z816⟩,⟨Z1644,Z5778,Z1644,Z1644⟩,⟨(R u120 (R u116 Z2685 116) 120),(R Z7024 u70 70),(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4018 u8 8),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u22 Z1106 22),Z4722,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2064,(R (R Z6401 u21 21) u85 85),Z2064,Z2064⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7498 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z4178 u14 14),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u27 Z1364 27),Z5020,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2294 37),(R (R Z6780 u21 21) u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3262 u128 128),(R (R (R Z7622 u21 21) u85 85) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z728,Z4396,Z728,Z728⟩,⟨Z1530,(R Z5180 u14 14),Z1530,Z1530⟩,⟨Z2488,(R Z6943 u70 70),Z2488,Z2488⟩,Z3538⟩,⟨⟨(R u65 Z866 65),Z4556,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1735 u38 38),(R (R Z5978 u21 21) u85 85),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2753,Z7092,Z2753,Z2753⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4052 u14 14),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R (R Z4761 u8 8) u14 14),Z1168,Z1168⟩,⟨Z2148,(R (R Z6438 u21 21) u85 85),Z2148,Z2148⟩,⟨(R u57 Z3110 57),Z7528,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4220,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),(R Z5080 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z6812 u21 21) u85 85),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3319,Z7673,Z3319,Z3319⟩⟩,⟨⟨Z760,Z4436,Z760,Z760⟩,⟨(R u27 Z1560 27),Z5381,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2567 u52 52),(R (R (R (R Z6962 u21 21) u70 70) u85 85) u99 99),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3593⟩,⟨⟨(R Z931 u86 86),Z4590,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1825,(R (R (R Z6052 u21 21) u70 70) u85 85),Z1825,Z1825⟩,⟨Z2858,Z7131,Z2858,Z2858⟩,Z3824⟩⟩,⟨⟨⟨Z187,Z4096,Z187,Z187⟩,⟨(R u22 Z1203 22),(R Z4823 u8 8),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u108 Z2250 108),(R (R Z6572 u99 99) u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3172,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3172,Z3172⟩⟩,⟨⟨(R u108 Z598 108),Z4268,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1423 91),(R Z5116 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,(R Z6853 u99 99),Z2388,Z2388⟩,⟨Z3376,Z7756,Z3376,Z3376⟩⟩,⟨⟨Z796,Z4472,Z796,Z796⟩,⟨Z1606,Z5710,Z1606,Z1606⟩,⟨Z2594,(R Z6995 u70 70),Z2594,Z2594⟩,Z3649⟩,⟨⟨(R u91 Z977 91),Z4626,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R Z6090 u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2933 121),(R (R Z7362 u99 99) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3996 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1021,Z4676,Z1021,Z1021⟩,⟨(R u37 Z1971 37),Z6312,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2956 57),Z7434,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z348,(R Z4148 u14 14),Z348,Z348⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4897 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2271 108),(R Z6721 u70 70),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3219,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3219,Z3219⟩⟩,⟨⟨Z701,Z4312,Z701,Z701⟩,⟨(R u22 Z1502 22),(R Z5162 u14 14),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2443,(R Z6918 u70 70),Z2443,Z2443⟩,Z3471⟩,⟨⟨Z820,Z4526,Z820,Z820⟩,⟨(R Z1655 u128 128),Z5829,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 (R u116 Z2691 116) 120),(R Z7029 u70 70),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4026 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1110 22),Z4730,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u121 Z2100 121),(R (R Z6410 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7503 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4186 u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),(R Z5057 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),Z6794,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3270,Z7633,Z3270,Z3270⟩⟩,⟨⟨Z735,Z4404,Z735,Z735⟩,⟨Z1539,(R Z5190 u14 14),Z1539,Z1539⟩,⟨(R u57 Z2503 57),(R Z6948 u70 70),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3564⟩,⟨⟨Z887,Z4564,Z887,Z887⟩,⟨Z1761,(R Z5998 u104 104),Z1761,Z1761⟩,⟨(R u120 Z2781 120),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,(R (R Z4766 u8 8) u14 14),Z1180,Z1180⟩,⟨Z2160,(R Z6461 u104 104),Z2160,Z2160⟩,⟨(R u57 Z3118 57),(R Z7536 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4228,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),(R Z5086 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2365,(R Z6820 u99 99),Z2365,Z2365⟩,⟨Z3333,(R Z7688 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z768,Z4444,Z768,Z768⟩,⟨(R u27 Z1570 27),Z5402,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2574,(R (R (R Z6968 u21 21) u70 70) u85 85),Z2574,Z2574⟩,Z3613⟩,⟨⟨(R Z935 u86 86),Z4598,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6064 u70 70),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u120 (R u116 Z2898 116) 120),(R Z7140 u99 99),(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩,Z3839⟩⟩,⟨⟨⟨Z191,Z4110,Z191,Z191⟩,⟨(R u120 Z1234 120),(R Z4837 u8 8),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u108 Z2254 108),(R Z6594 u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3181,(R (R Z7575 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u108 Z610 108),Z4276,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1427 91),(R Z5131 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2395,(R Z6860 u104 104),Z2395,Z2395⟩,⟨Z3384,(R (R Z7770 u99 99) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z804,Z4486,Z804,Z804⟩,⟨Z1625,Z5735,Z1625,Z1625⟩,⟨(R Z2616 u52 52),(R (R Z7000 u70 70) u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3658⟩,⟨⟨Z985,Z4640,Z985,Z985⟩,⟨(R u101 Z1898 101),(R (R Z6118 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2937 121),Z7399,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3891,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,Z4650,Z1003,Z1003⟩,⟨(R u101 Z1904 101),Z6162,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2945 121),(R (R Z7413 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4120,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u120 Z1245 120),(R Z4858 u8 8),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2260 108),(R (R Z6628 u104 104) u128 128),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3201,(R (R Z7583 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R Z639 u14 14),Z4286,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R Z1469 u21 21),(R Z5138 u14 14),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2427,(R Z6886 u70 70),Z2427,Z2427⟩,⟨Z3417,(R (R Z7786 u99 99) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z809,Z4504,Z809,Z809⟩,⟨Z1630,Z5752,Z1630,Z1630⟩,⟨(R u116 Z2627 116),(R (R Z7007 u70 70) u99 99),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4006 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1029,Z4692,Z1029,Z1029⟩,⟨(R u101 Z1999 101),Z6364,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2977 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z385,(R Z4158 u14 14),Z385,Z385⟩,⟨Z1351,(R Z4914 u14 14),Z1351,Z1351⟩,⟨Z2276,(R Z6728 u70 70),Z2276,Z2276⟩,⟨Z3234,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3234,Z3234⟩⟩,⟨⟨(R Z720 u74 74),Z4378,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u22 Z1511 22),(R Z5171 u14 14),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2451,(R (R Z6924 u70 70) u104 104),Z2451,Z2451⟩,Z3508⟩,⟨⟨Z825,Z4536,Z825,Z825⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5953 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2714 37),Z7056,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3743⟩⟩,⟨⟨⟨Z88,(R Z4038 u8 8),Z88,Z88⟩,⟨(R u22 Z1115 22),(R (R Z4754 u8 8) u14 14),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u10 Z2126 10),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R Z3074 u52 52),Z7512,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R u10 Z481 10) u14 14),Z4202,(R (R u10 Z481 10) u14 14),(R (R u10 Z481 10) u14 14)⟩,⟨(R u91 Z1383 91),(R Z5070 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),Z6803,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3280,Z7649,Z3280,Z3280⟩⟩,⟨⟨Z751,Z4420,Z751,Z751⟩,⟨Z1549,Z5341,Z1549,Z1549⟩,⟨Z2551,(R Z6954 u70 70),Z2551,Z2551⟩,Z3574⟩,⟨⟨(R u22 Z901 22),Z4578,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1787,(R Z6032 u70 70),Z1787,Z1787⟩,⟨Z2824,Z7108,Z2824,Z2824⟩,Z3805⟩⟩,⟨⟨⟨Z172,Z4078,Z172,Z172⟩,⟨(R Z1195 u85 85),(R Z4783 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2191 u44 44),(R Z6536 u99 99),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z3143 121),(R Z7544 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z570,Z4248,Z570,Z570⟩,⟨(R u27 Z1400 27),(R Z5108 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,Z6833,Z2376,Z2376⟩,⟨Z3351,(R Z7738 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z774,Z4458,Z774,Z774⟩,⟨(R u91 Z1586 91),Z5544,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2581 116),(R (R Z6974 u70 70) u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3633⟩,⟨⟨(R u27 Z951 27),Z4612,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1880 37),(R Z6078 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2923 57),(R Z7312 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3980 u8 8) u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1012 u52 52),Z4662,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1958,Z6254,Z1958,Z1958⟩,⟨(R u57 Z2949 57),(R (R Z7418 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z300,(R Z4128 u14 14),Z300,Z300⟩,⟨Z1254,(R Z4876 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2264 108),(R Z6713 u70 70),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3205 u128 128),(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z648,Z4294,Z648,Z648⟩,⟨(R Z1494 u85 85),(R Z5147 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2432,(R Z6891 u70 70),Z2432,Z2432⟩,⟨Z3437,(R Z7805 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z813,Z4512,Z813,Z813⟩,⟨Z1635,Z5768,Z1635,Z1635⟩,⟨(R u120 (R u116 Z2679 116) 120),(R (R Z7013 u70 70) u104 104),(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩,Z3694⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4012 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u116 Z1034 116),Z4704,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6380,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2981 121),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4166 u14 14),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R Z1357 u74 74),Z5005,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2285 37),(R (R Z6735 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3258 u128 128),(R (R Z7618 u21 21) u85 85),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨(R Z1523 u14 14),(R Z5176 u14 14),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u108 Z2468 108),(R (R (R Z6933 u21 21) u70 70) u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3514⟩,⟨⟨Z829,Z4548,Z829,Z829⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨(R u101 Z2734 101),(R Z7086 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4046 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1157,(R (R Z4758 u8 8) u14 14),Z1157,Z1157⟩,⟨(R Z2138 u44 44),(R (R Z6426 u21 21) u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7519,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u27 Z518 27),Z4212,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),(R Z5076 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,(R (R Z6808 u21 21) u85 85),Z2341,Z2341⟩,⟨(R Z3288 u56 56),(R Z7662 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z755,Z4430,Z755,Z755⟩,⟨(R u27 Z1554 27),Z5371,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2562 u52 52),(R (R (R Z6959 u21 21) u70 70) u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3579⟩,⟨⟨Z924,Z4585,Z924,Z924⟩,⟨Z1818,(R Z6046 u70 70),Z1818,Z1818⟩,⟨(R u120 Z2839 120),Z7113,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3816⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,⟨(R Z1200 u85 85),(R Z4797 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2197 108),Z6564,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3160,(R Z7565 u128 128),Z3160,Z3160⟩⟩,⟨⟨Z582,Z4262,Z582,Z582⟩,⟨(R u27 Z1404 27),(R Z5113 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,(R Z6847 u128 128),Z2380,Z2380⟩,⟨Z3372,(R Z7746 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z783,Z4466,Z783,Z783⟩,⟨(R u91 Z1596 91),Z5656,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2586,(R Z6982 u70 70),Z2586,Z2586⟩,Z3642⟩,⟨⟨(R u91 Z970 91),Z4620,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1891 101),(R Z6082 u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2930 121),(R Z7335 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3986 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,Z4670,Z1016,Z1016⟩,⟨(R u37 Z1962 37),(R (R Z6298 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2953 57),(R Z7425 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4142 u14 14),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4887 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2268 108),(R (R (R Z6718 u21 21) u70 70) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3210 u128 128),(R (R (R Z7596 u21 21) u85 85) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z669,Z4306,Z669,Z669⟩,⟨(R Z1499 u85 85),(R Z5156 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2437,(R Z6898 u70 70),Z2437,Z2437⟩,⟨Z3460,(R Z7810 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z817,Z4520,Z817,Z817⟩,⟨Z1646,Z5782,Z1646,Z1646⟩,⟨(R u120 (R u116 Z2686 116) 120),(R Z7025 u70 70),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4020 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1107 22),Z4724,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u57 Z2067 57),(R (R Z6402 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7499 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z406,(R Z4180 u14 14),Z406,Z406⟩,⟨(R u27 Z1365 27),Z5040,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2296 37),Z6781,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3265,(R (R Z7624 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨Z729,Z4398,Z729,Z729⟩,⟨Z1532,(R Z5181 u14 14),Z1532,Z1532⟩,⟨(R u57 Z2490 57),(R (R Z6945 u70 70) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3539⟩,⟨⟨(R Z878 u85 85),Z4558,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1737 u38 38),Z5990,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u22 Z2760 22),(R (R Z7096 u21 21) u85 85),(R u22 Z2760 22),(R u22 Z2760 22)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4054,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1169 u21 21),(R (R Z4762 u8 8) u14 14),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2154 108),(R (R Z6441 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z3111 57),(R (R Z7531 u99 99) u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4222,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),(R Z5081 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z6813 u21 21) u85 85),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3321,Z7675,Z3321,Z3321⟩⟩,⟨⟨Z761,Z4438,Z761,Z761⟩,⟨(R u27 Z1564 27),Z5397,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2568 116),(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3594⟩,⟨⟨(R Z932 u86 86),Z4592,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1831,(R Z6054 u70 70),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2886 116) 120),Z7134,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩,Z3830⟩⟩,⟨⟨⟨Z188,Z4098,Z188,Z188⟩,⟨Z1206,(R Z4824 u8 8),Z1206,Z1206⟩,⟨(R u108 Z2251 108),(R Z6578 u99 99),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3173,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u108 Z600 108),Z4270,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1424 91),(R Z5127 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,(R Z6854 u99 99),Z2389,Z2389⟩,⟨Z3378,(R Z7758 u128 128),Z3378,Z3378⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4476,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1620,Z5714,Z1620,Z1620⟩,⟨Z2606,(R Z6996 u70 70),Z2606,Z2606⟩,Z3651⟩,⟨⟨(R u91 Z979 91),Z4628,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R Z6092 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2934 121),(R Z7367 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3998 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1025 116),Z4682,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1972 37),(R Z6318 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2973 121),(R Z7445 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z349,(R Z4150 u14 14),Z349,Z349⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2272 108),(R (R Z6722 u70 70) u99 99),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3220,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3220,Z3220⟩⟩,⟨⟨Z707,Z4370,Z707,Z707⟩,⟨Z1504,(R Z5163 u14 14),Z1504,Z1504⟩,⟨Z2444,(R (R (R Z6919 u21 21) u70 70) u85 85),Z2444,Z2444⟩,Z3472⟩,⟨⟨Z821,Z4528,Z821,Z821⟩,⟨(R Z1656 u128 128),Z5850,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 (R u116 Z2692 116) 120),(R (R Z7030 u70 70) u128 128),(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4028 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1111 22),Z4732,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u121 Z2106 121),(R (R Z6412 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7504 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4188 u14 14),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1379 91),(R Z5059 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),Z6795,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3271,Z7640,Z3271,Z3271⟩⟩,⟨⟨Z739,Z4410,Z739,Z739⟩,⟨Z1542,(R Z5191 u14 14),Z1542,Z1542⟩,⟨(R u121 Z2516 121),(R Z6949 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3566⟩,⟨⟨(R u22 Z888 22),Z4566,(R u22 Z888 22),(R u22 Z888 22)⟩,⟨Z1762,(R Z6026 u128 128),Z1762,Z1762⟩,⟨(R u120 Z2790 120),(R (R Z7101 u21 21) u85 85),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3787⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,⟨Z1182,(R (R Z4767 u8 8) u14 14),Z1182,Z1182⟩,⟨(R Z2168 u74 74),(R Z6463 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z3124 57),(R Z7537 u99 99),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z560,Z4232,Z560,Z560⟩,⟨(R u27 Z1396 27),(R Z5087 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,(R Z6821 u104 104),Z2367,Z2367⟩,⟨Z3335,Z7691,Z3335,Z3335⟩⟩,⟨⟨Z770,Z4446,Z770,Z770⟩,⟨(R u27 Z1572 27),Z5415,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2577,(R (R (R Z6969 u21 21) u70 70) u85 85),Z2577,Z2577⟩,Z3615⟩,⟨⟨Z936,Z4600,Z936,Z936⟩,⟨(R u108 Z1859 108),(R (R Z6066 u70 70) u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),(R Z7142 u99 99),(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,Z3841⟩⟩,⟨⟨⟨Z192,Z4112,Z192,Z192⟩,⟨Z1235,(R Z4849 u8 8),Z1235,Z1235⟩,⟨(R u108 Z2255 108),(R (R Z6598 u99 99) u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3183,(R (R (R Z7577 u21 21) u85 85) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u108 Z611 108),Z4278,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1428 91),(R Z5132 u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z6869,Z2401,Z2401⟩,⟨Z3385,(R (R Z7771 u99 99) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z805,Z4488,Z805,Z805⟩,⟨Z1626,Z5736,Z1626,Z1626⟩,⟨(R Z2618 u52 52),(R (R (R Z7001 u70 70) u99 99) u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3661⟩,⟨⟨Z989,Z4642,Z989,Z989⟩,⟨(R u101 Z1899 101),Z6130,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2939 121),(R Z7403 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27795 ok27795)
