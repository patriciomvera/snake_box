import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34030 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3522871) (lf 1062957271447371844) (lf 155655)) (node (lf 6912598055) (lf 116558702706772) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241696) (lf 135798813884424) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 6051252710184853962766) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750407) (lf 107215269789760) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957943850287122137102) (lf 105563317338136) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695883) (lf 1112510065246175268) (lf 1695883) (lf 1695883)) (node (lf 1126030764565946594) (lf 6493992588950267789338) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1269787) (lf 1144021518340046878) (lf 1269787) (lf 1269787)) (node (lf 417815) (lf 7379472340983537303592) (lf 417815) (lf 417815)) (node (lf 14967038103) (lf 5369282611) (lf 14967038103) (lf 14967038103)) (node (lf 7852564533) (lf 1071944679627030560) (lf 7852564533) (lf 7852564533))) (node (node (lf 53330676293657) (lf 900827140743299136) (lf 53330676293657) (lf 53330676293657)) (node (lf 558481542260146228) (lf 123158187999296) (lf 558481542260146228) (lf 558481542260146228)) (node (lf 123709890863261) (lf 720650711867850760) (lf 123709890863261) (lf 123709890863261)) (node (lf 1139548160517701820) (lf 13153992772) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335435) (lf 3490135) (lf 1062970465587003462) (lf 1335435)) (node (lf 31339370061833) (lf 900814493138354220) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 1062947927880466446) (lf 1614019) (lf 1614019)) (node (lf 130307497681061) (lf 738668412804562958) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 87970662170760) (lf 756688309610414104) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737416622121) (lf 900814493943660588) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 974918) (lf 6375989319) (lf 6375989319)) (node (lf 9298226494919463764140) (lf 8191237158922709663770) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 121508719763613) (lf 1144006673658003496) (lf 121508719763613) (lf 121508719763613)) (node (lf 9076653869361316282518) (lf 7084387488397454164012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711852233) (lf 12013535302) (lf 16711852233) (lf 16711852233)) (node (lf 2040055) (lf 6936768495413189017636) (lf 2040055) (lf 2040055))) (node (node (lf 106113677893777) (lf 1135017070347386952) (lf 106113677893777) (lf 106113677893777)) (node (lf 139101174472885) (lf 9298167937122211463254) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690001951) (lf 103363220307976) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841377) (lf 1048656) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4764852231) (lf 3359091) (lf 1071986461069115472) (lf 4764852231)) (node (lf 101716705222793) (lf 1026922979286351930) (lf 101716705222793) (lf 101716705222793)) (node (lf 56630687899719) (lf 990890334647713818) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 8707655914397899292686) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5704687641) (lf 92369446854696) (lf 5704687641) (lf 5704687641)) (node (lf 7084346957107568115856) (lf 900822190525055034) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5839167571) (lf 882803945067020336) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 738678304516898848) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 34636696870927) (lf 1144021519279570988) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526441) (lf 9372080991117006307372) (lf 12953526441) (lf 12953526441)) (node (lf 6376087635) (lf 8590909520) (lf 6376087635) (lf 6376087635)) (node (lf 17114833147) (lf 990882084149575716) (lf 17114833147) (lf 17114833147))) (node (node (lf 11208532131) (lf 1026943873429831776) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 12013461584) (lf 4362592287) (lf 4362592287)) (node (lf 8265145767599913156766) (lf 7231970428395444469768) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3514795) (lf 8781532981377116962864) (lf 3514795) (lf 3514795)))) (node (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577765) (lf 756690509506084888) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 1062947929088426016) (lf 13490495625) (lf 13490495625)) (node (lf 126459139653800) (lf 1071934784022298638) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 14429708439) (lf 126454307315814) (lf 14429708439) (lf 14429708439)) (node (lf 4094107701) (lf 15033663584) (lf 4094107701) (lf 4094107701)) (node (lf 14832804051) (lf 103358791122995) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 7231970441589584003104) (lf 2023603) (lf 2023603))) (node (node (lf 122606218076311) (lf 1008913530995081268) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126004373065261234) (lf 7822320306140008218676) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1810525) (lf 639585919246123016) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 103365904662576) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 95119098552453) (lf 16912572540) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 74771488727048) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600452128) (lf 999873890375827464) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424553) (lf 8781532987974186729532) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 990899678751719492) (lf 548883)) (node (lf 15503515811) (lf 138548935262332) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171377) (lf 9529876494) (lf 106115557171377) (lf 106115557171377)) (node (lf 64328745918533) (lf 8191075022739054264334) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 42884040736783) (lf 123154967126112) (lf 42884040736783) (lf 42884040736783)) (node (lf 105015240155279) (lf 963857192145567774) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794187) (lf 90168543830052) (lf 1794187) (lf 1794187)) (node (lf 68177036656740) (lf 8707601877799440515098) (lf 68177036656740) (lf 68177036656740))) (node (node (lf 49481915785234) (lf 878304193193394216) (lf 49481915785234) (lf 49481915785234)) (node (lf 1515687) (lf 8265042157312772997160) (lf 1515687) (lf 1515687)) (node (lf 14430150857) (lf 120952453644339) (lf 14430150857) (lf 14430150857)) (node (lf 16712114357) (lf 8707863089876363362336) (lf 16712114357) (lf 16712114357))) (node (node (lf 432380750814494744) (lf 1008911878976176192) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 106115557187765) (lf 126456722931776) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053717661) (lf 720650715760164872) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023726687) (lf 130855037943876) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597603) (lf 3440993) (lf 1071978764487606342) (lf 1597603)) (node (lf 10920724719606218129416) (lf 11543904300) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 55531042054213) (lf 10335182874) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 9530032142) (lf 15906676901) (lf 15906676901))) (node (node (lf 96767761850504) (lf 864774700667502616) (lf 96767761850504) (lf 96767761850504)) (node (lf 35187660800044) (lf 1135001674567352364) (lf 35187660800044) (lf 35187660800044)) (node (lf 6375989263) (lf 974928) (lf 6375989263) (lf 6375989263)) (node (lf 499957839600140334) (lf 999883785980395546) (lf 499957839600140334) (lf 499957839600140334))) (node (node (lf 990895282853224602) (lf 864785695783780396) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 3825639449) (lf 9371783753541599313964) (lf 3825639449) (lf 3825639449)) (node (lf 16711950489) (lf 122057803939920) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 8117360116132747804708) (lf 2039929) (lf 2039929))) (node (node (lf 123705863905425) (lf 1026937276360065108) (lf 123705863905425) (lf 123705863905425)) (node (lf 103915996946589) (lf 136354475212896) (lf 103915996946589) (lf 103915996946589)) (node (lf 4649011904371877396558) (lf 120955406614536) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 70927023611969) (lf 14764998748) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3506547) (lf 8781650099156684619868) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 1008911879311720512) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 3763487111394867298310) (lf 12013797408) (lf 3763487111394867298310) (lf 3763487111394867298310)) (node (lf 1108016365720846502) (lf 8707709957593427836942) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5637570584) (lf 95667981738030) (lf 5637570584) (lf 5637570584)) (node (lf 864788446912512144) (lf 954868684588482624) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14295916691) (lf 98418102419504) (lf 14295916691) (lf 14295916691)) (node (lf 1007667) (lf 8781388857392947822624) (lf 1007667) (lf 1007667))) (node (node (lf 86441664369572614550765582) (lf 1026927929101942830) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16711622825) (lf 9298167915131978907694) (lf 16711622825) (lf 16711622825)) (node (lf 8255135771) (lf 1112518865097424988) (lf 8255135771) (lf 8255135771)) (node (lf 17114816747) (lf 90168543985700) (lf 17114816747) (lf 17114816747))) (node (node (lf 29139809902627) (lf 1135030260728823904) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523341883) (lf 806232303356608520) (lf 8523341883) (lf 8523341883)) (node (lf 9371950412022486253726) (lf 882780299124572168) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490055) (lf 1062946276331012144) (lf 3490055) (lf 3490055)))) (node (node (node (lf 92919001391241) (lf 83572548526104) (lf 92919001391241) (lf 92919001391241)) (node (lf 129754184655012) (lf 864776900563173400) (lf 129754184655012) (lf 129754184655012)) (node (lf 745551) (lf 792723697793630244) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 1062927584633421838) (lf 1925227) (lf 1925227))) (node (node (lf 2214797321) (lf 138548935221372) (lf 2214797321) (lf 2214797321)) (node (lf 93091568025198314593337380) (lf 16644276344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443482325) (lf 135802839941188) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 882793493264105504) (lf 1859795) (lf 1859795))) (node (node (lf 122606218043535) (lf 1135006071473012788) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 123157382692916) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 639585922467348488) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 120958090969136) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6641602578041397330052) (lf 1135043458626453624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356260913) (lf 98415418146824) (lf 35738356260913) (lf 35738356260913)) (node (lf 123710025212065) (lf 8191345235418162102280) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359023) (lf 1071960072789737532) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1062957272789778500) (lf 1204357)) (node (lf 8486285992611741450374) (lf 10604380190) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7121298999747529801888) (lf 882803942785318926) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13134604257418382426148) (lf 90169483231246) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7600770206283894702214) (lf 1597584) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 774711505353801768) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480325) (lf 12013928496) (lf 15906480325) (lf 15906480325)) (node (lf 68177036607532) (lf 10335420442) (lf 68177036607532) (lf 68177036607532))) (node (node (lf 6862900449933387776138) (lf 954870334661230632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466535) (lf 138549740404776) (lf 1466535) (lf 1466535)) (node (lf 16711950551) (lf 122057803939910) (lf 16711950551) (lf 16711950551)) (node (lf 16443547861) (lf 107763145932836) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357598865) (lf 1116999922857476160) (lf 88521357598865) (lf 88521357598865)) (node (lf 103916399665325) (lf 8412724213885960978504) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976811344028) (lf 7231862342004387381256) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140204578824383) (lf 14898937926) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 130850474541126) (lf 13221798021)) (node (lf 11879653543) (lf 864790094165835828) (lf 11879653543) (lf 11879653543)) (node (lf 125908377247941) (lf 846775146571595802) (lf 125908377247941) (lf 125908377247941)) (node (lf 134706081079493) (lf 129751902421006) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 679955) (lf 13087473688) (lf 679955) (lf 679955)) (node (lf 97318524526737) (lf 837768497206870068) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714383) (lf 14898937907) (lf 16040714383) (lf 16040714383)) (node (lf 131407411994799) (lf 990876586591518746) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18144022454287) (lf 1008900883859898412) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120705081) (lf 9371810775139363586092) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253227672) (lf 129750358917200) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114361) (lf 7231970443788607258660) (lf 16712114361) (lf 16712114361))) (node (node (lf 8264866511433774596240) (lf 1135023667417153620) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7084401006900703232156) (lf 9372063007504822370404) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862875) (lf 9127854088) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926620958785) (lf 15972958318) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 747680011046158471) (lf 3424633) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 59926672416805) (lf 14228258900) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 882803943993278496) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999689) (lf 8191237152325639897102) (lf 16711999689) (lf 16711999689))) (node (node (lf 2080563219) (lf 105563586388032) (lf 2080563219) (lf 2080563219)) (node (lf 483379) (lf 1135012669683630144) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 135801497845808) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 10738073632) (lf 2023669) (lf 2023669))) (node (node (lf 105014166282395) (lf 878304193998700596) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638710399003) (lf 7084387492795500675124) (lf 34638710399003) (lf 34638710399003)) (node (lf 16846135515) (lf 1062971569863491678) (lf 16846135515) (lf 16846135515)) (node (lf 16846119099) (lf 1071946878650286116) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528357437477) (lf 15301959780) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 9127223304) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051105) (lf 882780302345797640) (lf 53332690051105) (lf 53332690051105)) (node (lf 3490073) (lf 999895880608383024) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379382255801213173892) (lf 86871083409438) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 10470227992) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 882803944261713956) (lf 1695949) (lf 1695949)) (node (lf 7449960547) (lf 8707854072781503954958) (lf 7449960547) (lf 7449960547))) (node (node (lf 88520954929289) (lf 810734803673841694) (lf 88520954929289) (lf 88520954929289)) (node (lf 846777897163571364) (lf 1144050655263965304) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1761367) (lf 999906881429028932) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 990879885126320160) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104918) (lf 878307492936286266) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 123157785346106) (lf 33539064504365) (lf 33539064504365)) (node (lf 68175962783828) (lf 693629114103578632) (lf 68175962783828) (lf 68175962783828)) (node (lf 139105067049149) (lf 107764756545596) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8412526040113556504708) (lf 85772108693528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221944865) (lf 1112510063367127048) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913040483) (lf 999873892657643528) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 107757508804676) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 129749620490310) (lf 1204359)) (node (lf 26940786663433) (lf 11275468840) (lf 26940786663433) (lf 26940786663433)) (node (lf 869299194036617376) (lf 78073312182286) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676963) (lf 738668409583337486) (lf 15906676963) (lf 15906676963))) (node (node (lf 88520417992841) (lf 138551552508028) (lf 88520417992841) (lf 88520417992841)) (node (lf 1071961176731410574) (lf 783720903631814700) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465223) (lf 13154803780) (lf 5436465223) (lf 5436465223)) (node (lf 1135037413930598604) (lf 8191147086930162090010) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 8043618172539877081226) (lf 11275427880) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023615) (lf 7379508371979579588652) (lf 2023615) (lf 2023615)) (node (lf 16711868569) (lf 135805524607046) (lf 16711868569) (lf 16711868569)) (node (lf 991351) (lf 122056797306916) (lf 991351) (lf 991351))) (node (node (lf 123708011454623) (lf 1144021520621748288) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021037) (lf 138551887888456) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826911) (lf 8707601867903835865096) (lf 1826911) (lf 1826911)) (node (lf 1148555360443547838) (lf 14764703824) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617319431) (lf 3408231) (lf 120954869743696) (lf 2617319431)) (node (lf 11879653541) (lf 1135006071808557108) (lf 11879653541) (lf 11879653541)) (node (lf 8412634141899923931268) (lf 84667764465690) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 792711604440793102) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161240211) (lf 1143997877564981272) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 1116991674104348724) (lf 106114751766697) (lf 106114751766697)) (node (lf 52781994590280) (lf 15972810803) (lf 52781994590280) (lf 52781994590280)) (node (lf 1144045712696983726) (lf 84670985928730) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 34636831121423) (lf 13087637548) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526453) (lf 9298167914032467279916) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 130849870561360) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 882795692287361060) (lf 8389615723) (lf 8389615723))) (node (node (lf 8265006124671490523280) (lf 14362435670) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9298023808193998979228) (lf 139654889193596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699612375) (lf 8117360100739585015816) (lf 140202699612375) (lf 140202699612375)) (node (lf 581032529705566272) (lf 882802288686039088) (lf 581032529705566272) (lf 581032529705566272)))) (node (node (node (lf 21991843241990) (lf 3539321) (lf 21991843241990) (lf 21991843241990)) (node (lf 4094009381) (lf 1144039659342381156) (lf 4094009381) (lf 4094009381)) (node (lf 1477220814650114056) (lf 87966299349024) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16711983273) (lf 78070694854670) (lf 16711983273) (lf 16711983273))) (node (node (lf 10268893319) (lf 117658214293590) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 1008922875233304660) (lf 1532083) (lf 1532083)) (node (lf 6241820741) (lf 1112511165563125808) (lf 6241820741) (lf 6241820741)) (node (lf 2007219) (lf 130852622024736) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282383) (lf 954862086377865268) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559963) (lf 8265006135112823734324) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070875) (lf 6051171642093026263048) (lf 14967070875) (lf 14967070875)) (node (lf 68727732019293) (lf 8707863092075386617892) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 450388552992464930) (lf 15436177510) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 12819325103) (lf 1112485874110955528) (lf 12819325103) (lf 12819325103)) (node (lf 70925010313297) (lf 1062924286098456584) (lf 70925010313297) (lf 70925010313297)) (node (lf 3473695) (lf 8781641067768174051376) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7379454317793767399556) (lf 98965711314996) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026184060943) (lf 7822194189957278826520) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679499) (lf 90165322604580) (lf 1679499) (lf 1679499)) (node (lf 15906726115) (lf 999877191192526862) (lf 15906726115) (lf 15906726115))) (node (node (lf 10805780617) (lf 1008893187278503966) (lf 10805780617) (lf 10805780617)) (node (lf 1098981675319574692) (lf 94568603549726) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12618104419007622332438) (lf 107760730013747) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131061) (lf 87969520730144) (lf 8121131061) (lf 8121131061))) (node (node (lf 1318945) (lf 1008913531397734458) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 109964048269376) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928845) (lf 6051252706886319079432) (lf 123709890928845) (lf 123709890928845)) (node (lf 139104127525053) (lf 129754989428796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3154452519) (lf 98966516662324) (lf 3154452519) (lf 3154452519)) (node (lf 70922862534705) (lf 1071931485487259656) (lf 70922862534705) (lf 70922862534705)) (node (lf 15504023779) (lf 6493947546356924235790) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 1071964470836248644) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286727) (lf 3359035) (lf 1071964470836330564) (lf 286727)) (node (lf 11745435815) (lf 123155772473440) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421873) (lf 806229005224329230) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162520133) (lf 6936696425724523053070) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 25290780827654) (lf 109964250185800) (lf 25290780827654) (lf 25290780827654)) (node (lf 11142328850567594819598) (lf 9371810764144247308312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794243) (lf 999897534573559844) (lf 1794243) (lf 1794243)) (node (lf 1941613) (lf 7231862351899992031258) (lf 1941613) (lf 1941613))) (node (node (lf 31887850692626) (lf 878296496611885096) (lf 31887850692626) (lf 31887850692626)) (node (lf 93696104730989123072213014) (lf 98967321215016) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122609976631447) (lf 12013142086) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 87969520812064) (lf 16980582645) (lf 16980582645))) (node (node (lf 35186586927128) (lf 954868683447631936) (lf 35186586927128) (lf 35186586927128)) (node (lf 558481542260146220) (lf 9298167925027583557696) (lf 558481542260146220) (lf 558481542260146220)) (node (lf 139103322218653) (lf 720650712538939400) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 120959433146436) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1071977664975962182) (lf 1597579)) (node (lf 10920724719606218145828) (lf 954857688666898476) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1728707) (lf 1071955127135223822) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 96766553096206) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 96766755192968) (lf 774702708119928856) (lf 96766755192968) (lf 96766755192968)) (node (lf 35737416605737) (lf 954857689472204844) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 2023494) (lf 7449731143) (lf 7449731143)) (node (lf 1135037413527748780) (lf 882790197950447642) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 103364831715482) (lf 878297596391964716) (lf 103364831715482) (lf 103364831715482)) (node (lf 1515577) (lf 7379535393577343860780) (lf 1515577) (lf 1515577)) (node (lf 16711852185) (lf 16576938054) (lf 16711852185) (lf 16711852185)) (node (lf 2089207) (lf 7231916400593078714404) (lf 2089207) (lf 2089207))) (node (node (lf 123705863938193) (lf 1144024265844047944) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557073053) (lf 138552827412566) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701855) (lf 107761266884616) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841345) (lf 122060555403356) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4765048839) (lf 3391859) (lf 129750962896976) (lf 4765048839)) (node (lf 12416589993) (lf 12483428410) (lf 12416589993) (lf 12416589993)) (node (lf 56629748359175) (lf 1062947928685772826) (lf 56629748359175) (lf 56629748359175)) (node (lf 13208400242012120989734) (lf 7231970431693979353102) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 3489857554) (lf 107213659275304) (lf 3489857554) (lf 3489857554)) (node (lf 864788446912544936) (lf 12483526714) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107603027) (lf 882802291974373424) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 738678305187987488) (lf 958563) (lf 958563))) (node (node (lf 52228882915343) (lf 878304193596047406) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 9150422825756193669166) (lf 12953526425) (lf 12953526425)) (node (lf 8255168603) (lf 16576938064) (lf 8255168603) (lf 8255168603)) (node (lf 16980599019) (lf 999889283538534436) (lf 16980599019) (lf 16980599019))) (node (node (lf 15235063971) (lf 15033524320) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 135804450734131) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194654) (lf 846751501434454024) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3383707) (lf 96762392526896) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812916909) (lf 774704908015599640) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490495625) (lf 87969520574496) (lf 13490495625) (lf 13490495625)) (node (lf 1117019166727536808) (lf 78073916080142) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 7895918115861830975622) (lf 1278091) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639461) (lf 1117015863360159840) (lf 3825639461) (lf 3825639461)) (node (lf 14295916741) (lf 103366106071100) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 846764695573987360) (lf 2056419) (lf 2056419))) (node (node (lf 105014032031887) (lf 1026927929504596020) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 8265042163909842763828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 8117206978352254140424) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889361469) (lf 107763951239216) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125906229469349) (lf 16913031292) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 98415418064904) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450695200) (lf 1062924286098538504) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457321) (lf 990895278289109052) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 36286165565446) (lf 3408193) (lf 8781650085962545086532) (lf 36286165565446)) (node (lf 11745419399) (lf 756691608480841758) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171361) (lf 12013649934) (lf 106115557171361) (lf 106115557171361)) (node (lf 64328745918501) (lf 8707583856803861233678) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 87420906365063) (lf 123158389719136) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458762415) (lf 1008893188419354654) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925259) (lf 90168544387108) (lf 1925259) (lf 1925259)) (node (lf 59930498072620) (lf 96767358402586) (lf 59930498072620) (lf 59930498072620))) (node (node (lf 102815008792731) (lf 864783496760524840) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515671) (lf 123156577386536) (lf 1515671) (lf 1515671)) (node (lf 16711868629) (lf 120958292295750) (lf 16711868629) (lf 16711868629)) (node (lf 16980549861) (lf 999887086797176864) (lf 16980549861) (lf 16980549861))) (node (node (lf 52780853370904) (lf 1008913531800387648) (lf 52780853370904) (lf 52780853370904)) (node (lf 106115557187757) (lf 136352327729216) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053652125) (lf 90169080578056) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138711704186634616894) (lf 13154385988) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 122054381387846) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1135001673762045996) (lf 92919941079177) (lf 92919941079177)) (node (lf 46184320770114) (lf 12013748250) (lf 46184320770114) (lf 46184320770114)) (node (lf 16443547845) (lf 9530114062) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 878307490654584856) (lf 1204243) (lf 1204243)) (node (lf 35187660783656) (lf 1144008873822109740) (lf 35187660783656) (lf 35187660783656)) (node (lf 7449731087) (lf 2023504) (lf 7449731087) (lf 7449731087)) (node (lf 567514583058202670) (lf 1062934181703106586) (lf 567514583058202670) (lf 567514583058202670))) (node (node (lf 120958896808090) (lf 878307491996762156) (lf 120958896808090) (lf 120958896808090)) (node (lf 8120639541) (lf 7379562415175108132908) (lf 8120639541) (lf 8120639541)) (node (lf 16711753881) (lf 135804584968272) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259515448) (lf 8191147092427720228900) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123708011454617) (lf 14228217940) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971885) (lf 138553498501216) (lf 139100905971885) (lf 139100905971885)) (node (lf 3542202753600629358622) (lf 122054918258696) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 70926889590881) (lf 130856782774366) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208302727) (lf 3539315) (lf 999920072146010204) (lf 11208302727)) (node (lf 1417261) (lf 12886081600) (lf 1417261) (lf 1417261)) (node (lf 3763523140191886262278) (lf 16577200160) (lf 3763523140191886262278) (lf 3763523140191886262278)) (node (lf 16711999717) (lf 882783596988366862) (lf 16711999717) (lf 16711999717))) (node (node (lf 2080579607) (lf 98966516621364) (lf 2080579607) (lf 2080579607)) (node (lf 864788446778294416) (lf 1026926278626541632) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14698602707) (lf 135801497763888) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 103364830920736) (lf 811091) (lf 811091))) (node (node (lf 86441664369572064459407374) (lf 11678081070) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16711622809) (lf 136351119769646) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 1071977664975962163) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816731) (lf 990882084149657636) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528088969251) (lf 1135030264486920288) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228243487) (lf 1112477078017802248) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 8117450172732132589576) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 1071953475719970864) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187435657) (lf 10470162571) (lf 110511187435657) (lf 110511187435657)) (node (lf 129754989985965) (lf 954848893110747160) (lf 129754989985965) (lf 129754989985965)) (node (lf 876623) (lf 792723702357032996) (lf 876623) (lf 876623)) (node (lf 7449976939) (lf 1071934784022380558) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825475609) (lf 138551552606332) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447589) (lf 16912711804) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416773) (lf 107764152664132) (lf 16443416773) (lf 16443416773)) (node (lf 1859763) (lf 8117450185926272122912) (lf 1859763) (lf 1859763))) (node (node (lf 122608365592719) (lf 1135014320561684532) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026805) (lf 138550545711156) (lf 35738222026805) (lf 35738222026805)) (node (lf 558499136593936468) (lf 84671522357256) (lf 558499136593936468) (lf 558499136593936468)) (node (lf 114852565098911132447113276) (lf 122057602613296) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113757855906) (lf 1144050657881211000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862583857) (lf 74774777298952) (lf 70922862583857) (lf 70922862583857)) (node (lf 15101321377) (lf 8707854069482969071624) (lf 15101321377) (lf 15101321377)) (node (lf 3408175) (lf 103362683519036) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1071964472044535876) (lf 1335429)) (node (lf 1384489) (lf 774711504548495400) (lf 1384489) (lf 1384489)) (node (lf 869299194305118384) (lf 98415820718094) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568224772871192612) (lf 6936714440123032567822) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7600842263877932630150) (lf 136349106659448) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855780697969049742) (lf 810740302372831272) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906611405) (lf 16577331248) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639725) (lf 7231916395095520575514) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 8043492070650799079562) (lf 1008898684836642856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466519) (lf 139649252048936) (lf 1466519) (lf 1466519)) (node (lf 15101255833) (lf 122053777408070) (lf 15101255833) (lf 15101255833)) (node (lf 16443547829) (lf 11006427172) (lf 16443547829) (lf 16443547829))) (node (node (lf 106113677910169) (lf 1135012668542779456) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399665309) (lf 123158724870216) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811278492) (lf 738665111048454152) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140203773386943) (lf 15838576710) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 107763146489989) (lf 3457381) (lf 999920069864292432) (lf 107763146489989)) (node (lf 11342766217) (lf 900818891184865332) (lf 11342766217) (lf 11342766217)) (node (lf 125908377182341) (lf 882803943590625306) (lf 125908377182341) (lf 125908377182341)) (node (lf 134706081079461) (lf 130851414065166) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1812127763) (lf 1116999920173121560) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 864790094971142196) (lf 106114751783081) (lf 106114751783081)) (node (lf 130856783569038) (lf 14899634270) (lf 130856783569038) (lf 130856783569038)) (node (lf 140203773452495) (lf 999883785980477466) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 52229017165851) (lf 1008913530458210348) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825541145) (lf 109962706092076) (lf 3825541145) (lf 3825541145)) (node (lf 1117010369560772760) (lf 135805524607056) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2039993) (lf 846766894597242916) (lf 2039993) (lf 2039993))) (node (node (lf 8265006124671624773784) (lf 1144030862913814612) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401697964) (lf 9372081021903331885156) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862871) (lf 7231916385199915925512) (lf 140202833862871) (lf 140202833862871)) (node (lf 581033629485826112) (lf 7231970450385677025328) (lf 581033629485826112) (lf 581033629485826112)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 1026943870007279712) (lf 4094042157) (lf 4094042157)) (node (lf 40136939708425) (lf 1112496870838009888) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999657) (lf 8707745986390446866446) (lf 16711999657) (lf 16711999657))) (node (node (lf 5838725143) (lf 107215269888064) (lf 5838725143) (lf 5838725143)) (node (lf 417827) (lf 1144019868938387520) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 990888681219186736) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 120957017227296) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326811) (lf 864790093830291508) (lf 122606352326811) (lf 122606352326811)) (node (lf 11585104751533025091634) (lf 102266661453876) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853147) (lf 1071978764487606323) (lf 14832853147) (lf 14832853147)) (node (lf 9372081034554964132026) (lf 90168544067620) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528894308389) (lf 15302418532) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 12013600776) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 74772159971336) (lf 70925010329681) (lf 70925010329681)) (node (lf 3522841) (lf 1062946276331094064) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7379454313395251101828) (lf 92368641548328) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189316623) (lf 1116978479696379928) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679555) (lf 882795694904606756) (lf 1679555) (lf 1679555)) (node (lf 8255299691) (lf 8781641049076476379150) (lf 8255299691) (lf 8255299691))) (node (node (lf 10805780631) (lf 878307491057238046) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759972) (lf 1144052854287220860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470535) (lf 1112511166905303108) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389599349) (lf 999887084515278880) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843104910) (lf 900827140340645946) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860085) (lf 136351925076026) (lf 68723570860085) (lf 68723570860085)) (node (lf 68176164134996) (lf 693629114774667272) (lf 68176164134996) (lf 68176164134996)) (node (lf 139104664527069) (lf 12617039932) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526040113757855876) (lf 10201727000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567473) (lf 999897532694511624) (lf 70922862567473) (lf 70922862567473)) (node (lf 7181475939) (lf 8781713103371979554824) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 990899676335620164) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 130849266335814) (lf 1335431)) (node (lf 31339370061861) (lf 810742500590780460) (lf 31339370061861) (lf 31339370061861)) (node (lf 869298094524989600) (lf 135799216144398) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789637) (lf 8117306060842591354894) (lf 15369789637) (lf 15369789637))) (node (node (lf 97316511015049) (lf 139647641542782) (lf 97316511015049) (lf 97316511015049)) (node (lf 1071961176664227982) (lf 810742501396086828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376005711) (lf 16577495108) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598572) (lf 7231970438291049119770) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 103914654638235) (lf 13087604776) (lf 103914654638235) (lf 103914654638235)) (node (lf 1368215) (lf 8264952087519248678956) (lf 1368215) (lf 1368215)) (node (lf 15101239497) (lf 130849266253875) (lf 15101239497) (lf 15101239497)) (node (lf 1040503) (lf 129753378816036) (lf 1040503) (lf 1040503))) (node (node (lf 88521223381137) (lf 1008916280780783688) (lf 88521223381137) (lf 88521223381137)) (node (lf 139100906021021) (lf 139651399532616) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701915) (lf 8781388844198808289288) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148553160883421374) (lf 14898937936) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4764803079) (lf 3457383) (lf 1062971565098647632) (lf 4764803079)) (node (lf 101716168319113) (lf 864793392700719162) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 98416626106394) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 792711605111881742) (lf 1892455) (lf 1892455))) (node (node (lf 945853788618670227) (lf 1144021517937393688) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 97318390276241) (lf 1135006072613863476) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436457032) (lf 15973376110) (lf 5436457032) (lf 5436457032)) (node (lf 1076488969238724782) (lf 990876589007536154) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 52229017165839) (lf 1116999921515298860) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622761) (lf 136350985551916) (lf 12416622761) (lf 12416622761)) (node (lf 6376104027) (lf 135805658841168) (lf 6376104027) (lf 6376104027)) (node (lf 8389615707) (lf 8117450188125295378468) (lf 8389615707) (lf 8389615707))) (node (node (lf 1335331) (lf 14362894422) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 135800021213210) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 8191147077034557440008) (lf 140202699612319) (lf 140202699612319)) (node (lf 3416479) (lf 882802289357127728) (lf 3416479) (lf 3416479)))) (node (node (node (lf 39584029286406) (lf 3375485) (lf 39584029286406) (lf 39584029286406)) (node (lf 7315234853) (lf 16644178040) (lf 7315234853) (lf 7315234853)) (node (lf 1477224663142154248) (lf 98417028759584) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16711753897) (lf 990869989521670158) (lf 16711753897) (lf 16711753897))) (node (node (lf 14429659287) (lf 123155772432480) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 14228357204) (lf 1466531) (lf 1466531)) (node (lf 7852499029) (lf 96765613596720) (lf 7852499029) (lf 7852499029)) (node (lf 2056439) (lf 10738466848) (lf 2056439) (lf 2056439))) (node (node (lf 122606352326799) (lf 954870335466537012) (lf 122606352326799) (lf 122606352326799)) (node (lf 138001394393243) (lf 105565196386356) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 78074452492296) (lf 14698569883) (lf 14698569883)) (node (lf 70926889558109) (lf 999889285820432420) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 450388552992489509) (lf 15436636262) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 12819325087) (lf 846775145363636232) (lf 12819325087) (lf 12819325087)) (node (lf 53332555735073) (lf 1071931485487415304) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457315) (lf 8781713125362212110384) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1171595) (lf 107214464483380) (lf 1171595) (lf 1171595)) (node (lf 61026049777679) (lf 94568200896536) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695939) (lf 98417297195044) (lf 1695939) (lf 1695939)) (node (lf 16846266603) (lf 1062927585975828494) (lf 16846266603) (lf 16846266603))) (node (node (lf 12416458905) (lf 1008913529518686238) (lf 12416458905) (lf 12416458905)) (node (lf 466995) (lf 95668115193886) (lf 466995) (lf 466995)) (node (lf 12618104422856248573974) (lf 107764153057348) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566565) (lf 990879885126402080) (lf 8389566565) (lf 8389566565))) (node (node (lf 35736342749209) (lf 12483387450) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311917) (lf 116561118134336) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218709) (lf 87970057289736) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054703836) (lf 130854501072956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6912548903) (lf 102265051545658) (lf 6912548903) (lf 6912548903)) (node (lf 70922862534689) (lf 1071955126732570632) (lf 70922862534689) (lf 70922862534689)) (node (lf 15369789603) (lf 693632412638461966) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 107760730030148) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 107760730112068) (lf 548871)) (node (lf 15503532199) (lf 1278096) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421857) (lf 806232303759261710) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930162520101) (lf 720654010402734094) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 42882966872070) (lf 116557897359444) (lf 42882966872070) (lf 42882966872070)) (node (lf 97318524477583) (lf 123155503644696) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925315) (lf 1112511164757819428) (lf 1925315) (lf 1925315)) (node (lf 68726792478821) (lf 738675006653104154) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 49480036737042) (lf 810740301231980584) (lf 49480036737042) (lf 49480036737042)) (node (lf 1515699) (lf 102265856147496) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951382) (lf 7986610246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 8191345248612301635616) (lf 16712114405) (lf 16712114405))) (node (node (lf 52778772971544) (lf 954870336271843392) (lf 52778772971544) (lf 52778772971544)) (node (lf 558479892791328812) (lf 9371954901322555981888) (lf 558479892791328812) (lf 558479892791328812)) (node (lf 139103053717709) (lf 8117288043145546956808) (lf 139103053717709) (lf 139103053717709)) (node (lf 1139544861982818492) (lf 122058944790596) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1335443) (lf 3490139) (lf 120954869743686) (lf 1335443)) (node (lf 10920724715757726105608) (lf 1008900884195442732) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1859779) (lf 98415821193230) (lf 1859779) (lf 1859779)) (node (lf 16443613413) (lf 103363622961166) (lf 16443613413) (lf 16443613413))) (node (node (lf 96767761850510) (lf 810731505138958360) (lf 96767761850510) (lf 96767761850510)) (node (lf 288257317273960488) (lf 1008900885000749100) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 5302181903) (lf 655411) (lf 5302181903) (lf 5302181903)) (node (lf 1957999) (lf 84667764621338) (lf 1957999) (lf 1957999))) (node (node (lf 120957017759898) (lf 878300894926897196) (lf 120957017759898) (lf 120957017759898)) (node (lf 4362543157) (lf 8264979109117012951084) (lf 4362543157) (lf 4362543157)) (node (lf 16711950537) (lf 120958292295760) (lf 16711950537) (lf 16711950537)) (node (lf 2023655) (lf 792723699068698660) (lf 2023655) (lf 2023655))) (node (node (lf 123708011454621) (lf 1144024269602144328) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472877) (lf 9150612004428334268512) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825364451359) (lf 9127378952) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023808609) (lf 129757136912476) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 79187223900077411688054791) (lf 3424627) (lf 130850474541136) (lf 79187223900077411688054791)) (node (lf 11879653513) (lf 1135009370343440442) (lf 11879653513) (lf 11879653513)) (node (lf 3763523143490488295490) (lf 1071941381091909658) (lf 3763523143490488295490) (lf 3763523143490488295490)) (node (lf 16040911075) (lf 846754799969337358) (lf 16040911075) (lf 16040911075))) (node (node (lf 5637341202) (lf 94568470110252) (lf 5637341202) (lf 5637341202)) (node (lf 797232803100295312) (lf 1135009371148746810) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 3320801289020732096530) (lf 1112496871911751728) (lf 3320801289020732096530) (lf 3320801289020732096530)) (node (lf 958547) (lf 8191093047033168429088) (lf 958547) (lf 958547))) (node (node (lf 52228882882575) (lf 900827139535339566) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711688377) (lf 105564793733166) (lf 16711688377) (lf 16711688377)) (node (lf 6376087579) (lf 999920075568562268) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 1062939679261245476) (lf 16980599003) (lf 16980599003))) (node (node (lf 1017911383462019235) (lf 15033983072) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341807) (lf 806222407751811080) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161129118) (lf 8707709954294892953608) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424519) (lf 990888681219342384) (lf 3424519) (lf 3424519)))) (node (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884133) (lf 783712107270357016) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646729) (lf 11006271524) (lf 1646729) (lf 1646729)) (node (lf 136354878521512) (lf 990869989521752078) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 1253401) (lf 1597596) (lf 1253401) (lf 1253401)) (node (lf 4094074917) (lf 1135030261869674592) (lf 4094074917) (lf 4094074917)) (node (lf 121510330785989) (lf 990895278289027123) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056403) (lf 8707709967489032486944) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076303) (lf 12080734260) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126003273486450842) (lf 9298059832039456702516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057755) (lf 8190993954647226564616) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 11811733552) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99517413499013) (lf 17046790270) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371810785588751483038) (lf 135798813409288) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 12987084341976450596896) (lf 1071931485487497224) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3506473) (lf 999902477678067772) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 999906878006476868) (lf 1106053)) (node (lf 15503581351) (lf 810734804009386014) (lf 15503581351) (lf 15503581351)) (node (lf 106115557105825) (lf 846754799298174990) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930162274341) (lf 8781370833098833657870) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 96217938927759) (lf 125357412974692) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 10604478494) (lf 131403519221903) (lf 131403519221903)) (node (lf 8634058124478226382986) (lf 135800692932644) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68177036656684) (lf 107762474844186) (lf 68177036656684) (lf 68177036656684))) (node (node (lf 120407194837147) (lf 900827139132686376) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023609) (lf 9298167911833444024360) (lf 2023609) (lf 2023609)) (node (lf 14430150809) (lf 120954265763910) (lf 14430150809) (lf 14430150809)) (node (lf 16980549845) (lf 96768029491236) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357631633) (lf 12886040640) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557187741) (lf 138551351017536) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811344076) (lf 6493992579054663139336) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 115457101795695841518534718) (lf 655430) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 1071986461069115462) (lf 11074084997)) (node (lf 11342766245) (lf 11678122030) (lf 11342766245) (lf 11342766245)) (node (lf 54980413792322) (lf 806241100657721370) (lf 54980413792322) (lf 54980413792322)) (node (lf 16443547813) (lf 120955809267726) (lf 16443547813) (lf 16443547813))) (node (node (lf 188435) (lf 1026927927625547800) (lf 188435) (lf 188435)) (node (lf 97318524526761) (lf 810743600907714606) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040845519) (lf 14764703795) (lf 16040845519) (lf 16040845519)) (node (lf 567514582789767214) (lf 1071941381092065306) (lf 567514582789767214) (lf 567514582789767214))) (node (node (lf 120958896832669) (lf 900827139401121836) (lf 120958896832669) (lf 120958896832669)) (node (lf 4362543145) (lf 105564659515436) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253227720) (lf 129749620490291) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1693419988264583224) (lf 8707655926492527198244) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 123708011454609) (lf 14228676692) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100905971869) (lf 139653010145376) (lf 139100905971869) (lf 139100905971869)) (node (lf 4649011904371877330974) (lf 129751499767816) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 70926889590849) (lf 14899216478) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134610055) (lf 3375481) (lf 1062970466929311836) (lf 10134610055)) (node (lf 33538393350181) (lf 1135012668878323776) (lf 33538393350181) (lf 33538393350181)) (node (lf 3763523143490421145606) (lf 792721498770374688) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 15504023753) (lf 882783597659455502) (lf 15504023753) (lf 15504023753))) (node (node (lf 1677910023) (lf 107214464581684) (lf 1677910023) (lf 1677910023)) (node (lf 1466419) (lf 12886179904) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 96762392371248) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 107762877497376) (lf 811059) (lf 811059))) (node (node (lf 88521357615255) (lf 13087653934) (lf 88521357615255) (lf 88521357615255)) (node (lf 9150449853405299277976) (lf 138550143057966) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967087323) (lf 120954869743667) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 999889283538616356) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894275619) (lf 1144037459983581280) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341871) (lf 806234502379896840) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051153) (lf 8191237149027105013768) (lf 53332690051153) (lf 53332690051153)) (node (lf 3424537) (lf 96765613752368) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261177481) (lf 10470162499) (lf 110512261177481) (lf 110512261177481)) (node (lf 129754989961380) (lf 1008892088639291416) (lf 129754989961380) (lf 129754989961380)) (node (lf 876635) (lf 846775147242684452) (lf 876635) (lf 876635)) (node (lf 7315742819) (lf 78073916162062) (lf 7315742819) (lf 7315742819))) (node (node (lf 3825410057) (lf 139648446849150) (lf 3825410057) (lf 3825410057)) (node (lf 134702591025317) (lf 17046929534) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 990899682174271556) (lf 134705007206597) (lf 134705007206597)) (node (lf 1728691) (lf 8707745996286051516448) (lf 1728691) (lf 1728691))) (node (node (lf 7010483411371519295630) (lf 1144013270727770164) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026797) (lf 105565599039546) (lf 35738222026797) (lf 35738222026797)) (node (lf 52782799994964) (lf 6493947543058389352456) (lf 52782799994964) (lf 52782799994964)) (node (lf 139105067180253) (lf 129754184122416) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8412490009117514285188) (lf 1144052853146370172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862583841) (lf 135798813491208) (lf 70922862583841) (lf 70922862583841)) (node (lf 15101304993) (lf 990866693402886152) (lf 15101304993) (lf 15101304993)) (node (lf 3440943) (lf 1062952873400860732) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 120952453726278) (lf 1597573)) (node (lf 26940786663461) (lf 837761899331797032) (lf 26940786663461) (lf 26940786663461)) (node (lf 869299194305118368) (lf 135799216062478) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134604253569890156580) (lf 7231862345302922264590) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7600842271574581174410) (lf 136352529252472) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1071961176731410598) (lf 11275567144) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 129757137707204) (lf 12616958003) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104127590573) (lf 792718201510559770) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8043618172539944263818) (lf 1008913530189774888) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564839) (lf 6862999537914772619308) (lf 1564839) (lf 1564839)) (node (lf 16711868617) (lf 135804584968262) (lf 16711868617) (lf 16711868617)) (node (lf 16443416757) (lf 11006509092) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677910161) (lf 1135014321366990912) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100906021045) (lf 9298167929425630068808) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298154428528259072156) (lf 8117306057544056471560) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1148555360443678942) (lf 15972810822) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1105927) (lf 3506533) (lf 1062970465587003472) (lf 1105927)) (node (lf 101716705222821) (lf 1008905282241953844) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172896167502018) (lf 84667093377050) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 9530507278) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10403111059) (lf 1134990678310223896) (lf 10403111059) (lf 10403111059)) (node (lf 97318524493969) (lf 1008905283047260212) (lf 97318524493969) (lf 97318524493969)) (node (lf 53331750412361) (lf 16577708126) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452463) (lf 1062934181703188506) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18144022421519) (lf 1026927928967725100) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639529) (lf 9298059827641410191404) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253129368) (lf 130849266335795) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056315) (lf 8707709969688055742500) (lf 2056315) (lf 2056315))) (node (node (lf 8265006124671624773776) (lf 1144030866671910996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9298023808194401697948) (lf 138555109113976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862863) (lf 792708305905909768) (lf 140202833862863) (lf 140202833862863)) (node (lf 581033629485629504) (lf 846773491667009584) (lf 581033629485629504) (lf 581033629485629504)))) (node (node (node (lf 22541666164743) (lf 3473785) (lf 22541666164743) (lf 22541666164743)) (node (lf 59927477755949) (lf 15033565280) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120453641) (lf 98417028677664) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503794345) (lf 8781532962685419290638) (lf 15503794345) (lf 15503794345))) (node (node (lf 10268893331) (lf 116558702665812) (lf 10268893331) (lf 10268893331)) (node (lf 417811) (lf 13423050824) (lf 417811) (lf 417811)) (node (lf 6241820755) (lf 1112510066051481648) (lf 6241820755) (lf 6241820755)) (node (lf 2007267) (lf 122056528871456) (lf 2007267) (lf 2007267))) (node (node (lf 88521357582479) (lf 878307492533633076) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 9297996781644673400884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 129754385612908) (lf 14967070931) (lf 14967070931)) (node (lf 2072701) (lf 8191345250811324891172) (lf 2072701) (lf 2072701))) (node (node (lf 55528894341157) (lf 1135032463510175844) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 16577003528) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 990866690986786824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359007) (lf 1071953475720052784) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379454317793297612932) (lf 94567664803884) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 1134992878205894680) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794253) (lf 1112496871106445348) (lf 1794253) (lf 1794253)) (node (lf 13355992209000642732130) (lf 990869991937769486) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10268893321) (lf 963857191004717086) (lf 10268893321) (lf 10268893321)) (node (lf 1098981675520925874) (lf 92369580261406) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 52232641372183) (lf 1062957276212330564) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 1062937480237989920) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140627843072142) (lf 963872584167505978) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860077) (lf 138550948364346) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 8707556831907562078216) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 12617121852) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368103) (lf 92369446895656) (lf 1368103) (lf 1368103)) (node (lf 70922862567457) (lf 1062947927477813256) (lf 70922862567457) (lf 70922862567457)) (node (lf 6778806307) (lf 1062924287440945160) (lf 6778806307) (lf 6778806307)) (node (lf 3506485) (lf 999906875724578884) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 8590590022) (lf 1597575)) (node (lf 26940786647049) (lf 837764098355052588) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 990890333842407438) (lf 565315) (lf 565315)) (node (lf 15369789605) (lf 8191093037137563779086) (lf 15369789605) (lf 15369789605))) (node (node (lf 97317584773263) (lf 85772108652568) (lf 97317584773263) (lf 97317584773263)) (node (lf 1450033) (lf 837764099160358956) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 573491) (lf 7449747535) (lf 7449747535)) (node (lf 1067481769849749676) (lf 882790194058133530) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 121506840682651) (lf 1134999474403246120) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023591) (lf 9297969755648862617644) (lf 2023591) (lf 2023591)) (node (lf 16711950549) (lf 130853897093190) (lf 16711950549) (lf 16711950549)) (node (lf 974951) (lf 130852890460196) (lf 974951) (lf 974951))) (node (node (lf 106113677893785) (lf 13422911560) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138605) (lf 138552693194836) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690034719) (lf 738665114269679624) (lf 53332690034719) (lf 53332690034719)) (node (lf 9408965512754617893054) (lf 15838576720) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3441003) (lf 1071978764487606352) (lf 1543626759)) (node (lf 12416524453) (lf 900822189719748666) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172895966150788) (lf 135800021450778) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 8117360104038119899150) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5704458259) (lf 86871888715806) (lf 5704458259) (lf 5704458259)) (node (lf 106114751766673) (lf 1144013271868620852) (lf 106114751766673) (lf 106114751766673)) (node (lf 6443114574) (lf 1048627) (lf 6443114574) (lf 6443114574)) (node (lf 1144045712696787118) (lf 90170691190816) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 52231030448159) (lf 1135001673426501676) (lf 52231030448159) (lf 52231030448159)) (node (lf 12416622745) (lf 138550008840236) (lf 12416622745) (lf 12416622745)) (node (lf 6241869907) (lf 8590590003) (lf 6241869907) (lf 6241869907)) (node (lf 8389615675) (lf 8781532974780047196196) (lf 8389615675) (lf 8389615675))) (node (node (lf 2617548835) (lf 1144031962425442390) (lf 2617548835) (lf 2617548835)) (node (lf 4362592315) (lf 135800423866400) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579551) (lf 8707655911099364409352) (lf 140202699579551) (lf 140202699579551)) (node (lf 3449251) (lf 8117450194722365145136) (lf 3449251) (lf 3449251)))) (node (node (node (lf 39585103028230) (lf 3416479) (lf 39585103028230) (lf 39585103028230)) (node (lf 7315365933) (lf 16912613500) (lf 7315365933) (lf 7315365933)) (node (lf 1477224663142137864) (lf 135800424103968) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 136354878750920) (lf 999877188910628878) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 14429642899) (lf 123158389817440) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 1008923974744932438) (lf 1466515) (lf 1466515)) (node (lf 7852433477) (lf 882808893070671932) (lf 7852433477) (lf 7852433477)) (node (lf 2023651) (lf 792721500716531744) (lf 2023651) (lf 2023651))) (node (node (lf 122608365609119) (lf 963869285632622644) (lf 122608365609119) (lf 122608365609119)) (node (lf 138001528610971) (lf 9298023803242437673012) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846119067) (lf 7231763262812585050120) (lf 16846119067) (lf 16846119067)) (node (lf 70926889558077) (lf 1062939680603734052) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 95119098552483) (lf 16644137080) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325179) (lf 882803942382665736) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313249) (lf 74775381196808) (lf 70925010313249) (lf 70925010313249)) (node (lf 3375401) (lf 882808885755805756) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1269899) (lf 102264246198330) (lf 1269899) (lf 1269899)) (node (lf 61027123585039) (lf 7379508360984463310872) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794255) (lf 90167940087844) (lf 1794255) (lf 1794255)) (node (lf 16040943843) (lf 1071934785230585870) (lf 16040943843) (lf 16040943843))) (node (node (lf 12416393353) (lf 10604339230) (lf 12416393353) (lf 12416393353)) (node (lf 516147) (lf 7379508364282998194206) (lf 516147) (lf 516147)) (node (lf 14967038163) (lf 107760730431556) (lf 14967038163) (lf 14967038163)) (node (lf 8389566517) (lf 999887084515360800) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528793625) (lf 13087752250) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810925) (lf 9371900858127027437632) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890928797) (lf 6936696422425988169736) (lf 123709890928797) (lf 123709890928797)) (node (lf 1139548161054703804) (lf 12617515068) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3154436131) (lf 105563586428992) (lf 3154436131) (lf 3154436131)) (node (lf 70922862469153) (lf 1112519958971924488) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504007331) (lf 693632413309550606) (lf 15504007331) (lf 15504007331)) (node (lf 3473719) (lf 990899676335702084) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286739) (lf 3440955) (lf 8191345268403510935620) (lf 286739)) (node (lf 11745419427) (lf 136349912006776) (lf 11745419427) (lf 11745419427)) (node (lf 106115691323553) (lf 738668407637180430) (lf 106115691323553) (lf 106115691323553)) (node (lf 55531981545509) (lf 720654011073822734) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 42884040613894) (lf 116561319952468) (lf 42884040613894) (lf 42884040613894)) (node (lf 131403519221927) (lf 138548666662936) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 1112518861339328548) (lf 1925339) (lf 1925339)) (node (lf 68726792429613) (lf 8117306067439661121562) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 49481915809819) (lf 878300894658461736) (lf 49481915809819) (lf 49481915809819)) (node (lf 1564857) (lf 105564391079976) (lf 1564857) (lf 1564857)) (node (lf 15101255893) (lf 16576544838) (lf 15101255893) (lf 15101255893)) (node (lf 16712114389) (lf 990879887542419488) (lf 16712114389) (lf 16712114389))) (node (node (lf 52780853370910) (lf 963877535526600768) (lf 52780853370910) (lf 52780853370910)) (node (lf 558481542260097068) (lf 125357211287616) (lf 558481542260097068) (lf 558481542260097068)) (node (lf 121510330736797) (lf 8707583853505326350344) (lf 121510330736797) (lf 121510330736797)) (node (lf 2089087) (lf 129755526299716) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3375457) (lf 1062971565098647622) (lf 1597587)) (node (lf 10920724719606218145800) (lf 1026915282704957484) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1613893) (lf 720660606197432346) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 107761669537806) (lf 15906676933) (lf 15906676933))) (node (node (lf 792721505079378056) (lf 837753102903230488) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 26941122248744) (lf 11544002604) (lf 26941122248744) (lf 26941122248744)) (node (lf 7449862223) (lf 1466448) (lf 7449862223) (lf 7449862223)) (node (lf 567514583058399310) (lf 990876586591436826) (lf 567514583058399310) (lf 567514583058399310))) (node (node (lf 990895282853224602) (lf 878304193461829676) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 3825639465) (lf 9297996777246626889772) (lf 3825639465) (lf 3825639465)) (node (lf 15101141145) (lf 135804450734160) (lf 15101141145) (lf 15101141145)) (node (lf 2023639) (lf 792723699739787300) (lf 2023639) (lf 2023639))) (node (node (lf 106113677861009) (lf 1008922874092453972) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472861) (lf 9298194964217533874272) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825364418591) (lf 9127460872) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808577) (lf 130856648556636) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9597689991) (lf 3473779) (lf 8707863122861712195676) (lf 9597689991)) (node (lf 12416524425) (lf 900825488254632000) (lf 12416524425) (lf 12416524425)) (node (lf 3173191301036161646598) (lf 10737836064) (lf 3173191301036161646598) (lf 3173191301036161646598)) (node (lf 16040911015) (lf 8191201123528620867598) (lf 16040911015) (lf 16040911015))) (node (node (lf 5637570578) (lf 107213927710764) (lf 5637570578) (lf 5637570578)) (node (lf 864788446912544912) (lf 900825489059938368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 96761721282608) (lf 14430150867) (lf 14430150867)) (node (lf 958515) (lf 8707601881097975398432) (lf 958515) (lf 958515))) (node (node (lf 86441664369572614550798358) (lf 954870335063883822) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416524441) (lf 123156980039726) (lf 12416524441) (lf 12416524441)) (node (lf 6107586587) (lf 1062970470351863900) (lf 6107586587) (lf 6107586587)) (node (lf 16980598971) (lf 1071946878650204196) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351717) (lf 1117015865977405536) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 806229004821676040) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918370892693662) (lf 882780298453483528) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3457287) (lf 999895880608301104) (lf 3457287) (lf 3457287)))) (node (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (node (lf 103365905588388) (lf 810733705034629144) (lf 103365905588388) (lf 103365905588388)) (node (lf 647235) (lf 12013830180) (lf 647235) (lf 647235)) (node (lf 136354744303784) (lf 999877188910710798) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 1677910025) (lf 136352529350776) (lf 1677910025) (lf 1677910025)) (node (lf 7852236853) (lf 1144037461124431968) (lf 7852236853) (lf 7852236853)) (node (lf 14832804037) (lf 107764152582212) (lf 14832804037) (lf 14832804037)) (node (lf 2056371) (lf 882793492593016864) (lf 2056371) (lf 2056371))) (node (node (lf 122608365592731) (lf 13087703092) (lf 122608365592731) (lf 122608365592731)) (node (lf 1126004372998078618) (lf 9371846808334429126708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718605909) (lf 8707502788712033533960) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 11811815472) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 74772159815688) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 74775381278728) (lf 15101321437) (lf 15101321437)) (node (lf 3522857) (lf 1062952873400778812) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8781713136357328388164) (lf 1138821)) (node (lf 15503515783) (lf 1026907586123563038) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 846775145766289422) (lf 106115288670369) (lf 106115288670369)) (node (lf 64328208785445) (lf 720654014295048206) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 6420178585566483398790) (lf 1179787) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 1144001177240715294) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738501) (lf 11811577904) (lf 14832738501) (lf 14832738501)) (node (lf 558506284292014124) (lf 10335338522) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 102814874558611) (lf 954855489308098600) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564851) (lf 136350717116456) (lf 1564851) (lf 1564851)) (node (lf 15101255881) (lf 135804450734150) (lf 15101255881) (lf 15101255881)) (node (lf 16980549813) (lf 103365099356196) (lf 16980549813) (lf 16980549813))) (node (node (lf 106113677910173) (lf 13087801408) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472891) (lf 139650862661696) (lf 139101174472891) (lf 139101174472891)) (node (lf 8265136760400524181660) (lf 6936714436824497684488) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140204578824415) (lf 14764703814) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13221568645) (lf 3375461) (lf 129750962896966) (lf 13221568645)) (node (lf 97318121824393) (lf 837768496401563700) (lf 97318121824393) (lf 97318121824393)) (node (lf 54981219098690) (lf 846761396367941658) (lf 54981219098690) (lf 54981219098690)) (node (lf 15369543845) (lf 122055320911886) (lf 15369543845) (lf 15369543845))) (node (node (lf 221203) (lf 10201686040) (lf 221203) (lf 221203)) (node (lf 106114751783085) (lf 11678220334) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972559) (lf 14765416540) (lf 14966972559) (lf 14966972559)) (node (lf 140203773485287) (lf 84670985846810) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302559) (lf 954870334929666092) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 9298023798844391161900) (lf 4362543129) (lf 4362543129)) (node (lf 1008923978503880856) (lf 129754385449040) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2040053) (lf 8781442902787499622436) (lf 2040053) (lf 2040053))) (node (node (lf 7084274890716363292816) (lf 1135023663659057236) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100905906333) (lf 9298276031209849946212) (lf 139100905906333) (lf 139100905906333)) (node (lf 4649011904371608895518) (lf 130851011411976) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 70926889394241) (lf 15838740588) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 1071977666184069212) (lf 11208351879)) (node (lf 3288703013) (lf 13422952520) (lf 3288703013) (lf 3288703013)) (node (lf 1646665) (lf 846764694902824992) (lf 1646665) (lf 1646665)) (node (lf 15504023721) (lf 8117450176030667472910) (lf 15504023721) (lf 15504023721))) (node (node (lf 5838675991) (lf 102265051504698) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 1116998271174115392) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 96765009854512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 10737991712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357615247) (lf 1135014320159031342) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 139649654702126) (lf 1531963) (lf 1531963)) (node (lf 14832853203) (lf 120958292590684) (lf 14832853203) (lf 14832853203)) (node (lf 16846250171) (lf 1062939679261327396) (lf 16846250171) (lf 16846250171))) (node (node (lf 29140078370853) (lf 1144037463741677664) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 1112479277041090568) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329693) (lf 8781532959386884407304) (lf 70925010329693) (lf 70925010329693)) (node (lf 3473689) (lf 990888681219424304) (lf 3473689) (lf 3473689)))) (node (node (node (lf 6198790635083801870468) (lf 13087506576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877965025444) (lf 1026906487148806168) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 58280156708930) (lf 882795691481915428) (lf 58280156708930) (lf 58280156708930)) (node (lf 8255283307) (lf 8191345238716696985614) (lf 8255283307) (lf 8255283307))) (node (node (lf 10330428900450345598984) (lf 139651064234110) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 134702859460773) (lf 1135043456009207928) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 1112510067393658948) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 87966299504672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191075032088930599054) (lf 1144021519816441908) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 68176164135002) (lf 7231817306008113594376) (lf 68176164135002) (lf 68176164135002)) (node (lf 139105067180221) (lf 11812208688) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8412526037914533249156) (lf 1144052856904466556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222010417) (lf 990890333439754248) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709958095008) (lf 8707863076682223829000) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457327) (lf 8707863105269526151228) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 122052099571782) (lf 1138823)) (node (lf 22542605918217) (lf 1008898685172187176) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194305052832) (lf 98415820800014) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134604257418382180388) (lf 738668408912248846) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7600842271574514024582) (lf 138548129915004) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071953480082833550) (lf 1134999475544096808) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695823) (lf 12617932860) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 792718202181648410) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8043618171440365453450) (lf 1026927928699289640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564823) (lf 7084360466799689891884) (lf 1564823) (lf 1564823)) (node (lf 14430052505) (lf 129754385449030) (lf 14430052505) (lf 14430052505)) (node (lf 9298276040562678857908) (lf 120957285662756) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123705863954577) (lf 1144019867797536832) (lf 123705863954577) (lf 123705863954577)) (node (lf 103916399599773) (lf 136352864600136) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976408625308) (lf 8191093033839028895752) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1148555360443678910) (lf 1048646) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1006706695) (lf 3359079) (lf 1071977664975962192) (lf 1006706695)) (node (lf 97318121808009) (lf 12080775220) (lf 97318121808009) (lf 97318121808009)) (node (lf 7822338331541218279556) (lf 98416626024474) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134705543946405) (lf 7231916388498450808846) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14161207443) (lf 1135014318682636312) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 12080873524) (lf 106114751783057) (lf 106114751783057)) (node (lf 52781994590280) (lf 15839158380) (lf 52781994590280) (lf 52781994590280)) (node (lf 1144045712696983758) (lf 1071941381092147226) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 52229017165847) (lf 11543863340) (lf 52229017165847) (lf 52229017165847)) (node (lf 8120639513) (lf 123156845821996) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867118911640) (lf 130853897093200) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523849851) (lf 882795691616272420) (lf 8523849851) (lf 8523849851))) (node (node (lf 8265006124671624741008) (lf 1008923977362178134) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9298023808194401632412) (lf 139654620758136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202833862815) (lf 792708306576998408) (lf 140202833862815) (lf 140202833862815)) (node (lf 581033629217194048) (lf 8707709976285125509168) (lf 581033629217194048) (lf 581033629217194048)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 1135030261064368224) (lf 7315267629) (lf 7315267629)) (node (lf 44535120437257) (lf 135800424022048) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983305) (lf 882783600880680974) (lf 16711983305) (lf 16711983305))) (node (node (lf 10671562903) (lf 116561320050772) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 1135017067730141256) (lf 1482931) (lf 1482931)) (node (lf 5704933445) (lf 999897535378866224) (lf 5704933445) (lf 5704933445)) (node (lf 2007251) (lf 129753110380576) (lf 2007251) (lf 2007251))) (node (node (lf 122606352326807) (lf 900827139937992756) (lf 122606352326807) (lf 122606352326807)) (node (lf 11585104751532957909018) (lf 7379562419573154644020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846151899) (lf 130850474614894) (lf 16846151899) (lf 16846151899)) (node (lf 70926889607277) (lf 8707854084876131860516) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 234211372563734562) (lf 1144039662764933220) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 17114341567) (lf 806241099449761800) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329633) (lf 999873890375745544) (lf 70925010329633) (lf 70925010329633)) (node (lf 3440927) (lf 8707854091473201627184) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7379454317793767399558) (lf 107213927612460) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637904994319) (lf 86871619387416) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925325) (lf 98417297113124) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 8781650056275731136526) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715631349897) (lf 963877533244899358) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098979476296319140) (lf 7822194193255813709854) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104422856248672278) (lf 1112519962998456388) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131093) (lf 1071944679626948640) (lf 8121131093) (lf 8121131093))) (node (node (lf 8191210140077751713934) (lf 1008908580441292858) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221977645) (lf 7822320312737077985344) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766813) (lf 693629117995892744) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 122058407919676) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2751782947) (lf 94568470151212) (lf 2751782947) (lf 2751782947)) (node (lf 35737953509409) (lf 1112518859460280328) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181492323) (lf 1071931486695702536) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 1062957271447289924) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 999920069864292422) (lf 1204363)) (node (lf 31338833158153) (lf 864785696119324716) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 999897533097164814) (lf 581699) (lf 581699)) (node (lf 130307497681093) (lf 8707601871202370748430) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 97317584773257) (lf 107212853936152) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941189365801) (lf 864785696924631084) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465167) (lf 1466438) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413930401964) (lf 882790194729222170) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 121508719730843) (lf 1135014319756378152) (lf 121508719730843) (lf 121508719730843)) (node (lf 2023575) (lf 9371756731943835041836) (lf 2023575) (lf 2023575)) (node (lf 15101239449) (lf 130849870561350) (lf 15101239449) (lf 15101239449)) (node (lf 974935) (lf 11006902308) (lf 974935) (lf 974935))) (node (node (lf 123705863938201) (lf 13423370312) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557138589) (lf 139652204838996) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825498701911) (lf 96766150443016) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841401) (lf 15972810832) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 122054381387856) (lf 2617368583)) (node (lf 11342749833) (lf 1008908580776837178) (lf 11342749833) (lf 11342749833)) (node (lf 43435608825863) (lf 990876586591281178) (lf 43435608825863) (lf 43435608825863)) (node (lf 13208400242012121219110) (lf 8191147080333092323342) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5704687635) (lf 107212988186654) (lf 5704687635) (lf 5704687635)) (node (lf 106114751733905) (lf 864793393506025530) (lf 106114751733905) (lf 106114751733905)) (node (lf 6443114568) (lf 1466496) (lf 6443114568) (lf 6443114568)) (node (lf 1144045712428351662) (lf 7231862355198526914592) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 17044242358287) (lf 1135014320024813612) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622837) (lf 139649520484396) (lf 16711622837) (lf 16711622837)) (node (lf 6241869851) (lf 12013535312) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 90165322760228) (lf 8523833403) (lf 8523833403))) (node (node (lf 10699552943005363372067) (lf 1144031966183538774) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4362592303) (lf 2023475) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194702) (lf 8781442887394336833544) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3482023) (lf 8191237171017337569328) (lf 3482023) (lf 3482023)))) (node (node (node (lf 39585103151113) (lf 3441021) (lf 39585103151113) (lf 39585103151113)) (node (lf 103915728511141) (lf 17046831230) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646789) (lf 990879885126164512) (lf 1646789) (lf 1646789)) (node (lf 136354878750888) (lf 1062927584633339918) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10671546503) (lf 125357413072996) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 1144031963566293078) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 1112496872717058108) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023635) (lf 8707655924293503942688) (lf 2023635) (lf 2023635))) (node (node (lf 87421577519247) (lf 1008905281906409524) (lf 87421577519247) (lf 87421577519247)) (node (lf 855787295844221082) (lf 9371810779537410097204) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9224371956933029675162) (lf 639585918575034376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492573) (lf 1071946879858491428) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 99517413531813) (lf 16644595832) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 1112496869227397128) (lf 12819226783) (lf 12819226783)) (node (lf 70925010214945) (lf 990866690986868744) (lf 70925010214945) (lf 70925010214945)) (node (lf 3408169) (lf 8707746011679214305340) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1171471) (lf 105562781081664) (lf 1171471) (lf 1171471)) (node (lf 11142328850567662002214) (lf 7379562404179991855128) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925327) (lf 135800692539428) (lf 1925327) (lf 1925327)) (node (lf 16846282987) (lf 87971265249306) (lf 16846282987) (lf 16846282987))) (node (node (lf 828750302635278472) (lf 13087522846) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417831) (lf 123155906297886) (lf 417831) (lf 417831)) (node (lf 14430134423) (lf 135802840416324) (lf 14430134423) (lf 14430134423)) (node (lf 7852564565) (lf 1062937480238071840) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293663) (lf 1144021520219095098) (lf 53330676293663) (lf 53330676293663)) (node (lf 288263915149099052) (lf 117660629778496) (lf 288263915149099052) (lf 288263915149099052)) (node (lf 139103322218701) (lf 7231844327605877866504) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054572732) (lf 13153910852) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3154436103) (lf 109961632940104) (lf 3154436103) (lf 3154436103)) (node (lf 96716463925156082222497824) (lf 98415418540040) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8634112179769926238370) (lf 8117261024846317568014) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506487) (lf 999906875724660804) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p34030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c4c45121a2260a62888d1111225447e883896486bf0b641af511d8e821df288bd1171385446e113872d10ab1f8c41f8854a22f1eac88b511985ae0ce417a511791c616244f051158246238a889c7b1131924c649487b112614446883895ea21f3af412d8ed6a21b0da424484790b26440c1d1893d123a0e7c885491d92261eac48e510ba20e44264af87ab12d1441e19a8719059e1be40e791058e5a0ba43f8884ea207440c4e487ad1311440e3d587b1132524f649887ab127905ce1f1816c82df05bc18b8172a1a70f8c86951018e1e1dfa87fc3d7083143f6244847900fa049409183ad0b1943ae87580ee8f9b214c3e6435f87a20d7a87dc715074215ec3bf50d380fa01ec07090d2a1f30ce438a82d707420bd287bc81f107720fc41d48418f86210436750f5891211e4090858e8fe321743f8417786160c1c03e807b02da17ac0bb50f38e9a1e62878c7c30fee0c0a3f0c8530fc143be4318836a1db0c0c83b87caa1d71f34429880ca1d30e9c09450e78dce0c823e7c333044e03bc3f1883f0f9d439600f80170a02438e0ab80e2a167005c00790b2a12b1224240807d00f6008c0108017001e170484a819302d943863238320a1bf1c4c17b50dd8e460f843cc879b0dce0a1c19048938a52224a86bc465219f03e403a50bf88a22f8a857c7410ef6098c3bf47bf83d218e214cd0af053a0a64245848112961efc352891913ba1aec35e87330e5e19443258647219e435c4c690dd13a2437c0e990bea1bf0efc19681f904461f743f4c7c30fd209fa86ec021001e097c86dc1ef21b30b5c17a50d7857a223a86ac7c10fa1433e4e88479001e008c21c899d1232008400b8937058a0b0c0f681d107ae43544578075219d4356390807b0a46069c4d580a1085203d463883208f7f1efc4ee50d38b7a05da868c4572189433e02b8d8aa19b0b64391874d0ddd432e1d7812aa1933c4c12d8f928f7f42bc14c87bea18b114c7c650c388aa3dfa860c4511b49276618786ee85e70b5c17947bf853a24640fc87bf13b21484291899d00ae22ba4ecc07b00a6223c05089ab13b2267402b88af0336238a4ecc72f0e661c8429286510a5614544e189d9115e26e438e80cf21821f0c40d90690b3216842cf88fd13ca0f8c3cd50c186661f7411180c1038e42fe4b282f785ae0bda3dfc91903f20a7400b800f217e430429487bea1830a7403e8017001e430428c8523218601cc04f90c5218f049447150c5891211e403e858d0b1e048c1d783a70585430e4e18489090211e403d8da70bb2174c44780a10322066c2e0858f1bd1430648c81f9002e003c3dfc8af00ea0ccc11387e30f7e1f3c447807b014205e407780cb11fa063447150bf8a4a194429585210a2a270c4ec88af135626e438e83330982033c11387dd0fc61f0c3df881b0f9e13dc2eb80eea17b3c3412d8f6ca17709747b050b9878a42de39e835385a20d4a85ac46500e50a6614c90aea167119403a50b180f642cc05150af80f6005c00790af216201d403990b381f20292858c07b0c8542be03d84650c87028c447429985321a94244848100f60a2c48c89dd0e42190c02990af133a015c457888f0a3214a415b89c3131a02843d487af032227944f085c10e821e62857c29d0ca2195c29589d913a222bc38e81fb0666414c447883705621f0c49b87dd215b0744111464392320a743528643133a194432b852b13b22744457871d03f60ccc8298227215320dc43187dc8c871c8448c828b053a1a9424584812152192c35b89d90e3a07ec44782b7131a0cb411387dd0fc61f0c3df88370f9e190c22089b90a2214644e188af0f5e06044f080ef0e82032c3cc85bd11f942a62278017001e198435a89e5215201d40398529056e270c855c7a9131942a64f290a913861ea485550a993a211e4227800f004610e428e89ab0852368a14cc489090211e403d8023002e003c856844f21521c94106829b07a60f841ef891913ba26344f288fd0c960a6421c89d1138614a428e851100ea22bc4d589b90b92015c21485a71b9942b603d829713ba2674390852513860a64855c98d056e223a854c07b052e0a7448c89dd13b207ec390871d111e0adc4c6832d0532270c294851d0a2222bc4d589b900ae033c22084c1044e13e43ee90a790c6206a14cc7af0f5227844f283e10e821e5a14bc297062a0a62852c1c104211e162a9811285e30b5c17847818f0a1b4c3c050a385b21d1c1b250a185b20d7a20dc70d0f05105e20d8307082d427e5c58bb50f462eda84ec3d70f31426e18a841289f71c7c27d428185020c0c84cc7ed212f214c3fd486790ce1fbe41f87eea12b035c06a85c1091200aa849c07b0125424612782a6a11f0d1c832508d883a1834216508b8e161bba844c6770919421e2aa86eea10b09e404350838ab21232840c21d20ff114c83ec03b00b941ee1228072a0f30d0c20c481d8d9e207442e8842a0ef218c3fb507587a60a6a839c23700e541c60748184a0df0104043506d847e01ca835c3e30e82419a078c0f1064120ae416882aa0d3130427b50678e4616dc3cc50658e4a0814190506387ba1d341b150618962025a2c5c39b0b1604b282fc7230d6a41761068648a0b7141406d8536a0b317c43085057833604b282ac24304620c825a1c3bd077e2d0a829c5f10c7d41460ee81e10055) (ReplayFast.packedGroup 6 0x1aec156829285330cf417a4177853205dc88986ca82ef0a6436587a50f861cd40bb8343123227941eb841506d20e941d0911f126d1eee38c86f720d21cb43dd881a8d971b2c4e147c38d9605dc3e187e8901b088c18190770fb91fa6444819b11b51f0e14c87b10f8605dc43f819b11a1051e0a387d18606425c3eb47c382ee06740d3886a8e6b1b2c14c873511b61eac47447358e6a0a64365910302ee247403e819d02520da41cf83a32212441c49e473585321b2c88188f907ae05dc1a1848908f2164c0ce910d08291b2e0bb829900fa149c471819f024a160c365873513111b2e03d86cb014221e403d80a100fa048c1b4887310fa0e8c88388748f8307e44c146cb802e003c029807321620a744b286f91232262415b898303f2252a1ffc7230e821e52140c7e9109905de14c83ff050205dc36587c10f4e1e7c4c988e900fa069409287350afa25a406089ae8f831b2c19b871900fa24844f687ad0de6265c3e1851b0a0e268c4de8057019e1cb442b87c10fa203bc0bc88ed0afa04923e1c9b3018225b4476873580fa06941cf81228d9722d43cf88b882ef22bc1ff86cb0d8a24141ff86cb0d8a05dc029807b014221aa362c583034a1f0a0bbc6cb113a0ffc3658299066e1b1439a88a3050222940bb83d5082a0da41d28885101a232a452c4890902232c06088d50af6141c2e485ee8e6b05e40d2819901de032c45e46c585320cdc38c87d10f82215c36286f70e591b1636583ff0d8a1cd446a88a38b061f0a44ec2d707420ce441bc70f05e91cd636282990d960ffc2bd87350f8701f48744735a1f21f443e08857066e1c6445388ca8d8b0ffc365828105321f443e088570f961f0c40d83370e321cd439681990e321b1437886f9106e25641d09118906f141c87c88a911e225742d384f68e6b26cc39a90f90df225b2365c28107fe0a64365898d0f4e20da39ac7190e6920de44d81a311d91cd63e887c110ae1cb2365c28107fe0a6439a807d024a234403e81250d951cd62c188d10d971e9c476428187fe1cd414083bb8b06238a140c29907fe1cd403e82810b3217ac2d985b707761b2c485888502522302365c29907fe1cd414085eb0b6e16642d983bb0d9601f409288d08d971d0444e88a9106e1b2c38690fb0efe23c41b483a7074a203244ec07d114604a444e48a386d20e841d288a5220e228a41bc74100f6005c00780cb0d961c3428d90fb0efe01d41b483a7074a028443c880da20e2312365c7410e460f5c3cb86a512be0cd441b83a70742232c40682cf0df21ad436588e0906f1d0438c807d02521dfc378872d109a1f0c40d88d520d22362406c07d024a0e8446443bb8e3201ec00b800f066223f445789b91392032c0bd888f01de02843e580750f86146c40d906913550a063a08723213a1e643ca83bb07ba0f8c1f086a511fa246445780cb066e1c6403e880d0e161dfc3bd8695058620dc4bd894b05a207e415082811d16050c7b5483786d224a488388d1075a254a406c71912f6252c4e882d103f21bd449847f7824a21aa365c71903f61cb442687c30fee206c41b83030c7e1b2c27b8975078e23d23ddc86310991cd639183ff134e0f5c406895f0bda179c4bb909d0e6a1eea487c719121d1eee1ff829912f627841688919066a1c6403d88af11fa032c1e3888f122602940fc82bd060624dc3fc83750f7620141a949c980f6014c050888e934f0a644c4c9e10f5a26324c1c3350e32446a43ec8970f5a21fa3f1c83f0fc52036406893707ae0ffc43e888f122706b44a5807b056e1064184829290fb0ffc14c88af10fa06b403e90c690fb0f5c4af83370e32225c43e86f306ea1cf41e283531226200a4bbc07d00f616dc0b7495f80fa233e16c874d06cd203640683a311c5232646583370e320b3c37c88c9119e22f40fc83c5019624c618187f712271f0c487c84d0e5924160d6886a901b20341ff48a9819e032c47a480d80fa203409488e2914f1be4396480d835a223a1ffc9c3053222a4890880d07fe01f449b83a50256238a406c299101a448c45389970f622732453c299101a440c1ff87412242244c4c488a712be1c3c3bf83ad11b521464298850914f0ddc88348a187c613f42e0480d87fe0a6440688a1120a1eac453839f11d1241614c88a1123a0ffc406836922160e7c46d48f991f227343cf89c891f31eac3d289ec9153270c3d589e0914f247440683692215228614c83ff101a0da41d0911f05320ffc4068885874e2302406c24b13861eac3d2848b08f227944f087810e821a74385877e8f7b1e944f243ff8532445c23c84890b1a163c03e83ff0f7a048c40681a1111d203688989c28f7b0e9c1d7893087ff0a6439491170a6211e4244858d0b1e01f41ff812321fa0da41d391110f6222a21ffc4790912163c1ff87a51142448a1ffc07d08f212242c690f5214605e42c78719110a244c4d389cd12ee0cd437b90d311f20f1c453898905460db41ff880d0f7a214439648a788f212242c788a183422222442c7b111421b4c3a088b9132e44640d088849143229c3b988a113190be616b82f8914301f485191190342228488c8885910a030443c48a780fa428c3be870f1152068448288a1914222944c188a6920b449448280c1121d449643c887d13070dc488348a9930622a40608952a22f445c14c51238f4a)) (q (ReplayFast.packedGroup 6 0x34408e8eb8918311ac24c84a32082095424b84a1207a056c4748de50d16180446a88c1206e01ec14e89ab05520aac1388213043a025c4b28f50935712842518499207a17a423483e706de0de44d589af815e04224d5ceb7023a1e140d980ab01ca030a083c8db0932041c7ba484390861b3a4cec4991339269e00d81ec9347006c0f4499d8ec21d9481c499784e204bc47a4107820e236a49ec499094a38aa083c4a5093211ac49e81071cd2265c736493d89421264235903f132e40ea083c4a3094a126414e8497133a0fc449e8d2d1a62094c154827111ea04bc0b281071d6924f612a83f1053a105c49e499d88d63bfc781899784aa264e3b0868c820f0fc4234825305520aac0828107030607e41e280b306660c0c84c828291b7236c7b94975891e25d24c4c0e5036d25d621089750b1925ee273858c92eb13b4272897492ef080c14a436185b20d82365c54d0d9525d6246896d8cfe19f437748db91b63e5c3b08f9291eb01ec47a496989a202ac0634965801a006c4afc26b03d92576210802f08c210e24acc12f030d254e4a5901b094e405a4a5c49d093640a249ec26b165924de05780c292631e4c2e249218e8e0d8248ec4250ddd24662e7856e92270d04209490b89a215c246dcf8d11b6127c71448e389ce163a46dc49b11c6236a476c5df1f2d238e471816511c604bc476846b120a1a34755490588d2200a471c8ed11c63e5a47cc54d0b8923d604a809711e3011c05448ed9ee609547c948e388d61a3447148e980f6011c04c809091c7127c72f8fe707e601ec7f3829d092e0aa415582710426025c006801b008e376410e8f4511c30e1c16f826b03d1236e23590271fca095434648d588d61a32468c7270e461722457c47508e21f4639387230b7d06e609081b88e631cc437744b5915e126424d84b5093a11ac23385cb08ea11c446887d10bb2176c7fd902f2062348c8158d211df2056c2e285c111821e4c2808feb11aa003400d8035008e013c6ee832101f6102c0d981b7023602747578fcd015e095c34586010d1a002c02e85690396084c0638f4911b30b7c0f748d59a42348c23c8471012e0a3c35a832101f6117c3998537086219723e8c8d1115e126424d84b5093a11ac2e5847508f211c43e88ff71fea3fe47fd85df1dce056c2e285c10f26140446a8091012e02741388fb904ae1a343d782a891ab339c674800d003600d4023804f1b8e0c8407d88d51f72027420781b691ab095c346868b00ba1d843008213043a3f7479b82eb03dd234624c849f1c96398c24785d91cb51f4624784991f1d0346083810901a21f440a448c9805e01d2462c25f058123063b2825d0d1922f616e82db005522e6072818100ea22d610982aa915f124c24884991fe612642ec8ffa9153056c2e048a782aa056419048a583f6414a451c5db097d171e018843a8b87171c23e85c2913711fc24385c0912f1c8c1ee90f28f331c8c3cc487f87321d1c3be42f585b20e4417a4871805e118421d429985ae0a62434c51d03651b2e2f485928d8b191c10844818bda164a156c34507ae104a0b7cf6f02de05e4156819f112d0ab603d80a482df0ab40bc807b014a2224362816f10d205f4365887082df05bc43f86c5055a05e43aa848908f201f4240850d0b1a0492240c489090242541eb85be82df05e403e807b02de228c438487f80f605e4052886a8d8b0ab403d8179014a222443f87af1edd0ab636288a302f2179c03d80a50559144e28985c88d8b1b14438489387ae0d1420c435585a20d52362c17900f61b1436580a510fd1b2e03e807b0d951b160bc807b1ede1e8c3628977014a226a362c6c510e1218643188608d8b3dbc3d6812f02f201ec05288930d8921c60bc807b10e1228e03e807b11463a640988e3e914701f403d8133027637e2438c0a510e122862a28143020922160d2841690f3068420b4803815e04123fbc4e7086d1b2e1ea8419061605b2362c87102f621a2245c86310050eee1ef8292855b01f43fb419f855a05dc245847900fa1b144c6819f0a3a1c342bd89dd0f4e27943a0877f0ef6238c1d7869d077617ac09243bb8c9e1b2a0cfc2ad077626ac156807d11c60494095819f075a22bc06089648d8b1b14471485787a6221239ac6190ddd1b2e3a087230916120443c42ad855a1cd42408177055a215c39087030ca6008c24580210cb217fc03d86cb0d760f841018293056a223a442c20305660a4a156c2ad074e238a43ec0f900e11f0e16786f90f8520de07c81b29037138437747e987aa10623e1c71906564412365c7410f2e27643a0848909020ffc4508796855b05dc15682d7067620da321c6e50efd0ab603e90a302ee122c244848108f201ec0118021003e003c3e187e90cb6196421b82ad0c86270c4b2897b135626744e886cb0852206c49b837103aa3cc2156c7030e42194c3a0877d055a133c27e88798f320ffc439c3e10d75206e15c864304cd1fa60bb88570682008400789dd0f7a0f5c20982b90fd2206c0f848579386444c4ee47e980fa428c3f4881b82ee122c24089c313ba1ec43de898d0e461d041a083d70f2e104c159864f0d751fa64b2897b13a224dc0ea83711e1d1f0e03e88e30b1204aa3dec7bd13851cd64e186cba1562792321c07b047e08e432142ad8e46194c32c85ff0d3a1bbc18783110f2e) (ReplayFast.packedGroup 6 0x5640aa88a720aa103c164516189261a644d1c7730eda15444d186eea2bf18ec224515d8926189430c85510b26163c3b6881aa2b70f6441f51598cee098434e5157828602123ffc4d9018919d639c87ff0ce9455604c804708c621f28a9c6272155454626c8842a29f003421c514d87ce06da8a5c0310c6a10f28a4d093031a025a3cec3dd0e9a1e7239ac6250e69451e30888330ff920ee238847f0d391fe641d87f8a28b02440268320a287117c21c51418956444289fc6770d3944f625785c4a27744ac89cc67b0cf244de27184eb0ddd44d629f8108a26714ec2b640f181ee03c2898c62903d944be314869ca25b1c343bf512b8922189c34e5129847e01ba893c83f0901449638884ee837f180c0df51238d0a15c2890c6e90c71420e2569082a23f1d7c346498987ce262288dc4531085445e07c8076a22718bc8555111806e4212886c26d059518760e1861ca21717ac2e048018e5e25b2367c6cf043e2002884c2450591202e20088051015441636085c3220718ec87ec4f1089943ee13880968c6f11b42b746238c4618dc37744f389b210ba262c4d509e602c426250f988be10d2004c53f0012041287ac4d10ad90026004846ea1e714fc4d748098d9e20241a94fe7880e3f9a874c09d051a424a872d0550591434e2a28802a18f00dc042461d8c3a42c632285fea0d3027414684b10129416e0e6800aa0a708fc03a41bf837e1fe24a9c74d07ba0d824a5c27920dd24f60008084926319ac13c86aa924317a42a684ad0b89229611782410641218e01b808690bb06fc3fe48538e4e416a425c49913c921262568930908f1c7445248458e3a414a320c71d0c8118fe38e863e90871074215442f883a10ba216c41d08590d5e168835689ef1c7c27b472b8e3e41a238cc7190e551cb638c872c89f31c7c27c478b8e361e2a3c6c71b0f19113620f844c888b107c222444b883e112a224c41f08910ba616782e8888f107c223483f85b2248241ec80f12a520b6257893c901f12644a54809901e20223f3c80f0fcd1f4e40787d28fff214c3ff47db90a61f6a3e2c8530f891fee41687fa8f9320b43e44821905a208240cc82d103106fe41f81be808b20fc0224833907e20ca418c85d1085209642e8830900b2174402454b90c6152a3eac8630fa91b3e42586ce9047212436747ff908a1b3a3fec8470d9d19d641e86748a97208c2a547fb904a152a181c7ff06051fe63fe83028fb71fec18147c78ff20c0a0dfc7db037d01163e380448f8b1f1402247c98f920112837c4a520dd42ae017843890e3108443845c78842171a854c0f321c94276391909c8f0b01f43c2411580fa0452088c07d0221045e03e8116823301f408c408f80f6023a830c07b20c1025e03d80968f2b1c8c3ca436785b20d9a1b2c2d906c91e76391879c8f2f1c8c3cb411380fa044a267c423099d10de21084368f371c8c3cd40bb85ba02ea82ec72520b9192639286488bff10942ff4435884210d221ec421087910ee210843a8873108421c41c585b6071204ac07b0129024603d80908a0b1c9c282509988424262049c4b101254266018848f09da18dc21e49c38bda238a2a8c5511385238e24788e2a12f11c423e858ea12b027403d814f0f0a06d400c80b5080e103c047908f850a0c8283bc61b0c561bba831c7890d5522a6257854d0bd222a20e4c1c901853fe62588feb851a1aea7f3c40f1d1501e604f846500f13f36020841f00b601740428087088e033c1e581f910193a2e0248e8a9e1f101c14582c89d33084c31d86609d17012c190480d80ba016c199880c9bf312b42a685e90b8134b6854822299d3114425d49ed89e2039429749e588aa12ea4f0c5d30979276612d8f0e80f303e4122807780ee003403c49d18e161df24e6c421091e139c018843683e708f419041eb83e6004c0f5409380f6013c14780929393057c19049c38a9e1bba4a9c9530942128c81e49bd848e0c82400c303101e20024dcc5370cce423c32e45f98cce19942fc864893671c0c3be49ab805a08fc0f947f78842123c231802f0fed24f603d855902ca24f24d1c4230919267621080310871259616c906292bf262c4cc87a5132124f608980190121248e3a5879891c309ac59e48db920624ac150892287d317742b7436385b20d8a068c8db093203447ba41078c5e07ba068c8db127a041c46d84a1093203440ad8f9a81a3125c08388e911b612641f480d11bc6125c474846b08cf264c6f340d191b6041c068846709320fa403d829d092e257c81a82a9055609c4109821d012e3d3c006801b11c21d8c821495f91b6041c068846709320fa44ce88d4918300344d1446789320fa42508467207623543b0903e88cf126446083e900f60a7424b84670bd2153446889651a5e0aa415582710426087404b8f4f001a006c470875512ea4004229842d0c02257a4b2c49907d2235401d849907d201ec14e849708ce1d543b08d3f12ea4014229842d00ba0aa48408601042609c47a98965012d034646d810700f6230424c83e9092e23a406883f3135623547ce49ab893226ac3b290429357126481c40d187e612640688de687d309547ce40d187e6128424c903f00760fa41f783f302f212942508499092e11a423385e90a9a23448218d411a7a34fc46a875506de25d480284530856017426882190b22))) (q (q (ReplayFast.packedGroup 6 0x26c93d824514d20fd477f8e0b093e2992537c42909712996532866694d33dd47248a67893e12f23e0c29d0b960f9c94382b7057e07ac3e08f751c924a4c24f8a65889e12e23e0c5cb0f820b947638e1f030e179c09d8f588f832ae454987c115592986386870f035249dc3b9870b0eee1c0c2f685830afe29845978435089e172c5328a691fda378c7a780e905ca299a535c0e9031529a62e584be94cb12fc77f4a618b9629846c38eed0bce3bfc9508f0894c3172c5658a6b14de29cc5308fdf0852179c7ba929f1fdd2986533832b07ea0b945348417056e0afc14e8a6514c207e4917885504452b2e2e580e90bce378c6f782e1893612f20d4c57f0b0649dc38787730e1a1c2c3bb87030de206a494b92951b8a3f7c1fa852725262acc5678acb05ca0b8491792910c2d4a4e20b82bf0ccd371638187770e161dcc93b9293252a172c2f3929d07ea3dd46e28fef2543115c94fc49b09714a76072818aa5370afc20b4ac9958e2b242148acaa5330d0c20a529583524a5477f52978a4e10d294ac1a90b9612f424d85e71e114a4e03580690ccd4a46412884ea51f115c25c528d801a46a2945c49d09754a26247843ca50f0af420b5285804a07ba941c36d14614a06247802f087949fe252924aa4fb27c44fc80c1140149ee5348ab301822b2293cc49f097149de3b98faea4eb123c21a52738b6e49c61f1879aa4df188c597526d946e292c1b58a42965f00c421e4b27953a2a6c1b58a9e9643097412c8f1a962b2c545978b1d06d62c9a58acb1516420dcc58b4b1586de0de458a40d581b20354015526b8c32154279ac03300551b0639287230d813c8612e825b1e413cb679a8fb704b23cb279ac253049e3cd2041c037010549a643088268e333ffc0a18e4c8df31be438c5267893212ea932c48708fa498e39287230d6d498601b805ca4bf3a2c03a525d80220034071525b8cd612742375259897e1a2c22786010875495e12b868ca4ab04bc2e05253908612e426885cb0b21165e02084488b23164423a8596a4a301c403982032391493e20682c6a49b04743c2524b8082111a924c55902a61702923c53f1005491625888e8a48711448ff52418076111a351c4b121251a6e34d84770d45260e02b8982a47f156408a523d805622f41038320a477032c0be80ee8e871d0c3a2848ca473003400d81f0a46f0a440ac8094a46b114425c52338842123c24652318e821dea917c6f90e59106e0d2839f08291006386841b092213ba1e0c3c1080148b61d68298a457127c25d52298cee1a7a913c7410f31246629d891880bf423402f842ca44b1534256848ca443173425b4da19eea48846d0489b8f122eb2423c4cf22f51fce2ef84b889bb226c2df83e30f2d017e01d805b00ba112419988468073107407491830856000401c84dd0186017c216832703a60ba411187e38fc61fca911c2230fbf1f7c308522190963dca90fc09d02b606da90ec5d91ef9425608e9094a43715347da5219890e1a7290bc11d0aa6163a90ac27120dd1f7e41287dea4271384274917ca423154c08b520f81f603cc190520d8a7e15b2905c7210cbd45ee351869d0e8645ea904c23904c20b2a903c627227d4816257815b0121480e018862f0879480633d867909da139437751ff8bb612e28fec03b23053f9641f81189dc7127c7714fb5895e1702771c499093612747718fe91f6a39147f291fb82b641a289ec15b227947e6254813b011147de00c8074a3eb15640ba48d98c0223628f9c0df00a147c633b86bc83cf1c4c0f351bd84e246f21b1c74706c5474612891d0a3df423c8f6c169012147ae2ab85550c3d47a6306842ea3cf01042528084a3cb084c8f1c46500ed079e0f382f2a2a7118c8a951e184f202228c5c1172316044a8efc23f03dd42162559084a3bb1d7c2ee85728e330cac38c51db86360a528ecc03b08a6460a8ebc74d07ba1e5a8eac12f030918c630081d88c3f187c31886eea3a700dc8c145fd841217f40e251d18c1a47328e7c5e70b194736335868aa397039403a49bd846626f28e4c0fd01ea0c828e3c4a708dd423e048908f2125471601280ab03de0b7c06151c3851e0a4419051c182d205ac190508f87be423a839c02d008e026c83951bf8ba244ca8dec12f012d46ee21b84390c3644da8dcc3210e66199a8dbc62f0b8d46d609990d28393072400551b38892112c25084f6a36312c404851af809a013c19051878922461a4e4c163139134b640c8822908f07ec6968846a35b1c2439982f2a357254c08c51a9803607ba8d3d0f1234b1f7411351a392da420a8d0c12f0109467e2549198a33b04c4482c9050109466e05780c4a33304ec042519780fa124c33b84ad210610948b0519589fa133a8c9c041094a46460988084a31f139c21b518d8cee420e03e9082a3170f6c41f518981d227c28c3c63522b1461601b805aa30703a402d505ba0b6031a8a9c49122a544a60169128a303056c25788e8a2ff02642588093114e23a2874c4b121d145f633d917b8cf21bba8bcc71305f1228605788a0a2ef1124138863b0d7515ae3aa856aa2eb1544377867b091945ce03d84b122cf19dc3149166a2e31084248848ca2df084c02e499d892226728b6c4a922ad45ae01281ec933b18d44ce5169843a41f28b3c61d22c145962ad86eea2c70274834828d0126) (ReplayFast.packedGroup 6 0x30e42c28c34a6a7301c1468cb9194a12745e8935188ae12ea9a6d34d0d3e1de49a5534d89264d2e65c8be1994a127420e932517c2115c01d91ff1a112f8624e8ce917c1418e249877902421b2a606c4a720c52d4e16882cf08e211fc34f912f107e4b645a94c07a6724d2c6568c0726724d2c9a692d118194d2e9a68cad0136124c168824526960b1433d828906c2290a9a7c45124cd4d366569339268600d49a68c08980f4564603534d8ef2124c34f867b08fe2efc04d909301220f7c16682d1048a0b2c204908f02be0d9c521534b8d3e026c16882cf048a44bc16282cb05124b6441f8a2ea6934ce460452d185a20b3c12c933b070a495630087550d35490e12e9254a377117c8dd43c182f60f022c2c499248510062c28400898b107c262515984c24562925c4a524951bd637a872c9e43095c79050bb84ae42ea4ecc25d13b1106e19c841aa25f0984897419387aa064a94ac02d25291cfe1e192d08b2f12942cb43c987921cfa917c32b245d48de2589236a32b15548ca5347895e05ac1f08096a5b30e8496c522d8e1e48b230ec67d0c394d1623f869ea6871074992488b8926222a9a0c09f081a0b2a99fd0d903d54cf612c8c64a6734ce464e515989260914016862922b24c2e0f681c103861194985533b84b24c7299cc41d05aa0b4c020800aa66f172c25e4cada64232b299ac4d1070a1d542ca533385aa0b3c06345af8bae1e242d7533187fa0aa2997c77926254cb6127931ca65708fc03b53298cd61aa2993c25b26394c661299318a26b0b541689134a64b0b54169800a90e721cc35b53238a9a17a42c7532185aa0b3c26c80c6a63f1d54348531d85a60b3c0ec531b85aa0b3c07480c2a6330b4416783f106fd4c5e16a82cf01854c5624c84551c15473e2a691cea627154c08f8594a623046c1ac815102214c3e0a985590236044a87ec63b21fa1702986c27921214c2e3248660a613472403a487d808e026443e530782b226f283dc02f08c641ea982c267227d4c0e1e581f901962032980c57509194bfe24d9220a5fb134442152e589364b9297dc037233d4be629d856e8ed3210442d8768923b108c48e52f79082216a97ac0e923354bce20f853b094211ba978c6bb0d720f8c33f9066a5df180421a52eda25a10d2975c553023a270a974c6271d8d4b9e3138434a29712448a552e58baa12e2925c453249516ae2e8853b0b554b8e0968114a5c312a404251c78a76471a96fc04701361a8a0c9c19325311afe1cc915a8d731afc23f86b8a5bb14042e052db8e7a1da2223c5a1088d43ae38a82988783032c19790eb0781088e0fc8222a5b30ce4179c70f05e54b5e2458354a5ab096c78a52d387c21e6a968c7a3259f1cdc3c552cd87b21af286ac30321aa48ea965c49f218d1fc63f882e893bb113c421473f8e7e1e2a3dec7bd13b9078e19d871303c60bda964c0cb01dd4b1e300842ca58b0f5420a50eda1da03ba961c0af018d4b0619f90d8819b03349604f09894a3c223f6c7db0fda09fa960c0cb016611a404252bf90c21f72445c7790d3d22264458889005549461ef9250a57b0d1c19052bb8746105a95cc3f30ec61ed295bc5cb0b894ad6153832d05513f7e1298fdea5671ddc37752b1843a093c15552af8bb212f2082c5dd07fa29aa059c0b301960412956c5db09794a7e1f9929ea5570c6c12452a9867a0bc288bc09f222d04d601e813501094a9e07281b28d470a3435149a7801a269a952c4a31c154a8e0ac9054a543229c047529f8ec60e0a94ec40d03714a5e05a814d02254a5611581c103d118ce31986210ddd4a4e04b819721254a462e682e0896b12ec25a84bea503127424d900aa43311d490c5277805e10ea92ac76522ef19ac34650f983f63fde2f886409fdf0e943c04fed893a12f2734c4a51cd13ede3358673228d3c260209177010d3bb60f681eb03863b9617786ee9dbf115c4214ec788be139c93a4e698082492c04284f124a9392604e8289050a483c45381b69c1700ec2244dc58eaa1a22597c5510b192b3e2358acb84b61a2a564c25711a92ae690781b694e718a434d49b98172133a429c00f086d1fce82a83210e571024161444781a61caa0d4c4171591036e034834701fd01ae0b28118807306a493b87730e1a1c2c38180db007201ac3f98a731fee126401d844700b613c407285308fe729cc800406b80d6378c940900080d726e404f809b2502394c24f87f31dd900e606d81a90ee61c34381803900d6214c4dcc4bb09323762429c09b0976127c24c8e5e80d726e455c8de3013601ac73488530a5926e64dc8ab99bc6026c7348041203126e66f1809b0a6239a4429c4f12032129422340398ee63e7401c80db24ee1dcc42989b90976126477a49b987ea03a42ef818a90a7036c04e87732456212c72f403981b61dcc3bb8fed00723b9404e922b1c9100e614e803881b71c0c385870d0352113c36a86d90dae14dc29680db10a615344dc865d15720c540ae88490c912ae629b852d01b626e4333830700d203fa549c2e5049a2a6a489c2bf122529ce24790f894d300ec229805a94cb08e40f54855844621543964a61885212fa3e0c3d5253106a693b870f0ee61c3438587770e061bc42c181a914c217b43e0841724f629a453283f31dbd29a677283fd1f6d29961fa927a8f83014c2e5809b0f82)) (q (ReplayFast.packedGroup 6 0x46291ad1d11f3d482e2ef8ddca3df2fa42298d02a3db3e348bac4531b4d42964e48647214945be7a68e85236a3b0a8b5c29102d641828b2c4af22ca23d4148828f2391459611f804702d6023479a91c8a28b0ff42eb8186a14b272404690a483e708b40f9512788a242b622b8da49ef719ac7f68f7b0d55412e05a81189ef71e1c95b4f358c8e4292785c4d9237d3b7e2a9811484a31834128868a9ad7354c2c787770aa1354e2c9859109d215426a6ced11b4e352e8fe8f8c99cb1774670c3f5030d336e03d8047005a22f2669d03f236a3ae2663c289012a0f541634cbd83d622741654cb1802245aa656c2d705b607c264ac03522de269a647cdab236a35aa632c2591e29318e02691ec98bf14fc2b74c5982ca313e830801902313136391872702b61722623c475090e1a7a61fc04f211d30e61448094986b053c08a4a6f84c218a411c82cd03d60b5c5374c2f829e154c08e8785022a0064614912697f32fe478e4c29813a0a240ac808e984f127424c8dda981317342ec8df097f309647bd4a6f813a20ec537828505121fcc5ddc40f04860b2a537c09d21260254162804d25452986131885f8ef21a6a41ac5b70b7a14c23e4c5cd0bb23c2a3e2c26311151d9e24991748d9b124c34c84870b191b2e23893448d93128c92046c789360c062a2846e846b08d452042ff893a126481142fd8a7e14ec75942fb895e011c04d91ee859f15bc2b9846914dd04262ed8108844f0b7416c8116821317542ef904a808b1b2c11380450496042442f8c948213011412582d5195a124c2b0933906021b2417e86c705a20b3c3418c0902f232541c2837f07e61d9c42d87d505f630a408481030a8a052217dc11d17f1089e022824b0d960b441678c950f8a1b2c6478c95194a0114130824b195a124c6328227263a121c3008698844f011412582cf195a0b443e2804504961f24632931d083a0b4c16a800b26720c0417d82ff0d8e1b341678683044e1344249858d0b9629823e4c261191d089e4218edf085e11443e487e5106a089c0eb86108d9732b45dd87790926048436582d1194a32c46178c290a8a26ba5ddccad0ef2011424982d505a20b3c6528c47185e30a45dd810908d2309c92984b907520e5c1d1817f16a130be98984d11086309e2288c9c9813311c98c8c94980f12bc0b280910562025a5fcc5530901011699c804518112f4608e814f0f0a10fe00c809080df08ec03740df8aba4592022c0450c0210fc06f8c8e887f4cb43148c64808b329406f8bf9180e0114647849305a210fc64a8253184e1a8433b867b19720d949458a1d08ae02645e84c2784a6217e16882cf0f8b1d541c2443f81be301c0228c8f09260b44167811d0aa610fc1299335266510fe6038553008a04745fc84930bda163c268884308a23382022cc0717f2037c0228ccd1eea4c6462c40458ac2037c99c830105aa1b2417f86c705a20b4c1678683083a10fc0228c2f04a6002c98c8c2702120dfc1c2846907e61d9c25d8ce910be115c3e24c2f85aa0b44617810908d233a4670404581be10fc16882cf02020114129931906fe0fcc6314045a6720c0417f82fd083a313c992931b008a3df221fcc4d083a4c9466d8cc70bbe499c21f923485c317541704c0797f2037c603932119ca094c16882cf06fe0fcc6a64bf997f232b4249877902421a842438480980f4c846694bf9995a124c3bc86a1194a19dc5fc8c47197230a45dd9317093a05f425e4bf98ef2124c98984d126651f6623a84870d4101162ef83fd097e12f40c384510936052c02287d897c3124c3bc859481bf037c9a44bc38e1e43625dfc4af02b602525dec015005207a25ddc2d505a2040a5a9c4af012d290617581ea942b11ec01547f3914e45123efc4e10b290ee639380e106410e061d9810b07710b36392920a81bf037c1c0829d05f60bfc36386cd05a21a0c16680df07020b5416882d3083a325499e8a1d001600d43ef82c721260f445a947df851220fc632869b0c024cea166c1c70c5208e434d82c5051220fc50e8a1514821f7c85640df87022f8406f82cd025e30e45dd42cd87022f8406f82cd177e0b14163808f0462100c206804d177a1fca5dfc38117c2037c1668c07084e0a141448c47177e10341658be100f64154026809108e211ec23f869f0d3a1dd43b786190dde071405b8f3497770b345dd82c5058e100c2068bbd18be415489a815f184d2eee1668289188e10340aa814f059641545dd913517852f86314920904721a6c1d081ea81bf0e0403d8c07059a109c06f84930ef2222c34d847f090a121c33d86790c4a4d0c01a909301220a1409781c5187e2efc2ca86ef09923cd206fc2cd0702037c603841d17c24c9401a809108fe4d325f0c2cd07022f8406fc28d096219dc93186a30d7a0b1404a80df07c641521c0c09d188e2fe461a86290d361d5416882cf192a32f41fa8380988b0ce49624c3597f232549688c6497f302746239353180e30d45fc934b111611fc04b803526852fe60978bf91873124c3bc888b0d36121c3008c39187f0b54168811f020630a261cc59509a210ba5fccc3517c3301c09782d505a2040c5f08bf91a6a352c622845702ca4bfc6a94c35a6a6107425886771ff2498c35e8647111630d48308035264930d6166812f07c630d40af87f2986b0b541688103187e) (q (ReplayFast.packedGroup 6 0x16960728661238a01ec1fb864920ba070450a43f7884a070c0154189808e0bfc8298ec104ae04de7a28599107a107430686090c063d4479f8c7918fa19ac9a185430a8220c409b91451ea504f612882ff027a04bc0728fa10bae0ff40c4413d825e094462b8257008e0bfc829813d07ee47348a2904487ef166441e812f083a183430486031ea23cfc63c8c7d2686150c2a088311ea6213c2eb83fd0f121edc0c483370e5904f61288c5705fe011c829813d085e04bc2cc8427228a334c0b1815f1ea632ac1fb8d3f13790fde0af804720a604bc232807500ee004c04686c507ee1ccc69f89c887ef134412b85370a66172c2788505030a1b5c37480c10c7207643318003203a18ec567844c827b04bc8a28d18826f04f409b85a50b3a1aac13a87c707ee03ac0c5425198ae014c17f82511d823cac65084af11ea09c491a863c9e570bfc62b82511e563b047978f9a942b285447a4f2f84ae12bc47a8f2f224f18047a2d1cd1f3d3cbe11f802d01ea1194023807b0cc21c94106905d0dd21bac21281c3239200ac0f681ef07b202ec13583a9247d346e0238d1a9e57095c023805320a63b0465084af11ea09c4998863d23a2411231ecf510c7a3cfa760c04704ae346e830827126623e8268cc60d1ea5094617f825101ca04bc0c183fd1f41328681e91d11e99094662b82ff04a23e6a39fcc7b18fe26f2128c165008e414c0978f151d22200c23682508c7b095c33584a323a21aac92b92b505521aa4153873f0c7a4afc1124c9d85d60c82339c8031d49150e339854308dd32562a9811898af0bfc7ce48ed8a0249722cdc66b0b36496a17fc2ff08a223b47b2478b8e1618e22f1c78b24d2178a2cdc59b1fd930b6175834c91db0bfc227845111da42b49bf809901f201dc10980f90132011c6168257054e09c4849808f092e12c40ac8155097a172c12393551a3a474463b4c2d842602640238f451a2e34648488233048e09c49504997893a4ca2476c8ed224e0bfa2cdc59b0d4d23b617f84511d9e23b417f845105c23e42476cc9505fe11444cb860d159e12f476782ff08a223b24cbcc9505fe11442278997185a3b047a393391fd930b617f84511d9e0bfc2278451192a265c616849d1f2930b6023905301ca0bfc2278451192a265c2cc92ad04ae114420e8f95193a3284335925724b6473437d873b0852180c06287fb816202bc3fd499784ae3c4c257804720a603949c5899718ae3154616499787fa4c744cb82a8992b0bfc2288f92985b011c836916520a50bfe61682ff10963d9217fc2ff185a367a649c49900bd30b6616908d1086134493384bb097e2b242e587550ad2325464980d11a3e3d02649c2ff192a30b425f9267211a324c99c933a992b30b425f8257108612ec56485690eaa172c933928b09a210b430082ff1a3632540688d1f2045325624d87550b96034468f8dd5203e056c81287af05520aac138821320c2003400d8035192a07bc02d839d07524a9a68fc1210b21346e61682ff015212fc12b884309762b242b4926709a210b43008497192611a406887550b963ca42c88d1f023e084c68d803500b93ca67788e818bbe409268fc7550b96164408f8d1b001a006c9908c949a370244849812f04e20aa43d788031d5d324e9058d80985b0bfc9b38dac8d8f0ce419042ffa252346c17f8d1f192603e404c846500ee091c119887d0022460421386c7025e05640aa814f185a335e9aa89bd077217b436886df0e4213bc2994c2d99ae434c61646c7a11a10747978f2b0cd64544794924d0d8e3a02649cd1b05fe03e404c846500ee091c6488c9322fd44a67b68d1b85fe03e404c80471a36095c25d8497212609c48f282a69a37346c17f4d1fa2520bfa68dc09922523c6c134931685ff0bfc9a78f6485ff4e24846842d1086182430184d12516499c25d84bf08d22b2406885cb0eaa15a41b4938d1dee346c68f82ff0bbe164408f8ead09ae26bc96d873d25ed4e3624d938d26723b029c6c465008e41b4829938d0bbe315c7798c5522c94e36815938b808e414c232906d1a42348c8b25389a4ce3e4a9c3c5df097d41b6016906ca70b1ccc29a4f1b849e3c6a9c1d26511a14e060978802a6ff00b443e537d8cd64dee2538300a6f317a49bbc54d10914dd6257815b012d4dce45484f10d914dc644e81b2a6df1ad432f536d8a3206da9b5c53f26d313642b6536790963e4a9b2c7270e46170a9b1c75509a216429b0c46510f94d7e4de80f100ed4d762ec84be8e630c840f987310cbd4d6e920844909e218ec29887210e5e1ccc2a88321099e25b443953598e660c827dbc6711f6d03de0a7924c80df00b407b806ea6af0f4c2095355846611944de83b926a71c8429a51298132011c07c9128a69b0f4c14a493781d20b9449b534b8eaa16429a4c34301fd4d1632286b6a68719ac251846e90470f5c3cd47fb8ff6208a99ec4fd0ddd0d963a78364a67742344258ec0a673177c7a45335838617fa999c5d51f5543be1fe87890f69309e61384baa0b302f4005482fa0b22114877882ea65b19ac7cf5321875207ba829c02d08ca414a8edc31723b54c761fe85df03114c6616b82db03dd4c5e2328a20a6131194333423b847608ac19052d188ca4c2295bc3d905294a8e01281e8a4a72f945f684531a0d2f9622b845117c910fe2578165087e) (ReplayFast.packedGroup 6 0x126c25b50c180be2b3c11c824b20b21a9441e915100be092c82c825d013a430425b8f991eea329c655907ca18302747d18cb3196a3ddc83ec5ed081a231494e80fb1c91416604e920502b617ac2578bbf001a006c0279365051207a416b8ee3a41e1fcc68fc40f243d2b3e8468ace990b41f47cf4acf80be347c5678d41190a4302567cd1f00f2017c20e825b159e19ac77191c71e313b8e12d809d240a056c2f58bbf009e4d9414489d9081a431268fd08d1a3e017c642d0591e8a321268fcee3211a4302567c05f04b62b3c7a88f471096347a860cf5124ce3d1a771c05f083a19ac860842d0c1a3b8c7a2910d9e9631ec63f85ed212a4dec74250c180f2017c04e920502b617ac5df804f26ca0a24860842d0c1a43141578a28a18b06dc9078c7b179a212c63b50c184b63c5c6c593731e25231620688c4a0fb32ac6539162a0b331fc63d9162990b02741468bbf190632148b14f45893612ea771d28b1e9912de2e984b6959f092c04e828d159e0b1a6abc60d0d153536254846e9a831d7c8bb4d3f84be0b0a69ec0791b49119e33584671ee9347e03c8d9a9a3718e4331405f80be346c03c90c11b4d346e868805e997319ac20e91c699271b943bd4c8b80f2362a644cd1b04b6115c78a4c7d89a21d5447a4c798cd61a22567c40d13b120c639186b88107176462f405f9062020c02f884b1c5120c602f8e2a8107017c418809f1ab5017e02f922b0105017e91582391062017c12e824b013e3dd42068acf05850e561ca8116959f369c1388863094a3e32041d08d1e29017e846805f010620367608e188107017c418809f053a020c6498179097612fc46a87af0ec22034206825f1659203614e8ee2810738ac02fc831211a027c14e80832456364c63c8c7d101a017c79f40839062027c6448239085a180412f81eb2456020c56748f58bda347a041d18501ca103442184d1058609c4041906f025e23d48a8901491eb17b447a4c899062027c846829d159e00dc8c2805d1912322c69e849f2516218c0428cb91aae4c0a645c29d0d4a017c7cb4c899062027c567922b1eea1d846a0922b053a1a947a24acfa456369a418c83104b634fc7958d3f106208e412e8cd324563dd2418d0591a7e20c414e80791a9a127c8468d9d1916322401b918500ba218c9818084906334fc82c8079245641f47ba840d218a17b45678830a18b45448468f4aa0fb48ac34183690ec241f41f3910d042642349308d92a0fb0e1c421908d018246146c95059a0b201e40e38d3f053a41f49158d3ca0fb416411c8cd31a7e48ac7ba87612456350282cc6a500f234fc14e922b1b4e3d1602f8f8c9e5f19ac4c94d3f9c5634fc8468ec1a4ce385a69fcec1047201e40bc8cd31c560a746498d3f1e5d324e6b48e7d0d4a324c7314e7da51639f2797cee309753cae9158f149d8308e412e8cd31c4935368468f5280bf129402f4d41a65a1a3269ecde71a7a3504406904499a710346694d3f89761d8446a480d895600dc0428087101a016a567c03700b601740728213159d346e12d8d8a81bf037c08c4d1980f2356a66bc0791ac1334e12f82ca9943159c2374c578c5a1c3c0f54acf836e0b2409782710105203606583cb04f6203240dc4e910352ab6099914487d31d7c1f44a15a5fa163238dc71b0e3a1a9a42ec553023e164a418d08d1b25180e31d86628603174497c42ff84e24242037c047013201bc8bf42d38ab2316209bc2ff026e3d9a128c11d1dbd06ee1e8838f107d04de17f8f8d18ae0944229842d0c06182483f82191086420409b841d037600ec335934324ae4a94261873b0e3a16940f2c2d310b906ee17f8f9e826f04dc17f82511f1a420478a4191823a154c61a413d8e660d3209bc13705fe06446d3813d05fe431402780350036003417f842d108601748a8805b0c021344109830101ca269c0f7826b07520e740d985ed1f31064609b82ff0322084c6d3907f1f19064617f8251218a064462b8843085a1804128813d05fe10748a88f8d051e134412b803b00b6169407281bb03ca3e6401d861d096217b44188cb103d60b5c47a80d124824d6c27880e291eb04849b88d1e906309ac0908d1f0f8f0e940d941e58076187414784b1025e056c0aa814f011a0c0400887c70bda20c416b81e526b627dc09080d0906307ac93e812104d51f1e75890d320650c060f681ef060209ac16b85ed106106461288f350962424c09e8097032206540a7812f26ea45249498c5704ae210c268842d0c020bfc20e91510f8e00ec83e805b0b4a03040dd88f5142a07941804a1595320a8454f48f5955a0a8493d430183da07bc180826b05ae20c61758d27114d1f1e75290d3202d169682c805a860307b40f7826b0756347a128c2ff026e369a09ec13d05fe04dc8f6418989420c0209ec2ff1a9a04de09b80f90132460402382ff084e315c232906d10fa01dc008821304a220f409e815902aa062439f91d11a6d04f612b9181083a23a42d2866b08de4744650853b027a03dc7a545a59ea218340ed842f09e6134481b85ed05ca425c0908f7484a3026407c846500ee109c258923711d205546538189848e08cc23280f919ad04f67a8937d1d0904de09b82ff1da104de62b825705fe094409e8d1b026e0bfc62b825704a204f40c48d1b08ca011c016823f224e169231ec3fd0315))))) (q (q (q (ReplayFast.packedGroup 6 0x1b342c787550246309c4068c859c3239b470382e51909203642184d10d9a1d54330863b059a347c40685df1c42398c172849908920e1c000818101852036584880c9a3f30148cb928b1c19309e7ba8e031c263df45c8c5df1613199c5848b91235a074c5b1420ba47a082c190442ba2a238b20e5ce2504b2384202ac0551b4e072c21688430402107414e8f5e839738ac02ad22b184e356c21582cf1a3e210c216907d083a389476082e500aa000c0e5805c9d830b3c1308ec080ab16940eb800100aa030a68fc4931a3d41f62168601059e098c42f922b184d3d7e37f907c984f43148a8917a88570b3c8c28201053a309c2158da6984f0b3c8c29151184e3d7c6d4442b883a10aa613c24b059e124c7af842d0c0244fc6134cbd847218a465e8a72a30b38ac8a88e2d0926092c68fc42d0c0244fc68f517b9096396a14dc309053545be9638a60a1ef4654377508f83d632c490c839489a71bfc2698fb6859f08047ce922b059d41f68c2803724c20ccc2d281f7839607da7afc201083a0a74215c42d08561bfc01b9261230a16940e880ed03ed3cae33085210cbd0a6e183829a9bd31c0c3bf4c09981237a42e98dec9e53091413193409e3f098c34d877522f53b263b189189c8f174c73a4e339eea380c9728e469c0b304c60a86ee9bb7127473b41f783ee17d49114d1fa51638ca591c7630ae5211e90c884695431de424986a0888f196434d43999b5217646d842cf840238c2114c13b23cd080665a8399237208a410091511f310806114805f16462a843528447085a210c1678d1f24f208047944d1f888e08a45919387085a0b3c73a4229996a0914114842d0c02347c23286610c76165c7c64d1f9c5608a655086a5088e10b44219387045249e41008f96908b059c424422987322a84223938725ca32d4122842d0c020b3401693190c3a08a423286610cce18ec32387330e5e39e473190d90aa212b42f3849903de111400d84f125a21e4c2df444780be48ac68f42018b2e49fc8f3906f0402211487b84469a3f499c7024aa1a456347c5504b238452017c591922b1c052cd6921903896570f5c35e4b23a70e3df2550c05f251648ac7064399a11a32d4114839916463c7c96f8aa09647376c65a8f1f25be423494593871ebd2a867a88f751e5e3d4a406c4b924f2126470b4287850e3caa1ccc9d9045332d411491b9085a18344068b23196a091411480470136017c63d8c7f22a23d2c42184d108ca01dc03980fd01ea004484782fb08e211f48b7811f022e0e64989480d8c1a017c65a880d04522c8c122809b18f631fc8a88f4b08ca01dc55080fd023e0bec8b74b23964632d411492df25164e1c9339030964732d411491b9196a08a496f805f211a3b249458ec284533c7c12f8cb5046e071c406836900a60a742168601134e07ac16f846520a62c0455080e5073e0eb41c980c316562cd459180af065a1cf41de907d0451449e39287210cc93c7e8468f15211a449c9c38f1ea24f017c8468e0124563b0a406d127196a20348dcc46520e5459616b82db03d144a625781650121449e12d8cb5101a4b7c78e928b1e29443609791e6901b203465a8237005a092c886922b1956329c8a8842d1f3218044d381ed03d632c482981c103860b7c17780e525a2154406180af1d22047c1ac8116a21b38ac9338e289e570a2c190480d901a096c795480d84b6203279ac04d07aa3cd2862d1511ac5430605c86eea12b4154162507da5ae1f7279ac2cd1e69416620482c89e8b41548dc4f3583de1b1e16b86c6859f176c3b282ce9cfb127c8c290c702fa49e26a5c25f023e32c43c24cb59cfa369c65a8e7d1a9532d665a8e7d9cfa4d3c6d24ee3809e3cd273ece7d10964e1c7cb4e7d80be39264258ece9bb7423402f8ebc9a7b0f5c1a284149a3f12fc2ef8e7c996b017c7684c8587ea0e1a5f2c0411b492b3e6d884571f41017e03c805e9573053c08c44b7823606ba233c55d06c204420dccbd108e230ba02fc05f1b623e844258f9680bf017c0dc8c85037212dc03c805f08ae11446ed8be517c6458a0dcc4b700f2017c04e841d0cd62ae411c8acf196a06e469e8cb91a3e114c6ef8be917da41f42334d1fa6f6347a69ec4b7159e017c65a8079118b378422990168373017c04e825d194e3dd47cd8cab081a231465c828505123e6490785ed037108d612f8234959f114422b8d3c957319ac25b805f083a2ae45678cb51f3632e46ab910c9a3f341c6818ea520b2405265ac07923de322604e8bbf051217ac0ad9365240a013c2578ee2959f19ac03c805f159e32e422b8451083a4dec5f28dd517c641646b84acf88ae11443358079159e447c6ea4acf88ae114403c805f0bda375c22b845100f2027490284af177e318c0278be517c60a24190920f1a3d2ae625b8079191112de25b8ab91e8a321402f4ab980be2b3c11c8ab9096e32d255cd2c7157112de8a8805f159e08e425b842d0c022ae433586a51c921e2484a90c104be264c7ba50c18472269c614879b167d215619a8854a12b129c25d50598bda4252724c05f159e08e425b842d0c022ae4335809d251640cc6948d2b0bda264c7ba840d04be231411a8e4895730274902815b0bd62efc82c800d009e4d9414482af26322ae225bcacf0472017c12590592182321425b8cb59f5632cc65a9162896f) (ReplayFast.packedGroup 6 0x74c0e791cc9af302b47c6462d85da18b40f544f7a14e13da698c62524d534be68d8dd09a5b11441004b09813636a2552c0b91611210644e82c2902f171428385c88faf059404b4217889e2732056c217015a383a26ec47f0bce13f426e40ad815a085c73c40ad842e383c0568217102e1f5c420862f1f0121062278f810062123c21c47d78fae03a440b8217015a21045528d2d0c0218bc7fe8e13200934b62278f81166b08e4018843b09a2032416f81eb0496097c7ba8f2f16692a9610b8f9c9083113c0568217133a3e0240bd1fd0faf085c76845918ab205947da42178b22085a3adc0b92329085e05682171dee128c04d8d1b1ba219c46f686cf8bb63fb210bc84b042d19c63178ec68c6318bc22f8666815b02b42138ec1015a16462518ce887db11448fe42f18926164210bc09b1af502b605682171e29087e3008dc4842f026c10b84a31af2346c6ce421788aa47f475e40bfa2763d7a056c2f1015a115405f414b88be198205fc4a3097502b67688e2505e218c469680ad194e32ac78f40ad8c622a9420f803b01d201640e480ad016202bc003821f042e4c6c251807f102e34c481a90430bba06140c583ed0fb61f5c0a592f3060246fc2a186710eb602fc36748178946107c9a1866b0d1a1a2c38d86fb0e76074c30288410192205c2b384de9a5b03a401d8f75025a09641728e0d2306113c63280c9000e13440ec8601086a124413646318c623dd442f8aa501d2139c01d841f2306016422781c924ea02ac00380af0c02076405f84e724ea1804247862b0c3647346978d331d6a154408f9313022e21fc551463189ce00ec12c80e905ca460c632844f000e18c493a4bcb877e43c2178ce251c1e361c696809b17962f246c28f1f0d4a04b46be82e50c4e0bc455b510980224652696c09b22a91b5669684de85e346b417c82f10676197c36a83090c91361e7128e0f25d236166c38d849b130ebc59b4d8581364424335825b22aa361488f8d88a2ab128c8735109813636b2873cd1b255a37b2862d1cf232a1dc26c3c4a3013641f46c38d1b1be941f612d907ba39a18047635073869e046278fc4910c4e3d7c2718f1e9ebf124422f92e690bf098c313885e9c4b38947608ecd1def11548fe4ef587361a6a779c5d1026704cc2d64ef18ab205940894ec19f02383c73cd1d91da11b3e00581d7016202b43674e338a7e0fa2590c7611641389604d8da29c271d7c63c4e0f8136369a706ca6325522a6a704c7650ae5380e38782f89c0345f455042fb805e455204dc09b008e41ec17d819319350bee04d804720f60bec0c992df1f110bee0c9804700f60bec64c8d5b884200bc45e4d1f829e024423e81189a37177c25e4cbd84b63c4265cc92503a624d2642c6e50ef9319617280c285f701e404d804720f60bec0c98f8085f7011c04d824508ca01dc07e82fb093a064c83d8ecd097a0b842ef900c98c73dc412c8f10984f0b940ec4bf9895e318a58cc02d22c912de0a784b68c871b5c3214a15824a27da42ec4930a9a1de42f38a14832711940c947c18232044c08d83608b231de442e41938136091403b859125be064c1428289224e472437592c720ba19820c9c09b048a01dc023808f0f820b14164826303251f062c882010136011c849849709763e723b8c7712565164604d844f048a01dc2c887c104c6449c162828505122c623e0c09b089e091403b9073084e1f0414282890da22c668e48c9f08a2329a368c7210e4a1b4436e8d1a8f83026c227824500ee03d42c8804700e6004403c907325be424c047849708e211f42578bf9080605c461387c107460b123e0c4030f36045c1c5838f0b261f042288b19021212f23e0caa50f823b42552d2d51f391f065558aa515521e843e04c278bde147c08f9313071e045a5fcc09b22112d5e2ee903296333bd47798ef719723bc23e0d03f1e1640e22c8c591089e026c122807700f241cc58c87c08db71b6c8734a9f953e42845934a9f9536045c54f883f06f22aa23e0c09b089e091403b859120e6011c3e0808e96330a241368b5693b3276458c4b57a5320b2a3e0c19304da0b022c8c09b089e091403b8079008e2d5c3e08493048a449c04d807725be0a1414485f9239214a429186eb2532417416586610d2a16442c6855302452d5e22780790136011c122807725be03f407a8b570f83023c3e082c896af113c893828505120c84375905d0cc218045ab845109e634925abc4f31a152c861fa838296332c847bc4b0989c2133a1cac1eb19620e52580c15106b20942406c2591ef1165e1c68118859f14fc2b841cb85be4b0a02ac05503960b3c1229151245610b430084650cc218ec2cb9014859f20340e58055059e45641228b09085a1804530922b1eea3b442328667235a3c541728b0114660af47d083f516ad2c268ac8b0916322e466328f749633092c963885e961345648b792c70496124c89f928b17f12c0658081d3163110ae1308cbc839710ac02a82cf258e072a406c07900a91b3605c8116839745641228a61039601e442184d108ca199c8d6880d0d9a172c29480771c662c2470c8e6d1c0e0b941fa8b19057a2d5a584c4b90936126472e46cd94c2072c3668c270eaa321458492e51cf22e4470e4b099c02383c70485d3161120368ac8a61048a124c03c84650396210c268854d0bce)) (q (ReplayFast.packedGroup 6 0x18d62858666897f089c22a8031001a01946648c77043a189c7af8ec709a2342c25a8d1105fe4dd2113c00d00ca0274902822708aa34443138f5f1d8e134468584b58b9a44ca113c065001a027490290e902db203c25d410d8c4e052a032c227021a05b4032829d026e33d40ba8bf518c23bdc68b410d80ca0a74113816d026e18d4032829d04ae089c0b68137021a12fc93384bb096a172c24d8a1118aa344445188d51a161d542a6897a821b113c032829d015204340b682d91422283462a8c7705c2344421f89cd0c5e30dc68585c70bb614fc87a4a0d821a126442584bd179a2f242ed89cd17dd04360b6807b141a2844509844f021a126442584bd1792176c1708bef17e6153410f84af146319a4919410d80ca28340e3825718aa043415583fd1a41284e032829d141a02a418281c70622092412b822724ce04341348a129423019414e822702da04dc8e3926719cd2836032829d044e05b409b8635993205d603d913a82db05d46028c13109605b45e24175893e31240ba8041193d089e1138c490c6a45ec25e4635893a126468e4227997e18d41138c4900ca0a742ef83fd097e12f415581870316113c24f8213025e039402b88f1014a01dc5e248f1896241844788094844f0194624863504e24cc41138a0d0ef21d546248d4f0bb615bc23492ac941b0c44032829d061e0a5433b841104e218d4624933119f64d3c6904a0b893212f247ed05f0cc9104624886270d31089e0328c49192e0fc414e88fd04ce0c3c182841105b60b5c508802d141a02945058226942301946248c9707e20a741878305082202a45254a0d80ca31241f882db05b20b5c0168cdb12aa25c41b9899514171a548ef48fd80ca312431a829d061e0c1420882d7192e0fc450f892b162e02a40528cdb230918d6032863504a6325a31ac0650496093c6338635193223f4945842d1976180433b8aa122a232ba47ec63519320b5c22b858517a518d601882650c691616132862913550fb61b5897c82eb0b6416e919f010a16140ba422785b20b5c0ecca3114760dcc5264175810a04c4615410d97c6087463b406599220fb4624810d00c905b624c9267255a089c60e406598160194608824b1632319c12d8cb680cb05d4608849f0262021401a800323ce0c3c189810102da23f401788fd00ca019c50840658dd61b6447e802d0c720b5c0328a0d141e282c0e98c7680cb23f4032802d14ee31dc68b8ce70c1a47a406081d891fb0b6c16e88fd11fe00aa608c1750262479c9658be282eb327c02081751822309622a8e7c982330445e34175993e010424f8085193e24f402091b918221fdc24f81749823127c6088084984711549154c11a33e04bc60892ad22c9304616c82dd19291b8616c82dd18863ed46a84585825e04642ac8cb282eb4ab4620410d98920fb408681751815089e22887f7182105d68c98c9e821b31241f686e1021a05d40928c412312454c6198585186d05d609782d905ba04642ac8175183a4a4460f4175893e04ec9568d44821b0434615830f06260b6416e811123ea089a086c2d905ba049408681190ab204242f78afe821b01f4187831302ea04346118677095a45c46128c1d182216146094c25893e479c9568d0a9847308c8f38c9e8dc332441f68c49061e0c4c16c82dd185601f42a98119025e05d43708e0519323834611cc23093a346c6124e0d893e4b2c04280351ab62f4a702cc9f127b114402a46e185ba0b642a98119025e389408f807d092619dc25690832466007400a91d100aa42fc8e886eb0dce1b6437686e1089e11447028ce3048a383424f807518ee039449e8c64a3a330448f38ce6a3130c4c18280a101fe46245e3463585b60b5c31a81f0a3730b6416e812f026204ec6198fb519e1459616c82dd18823ed46a2410785b60b5c0834c5988ae015258cc23716310fb66248c9105c20fb4210807b2372113c8b284551a2212bc62c8d0b091e153476389cd09ce473c24686010c4e31dc3aa866923a2345a62cc5db23da345c5658d1d051a31641f48d2098b30b6429c853f18b230da8f6c2d905ba3d7c26880e920e203142b6812f015e14e408c8c36a3cb13447af51d184b61a3a8dcc42100f60b6c16e91d123ca03a48c18035000200ac0188c7718ca338c8f68d1d051a418409791b9030947b624e8acb23fe345c42f8d0aa3a3026c5f184990972177c5ff43ed9922026c1f691d0a3cb212c8b251d1a38e2f748fe8ce6a38f42fc5ee845519cd42fe22b90be87db45941f68c9ea373177c690519784b2325a8c2c2e518cd45ee2ef8cbea2df0a3425886770d75459604d8bd2a2ab17bc297443f8ab210fa89dc0471ab5410e0978fb58ab20462760c11f1c4939e64fd89f906d627f2712c553044d383e13182390c5229cc1d681ea9c1b08e4130862914e607ac3338c5705ae1ccc377876f21b11d9e31287669bdb0c2418a84149b8b17bc29b4d8788ae080265ac4d108752cd612e8f2e95972b2c65a80ad166a127433592ad0976346c2279025043f123c273821f239d2cd624e8d1b05c240aa10fc21f24e92b2e056809b1ba632d422f80ad01d219ac5659015203a384c88f860104b62cd479f4acb9d8e19c43008acb1e7d361681f85d1207132d66bc80ad196a127404d8d1b1bb932d66bc849d015a32d468d8ffa996b026c22b8cb49afb) (q (ReplayFast.packedGroup 6 0x1946534a3994720dac52252cb885e13449a5869081c316f41f180e10f321b9428243cb8796032c87852bf8bb2177477452bd8b72248a959c2571ec54aae211842108e6164c27751ed95c247b457452a79f423e5c7c58d2d1f5d4a963a9891ca5430f4c15b8418973b1bdc3798b9ca53b2b6c570856915d549fe3a59086845700b4115527d8152228c052527b88a6080293cc489090600aa8f1c047012d42f667d90bc845708ac8f14061814a018404b40dd81ba02ec264852ca4d7269c83645138a2617ba61fc31d187d4986248843c8e6f013c04845e38e6e168c1e785e2a4b3168c1e792cea4af011c047523d8c52197a91ac33d24471c2486c43c990c20f2242ac29f10a92bc63d587a115e1487e7ba8dc108aa3f72905c23f1961481e2a9858ca40b11e4244858ea3ff11c423a85c4a3633df47bb85d31ee92bce14991b105292b9e3d28af295c72b8c572879f15cd47d6575879f15d947b63d58aeaa3c707040f651e188e6120c2c7485583f221528efc7210e4a198a64ad0550ccd2ece3148666976309747c34baf8f4a1eac5d94ba5825a32540914adf8dae02ea56ecbb1175e1e845d24a8f84ba1d945544a8b84ba1d9431b4a8995122a2c56e85a715cd2a2e2d185a115bd2a265458a890b3e2a3a7efc04f050a023a500ca09140615a4500480584ae3f7a1a3c34701b601a495547eb900a1faa8e8c0f923c5471e29d85cd26d1471623886baa22f1a4c3c050898cfe12327f3c9bd213d2c5e439922681af12c4023809300e201cc58b80d7257923b63a48794914b173c2b6424180f612c4844422f81f2445c120822f11da05740ab83b926a62292476d11701f2027c9b281b71fce101c03888ed114946e6008801907a226f403a45fb8bf607128d4c315060e09228cbc677095a45c28c4c2e51ef92c664b68b18a16f13a48e7509f80ee01cc02591c89aab11dc6aa4ac583b6015c0614abb85224182179c33b05e52ac61e390b686fb2ac41b8837d15892ac6558837515752d461be837516a12d561b6837b06ee2d52619cc41213e30cc5c74c418f0e310206cc24f01b146160bc80ac9dc708b47714189883e06223e4c5db0f91131629d84c4926312ac49841078062041a552c54f154918b611e862ca2f705749bc5165895a4e0a626c4af1899451e1308a7298b7019462d4fcd894a3f32882c4ad22093bb698c8eeca27700448e251338e921232874c62f10e127b627389eca12b16847bb4fbf88ea17027dac4a908de00148cf4f2d812648dc3f94f21883e4d0a004c4ab0262002278dc56d09a2496273ec0e520a5389607c8e0d88ca4caa3b3c6190ecd381610e92609aab19fc8dd4cc78d4601341468cc72129354643982929a9f0ff47be4d478cd6495a6a2c47f0d31347e12d8d409a3b12ac8f04d1788a2210a5cfc75f0eca3df25bdcb9d16f61e8c5cf4cfb84ae3c6a67ac6db0f3133267498fbf028638da65bd32103d9325e008801900e5319e7908f2c98c3006c009807298ab1d7c48c4c439866427a620d09f188230ce3d38c3298831e7c5c64c338f5a2ee2610c25b04ae3c8a60fc143248d307628285308ad713442b54c11826e028a607cb190cd2087a605c39702593016096923e9807107429f846e97ff44a40b2843f009e4adc04a4bf582ca17125f9c00d086d1ce612b911f08da0fa22f9c5f30d0a1ce48a34b53808e2d4a31bc6370d1d2c9e17487e304492afe55f8253049e3cc255fcfb304b23c8a559cb27157e2ac41b68ab2957f0ddc1b88abe81b309647b040d781ae03640484bc98cf217fa58cc421091e489258bd09307be02422dac02d235201d22d8c5b50b62123231ec5dd0c79037626680dd017529de01b92e094af01946754a4d8cee3e2251fc3d7147b0f443a94a3580ca05b402f8c99006208e40834227a456302a0b6c16d044e326216dc02d05b5284e24f88628327064c02a4083978e020c5ff46e18ab20b6416e86e092f7098411c862903d5089e11390bf24ce327a46ac21d2121089e4bd800d044e23546054a11823a3892506c67709264892113c0650132089c506934f186d28360329181141a114450884971a2227846904a11a30223a409790d31a2128360329181141a23a409790d31965283624b84ba92f7019446a936118150b6e16d82d70c52477a46ad22b08a2327a451c09b026d217e51f8a3506e6295a376ca3d14660dac523463588be26720b6c16d196e1244313914282db05b46058635196e00c4017849f17a600dc63386ed1922087402e880f88aa327a376c85f195e4abc65f46358062319c0b6806505b20b7431a8c21181e0b943138f5f1d8e134460e84b5018e307c0578c030ab21b860a981188c6b465c64b863505ca1b8493081d703b6113c0038601018e134421a8491196d1b8617286e1000e031c2688f5f196d1b8631a849f006e02140978c270c021bb47638d471aaa3b243b185d918be1b82376cc270c02084c37686eb062219240a546ed8c021b9c33b84111ebe3b1c896416d82da18d60178bd2897f1244903443385b20b740a7811b02210bfe10e82fe82db05b465b422785b20b7468f416d844e12fc7af845f09ce10cc182802f062200c41248491001e003403286e70dda0b6416e8635101e05b433b84b1227e45c420882670abe0ebc0a78110901f019437585eb26ea056c2e1905f0295) (ReplayFast.packedGroup 6 0x7423d82af057a424a98dc0a11121372e210931b1b95430e9b989c4919b04b417c82e5119925ce2428473225e4d0c9b086990c4a4dc403c84211b4625cc2108f810842430a98dc4211ffa11547f94973a6364de432b91ad12e626841b98956a6f34dcc9bc876313c54de62108ffd1fe6126425c531b85f217b44cf865726364dce4f187ab13bd4dc69a1895326a60d3c12c82e506fd4d86210847b08e60a743e78425090a008c4d1875504b244bc9a18483004e3e0c7c085d918be3a348c5936126cf0b944b353618eaa4d0c16f8b6b235a0e1c9afc74126b7279c3d389dea6ab25843d4896e9937108464d535393ce1e8c4f148c3884204b44698f110572230a9a5c4211d994d0e7cb84211f164d3c7d0534186820aca99ed36b233605f4923463f8ff218fa99dc2050c914ce68298266a65b18a413353298e2a0be21b6c36d12560dc44aa436d86da0dac492487b910222641bc887aa64312946744ecb890a11cc1318eca827b483c09e5089895e01ec2ab9088a63b04bc4244c858dae321298dc9cb12c20dcc4bc531782260e5c08c52958612436494a5315829a412a319c5570c654c1e40d91948aeb15d42c1918aa6071c8429653019e1e124421c5119857a0ae403b41ff84ae09e415341fd83fe07f400549b38e8226ca5fac58922591f8e2ac84af17e90ba61ea83d301290ace1e982b30831088e37e81cf05d21f8c11143db873e44621b1c10b07b60d8a977c3410572104a111c29f04454b8623088c8951306840ca8a8889f71c7c181882109f546be8d7809691bf4aac44fc89f119a030446b48c3918623340e988dea0f3069c83c490f8796243a960c339073a104a94ec725041a0c8235bc6b7041a1af2944c491086d469e1df81f9065a469a8b4c75f0bb245a2591c6770d6d209e29b852f0e5e4cf2361c5dd1645185e1f882aa8c27184c361861687930f24413525184f23e2291ac37315354876869901ea4031c9c9a951eb891209028cec2650d3538061328e00a2d32b2425e43dd97522eac3d68b8086cf0f741b348f589ce23d263ec60d23d231f4348514b8936278284cc155260d41a626886ea9ad7354c6b584e10ee1410e83b8ec69e6b174c751476780624264317861d251213962a884e512da48ca244c54f091211f43b34f0fa3d6465a76bc339068207ba765cd5b0d3d3af629480749ab71dbc3ba891c9a2f1de4963869881ef027407b814f0032023a126c3f3049a0aa2688c53b1a99338e2ac8112845f11842f5822e8093091404f8f0f0091331e26892ee9977095c8e64cb388aa45a2641c3410406092263bc3a30829312e55b80c114e13126317845f0b8d311605c80de9857095c76b8c2b049e18a475e4c2b84a6093c1258c2b1da63b6c7688a111db212fc76684d91a2e3b3a615cc2b1d962a8433b8ed91d9e128c6748ed09857312475e8ecb189630ac76645f38df617ca356c4a904f21e243564c3788c62732618c4b1198d30ae8a5920115412fbe928809097c71dbc3774bdb851a3b8c25882390d460254164800d00363cd22b4c56902fa178e3d085e28aff15fc9804bcd87ae248a5e3c415258a0f4408a406180c202a25e2c6fd06f20ba25b5c3ad22010d1e2be85ee867f033c07741e1873e31120eec1a30259036e38492c081ab066c1a380db03ba078406a42f78e120cfc17b4b1d8742104a562c39f24690d8e1cd8362957323b41ff869e946b21048a34a11893a4aba024ca11009601249af4a1180e201cc11980f0901f1d542b747cf85b2020c64c4783874e1dfa375c601085d1a06229805485b30b6496b458f8cd612ac23742d9994e324402f8064844f291403c8c90810732440c48082837b13444384189813601e416c82dd00ca316c60b81891a52340c8c991e7208630ea0c4c8a1233e30ec01a807d1ab5020e6488083194e01940b681bd1856327c24c841f02da1a0c032807b0dd61b9c0c484af23f61a0465d846f0a7214fc9198cae831305b45e98cb3262a062431d86691ff232ea0dec09d05b210fc55c814f0a7241a441e8cbb08de107c64f406b85b20b742ac806a810732448ce8083194e284451a8caf0dc2284416c82d7037a089c20683b50eaa04fc659422782da1a0c37386d90f062e7c57541bd82da1a0c3708a110dce1b6416b811b25c21e0c5cf813f19063ddc172826d163904fe29d85cd0add020e8ce8ca71922089c0418b6b027e2fbc22a8d0a827f32440b68a35044e020c97081790b1e2f145e38bcd17b62f8c20f804123ce02bc172800b027e030c0de8ec70f9e18040ed458f88aa338c63b8c371d8e02bc17286011589020e113808317a611546858c13186e139c2f6848f024222842c7854d1a21020e041816d0ebe32fa041c227101e020a5b5c16d146a4b8437385610db21a0c3c18b6b18621d94136812b15512dae29f86e70ac21b640b686830f060b6416b8b9f0ade15c42e5921d09a24a7452e8b6b16ea0dac97bc1a11719242e3aa890aa5cf04844e1519d80ca316c5f48c17006e4b9c8ce8c3aa5cf019460b8be918b64b9c09791e71a054b9e01b82d905ba04642ac919f1a512ae616c82dd15714b8612d825d18d92ebe25785e902b623e22b2c5651e412b765d78adca5bf143421b483983f62c9a2f8c5f11072209430a52db87e60aa265dc66b19754b5e0b68ca6a59f228c0ba8cea948b)))) (q (q (ReplayFast.packedGroup 6 0x184c4cc88b3061a0c146ad8abf127122ce19892d912760bcc1f684211272259c14f81cf129a31c463a8d5b26ad184e19883ed090a108423d83a5082e184c1a282ad26ae2f1435e884f92562532309c3ed06620e944c082f304261a541668683090a11cc212802308f6197c5ee864923e20f4c9ab92c1060a0c8c1a189a312ce274c210842303a61c043098825109e22cc4d68bdf8e1a13ba459c0c10e5a22ca5eec2f304261a541668331074a0fb42428473084a008c23d83d70e824b0420983050686268c89689cb92ce266e45880c113590cc6198898e933300a400a9130932b32e40e781d112c524ee21083ed1ec5236e9b88657133d0cc621083ed1ec64d0c19883fd26950cc6198934313c622443d789c50deb068c472433185e60fb49a1842106621bd416b870f11b624ec9af891c927733141f98cde91b70b5c1f38213084211ec1d58d5b0e4a0c6418e8723198a2c8c151829511b51bd6179821307da4d0c21088ff0dea24ec4ca89991ab633041fe8c50933333141fe8c52932b084c4bc493b884226546ad8cc517be087463a46f585e6084c47f83ed2686108437a893b1f660ff47708979802a007486b46f585e6084c47f83ed268610841f993671e450cc69a183ed0e42108419882d71ab636447b843318e061c84179821307da1a0c9a1842111fe0cc4292846519d6356c48e893b0e820fcc9aa82e51e450cc6179821311fe4d0c1f687210662108400a801d0dea14a403a89791276356c4caccc117ba0874638497988420fcc7dd8db31e461154172895692773ecc6e0821d1e6123fe01480150c5207ba37ac7030e420bcc10983ed0d064d0c2108015003a33ac6ad891d132a1d049aa88bf12f21bd41b580751f6603e464d48bf8f52279a37ac421133625e41b5921e85e70fb49a1893b117e0bcc39083310e06108448d865b0ca61bd447f891d0e82279c4cf89db0f5211044e28511137523fe66083f319b91bd634184211afd0cc62108ce71ab62662179c8bf12760bcc9a184250dea272c82f83e10cba489c2cc89df06621ec44e2906b0b6623fc4dd80d30f7631be28d89ac939722fc9ad93428deb22fc9a1935b12761a0c21084230e461d046758734866f0cdc37a48bf917e263a49dc8bf2686246c49d9370933310847dc83f31fb90bce179891a932b1c842428473084a008c23d8747134637a2179c94d05e622fc9a18421132a266444c872119ed2666210872319ed265645f83ed2686108400e847b1dce24ec4958097132a26644f487b10f4e272c93989ee93334d0c63787ad0f4649cc4f54995a68626544c8879f0f562664939898a85e722fc1f6934319060bca49dc48508e6196434c492b9c4e49447b142f38842099c55f8e831d7e24ac49d82f30f4e25044a9892706da3dc2641c8bf07da4d0c11e822d047e1a0c6414d9187e63d8a64dc3fd1dc1320e210801d08f633ac70a8097212602a44539149198a337c1f988d2917f0fb4242848308e6108c48d83411b2222fc2098319061e0f5c1e887530e6a1a6245fc3ed08423d8c64d80271236364475f838b09060e8c08b826506820fb42108c991d1a22fc2028f3704060a4c641917f12ed3cde2108f7f178a389c0208ee7210a3e22773c48508e611ec35d864f0d3122fe1a08421003a11ec766841905660f5445f80970262389a75fc48508e61a7a6c8c91b06820fb46c884130842326c67b4e83890a11cc32c869c9b230fb400e847b07a60f5404b8d91047e385605188909b230c3c18c8d5b07da099c24284730d3a18a449c8421157d35fe6ad8ceb82da33aa67bcc991ab531ce48d8341131d31be3d687af138d2f1600e847b1343424c0ca809693030c2484d49738e461d0448e48cd864a2f120f4c65903d10fb614e83ed19361f3c765489993ce277c3d3898e87db4d0c2428483084211ec1f6830d06321c84391926319ee279c4ef87890f4a1e9c67989c5131e23440cc841490f70af444847b99236074c4b343ed87da10847b843ed88420a743e7848508e644bc9a183ed1e7231cc6378f370f721a7c34c887b1c2a230c6c888cd1132027c15e8ebf07ea2652466c421053a3ce46398c6f1e6e4d0c43d8e15118636443b190b51e75230e22a8fcc90f7108479b809b26c236449b88455235a195c4ab89a106f226023dcc48508e644bc2108f3709321094011847b0eaa268c79d85d90f72385404d88cd1b211ee62ec848508e644bc2108f37090611ec013906f23ce317c5088271025e3a0c79e91ab0d790fb6210934312e611ec239829d0f9e1094242802310f6268c7758755225e1ee439491ad0e0624743a383ec8f731ee4122887b04b224e434a93088f7310849a1897308f611cc14e87cf084a1214011887b13463bac12c912f12721ee41fa8ee71afd1ee63aa8695070e0b7c46143ed92ce0fb43dc4eeba57e3ff42ef8eea9dcf3b9c7748499119b115425c487b92e60a743e7848508e644bc9a184230d3e1a643128735119a0be485a93730cb2192c51f937b090611cc399851d0b2a21ec091537b890611cc2c981230e6621ee43d8029003a11ec05082b1012e08444e45379890611cc9bc50b5a686120c2398015003a091485a93710cae01d49bcc52326f142d61228015003a0af485a53798a52163251fc48509060d1451f8414a6e74c6c9b0937193c6277c3d6898ea6c3) (ReplayFast.packedGroup 6 0xd1415c857d13ce43fc0f482bf112107a619681e90e0e148c3f582b9068a15f44f390ff0e420f5c20a81d1053a0b647658369084a0f6c4b3884f18ee24e4595866120be22c448d894d0652088a1edc70709060e7c95541e98fd6267c15c832d068a15f44f390ff0e420f5c20a81d1053a0b6476587f5117e097c0f4870507b623923fac33103a11fae295832d068a148415c857d13ce0f5c20a8029002a266c4b3839d0cb6195c0f682f68e130c9c1114143828639fa15cc303131e20843fa857d0906108c23d82b9062e0c3c1eb83d507a21fac20289cf12fe24042e287090a0a25bc4df837321290ae615c87f5068a104c40c8939090a11cc34f90bd140207a240cc8910fea0d1415c841307464b044279079113d0ae62be89e703a20a7416c840d080e1fd41a2872105721e5c3cd86d31102415436d881911120d140148015003a0abc13682110c96436a444c48508e600a400e869f0d320abc32582109103120c23d887b82ae4b7215cc7f5090a11cc23d887b055e1aec32586990fea121423d887b055e1aec3258029057210341a2801504da488c0f7487b881a1fd41a2881990321fd491181e89073115c6ea4819890a11cc34f81d1053a0b6420684070fea0d142be848308f6009c41c8953103206740c781191102142c2e0887b10452206241847311012066206848508e61a7c40c48818b1a04aa41cc9d9128120664ec88c68feb0c0c40c93430fea1eac4c588390346220241cc30311a520669a187f50f562064410c1a5125520660148015003a009c46e81a111111fd61818991112a0684473457da6861e1c2be897887130ce41e8838908291fae242848306320f449524613835a10622bec787065a15f427dc2d709f515f69a1857d0a3a26b445689668afb278c3d089c489f71c8424284830e1224743a9838901b50cb6181898e864b26c421489d486074d0c192857d0a3a0c0a168c0cf08820b4427d430386060744198861286074d0c1f3842508461964382864b0a524d4c4d6891b1162276c28890cd065a1c740fd89bb12fa130406782d1077a0c0c41084f90882236a389c331133d1bf64d289d7085226d2309c525133d15f69a183e726e1137e3f5827e87db0f8c833433193a610a44d6432f94ae263a192c9e30f5e2712179c9eb12bd0b2e2418027022e184c08941d187da4d0c47281d10e260b2c9b8858305e62f144e342f3a6860fb447281d10e260b2c9b885830f622712165c2cb0e26074447282f326860c942c189b314ad0c9619789a9038e1c4c0e883ed268600a400a833103de278c325937913b6259c458891b11b607ec19283790dfa015c59343318596036a197c2cb01b64d0c3898bb10cb226a40e381d10ac223944f187af06610b2e26f8713268623944e089a90596278c1b481c703a20fb40148015196e192c9bc88db1162259c48d89db00ae0cbc37e883889bf1964389934311ca27044d482cb13c61ebc0e381d10ac20cc64b389c513a61c04466857d0a221fd44d689bb1032130426f41e9805200540f481f08597270447281d102421c844d483ed05e612142418473003a0b5c38483a907264de448e90530ea60cc411c8d3f0596314405091cf0bce0234285921a86631084054833098a31214212847b047234fc165905f25a63fac05049a993520bdc4d4871303a223941f682f326864dc49a18583075a1c3c88e89ea93530fb49a189a926e226a438981d111ca4d0c2c18bdd938a2f163d889de93d727ac4e787a7138d27ae3d887a913d526a64d48bb185e627044d988e503a2160c389934314af279c3d489c493831c840e888e5084a1084211812114ae1dc24d4c9e30e264d0c3d781d111ca259c4e2857d135a22b60608529116107460e8871387da263a0e8c1d108424d0c1798f870ebe3e0a0e8c8e505e64d0c0148015115a07443c083ad075e1c4c0f8870b26be1dea389c2f30f020ebc210899912710746456934307da4dc20e7c4250842073c0e8896b13aa1c4c31c48bf884a108445f49258752036a456c8ad13c522fe3828638915b2394179842108461e0438183ad075e22fc595892512c6270429488ad09de03044d44925875a0ebc01480150e062cac0f88421176226644924bb1875a0ebc01480150e062cac0f88939084207547884b2b884a108431c8659177922fe38182f30ef61d0445f9342947b1c0c918497993be279c3cf89e290f71c8c2418029003a11ec01385c101c6437419090550d8921de3d289de909f120c38392aa86630cc443b43ed87da23940d0889087db0bcc42783ed10f624e42108a0112f22662500c39f11c90fb6179842114020fb449c4a0190f6213a4ccccbd1f0d25e611c8bbc91bf0f4c595484f909e4aec472484f890a108400e847b11be10641e983d707aa1af404b884e927742f449c48df87ce0d146398339082e0da449c8967220e277a442c96b220e27a2309c5b7112d0fb65d88f7086634acc7c342f38d061084675848508e6184c34c8625110a0cc41a286570e421a7c179821307da120c212891d13320e741d1838b0ea643fc4bc893b133e354c6e588df034e148c50048df8906237a4ccc345090a120c1568a3d082524ee1a2848509060e8c1c5875321fe24ae0d6886e910b184c24284730d3e0cc41f6888511670e8c4724885a686430c44288e48c270bcc10983ed0842)) (q (ReplayFast.packedGroup 6 0xcac47f8683024e113c448848508e61094011847b0336356c4d1934303ea3d2c7938f7509b20fcc46b8879130907d68a892671e8107c62328126833705b463d412791ca029c0b38703024e267c4488015003a06840cd81a3268607c432c8075065e22ec4b941f1824e22440d1818d0342059c9a180a70e06267c241847b065e25cc18792270b82142c1984167865a049c44881a103e1049e11189e311ca029c44884850906109423d80270e06108c0b3834525420c141d38973082a4b1420b81bb062a046415f86bd0c92198409390d90e09049e390848508e61094011847b1346049a0b3c8e50846029c381848508e6059c0fa87410d3a21bc2c4877a83eb4d0c0b382f3014d059e47283252686029c4cf8015003a1964325807503ea0b44197851d02cd0b463818a4512e5059e3999343065e14440b341f58e420eb43dd8a451ab5059e241847b26860cbc2c185ef0b920d8c2cc87030e421dfc3c086e705ae049c0b08167064207d416888ab130a03044aa42d18786246c4be89bb13b622c419982d088474d0c0538891075e4a1c21187130d2a1e044d98583065d108e1d793430a3a2fd43a0832e864b029c4cf8523064a108c3df869506611efe448857d065a0af4449442388460c94053834b11ca1214239869f060a0e9c42784148da7231422884571bad108e0539343065a1c0c2948a4512e60cba192c0a70a46239436987bf10de029c29182230e42267c2128423060a2b1437787050e060c92437c0a70e42267c196832b0e0a0cc23dfc72111221094211927d053a0af416c832d0e061bba369c0a70a46088c472899f11221b9c36987bf12e60cb41928893158a0af438247bf814e14a4291934311ca22442be922d0e261c143dd9287065d1eee45f870504be1eea179c32f0a3a1c4a16bc2d70e42224424284731ab646b489780a883e3088c47540a785e607c444884250842007423d93430afa1c2c44c87fb035a0c143df82bf26820d04309841706320f546ad8097014e08fc31c47bf83e24d0c44c87fb112206b418282f326861fec4488899035a15f4242847b224e1efc20b82b70d7a37b419a47bf8e1610942108029002a0e941d08d5b0f7d0c16182830f11651eee93e88908b3f23bc47387a711a50bce0f887bb0b3e0bca3ddc1f11122121423d886f035a199c3dd93410d7921be0f893430ff721dc4f342f385e64d0a2cfc71311021fea2a7c59f139e153c480459f90de23ec2cf88f690df168c2d389b68ff707c42be47bb8cce1fec32e41f1912a1eec0f8866711220cb443783d7057e184a45dd0bf23dd22560f888c690df0cb41a086668db31b6422984511bc51b666ec8457203107c6210842303e221bc3dd871283e307c41f3857b91064d0a0f8c7230e820cac4ef81f112cd0cae2128423112907c63dd899f03e2208419841f186560b6414e86d9061e0c143a087bb0e46121423993430af6104c1d2869d03e224ea3ddc8bb077a0c1418782d9053a1eec4c78413074e23923ddc8bb07ce0ef416c830f0e824d0c3cc888307fa17ac62d457b861e1d04210842311061e6483585b30b3223cc4c380d30f7626142bd84ee919b088c44881ad057a4aec47548c7a1864d0a45dc22313c50ef6385897286ab1cf41de835491670b6414e8418915b36042288d82912b0b5c446c70f0ddd22261bb8926910f1d046f443c387860ef44bf488397ba263a43bc87713892206210842310df15ec5ef484f874e12142398425004611ec18c89a30259208638689729017114c2288db68fd70ef440587ea83e310940148015084607c46568ee490333d9c13c8e2a8ff7109499d47f597de424a3f5c73d077a0dbc1a9457d844615f44f7454f8b4226fa0e7c1c7039d13762a784dc8fbf09744c947058e0a2caa39fc3d716391c26391927e86f70dec5a846fd87ce310a0f0c7a124b1063e0c781e086eb0dd485c46f3851e3b8a113c22717ad088e3aa82228bf30da454f45438116429216ac2d50ff513ee2a787de89bb1b9426e43db84b2309a1c4c23f0e7d0cd689385f88607127468d42b982f22b2a159c4a70a85088e9a183db21860cb42be89e707ae088c4b3841b11c9088e11182b30a4e22c2159c223018231ba111c3db13be0cb42be83db13ce0f5c15c8303084a1bcc4cf84fb053a1bf420a83690566246c19a872d109a122c11188fd1299088e44882bd1272088c85c8967071225f2159c32d057215f44f383030de6267c27d829d0dfa007423d82bf0566424c122931a8dfb10941a18c731162260c0fc81fb129a417c4ed44fb865a15f44f383d705720c0c20b841906d20ce46398967220e22cc49c43db83d2147419683450e420ae42be81d107b628fc20a830f07ae247438285250df90f6e0f4852507b507564ca8917120e075448143db83d21474196857d07b613ec4da896f0a52030445d43db85720cb40f48369068a43fc39081d1053a0b6476587eb1042147438487f5055e0f6c0f4832d07ae1c14595841b10dd1fd6390829d05b23b2c162825f117e0f6a384c2b9065a0d1487f81e90a3a07442418473003a11ec95080a1057a025c93985b725e217bc325859503c21fd440c8429125a2514486870912ad208600a801d1d7920664a48917126a1c244b147f59222251c497870912b51fae28e81d10cb20afc1edc88d110610a444341e9865a) (q (ReplayFast.packedGroup 6 0x123244cc7a314bd22563b990b689bb13748be48918bbe3e2a444c6010379221689b8871095a1aec35e86470c961e4c8e485330b6614da441c4b1008e026c032855902ca23c446888828af7011c2bd488395760a3c440d2d1239226f428080b501c521de02387f48a27144c2e2486f800e309a42ac28d06c5111638e871f0889213e6b380ad1be5211e25684650cee09148f3906f025e09c48f886bb05861e4c3238821239220c2420c397058520c600891f69043338c242812c901712b434a87ba90030b9406447fb8c8a2f223dfc3f11a9d1eee2569263210e12323dcc5df1edd1e2e13893308e871de434c4415882a3b3a0e8c4af008e0194109824704660a9c8e0827103a20242383c66708c618bc93b8707048a1ccc29190530b6a269c12f90d888431024197889683db118c122802f0c5e07b493b81ef04be43aa20ac415084212643fb8ed3255e3b6a389c12f04e24412382d31f0b19005600a908881ab005406a457f802a15fa105c0150415090600a82408def00548c645b1802a16c237ac01514191bc600a8cda8dcf005445e4695802a1d0a32bc0152449184e00a91a28b3f0054841448d802a12322bec01520a100ae00a802a867b19ac12d833c8acb19ac19ec499097a1594346416788c618bc30e823f0afa4cac4ae927724d64a3423a847721d6059c19e83ab1d1644dc3c887528b2f148c331457d88c641b22bdc2130466091c15389c921f5153e7bd827116a51456230899c8913170427884fd089a18ec33288010d750a2e161828b25a112162ac859719c5120e3e48f0688f70994539447384c218a48a38cb12432462a212c237013609843149209058a08ac83a4423802a124c506918d22290c9600a8493048212241924421893233a476644159c9235ea1e9c24320b10f0e3178bda877b11b4355436d962e2c8a1b3d07721610d8e392883080b7490402d845f13d90bce33b84b122de498c32282f286630f5c91342d785ae3b62197d1c1235d0cb6130897b228e08e4146884086572f2c3e5432584ce4862182c5d91edd0bce00a8677096201ec24991eb22c10b660978165248e39fa16bc0ad1d9d0b4605089f68597026492b42b78fee3942111cacf0b9e1b4a108c4bd08d215b2107c4d124ed08264058fc308ae36d20fac7f71e2107a600a91d7141a225a0eac3d306120ce41a0928d15e5074605291e30151073e00a8209041e00aa0c7c015124644cc3cc4181809608420b3c39121d5049e04d8fb88053068401440a7811a038a013c0c5018e06046be82aa803b1c9c981401583a200541968223003a005401389e90a42049a013c729031e007428e851b014d00761f38015112200741eb8167004e073c0d688cd0c26105c111893f067231cc1b48884839f059c0c7c015118d00a61d1812c804f059c00a8891057e0adc15e80290446009c4f44167802a0074111818f039e14ac0b341cf936222dc060896b073e23aa0c7cd3d112206840d681e911d500a6448848508e60af434f4027923e26c44a7893f039e1bdc42a4023815a3e4a00ec57d002b008c0c78015065e4d0a00ac01511ca0e9c44881a12535005647283a71122068400a829d082d005647283a71122068420b82d911ca0e9c44881a1031e008c093844f090611cc0148015003a11ec01382b7057a4d0c3fd87210e060d1428a852108ca195c96285bf108e07b404b854f03aa365c70e91d31d8907560e3830525b207520f8c30d0632104a0c7c127004607c40c7889d0a4a167c9a1418f80464d0c09385831122068c29281f1090611ec28785ef0b92063c44c41f1824e008c448848308f607d40d1858303e2149428782b1268617bc2e482cb074e2262165c3631b42259c49c837112f90ac62c183af03b907d609385270a36227a011c127089e224400e847b00460ac483581f5035a49f415b809700a907d6158906b03ea008c39187410656009c165836905a21e044b285830f090b2e158874103ea1c8c19582f3064a0b2c16b432585e60ac48358483004e0e6c08c832485e7008c3a0872306561df47bc870b13660bca192c8910346160c09242f393a6277c4b3860d0f850b461b6897111122542158c1270562196c448806d00460b4415f857a8563008c093889105621c0c4b982d9053a119460842b185624d0c1b481f50e461d041958023177a0c140ea8883127242f4206910f05e6177c78a42b1864a1bc40fa8425004626cc391874106562ef4182865f20be254c0ea89390562277c4b3837112862154484432580464472182c42508421e2a158c7230e820cac5de8c6d077a0ac2179c93312c2245488389c685af0d9c1d841f580461d0409381f50e0626cc3bd83af0a4214948f041f5824e119401181f505a304dc70a42b193be259c16887c283eb4d0c01187230e820cac0938891053a0af416c88831042149c0fa8781075e227a0fad34311220af4441858311c9008e39181271122121423984250046007423d81f5053a0b6476583bd1346221c34e9343057a0ac4441906b012e220c44884650dea02820fac12703ea196c17983050a4e0b5a182c7230e820cac4e542f3824e113c97e41f5824e07d42328683104205b468187230e820cac47f819b05b242045f442d791224d0c44183d720f107d634181f525ae0ef20fac1f50e461d0419582d18f72274a0fac7230e82) (ReplayFast.packedGroup 6 0x123c258807b086e10e4276861b09c9018605d8061060a074471b8c91064a239a0e8c4991c4e24cc2f681d108ca03e49008c9911850c1605d8f6300c202ec18284990732220c4778415124e3cec803824f20123bac45b49278dbe23be8c08cf119e6230a441cf8309321b7c9488cef19da230a1ccce4f255e395a182cf6303a33c440e2ccb31b4502ee03080bb25d21fdc0e883051b7a071477b8414860b117c3fb92e903ea02a485e8269144211546cf41f59922117c24784e71d8e186c315860125d217b400e855111c61634090875518ce1a420e8c45f091e139c763861b0c5618043fb92e9073207140548cfb04d2288422a8dac838b05b422f848f09ce10dc0078ec70c3618ac3fb92e90bda00742a888e30b1a048447784b10d2a1df205dc061017605b40e881c5127607d20e2c45f19aa38f40e28fd683eb05b422f81f5060a19dc7af84910c4e10442758439001e004c3fd880b1c7e33642588695226d0c1624c8dbd08aa0c1425c41f588be173429d81f50cee15aa0fac4991b7a115491041d180c202ec22f849903ea454c0178927049e24b420a894d1ce235241709047110604940e8494d893202ec36f892da2a60bec73892af1cf5249e8a98f571c3e0bec36fd2ad082907d603080bb093207d436f892d196605b422f84bd0bb237d42488627124e003c21c492d82da117c50585d91c423d6c7ae8c8d00f6465c78793010cee3d7c2488557002613ac3fd87ba8dbf018405d892d03eb05b422f81f5196637ac5f881c51ac507d622f8f571902386c0e2c6771ebe1244313841100f612c40fa40bb893202ec0e286df129310543dcc7b9097924d62ed8a0a8dbf0bec36ec91b1c79071624c893f13ca36e205dc68308be126412b8935005e12f42e58949082a4ab42ef8e750962011c0848883024a074418f831d0dba1b7c3e880bb038a49e20e8c04700ca074403a80e501fa03d48e188f1025e060c1348a9105422a624a4c2fb1c5a251e17d894589324abc71a4935909636a48b48db08b3b167423748c3813245fc12391d083eb1a5421c913700261fea030c8c300c207d449a4943a15226f249ac9350fee250c20a8f870926464c389900d0dee3a8a4a1c9350fee12647c3867712063e1249ac041126a25068cf8414926b05b423287f701f217b49008f870cee24bc7c587f7157e17b42e98267166d07d603088c30fee12640fa8933882a242644884bc83eb12640fa806111861fdc23280f90bda479c09789090c7f24843c78903240219f464c83ef9036209a0fac06111861fdc610846500fe16640fa8c91198a479c114812f199210542a9811d249a094494b80f90bda46e441b41f58fee01043528499083e467c20a85ed03ea12f4992808723ce45b41398277025e1684226871d0c7e086c15583e707de20dc08e81211d3524be24985ed0ef204848ae8698920712b4020808723ce09c409786bb220637e2461c061125e230c6118db291873b1c22f86010c56186c461884b1205230e24784e7086e004464888c304b624cc49a8415232630945ec8d6d1b764654309493589ce123c2f6801d0e0b15443824933a3ce010424c822922da10549758d6d08aa49042d084b8918736346358c69118524be497884b1b4524be24784e725d23b1c22f86010c56186c21b8011001e0e640b6892f126632cc6f78bf7117924ce2738c87117a3d62497c041125e32cc450919f1aea4bac20a492f8082366422a9183114210549758e888733126412b84bd1096172c00e86910eaa2f4c5974061926a0e640308f8291f7174c53347138bbe299a030c4990082021c1388caf23ce04bc231802f097a172c47d84ad26ca3554497871301ea03e403087931fcd24be8f3812f26ca12b4020808704e200bc6aa8713125e1e4c3c784e3125644dc83b92dd126523ee7d188fb14cd221635e86bb0f1e1914442493f8932246a49dd1531ed924d61cc892d126a3e2c49cc5d914cd24d62318499255a105407c92af097a172c900802f23ce04bc7d68cbf095a355438987930f1e24ac48e92dd0c3624ce32285ff137a006c970492f88c600bc93b84370a6e192c8e2492d8b9a282a301c60308991c262e085350e5e1c22389c041010e1c4c8f3420f8c02083a495c4750aaa41dc4ae456b8922189c208856b0869249e33b84910c4e104421a84390e1a004c3fd880b1811247e89b8f5e8733212c24c83990979247689b882692374abc7b7463f8082107c2ce85a1028a353431f844c922f36549578d9c922b1de491449118b26457438684e10eda462c377890d804a1fea484c7f71f09241e3c986bc9207189c6de490180f2368a47fc6450cfa17fa46dc67d1ad51ff646d8e4e8fdf1fbc3fe48fd8bb6105231fc66d0c7d23ee2e98fa891ef01e46d448f38cd2195a477ce411ace32cc70f48eb918a1dfa473cf63026e388a462c4ad118923962ab848c91bb01e46d648dba302401a46bc4171156291a3ebc4af0fad234e22884551ab922ce25788b2919b22ac52448c788ca427a462c5570cfe123245fca111edd22f68ca8b18916f0ff4998827112b22d4a192c4b1092619dc179824124c60c92458c0a511611d0e03d86f511450c961928d310e85153e257854e9167179c2a687d10926123426ec493112a1372439c65310e626f2458c417148d22ae3df8f6f07ea3d8244fc54d095e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12649108f1683eb137418281f5091e2f3c2768ec70bda097430d8d8f0a8304846b544dd89ba0c1427681f588aa07d2276d2e91b31137618284ed03ea1372276c45509bb2f3c6ac916320f6366a182c05301360c1219ec05b1e210ade2689288838b098c927405b856e308c19e802700b612640e2824b04b6137420a92ad04b636a48a98fa489bb0a74041807911ba2f5405f42d5a41e209a0e2c33d004e0adc02d849909ba4ab40e291531b5107166d491e7025e41bc138829d010613b40e2916505a9071611480410932107c7d393251f4a19ac38d81c489db08a47d144dd856e009c02d84dd004e105403c89391b61137647b8414891343f435d433d856e308c0138499120224ca15bc84b00b60adc013833d0932026c221d2af1b6108c6257823104860cba19ecb09004d0ade02d82b685ab12b40178d5508be221215bc9451c59016e16a802700b6096412d824b00ca105415b8c2308860cf44cc8493122a318a221d2e90fee36b219ecc2304b226646d1824508ca449c1148f8509ba1f147f083031ef90ade0328415056e0cf497487f71dee36b219ec999064a389a15bc415056e4ba43fb8ef7109d0ade15b8e27015a29343e28fe0856f403c0568e5280b70b540328415004e016c24992e9056e308c8c9822923ce04bc19e8dcd1ade1bdc6e883031b9d0cf69748493048a119419e86770f8a110c37b86f502ee3a8a221d00d1d423ddc2ef855307ea062c17280e506fe20c4839433d88ca091489392e909260cf42f3889509ba1f147c585df06063f841fa82f903160b940728b5922322c6a19ed00d0606402a15bc05b25d20b540328415004e126415b833d0972177c22183251cad110e97484431cad0cf6032845511a602b41798dce856f4ba404d824505c20adc72b817706061bd472a405b85aa019420a802709320cf424787f71d8e139c22f861b086e004402d8c230452479c09785410a9a179c8e7919526ca238c82187710e8e2e9202dc45f091e139c21b800f00223b1c30d862b0c021fdc0328415093213b425c92e50b9600742a8858d0eaa016c24488bd1aca37bc2588a310d1d016e01d805a89db115427645419a3637c2276c7f7082a126468d8db08913105424c884f1a3647346fb433d85aa019420a8027067a499c8f3812f20de09c41148c230082126422784ed1a5e126412286d1098615342f384ad091113b620f8041264a08a438985612022404c67e81c48987346c806433d85aa10540138499067a224425c4443815a404a19ec49908aa346c6d1809b1cad0b56933833d25d20b54013433d804e499c2278455067a0b52024c29d0f9e0914017912700910cf6247829d0f9e17b476384e70c56186c00e855113861634090833d04b6203219ec7550c0201e43488dac85ab115448042cb851a0d8c8b141f5807617b424c805a83a3093413892b900c31e1c8f84027a69e009c03082cb03a224fc7ec41d1804e018416581d10fee36fc22a803b25d23f6c8c181f508290b2e01382cb05aa22fc4258db885ab009c78681d10596009c8a98f6d067a3da2165c02705960b544258d8c85ab0b2c0e8802705aa105476392e90c020e6477b8dbc8733096c8e642d583a2009c0fa92e91ed90b2e3fb81d1804e3d8a0e2d25b239a45dc39d86050c16130c16a905a804f07140e8854f1fda126425d844f12960e640308565004e05b41658f871c4e01ec4598f84859705b42e582e1082a03e490082cb1c4d009e0e883990a9e07142b285611fda093c24c84bb089e252c20f866b24b647348bb871b0e761804302860b088613b42a0841519f2130c01345418b9603e472b9201230233c415b82cb8132474410982470466424445382ca88870744127854f239a182c3029177083e496c39d84990cd61c6c3418399038a15942b08fed0976252c17085d30b36150420a8443264a1da41b4826f1cae026451445659fda12644a58565082a4ab47c145658aca1b563fe8a11201a460472b45658b9a174c80442cb84e20b2a0e2c1d107320712013c24f239a182c30291770e760b847f682d5004d130e26186d48a9f0e640308f88873307441cc854f0fee153c1278cb320f64ba46d6454f893212ec227894b0a9e454c2b28fa5255a10548a9802f10fa38c22b2c24f093212ec22791cd0c0249dc268860b0c0a45dc20f925b0e7619ac38d833d005e3fb44a58565082a0b8412782d520b6031401a88b88acb093c43e84ed1ce9153e2a78499129632cc2b290e7082915966d484bb089e3fb4508817902da093c6048df51ad2300424886271ebe01ec2579139087213448b8800d0a7215649ba85711aee09c487982a9256a0dbc3f5454f99660cf46d444ed8f5e1e841558e990d4d0e660e88061049e32cc1cc87f709da4ba46f944ed97fa2fec2478499097a172c2738ec709cb1804315861b0e090e667d38499255e3ec20e8cf1100c23c740e883990fee4ba44258d98873312641cc84151dee13948a992ad1ead13969568d9487330e6424c82fb1096245a1ccc84b0732454c4a58e1e8733252c6ac41d184ae41ec0e843058fee35620e8c84b0932107c0e88305082a4ab422f8d9507323d54023802f04ae4ab48e684bd0c02496c93b88b90a7213442a7919b02ca3a1a1ccc5d509790c160e882fb1096095c2b28d9483a3252c12b8e1b1a82388205dc02f08c6) (ReplayFast.packedGroup 6 0x113c26c802708ce137460b8c1b0fea399c29d856d0b9e39b23fac6f70bd6054c36a4467804e119c60b8c5b00d63c2c694446789e6180426c802708ce1f1e7688f0b1f35119e0138677095a498c2ac8e2b1da23e8402381650bba1b0c04b8abb0ae63dd414788810eaa004498b869a88a3113c26c82db047e00b417782cd176619847ba80db0c8e16d40f780e50696009463080c520ae02bc07c84511cfe1b0c75c4451814a11444e4831708ce044a3ddc8c50f751ee60138f988e0f114c78446dd895a123442492dd137a42ca36ac4ad08ea47fc42485c125ba1e3c27e89bd0e6a198433385ad8c8e4d62030c4b1025e023403085ac8da33b0c8cc8f4c8c7f37848cf8d828c071c6474f45bb8082009c8cf91931d6516c64a991f08a933ba48cf8ffe8a8f009c7488c1f1f35150e1fe85dd170114d6250853b0ba216b2261c3fd055246f40c34463849e3c52221c793073b1d0495e85bb073a221c8968530873b0ebc3e342eb8b62063a10bcd510d7507962508ef2820f381c99e8dfc804f212c1758027020e079493382171b510bae0838499088508de132913e83cb212c9a781e48417094c96d41e5820e368a0e5c20b235d041e0138107046e1c1c08386d5020e0bac69684991211041e24c81e508c6009c3179277047e041c0208543010a04bc0e593370739041e0f28027186e041c24c81cb0da21b720e5c415020e12643dc410783ca009c24c84bb089e12f42e581cb0082252c8f3812f047e18bc4ae927723be11c423a85430b82041c1cec23f01f2414c29a85b5134e249406d839d106d041e11f8107186e01fc20a80a50bb6467c0b390488397126425d844f03ca009c61b823f0c5e49dc26884c301f2251c2a381cb20a5151e24c84bb004e1b44317895d08e2113c93b823f186e12f42e580f920a600d44a385432492391c737454389e2142c30144c389320bac25d844f03ca009c317927709a208fc61b8257097a10542ed8d1b0986150c0e5c047251a072c6ff45438c5e49dc2688c37005a22e48cd8eba898710542ed862f12ba11e4238823f24ee041c61b8e75047e477c01680470fea414c45c80f501fa148c89d84510cc6073e1fb81cf0c9111468e1854311e107961758027038e126420f823f08a201fc020932124ce113c2618c9119863314042812f20de24fc7de894901f220c49268e93199202bc00581fd07de3f0492d85470a9216147b0825d239a45dc2fa86fb03c9161607c85ed117e012a1f7c5ed0c3a24843c783ee89871144933844f2642009c11f802d0932252c8f384bd0b0a130c31f8f88917f048420281b28c7f113c0138499097a172c8f3812f264208fc07c8831249a18fc7c288a11e6918fe8f3812f0c7d130e2e5812f00fe105403280a50baa346c7c48cff09864ddc84f458588a20bac9908f8b22d23e0a228d26708a2113c01385850932499c22889328dab01e420a42eb85d61b5445f802711ba30dc24c8079082a4ab4181904c917f22fc36a8027186e234a45fc8e50daa0bac45f8fd691cb0bac4a58499004e237436a8fa51c624ab4368841491bb1b54469d34f1f0d1b5601382eb0d4a234c8a986d5269e23747b1802705d6252c945844f0b092376175841506063dbc175841506064d3c352816d12960b8472b807b1166403236ac2eb0d4a1b5401388d384c208dc016862926151b56013851505d6234c20a934f1f063d8c175894b25221b52469d34f0d9e3e0a458d2150d790bae45882eb004e22de11b87078c5e118c38348b185d6026c0b688b1127a3e1a458c0270a2a009c8ac88b1004e098404d8237116e41bc1388a3512f522de72a8e7308a24542458c0270517098411b802d0c5225ec8a382cd0456269c44e828a85d70bac3fb82eb116212647d292af1f5d22c628a802685d74d3c7c3934f116205b41758f8900fe009c3148493047e19dc30e82cd0d321db43b985510dde499c2278bb311221fac052489180ee325c44842eb804e0bac7e08cc522e638da175c027093212ec22782eb116e395403d937f1166105499984bc916f08fc314844f23be45cc7218e5707e61fac0528883882e292a175c2ef1105012e11f802d08ca03e4829925f0096102c175813c91634d3c7c18499255e3e2a2c2d37f1c4d0bbe11f8bb30c3a18a48ef802d04ca161423d89a719624864177876f00ea1bbc448c5190a46133a442d3070ddd220e2328629047e477c249877904ca1614406822b0fb232c4177867b0cf2380440d8649099e1634288866290fb1de48ce484f89264cba413c465116120361328aa0901713c4924404988be01223feca4303462dc23f5c0f9092618a411f913f08ca2ecc132877181b616d23b4c7631ef11c6e4c482aa8e2717ac3c7913c8e0b046c1ad81148da3118c9bf442588be17ac7df8438813f027c212460b9786181600892848b3719ec47245658cf24cd22a7c6f5033e473a276c4910b3d13760a7924488ab0f8c55d433d8c4e124422f84390026003c7af84eb0cee1fec4058410860b0a743e78677125e17b4249811d0aa6244490b41f588be14da02dc29d0f9e3222013d34f004e3bdc02d80271e2207d449a8f1683eb1fdc6c5402780b607d4013841519161264013829d08aa010420f93251c161c747e641f5867a009c14e87cf082a016c0fa8e1119123c620fac415053a1f3c0fa8c8b08aa)) (q (ReplayFast.packedGroup 6 0x4bc138807d0cee124c2a9848d092e0a7401381b10b160b9408c834f03d20dfc1c286b90eaa18ec34c844d0c021c7c06991a703b5162e055883101ca3192182c1070926154c1208043004e162c60d83048b1701f402191e720de04bc138825103d21ae43928304820f009c0838e90899312c493191628847009c71541078086041c21180271eea1324715809b1e2a3b4449b8da68993009c8c98ed08847009c02191fb1c560bce0218677095a498c14e87cf094a010478491e720de113c09782710d7647c431d86470c8a1e4c22684f10bd6483c384410785e6010c14e87cf0cee132403d84b10136498c8b180271f32041c0138ed11f0247646d342f385e6108c17986770926195c03d80271c561294481454780aa114c03c8d7285e7010c14e87cf05e613260138e2b004e0b6a260c0271da10e262fd85fd0cbd0c7e24982f90e2a1dcc2ca4143892619dc2f6811d125e457498241058276050a038c7730eda43048c54043863e01c402187eb02090b6e7cd88a11d2108ce23e8bcd0d79089e1258253071105be249869920d21632038c02702de118c18f8105008611942f680f92402124c33b8ca7125e01c47ba8267227e48a430c862522ba1db440d86ef0a6e196444881a11f420fcc596419b891a42cc3278233042d01c624986771a6224bc9824017a2f619dc24990631eea195c00780170bd221d47d083f31252069c0ca8879122637e4902850900e9010e038804280e745cc1924071863e0414038802708ca066c16d81b10c5245cc016823f05de02940398bb301b64a320d8c19b09263b0c1928e190082464c74286f7233e3d32038c07102de071c08280270cee06c476880a5004e089c2258f7507e2220a225c4930ef2213c8348698844f166401385bb1bfa2ab473641b189260c941208c5b0aa646d461d4071804e06c47cd844f02de093c0e3831f020a124c33b84ad0cae1d0c2cf8017001e0294038887504ce1de40b9c54d0bce473c07a850d0b8205cc2df41b182de093c0e3831f020a124c013867703623bf4694903f064a0ff468b88268363124c33b86570e86029443a885d04cd05be013831f00a6089c082816f1dba06c43f58f268363009c18f810500a6089c0b78edd092619dc0e383251c76129402085ed01f20214481812f1fa2228474b807d0aa604749269297242e09440d881b3099214140f48a8882df3344249867702de195c7e884c11e4e45cc22544c18cee124c0b786571fa2071c192844b845238ea1c4c88b1ee90c7e0138f67004e0e2418f80428713009c6d3804308a600ec20f86830d4a41fc216884304321bfc4178a690896033c26091b3103e169441985f50c21010e02187b9004e4ba47c040438ac2010a18fd0811b4d0b6e392831f06321c8463f83892479066e34182db033513160ae884888cf011c8b58465096219dc35d91f1012e191c2db91c10b7a47249c24149808e08fc01686f325a1041601380431f31032e4de92d08087009c7b380430292009c65380cb004e3e0419e85468197010c0a480cb020a009c33b8f811f3610447af853b1215041683782710082129433b84ad0d7618ec2f5880b0899032e0658043029201042528027020a18fc2a486350da2087402c80e91da1041637b8491020a4012065c0270292032a1e3c0271ecd0526013915108a6369c013804320de329c13884a50082021409784f30c0245442278149078e151c07c8677095a45942f591f10daa1b7434e84430d310f1e03f80a505c704945024149804e010c65384a5008202140979151089e136427980450d061a9420f814905c6181c307905b01620f1c6548f9b0a7619d46a642e3878e107c6548f9b0a760b8c6a643c7a2ca1fd20a4c043094a0104042812f09e6180426c8027083e052482d80ab0f8e0b6637b855919c60464096858b072e1a6a0a4c04300fe0294013906f194e09c42528041010a04bc3e38677095a459435d91f10c8e1e4c8e48e0d1e29010e0138f670cee009c021814905b239346fe84110a7e02ce3aa80b285b3009c258807b0cee041c7c041059b9204147744149808619dc01381491c9a088e24884110dee1d54733853b0165052603e84b10cee041c0138f80820f10448b887550a7202ce8f285708087010c013915109b2114c6b081071ae614fc057936b21e6491c99e80c7018a0f1c19480b301de1f2c3ea8de70b9e0522083c4f30c02454492988bb08a6113c26c8045004e041c12782d908ce378429d82230ad9119e0a784b10ab217ac89e8de725ba114404b82d300320d3c987929f1ee9114635a91c30e66197216cc0a91b063c2c6f0882d087e04b41cb8ef4820f12c45f5860109b2364c3798107029e0b646f0853b25e60b8e26285f30ae10b662ac85eb10924b740f983210e662eca083c0a91b063c2c6f09129105a10fc5fc800d003604b41ac81f3196d010e013915300863e02065d1531f01010e0298677004e01148a884f30c02114478a8467020e010c258918105b223a417e93811875010e26c841f183237f429f80af10064dac879905b018e031406583c700860b8c86a42d98962498c461410788ce1364013810705b2316c99e8c3a820f136408342d9804e1f1c279860122a2113c26c82d9267a3a4216cc6770962498c26c82d91cfe14fc9b585710b961d5436a86988ceb19d42b84467a2a2) (ReplayFast.packedGroup 6 0x10c33b8fc3044e341c6818017202e050c0e8c8a11d49005e0218fc304ce005a066c061008601e48a9817900a619dc341816d1efe011423280f90bda48040a1892f03a20a6419580cd05de398c4f08e5c819b0bdc0668f428657119407c85ed24021bd48bd89432165033617b8d131eee40ac75483f305ca02bc155837f0186086c10a8351019a43b217bc8fb11423aba14ccf251c723d847b78e9505ca02bc45080c71f8e134414c41d181b23c941298f3282a310b4300930480c30184077c0431f1901860218f130086454c03c838503a2054472d8fc5204a343c341816d049e299c2e9901f00c23a9c2e58d0d008a10740bc8053015e0bdc21780c5018e416c06681d3065200fc1559091065603ba17bc4ad01f2119433b84d10a5e14dc280872f05ee312c43991d102ee063436a86dd0f7616e49a241518d0605b40a88c151cc6176425e82ef00c24dac6fd4151893e0544127891a82a30da4029842b127211247578939083a136492380af018a0f040a8808105511126691868302da01848e3902a88573dbc2ec842b26d63a52215cccb0d0605b403084d9060907467c784211c72391473185d9255e125c0e8442192723e5a1c2ce4b1fe624e47fd4305896a3f1a180c24f1ec90bce095886a85df126c24f8e5c83ab07540db42998926153a143c265148108d634b8695220101c633b811d0aa601c4486918a84471e9c57641b18926154c1204071892604742a980710d31054626c905b09e5018623287f48087010c0309187053a1f3c0138151065a06c40f285fc8363010c03081510c5208e4166829d0f9e08d41308a7312f60e8416182870ede18743ba86ef2432383c1ca842b065a461c27f81b10142079623282ee836318a413082391962269c79480f321c605320a8c15100c2010c1309187004e18a4539897b0472269c62b832d0bfa0a64829415182a212b4013804300c209848c386770c5244bc539823909263e0403f8055089e199c44388b082a301840a8804304c218a411c883b243232c411191e720de04bc13885b1023105460218261230e18a4539897b047201e490c8c5719620534239842b21b206341838fe4829b0104013814d1d3e45b47ff414d808201fc0a64107a4aa15ca030c1b102a2010c33b810704c612fc14e87cf004e079403084ad24c617d42fe828d22de0b4c8f8864706b2108411882c280c3009c02186770f8a098c25f85f50bf617f4021802709823e6c258828d23e21e1c131829d0f9e0d8c618916f0cee1f14250853b237e0c042e884d10eaa16a4030869b09e24184327864d22aa01349a482c283cb010c33b81070f8a098c0a881b1053a1f3c03f81e5095a479c83782f3025e09c405082c7058a0f4c35d8821080602d483242f38cee12b493182630f8a211a0f2c041094a010c13184bf004e07941798ee923323ffa179c041094a01fc2f941e58086098c25f824503ca009c77482291ffd079602186770f8a009c7cc804304c641bc13882c3080613cc300883b0d36489c8f841b1820e010c13184bf004e3e0433b8043053a1f3c2648f29004e0c120a8c0430cee041c13184bf053a1f3c01381510362079425692630bea17f4146916f23e2191c3c982310e560cba0f2c0430cee1f1413184bf004e0bcc2fe828d096247c43c385fb05fa0e147748e9f03ca3ffa1c2c78704c6009c1c2907f08a6084c21682c30c020f5c913869a870b0bf46b98d8303ca3782179c043004e17d20d8c151008619dc08387c504c612fc14e87cf004e01fc25280410362479c8378271044604bc1b184ad1e121aec8f8844f0c76191c3c9844d09e20bcc05082c50c9e1a6c90c87550b82172c62f8e9f0e0e35ca179c24523920b0c204925f24ba0c82111d1e7020a009c2dd8efc8363009c77d91931d6105460218677020e098c25f829d0f9e009c264858b05e6009c021867704c612fc794829d0f9e13248f3860300820536013854700aa45b4369410d8cee1044313845f089215240a6815120aa32542d6810c820f06c40838043053a1f3c1118385089319dc208862709223d7c22f812d08720044009918b0ff615749329136870b06c40138223070a041c02184490a6a17d42fe4535851a05942f444498362009c1118385008617d42fd85fd096245bc31d828d23e21e1c2248035007641846c18de1025e14d2224c0271f36128422491751f0117f672686811ac117ee02180271ffa40cc6ef8e65094200ec229915f22dd17d604d8e2a84470e140d88107004e010c14e87cf0cee132473282230b17393402a845319ad0e160d88107070a479c837812f04e217a42c545f380aa114c3699199115917a6256855923e2254c971458b804e3e6c02084a5004e46647684385870a19dc0218411053a1f3c8f3906f025e09c41b185498c4e12447af845f0872004400987fb0e1a44dc211c74701bd0e1602180271f0201e403f8305a2ea01520f4c5d719c106c608381b10926154c120842283630104083807d0cee124c2a9848d092e06c4313841123ce41bc0978271060a113c224863b0d7207a476f81190b12004493043058aa610e421a80110b12462a0d8c041060a041c03e86770926154c24684970cae009c7ba81b104b21b420d8c041060a124c0838553048219dc03e8657004e3dd402191e720de1524022805508a6113c31f8043048a))) (q (q (ReplayFast.packedGroup 6 0x1ee23e3d0151fe631646ea47b99f1a3dfc85680548f1701547f84775a02a20e47f9474d81b6181229bc5ed01f2206c29b463fa6ea1ad431f47439ff64544812472b9f2e1c5637b8f8c8e13489c1f183e111e11c1e2f68b8087b3225c1ec86b88def17642e9901e8dbb05b468146db838607ba36ac15b22151b46016926b134e433c0524681816e038a33ac4151ddd0f963c983e48caf04ac3198ac115ae0dbc563405d80ba370a31fc5eb227918ce7f191511fb9189627f80e28c333f0c2e98fc68c233f148a88fb8860b3f0c1828fc48c0f181c7b9448387e6120a303c2531ec9180e7f18fdd020e370a2c9c1a1035a164a2ddc7730eda22122dcc8df06f515ae2b58f9b0b9e3e62084c1090b7216ec5ab8efc8bfb19dc931869b0eea2f8a2fdc33d0f2617222fac5550c6517ce1a082868bd3295452d87b1149504260848d851e0516ee2eb85cf1df516e62ef87c90ba63c122d8cae115d21ec456645a99ffa173c7ff456b8bb2174c7d1429f943228a414f8a2c8ad32eb45d587a31701153e3d78a5c8a9304941c680de8a8f40cc2798ffe8a6b2acc7ba44ed9456286c1b98a1c89bb292c521836f14b913264a9837a8983292c44c8a5c897f004495144b59496296c3d38a5e8943297452d87ad14950bce03e82f286bb0b3c3a6835d0d6e1b6a1bbc6b707761af20d8c3770361120e5b68b5b06e62e321b5c7fd17020dac5b442dd829e30d4088855b0e8a0b74446860488e72b3454a82a1155d119e4a992cd21410de6233847306f22e62239ca7f01822dda233cb6516ce2bf45b18b610ad229f2224d1b115c110ae4fe82a113e90f7e1f1818e87832ce458d837316490e16571837d95e22b9c57742a382c62aea086c5ef0152043452482a314490dde1bb837125050dde517837714750dee35b82930d7907660ec8a3906de0de4517433d87c60f7c35e432b86fa2aa491a8a9c864b2eb45d487a717010c061808b1506f62d741b88b6e86030f9c5aa8b148213042424142d58ea20d82167c953259a0d8214cc15d0f26170a077c3e3244d005e00b80ee8363286c50e836b143d03c624f9350802f03c402180171b49054609d81e881e303c4021815125d23dfa0a8c68302da0c94249867708ae316468b815081e303c40218f12833716cc2f7410d815217bc50b40f181e2010c7c740f1802e066c078810788ae4542078c0f1096201ec341816d008619dc08681070bb23fec8b88539067a0caa083c043096201ec33b81071efd066e0218da482ef113c8a79374820f45c42088539101d03c6341816d002e010c33b80f1020e375472d8d0f093e38148638457025e3fcc208833d0a92407c4508ea6820f005c02181b1020e115c702935d1cc5041e021801703621a0c0b6929105321a0c0b6849f1272431c431812f04e20d8c7fd867708220cf47af87550a923aa426882ce81e3005c02180f1020e05dc6ea8fc5203e066c62c8ff283371a0c0b6833c82ef005c021819b02ee015422b81b19abe127c9578ddc8337005c02180f1020e1a0c0b682d50602010c341816d0cee066c0d8853f06560e1419e8e4a870b12b429f844f0d0605b40218677093e00dc042813110c6105413883630d761af43c9878f070a3fec32386450bb243d40b943858cee12b435e878f092244ac208862704c64bb2195cff5016702cc20843019f720cf47e342d58d0605b491582999c960cf472e41b19d3a0cf4754419b8d0605b46eb833d1b8d041e021819b020e375462c8fc4820f126c2e6928f020d066e24d80430336375472d8ea7006e455a0cdc04325fe113c29d85cd0cee066c450856b1c95066e74e880f0821041e6b888a11abd03c602180f1020e3f140bbc20922a1041e02a8043215903c60218677020e03c47dc84ed1f8d03c602180f11efd05ce2f582d481e31a0c0b6867709221bdc68a80f0820f010c33b849b02e63f147dc85cd0a76041a0b9c043021a1a0c0b686771a1e03c47f9410d80863dfc29d85cd093619dc083c4b9089e15aa078d12b04c6043200bc0ef0086005c78940938bbe130a00bc107002e010c049841502e603c43a18177049e066c687868302da119c3c59024833705cc0218017020e024c078874302ee093c20a80470962176c0cd936b1d5d066e2ed84c282ef026c20a8e951f8a14fc2ed936881e3005c049841502e6041c341816d008603c4192901f236a3a9a078c0430bb63c2c9b58ea88127041c341816d002e12c4021918111d204bc0bb8093064a48747534093896223a404c8093246e1a0c0b6867724c603c484c8077089e45420bbc4b111d204bc8c091531d3a434c7fa4107802e026c02184dd020e05dc0b288f104e2026c180819b26623e5a0cdc09b1ec905de00b81b1020e05cc0218f8f00863c2c7c841738086454c7bf4107802e137420a401781de010c78980431c52010c00b84150cee041c0bb829909261de434c8385095a15342cf8173033505de02181070602005c05282671451041e00b81770cee1f1420a80431f1e098c8a985db020e3dfa0bbc043002e0cac20a8245092619dc1c2859f0dea42cc0bb92a902464624465438594ce0d462ef85d520550cae00b829980863e3c24f86de844f1fdc7c7410789b2041c27941438a76173c9b440cd9ede3f3c7648fd080c314ec9b44017808619dc03c8061019a39646818d07125e) (ReplayFast.packedGroup 6 0x124c43e912f082e06ac8bd86f50826003c0108ed6835719dc00b862902ae124c897801f10fa105c3f58043002e18a433b8157092644bc14586830dba1a6443e801f082e3dfc19887730eda187437780a31f2e06ac2f681af94aa296c3d28a5e83570cc420b83450bda1384209935707aa1ae43288a4f0da606ac2148a508357283c52985a314b1055e33b81d1095a498c00f88df002e010c14986830dba187431485b90f1e055c156841708260d0419c8343176607ac94681ab0d2e414c25680a305e617ac221848c8357181422781af1086134438b90f682af19dc256926311be1874314823704ca11ec2f985fd08ea137420c81eb247207cc28180b702ae17040d580e283a3005c0e8823f06f608b62328bb283a3007c16c83310eaa010c00b82930c520bdc0f280a306ba0ddc18e81d110ae1ae432a8a4e83a3005c1bd862900860a4c00f82d905ee1d540f2835d06ee0c740dd828b042e1a0c36e86770b7211f441d822d060e0f5439581d10c160462116c6431302105c0dd92c1241e104c302830b045a1414175853086cb0d9423345b189623cb2119c487046515f62ab892a8acb12bc36a42378c5208da24cc5570e250eee18883ba80df1bc403742ef89320bba290c4931129137619c873e899318842b2444984a6185a06ac2bb01a90f662e58adc87770c6c61f437b803e0a4c00b862905b20bdc20b80430eaa181c0f283e7068a0ab49ab86b90ca20dec07c91d10b6a21e40d682df070e11221bdc0a306ba0ddc527831d89ba1dd217bc67704ca1dbc41d909d0b710b66149801f002e18a4021867708f629cc34c847108ea16e446f82d885d713444218f7e85b3254c15692c108264bbc20b909d0c0a0c2c1a186670dca113c282822d089e06bc97e8530845b172c0d2811704590a4e00f8017228e22744bd428b863a0a4a00fc01f00e318d400b401f802e007c0388629047e4c2400b861d0d06010c36e8629047e0b3433b84930d321dcc3b686ef0aa245643f58465014a2242116c1d1042f0bbc80b84a91cb1074625c901703a239620f2cff11fe604fe09f8ff480e3005c314801f047e01c498441af9fe248ac7254071802e18a434180430dba007c0f28071035e02940968a04835f119411f80f90ee101c634180430dba007c1458016803f005c30e86290d06010c36e867700e212b493181af09261bd434c801f0b7506be0d780710086005c3dc80a3095a0b641bb837b0f1e0bdc250912d0d061b7433b92630f2607cc1168607042e19545148697033e1404175852c86f72c8c32984b485b301c425681af002e1ee405180430c5219dc16c87930f1e0bdc333844f0e8612840cf877f18ae1a5c17585e885ef010c443895303b3036c0ec835c85b3005c3dc80a3008618a416c8667096a113c3a142d980e212b48f886770d6e06bc00b87b9014618a41bd83bb05b21a64381888f11d50b66256847523fe14442fd4071835e005c3dc80a30086187431486830dba19dc03882d9092644fc34c87730eda3e5c25a922707b21c8c44b831503be067c17b84b5112e14821ecc0170c5219dc24986990d06010c36e82cd0cbe067c359916685270c64149836285ef1bbc05c857d23e6037a16cc2d900861ee40d7835d00e2028c1bb84b5112e1d04880926c85b3010c3dc8071014612841bb4071835e005c3dc80a30086187431486830dba19dc39082d900e208b432981df042e11c434c870309921db437783d90b6214442c18aa51cf20bda2d8c0a303be16c2290d26d05ef3dd472282f71eed0f661ec883e8993005c314867700861ee405181af05b201c41168653042e11c434c81df0cb6221c1ae86b90d7e1bb4171c77506ba14841bb407180861ee405181af0e5e0b8c26480710faa180c77c8e631bba4bec8154603802e187434180430dba1c84397876d0dde206c2a880a30c52067c8b387f50b06180a3fad0970a221d3426747d5802e187434180430dba1c84397876d0dde0b6435f889721461ae455286510a221f5477c901d1ff6377422b88d68fab29548d8861907e6292a038c0170d06010c36e8721014618a403885ed2146180e06d85b194aa49b48d844c98efe1d1c1ae80a3099114867bf84dd9d921b4a264c0db24d90b8e00b80430f72028c0d786290cee1a64249835d0cee18a434c84710e660b8c26e435d8c063dd2171c4c908ce0c5c1ae42d980860a7e3038a28835f005c132861d0c521a0c02186dd107617f433b9263243220343dc80a3035e13f42fd8521053e08b40f980b70b620b8c0b082d88b6317ac9078157036d0a7e33b862904ca20ec90c84fd0bf611ec0f58cb10cce197c1d691950c8e146c149829f0b623dba290c677002e18a4132883b0f7214841168653042d148633b80170c52099441d92190c3a1a0c02186dd0bfa06bc27e85fb08f61ee405181eb19620eb48ca852106f6198435a829f13fe08247dc41af802e099430e86290d06010c36e883b0bfa19dc406847b0f72028c0d78377096a489c3ea85ef021229523eacf8f0faa02e498847d58eaa028c2f485cb0f960bf42b747cb827e15bc29f8ea886ef40748128ffb020e37720d7c01708f618a4132883b06da194c0d7436d8cee0db20d7c0170c52099441d8677101a11ec0f583ad06ee06bc2f7810914050dde0778376835f06bc29481b48f9301547fd47b98086)) (q (ReplayFast.packedGroup 6 0x28820aac1bb002e0a5c05187550ede1bbc0ab81d1027f009c7c786f70f95010e0538703013e028c09f80db0efe1d1c0d8804306b904fe31480a7013e005c14b80a30eaa055432d8a4f027e009c0e8415782361b320aac1eb075a28120a6c11b0229027e053801712f6027c44e82610c521de411c8c5705860a6c99f409f8c6a029c130823912f6005c44e82c305362f0c00b80a704c218a44bd889d02aa08e490c809f1c1e0e540ab80270299055e0ab87c882ab029c130823918ae18a400b82c30536055499f41d58ade11a49574155847209843149219002e027c0538e0f072a07540a68155089e1e2a0a6c14d0b1507563aa80270e2a1f2c3e341558eaa05520d5c5d90ba6401a066cae904462b32053c073002e18a406684930d3223b433c867b090e451c23d80a7047e05240b981ab0b2647420d5c3f3171a2e3c3d0870682e70f1c7b240a782e607c440d80a682e7028c26040cd802e451c23d80cd00e6052441e8297035605cc0e8cf9f103228b20d5c823052e05e40d68195034206ac7cf8819169a2d1c5a78afb0ec6178a0d5c0270dee2b8206fcf6f1f42037c51682791c69033623d9147002e0334039c0731f2d03360a4883d052e03341f981731f3e20645a24173804e1bdc25e41499eea04f60138f72819b3d8406680271f8a3b247e340dfa09e404c0838df6816f14449b640a78b1a06942ca4073804e3e8202ecb9717361e7c5cc4043804e3dd2014c2d5214201f4246401f88e2351200bc0170d06010c36e801f065a029c01486751156105c33b805d02d212c49318073029202a409689fc8053037c33b868300861b7402e801f00f6005c30e80b70d2e1eec38184b124c601cc0538015225a090411a816902b60cb431a86f30c5217ac9078173073a14c42278b2323e2140432a8321027a075401481ab0e863e3c2ec8f8c835729b456c80c11569037e00f805d0cee05a400b84b10d06010c36e92630c521a6423a815b0de612c430e85eb093201c496e86ef0e620c840f982ed251a18fa05bc01f00ba005c34180430dba029c33b81690962498c039862914e648640ad84b10bd6126496e910103e607aa053c677003e01740b4868300861b742589263002e0cb4379861d0c5209942fe80a7016e037a0b4c4b10522241a05bc169009a140c5fc80b701c603d405440df8c520c840f98286814f005c11b84750c52187434180430dba099400f84b10bfa0174038c4fd0ac9017633b801f0962017446f80170c3a1a0c02186dd00f6498c039832d0c5201c420b841306160d0419c8343068a4a340f589a126de029c0dd86430d2e141412086950abe44b416e81a50a61029e0388677003e12c402e88df002e1a0c02186dd24c601cc196841708260ce43148341068a2ecc227928d0356029c0488199035d029e0d081ad070901c634180430dba005c314805d003e0cb433b84b111be187493186f304ca11ec2f985fd0742106419088a7247201be05b920f0c490176038801f0d06010c36e86770962498c00b832d00ba01bc38491f10522052202ec071003e12c400b86770d06010c36e926300e618d41968629014e037c32182e303561c540e887090e82489c4a980ef220248dc22a928d003200d491c821300ba1a5c120855f02220ac41b541d18086007c34186dd0cee12c493180730e2a01c400b832d00f6187431491f1096a0c9414880a9011a068c41f81d10d2e090434a855f05ba044405a81f283a3005c00f84b1096a1a0c02186dd065a02a433b926300e61c5419281a30c0e2a9a06fc071003e12c41b680170cee1a0c02186dd24c601cc31a862904ca1dbc06f8755244e11544d392390caa2dac0aacad5027f1dd40ab8155027e3fc20aac9190da5037e00b86290c3a1a0c02186dd04ca007c25885fd00e20db433b926300e60cb437991f10522037c08480a9021b17bc52a40df8c52483c06f823d03e6229c02684ff0d01037e9078265050e32c44d3929d114e1892053c071003e12c41b680170cee1a0c02186dd00f6498c0398635065a1c0c32880a70c0e1dfc17186950d2e2cca053c071003e12c41b686530d06010c36e867724c601cc00b832d0de61874314823704ca17f414384751962269c0538321067a2aea053c4ff099e1344291830501c60554084810c80e3005c00f8071096219dc34180430dba498c053804708aa0522053c017003e11ec03886770c521a6423a84b10d06010c36e926300e618d419682e30356029c25080a90e2a0f740d186330c220fcc56640a78962498c39980a701bd06ae80e902525fe40aa06fc5b1021219d42f788cc814f0b8c4a984b124c602a4053865b0ca61aec22893150cad029e25892630de61ccc453872f12a6187405385250a5606cc3a680df0255029e25892630de6229c33086b5012e43649464071802e007c25886770d06010c36e926300e618d48f8829100e230cc80e8ffb204a40ac24d85cd097205245674071803e12c459186510ca647c41488677002e18a434c847514e611ec34180430dba498c039863502920a4425892630de61874399872f0642013403886e5016e13fc16784cf0a46029c0ec40718962498c190804d0dde1d4c17a83650c0a2724048811303ba415c277807106f218ca038c07102af2b3c7fd40718eea2dec26c8fdd0ec6079200fc071003e005c314867702ae) (q (ReplayFast.packedGroup 6 0x1c8432e4145967a1e7c59d406f91da0ffc208406180c23e6c00b806100de0c0c7d54133882a3bf2037c01f1daa01860ab813300c205142eb914b003e01bc3c48151030e105c45581991156105c2a98493002e05bc0c888ed07fe4cb434c4191882e2b4c2c1834718662df429480db03222a0a0b7c01702dd0666249801715722e3a0c3c779109e0bc428e81871d8206aa0c3c30d06321c8c20c8c3282a3452c0a281331ece2ab4748406f8bae005c7ea8d371a760ff45568eb700de061c0d58f7502a2062c73580e501d237940239338832303045af416f970a23b41ff816e830f124c00b8ab903223dd420b8253166101be00b8fd5155a3adc1fe8d3b1a6e175c0cc81ab082e061c2d3806f14962b345bf82b10a2231020d5c84f2426112a0ccc3fd03223dd420b8253165906462498779109e047c445869b09f61c448be413380c2007c8a5814502ae066400b81331eea35e40c8410b96622aac20d858302162c7c5a08373165106668a5814500c2055c00f81331eea0544715419187ea175c0a88e6b013629ac6f241338bae06443c48199053a1f3c3e2867b0cf2064405681ab094e04cc75241ab909e341c40d41338a8a04ca0ccca610c0238ac450842f09a2213c74841918f8a19e433d829d0f9e005c69d881b109e46d475b4061828a452c030801f0bde005c7ba83f50bae06ac0d24061a296051400f85ef0322005c0e880610f12175c0cc83fd1ecd01862eb801700c240da0e8c5d71f76400c1fe81ab8f1206620c8c01f0bde05142eb914b002e098c0c88789206e400c29d85d726d106460cc8bad07ce0ffc96983dd088e0b0a0abd14b1f01051600f914b1da1037e47687950e961232053c81d09f101be20b88ab1701007e00f8f9b003e00860138f90803f007c03780a70f12008400b811d0322475c576401f83b2107403780a7003e07442538789028a005c2498f7504a6055c1f98e910a8a11bc33480df0f361e7441183ff060e120c0f38698828b0764037849303a2008400b8779035623b40a286991b4e18047c681c588a610b20d5c06f014e04843c48aec80df029c00f81d10042076403781dc81bf2bb45c781a114bd01be3c4801700de053c7cc85cf03561e743ca874b029901be7cc8045094e1e2400b85cf1d2232a47c681ab028a369c2299081108610b42698c02803f007c0e88f66803f008400b80a70f12074403780df0136124c617809d094e07647c68da71d22114c21686010bda007c9208bad0b42434a037c1d103ba00843e781d11ece02740e28289050a098c5dd8cab114e01bc19041dd9eea3b247cc41d99f0207460d780a70042005c0e881450386129c9a841d1814e174c3c481aa8387009c6d241af804e3dfa0d5cbad14be068c5764159804e3ee20a2c0990289007e3cd83ff25a6056400f809482af2ae459f41458f364b4c0ac9256814f067c0d2406f8fe60134365883b0ede01bc39a402182ae3e6c0ab8e2b02ae06ac05381af028a00820d8c2530551051613c84a70f120114127930d20de086c10a82a90d5a1aac68e83eb0e3a17dc32081450ff1008678a8ca7004106be0ab8f80814f029c0ab8f668357055c0d2c0171f3d067e00b816d804e3e520abc0a70d0605b401081572296005c7d58f6b1c5e127400b82791e32093c25e824d055246c43d78779052e2d320cec7a90f420e1a0cccbad10462e020abc0172296055c24e8199255e39ba0ccc9391f45055e82489391ced027e7a68f391e96173c04f40a7814e0a743e7802102ae3c5403c8f9b1c56037c14e87cf004206743c48f75002e0b9445081990f361e741f182511d210666748811d0aa606620cecf750926005c6f285ed05ca228453b8eb7025e485c4b4924c83330c7c55e415782ae31640cc80791b55066662c85d314ce34620abcf85002e174c94084bc81bf124c3bc812104c6311c24040a780f2037c0538f9b02863e6206fcf81014f029c06f8c5918123fb206fc01718b236ba053c017250206ac25e409f9e964dac7424021804201ca021ca7115b6030455b40218086008471240638f4e2cb2010c0a701be1de43b68043013e005c1ff802102ae01b40318199037606b40d0819503e2244c76f87bd062e00b429b80dd07ed06662f6815482af037c01080a70ee61de42498043005a027c00b83ff0c52197c25981570d2605240b983f30332260444e86db0c9106660aa898d0afd055e94a869d0cf219220aac32502aa1ec43d48bb682ab0c945c787a51715008605387790086036c11f8721008600b404f80a7002e18a409f81ef0d2600840e184b322c1037e02180df008600b404f80a7002e1c0c314823f027e099488b869701b61dfc0f78745004212cc246413f847e119436840df847e08b2021c073014e010c04f80df0d26124c0518017033e12cc24685771409037e05380430ef2027c00b80a302aa009c14f4043814e010c1328697013e005c31a82970146037c05183ff027e06bc25a81a5140904fe05182f30e061dfc2598694808718d404f8017052e028c06f86292432027c0518017014e0ffc3aa8043096a06bc0dd81a50332045409f8155852e028c0e840438c52486404f80a3014e1c843818733008622740dd81eb0cb6194c26481550c86104c27783170a0a055c0138f75036206940ce852e836327e44fd837113ed055e05182e30c0e) (ReplayFast.packedGroup 6 0x348ca81d99aaa10ec35e878f20ed07560ea81652055075614684b10ac2025c00c803501d2062c02c83e704260b0c81582d31816338a0e9c28d06c612c404b8019001a10dc21d8d5508ea18ac30d8ff90232044c2a4864f108106ce01380171f2506ae0b681a58f9e0b2a0cbc197004e10820cbc027032e009c731819d8bb21d7c0ea41979cc2005c72f4187825e41c20aec53b1f6905668eb811881b708e45d980db12f504fe707825f228e18a411c908e827b1d44246404b8096396a08ec1591f7503e624d824081a306bc7c0409f804e38a2025cd09049a408200fc04b22a6027c11b804b00e6007c04f8fc30096460400b8fd5103241bc71d409f8096454c025801700e6007c07c809f2302009c71480d104f2009c831820b1ee5034601390631fd20fcc06881b081f301cc04f804b003e460400b802701f2396c5088e6081f301cc04f802712723e3a068c2791f29027e0258073003e027c8c08e2a813f012c0d2894b1f19012e02587f700e6034404f804b05f6009c72f8939204103467ce809f80961fdc03980d100960bec04f813c81a33d9c04fc0d100e6009c04f875f1f1d027e025846105f603e404f811d027e03e40179053047e18bc00d8cb715d504763c0825711c103460ae811d01a2012c23082fb01f2027c09fc23f0c5e04fc1d585b482bb0954039411d813e012c23080f9084e05e40298a87173208fc624845d0c622c44285881506662e8c3e9833e81a301cc7ba876107e6047204fc04b0fee012c17d807301a2027c09ec0271c7224e47e240d19ece027e025809f00e645a40138226813f095c025846103b2012c3fb8f9904ae061c039825700961fdc3af809f01f2109c029845d102a1f4c068829102ba098409e415d8346362209ec17915c229c4566819707f24b2454640d180e6095c02587f70ebe027c07c8053052203441348aa681a30ebc1d3818d14f62be459683f92475027e137813c8097027c025823d0096057402580d1013e067445180271c71067624f807308ca08fc89384bd01f2414c01a8465004e127c64885d90c323f14042812f0b0a0fbc7b090bb1e5e3f2a068c04b01a205760ac809e81a3228c04f80730096009c71c8a67004e172c2ec8fc51e4a096c306869125961d840908f608097012c0ff809e8097027c0d78073013e452c12b802722d2228c068819d1cb639746098c1518fa385c2c2815d0095067623280f904ae027c013807322d2034424f8a670b9648040ce802d20a608fc01a8085025e3e3c09085852596180498c419d84ae027c039802722d203447c78c7d1e2504f63c08b3c81a3027c013813d1fba027c013813d100a01cc02983f30ec206740e380d1097611643ef88130cda1a441c388250e0218520cec07307e604f4402826f046a2cb443c8aa6827b42ec04f8465114601cc013813d1c8a0fcc3b08b3505560aa456486910d1a084c0fc84bd0c0219bc2e986670e521ecc1e6828310ce1e3209ec46500e6014c0d58a670ba604f41f9876103620aac348868d03f209dc10986010c1a19bc33387290f661e3443287e1044a0c9c0ce41438ebe447c2368570813f3d9c04f8f81114638aa04fcf9d03a601cc04f85eb01f2014c11181210366050c50241b384ae098434681b308da04bc0a991e70ce5088e039822304ab1d7c7cc422384ae1a347c0846d04463e620e9c073013e3dd41f982550ec204742b0859902f2014c59a868d0d220aac15483870cde074c0fc8277064e08943ee87e50fce218441588590f1a178491787b6823b1e041438a5c813f3e7416d809f023a046c502426195d60e94553411d813e01cc7ba83f304aa1d845258a2914ba281408e8fee813f027c16d41438eae1d8412b8a7115c22a9c3d78acd05520aac0ca838b04ee0ccc5468ac304c20d4a04fc073013e3e642f6811d15c2050c57587af0f422b345768195112e3b7a0a1c11d02863dd4580922715da1ea45668195071e3b7a0a1c11d07e62b340ca81bb1dbd027e039814300e61d7c04f856101f227cc52e82970f020eb41498a370182294204fc56100fe03e4039828b02861d7c14d82970346063404f802d053e13cc3009053047e006c65b429f8b523a7c38c8afe813f0bf43af8561013e0a7c30685a90add0a7e2b08c550a8d0a6e145811b00e6050c3af8296828740040a1903a852f1584575829315b613642d492f91ffd0a4e5ef870d19250a461348b3c80c7018c59f428b8ac201cc7ba87810ec60fcc143d2f715d50a16063837305090936686824c850b14fc057924721e615c406280c715620ca4130c8070f9a48ea128c40b080a0c82126c1992045090624f8dda847b009c7e44237804e3d9211ac26f04ae28a2028c31306220144373422d804e3e3a08bc4cb099a045a111c4f309b2448a10acfa103ff009c7c941fb8b9a3e3a0f8c2e51e95079e1d8853483cb1aec19e90e083bb09a459d41d984d22cca0e8c50b0cb906ae0ff821304f232ec30086610c76265a0ccc2570cd609e42558cbb03fe4214498894b1a3a4ad435481fb21f200f41e787f883231344624418784d228a2037c06125d215ac00b806100de226c0c38755002e452c97c9036830f452c03084110cf619e40c385cf1a4a349c48f418780c2104400b806f2296226c00b8d371a7605be33c867b123d055e14e80830c4e3c7c22f81518e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec7c740498042012408341fb8fee0082083c0210fee041a0eac25701e1070e31789aa833f008400f86de820f08b40838185882a00840bbc079003d041e367816c81e3176c25e846908d600840178f1a804300840e1404b9892187489b402181e20084013817704ae041c0c2804b05de12f42e5819f08be05dc2478ec709ce180430d862b003a1a443aa81d50b1a01942a8404b81e200840bb8257020e07ec025848f1d8e139c300931f239d012e0788021030a05dc0138683009645a481891411cc507ee0bb810708be07ec24784e710a6303a0fdc22d01e200840bb802722d23e5a0c2c107030a117c078802102ee095c013819f1d8e180430d862b0d221a2c3aa846b097a07541a8867483ab123c27385ed003a163464f8550833f009c0cf80f1004205dc8b4914b203d067e0139025252240aa0c2c0f1004205dc12b8107004e0a7422f81d5038e00c431785c7139a10e423a8185042202a42f5913d0f0e086433591cd1a8e07ec24e86a70df609d40cf4219820e075422f80f1004227340c28177004e087c811421189a203c4010817704ae08445df815b0bd61594138850d229a0aa2108c4af01e200840bb80270cea08447f681fb11fa09c404a80e902ca466c7534211804e408c2ed8210830b041c0ea803108be18bc21c84750b8e13ac27189cd01e20084013829d02ee18740c280a9189a126412a86ee830b075430e81070062117c317843908ee11d44e685c701e200840bb8257004e09540c291691a1e44dc24c867504324cc20c2c0f1004205dc0138255095e348c8128185226d08665fc86f3095e0a7413888f121261b040b2816b2382006c09281f31dae10aa0eac10701e200840bb8027043208f433a81d51e8e4ac41fe903083ab03c4010829d02ee041c10c823d004e19d422f807b181e090413888f1025e07548128f4107fa4ac211ec45f00f608f4607849902b617ac9b28027048209c49ba800d009e09548dd824d08ea131490742559a1645a4690424d8036003422f8d55123a186c8584241804e23547a091691e9108f622f80271e8e23541389375001a08f4811848f231d08f6013821fa2d240c210cc4af02ee03c40108257020e009c14e849d0cd64a2c8e68fed089e18042e5821f03f609c410c80a9082a23f48498f41006a08740748058843312bc0ad9375001a10e421d842523fe142c3c386a70c7619720fdc8d503f507fe02b89f083f7095c8e68d470df6009c4cb82a70432067e2f88ff682ef009c0bb8da4830b1e3c24c841503aa04bc40b4177804e3e4c0bb92e9020d05de0838635002e05dc41e8027097a07ec7c84177833e03c4010817704f2009c46a8f1282ef009c71480f10042009c0838627093a124414e84af08be10e40068177082a02a4956909305fe3d020bbc491004e3c4c24e88d504e205dc25d4107835e03c60138da501e2041c0c2829d026e027a0fac019006a46846714185804e36940138017030a3e520dcc203235d061622b928a828b02740dc4107846e051408380210f9e06140fa8027084e01847cb41f5802e061e03d88b2830b009c0108d871f2504160828ed4828b316401041078042041c11641218e6607d2010c021046d03e609093228043070c0d7802101f20a340138017030e1f3c1658415028a408424784e703fe409c24d85d501d2061425c812f089e2fcc83041458f9e061c01080f9028a0a34258807b004e005c763867106c6180430d862b0aa248cc33490c90d1507fe24784b100f6179c2a688c50fa2065e273848f237644248214145804e051480f82cb05c210520a2c14505960a340b282d30ab2418400c8113025a0d6c0cb4145804e0b2c20a8ea705c2407c07480af018a1344013828d096207fc81290610bbe4752085c145021503e60d78021030e1f3c07c823d082a09340138c15082a139c2478ec708be18ac21b8011001e09041778d1b1cc5093624f84e7091e009c763845f0c5610dc008800f14264bec68d827106c640ac120c4e7117908f607c80271cb6105424f80271a36409207cc22d013e009c00b80f91f264bac273848f04ba08f47c888a11d1d08f699181211ee503e601380171f26284c13885ed09ce123c763836309c900860d781870f9e008411680f925d219c420a80271d8e180411e902d1e8e40c412d85df0d1611ac25e423d85720c0c81740f9a5d219c404e84e70bda009c763845f0c3618ac00e855113864324090826d145100860c38021045a03e401392e91f2503e60138f950cd6117c10f4021830e08b401380211c52009c07c823d205219c4013907d1e8508f601b8941004e4bac11e88a11d5908f63e7823d139a113c25d423d8bda139c013845f1d8e0074300861b0c5647342a892e704b609747994021804e08b401092e91cbd0086116803700422504975802725d222847554235806249bc31185090871089e22f90770869061e0c38236833b188c7764187838606740c3413d8e9e04f2112c2bb057a0d32111ca6300ae2a420eac5db20e100a61b0874f0051074e0968a088357103404e814f096e3f7c9078c2900324c420cec0271fda17647cb4187830e05b20cbc28d06c6117c258809703a6003400d84e3226e35541b34187835e065c0d5841503660b8420a88fd033a009c0ea828d09621f3c7c88eaf241a13440ff818720c107fe1b1845f0032) (ReplayFast.packedGroup 6 0x1dc00b830d01d200dc8c1844f0276016410980a1002e0d4410b886304e20bb416483e70212062a09dc351091e139c4e68437030a004412d840b0292047c9898777242221fc16840a7807a04ec254919f218e2f9201ec27904ee0a0c00b803d04520d7201ec229237e174429d813b09520e741bc919f09b613542b78005007a1d6468885ab0cda029a13bc0770fee0c4c8cf80411f1d09ce1e4836a80bf017c36c8054842f01fc25282168443005c1a94077802e01da03cc54d221a01e203bc0d100ee0d4a0b0c16125b901de03b822100be034e143845301a6423419483271f99088603b81e7050e476406982ea83cf01fc8688054837f095c0a140d3806e129483791e7249609dc13980d3083a4c94229908120fe10b442184450b4a08840df4079895a179c03c884925ba415203bc29300ee034203cc4ad0a9a179c734844f091101de0f3835300f2007c13c807900ee087c1168739042101de03c91e7025e41bc1c582710082467c8c982ed00ee116414b873908b501de00f927d00ee08fc14584d923ba47a40934077895a1564468846500ee325c63080fd01ea338c08c849b06420d6409642ed86260bb439c831080f3125403f8055089e0e5418e835d09b21294020824500f20d3422391bf09e602141a88601025e167c33086b109650e5603f805500be09e42278395045a13648ee8210872b479c097906f04e201048cf805f072a12cc22c845b09b24772259c29d0f9e12b4122855907ca04b4602811312a6144c41843e58ab20d8c12284510032009441886c523920d6420183e4872b0c4c26c91dd0621079e2598353003e09e400f927d096e087c1ca821904ae079c2a685e7042211941fe9331055609c4109807718c2039424d8183263a47220f3c21f0482079c10844b788ca010483791e7233e09c41c5812f050612b42a685e726ca4b7442489bd118e01dc630800d0d8a4722259c4b300f209e2259c07f00aa113c1438245053a1f3c020919f050612268f3812f224e12b42a685e70b8a12242e0878f0cfa1abc27e86ef0e5e1992244c041094a479c837812f04e21222253c467023e236a24fc01f04f112761c5881a8937191c0c041e782764512082c1e70209120e3b087650631120636b8c928367007c0d9447b8dae4482233c07d0aa61232231cb9f0ed104a609489fc88bb464c16d445b853e464c1084459855a464c1164457815611460898119090a2102107ca8b041e3822225d1dd1edd079e09881e6888f0d748c982d48887113c8e94433825e0d3c60241e586c6079211ac727046906ae21981aa8857175c877406f8b3201ba038c55500e10eee18483ba884f156c4dc442588be2472197c4af065d108634a877a88370ffc3ca874b0b19105612b835288271574382440d90020522205c259080b2004663886f18c9001e003805487f30d4c02f80d083cf04ec15840218042079a0f8c02103e10bf601082fc87ef008423143ef804220621f5c021259d0f6e0108b9087ab008496a43cf804234e21e6c02117cd0f1e0108bc08763008482043ad80422fb21d5c02118790e960108d3287430084693439d804234121cac0211a050e3e0108f00871700846534385804234da1bdc0211a690de60108d0086ef00846a14373804234ea1b8c0211a550db60108c5c86d700842f243678042378a1b2c0211e9d0d76010901886a700847ce4351804240ea1a6c0211dfd0d1e0108fd2867f008422d433d80423f52196c0211f9d0ca60108cce864f008466643258042334218ec02120690c660109038862700848194311804240fa186c0211bc10c160109000860700847fe42ff8042401217dc02120050bde010903c85eb00846f242f3804240da177c02120890bb60108fd085d7008476e42e380423c0a170c0211df50b760108caa85b7008474842d9804237f216ac0211d690b3e0108eb68577008474242b180423aca156c0211d610a7e0108eb885370084752429780423a5a149c0211b4d0a460108ca4851700847cc428780423e32141c0211f3509e60108ed084df0084715426180423e7a12ac02119510936010901a8483008480b423d8042374a11bc0211e7d08b60109014843f00847e142198042341a108c021203907ee0108dde83ab00846f341b3804236da0d7c02117d5067e0108f38830b00847a6416d80423c9a093c0211ea5041e0108d9281e30084761409f80423c52049c0211e9501960108f508093008463d402798fe0086010801702da061401383031f2d008601380211f25001e17280c9018610a400383da8043012401088a300ca027a024c127009203c40138065020e0084023825705c23fd425780931ff5049e0108049035e03c60328027009200840938e4a80cb01940cf8021053a03c20d7c29d003e3b32032c23700ca017c20a819f804e127c68d8f96820f012471340bb8d124d8c2174065835e01260838017004e3e4c010819f0092007c0328107004e10540d981d504ae02ec25880471d02130c81240bb994602ea0cfc0210092007c20a81b303aa009c0cf87f71cb506ce0248236833f008402481b3004e041c00b87f72042127c0cf41b38366127c0fd8211004e01247e28049123508460ea822c8367008402480f1803e1052024c0490366041a024c049116e0082024c211009210540838017004e43240784211804e)) (q (ReplayFast.packedGroup 6 0x39c13c84ab000a02140058086800b091422f866b006a000400288c90b1e039406284d10ace21c4874860107aa1a3a005c12f0cd605740c4856100be049422f808105ba0a0c2be8287083e3c840058119072e0e4c03981c307aa447a005c2450cd60094055883103da002c07283d5013e03140618567039a1a3a053c45f08fe11dc8dd84370e92205a004c049004e029c00480e782e60a4412a8198801309140c4845f0cd612ac02f827905ba0574004828305b615f40fa82871192479c072812f022648fc05580b906b6031483b81bc814f012422f84ab004e017c03f80a110da163c29c853f052609e403982db218e4774709812f09a218041584049804e490c0a4402786a60a2c00787f71d8e19c4300802705ea0e640834027891e117c273843700223b1c315861b0c02017c338800f006e029c03280f10092009c255919f010a06140978131032e473c21182ba814f123c27384370022017c03f87f70142096c99380a701ce0584255866b218e1a3c3aa91cf262604120b0c00f071e0dcc97d90c505ed039e00783c7070a06643e740a7891e052405380e9080902f6271875a80bf017c073814902c2055c05e835282c305040a3c14b01db00dc842817281cf052c255814100be02f4863886304f609f4039817902c20d4c12c82e508be3d7c974849109a21014148825505164b0c07380ed1d92051a0b0c3530c6a027a05ec14b017a034e59a8072817b052c02f814900e602f468f825b22ee1d5447a828a817b052c039805f028212ac863812f029219ac01b908508be027c05e89cd223e0a2a05ec24b0f9e117c0b982dd07aa46dc018862f0472299426884e3033a0b7c20980c7015e0b6a02fc0bd01a2034c03f814100a6017c0a584ab22220d1a069c07f0282014c02f80d2817b02f4143415380aa0fba05ec41f0d06052c0a0803701a229a4229907f108603b405e800b129610b442186ff03ed052e0078260828305dc149412b8292028e12e83528047008c1d8407982660bdc8c2824080ef0e5c21f812480a312bc5ff404b80f6072a01ec6292415003e00b835300f201dc01e814b0146003c095807f009605fc0a4801704da1e04547404b88be05240b085eb095a005c0188c490c5e10e423c8475115e014443d84c5009607cc3c785bf0f02120c286850b15ae29d45728a9706fa015c0ea40a382ce0f540a9803d0296059c1b4807702c217ac007807f02da05fc0a080a3006e491c0b9812f013e087438d80588283054c0bf91350d4a0a7429f8073050e09543af841f094a479c83780af0ae207f4237814109b6135413f866d0cde1fba0bfc00f051505b60fd83cd035e08f40ea853f21e6491c20f84a50ebe11bc2b881410cda19bc26d84d51011059e03f8077007a052c0b080310bd612b422f8c490c5e10e423c8475115e014443d84c5009607cc3c785bf0a1a142c331864704a230b41904161803e0624117415380f20b6a007c077007a052c24784e701f2052412e848f09ce473c3aa845f1d8e10dc300800f11e61a3a0a5c07905b62284141410f940a0ebc52e4079802e0d4c03c84ad007a054c2f585590b8a1e3c92484fd26ca04ec370814b00ee005c025907708be01fc00f80a30f820f54134801113ee46ec21d811b021e13ac200814905f213b20a5c077007a01e425685eb02a615649248161027623442e284fd014b1e3c041c29d0106117c83b80a50b5a3252052c29d0106415483b814a80f3088403c828318aa01ca03cc077007a4bac145403d84f20a1c22e8279002e0d4c01e816700f205ca01ec0a5007a0a2c1c58296814b09e400b835302fe059c052817f00f2005c03b834702da096c13b8f6e814b005c1a980a502fe059e39c8072814b01e403f80a500ee020c192816682771564422407984f200f409d807903a60a6c098924680f30a1c03b829d0106464c1d580790559074e09d845c82ff076c03b413b802e0d4c03f813b014207640a482170ac2005c3b2878103a504ee01e81d90292085c2b0801702760d7412e8211164210cc672413b80ee118401e81d90292085c00b817f042a1d8c09d417f8ac209743b291e7025e30141a7838302fe083a0ecc217007a005c03f8229014207641b38037042a03a42ee80590316084c1f3835d20de09c416441d9850e08a42ac84ad094a07641d688d1025e431a0ecc041094a08a42ac8085025e41bc13881d909a247740ea80e900b20314109845683b341bc1388041094a021409781d900ed0ac621d85c700220f5408c8113072e0e6c5118a2714561a1465041d98eb60a7404184ad08be0ac400881d88563156408c8113090a0e5c163422984520a1a13bc5dd0ebe47744448636845301dc14e8083008212942308085025e41bc13883e4842f01dc01e829d0106085c13b8297045204bc8f3822c8453052400b831d04ba08a214bc559095a01dc24785e709ce473c3e8875b0c261c2c93a844f1cd2474c11e427780ee00f410b8149002e1fdc116831d04ba479c0978229980a0c641a78b20842f00f403b828b0ab2179c08f88e283b71fdc145413b8ac204b40a487811412479c1fa812f15a2301467183d112264a64418403d807a09e2053c14909ce123c4e6843501e245e4300840b05ca076c02b8a32807b00f4053810502760c341588037120904ee25490c7191d029e01e80a700fe) (q (ReplayFast.packedGroup 6 0x16241b480bb01361fdc06888a30926071c26882670dd61a82020c0bb06d2010203ec29306d205e409680bb0083026c02081c704ce0da40e3801f26520b9454d404186d20362000c0bb01a21364000800fa37e0a0a000c0010022003c03e84af0ab21234352816501a2010433c84af0ab2234403584f322a21804227828723b20a4c00f8b5323b6417433089bd07c2205a036c23f0b2e414a007c09b0526004405680d10082136407484f322a2032430082df001e25ec131840d046d010609b82b906a5004600080d104c202ec00b88a3026e0a4c8ec835d23b203a426c91e909e6032411b860105be08e453291bf251a301c120400181a2004426c808500020b3c00b88a300820a4a008c2db00da0a4c352801109a2021629f88030ada05f48cd406d81a20a1c010c45322a1000600082d8803f008405d806d002302ec04d801f011202140a48261052209e412a8011050601cc1f885d70f1210ac0f4875d089206c40c587b7066609d44874011810a02ec04d801f0022048c0448149008e1f5c0398271041502160088085023e008406880cb0176228c3bc849305b646d48e78282810b0084068828b0176026c008801f008e228c0428125018609e4785809f0506099406340c381860394044828b019618f403940c381120a2c05d809b003e0044092824f01960e2c16e84d922a23c2c2278283095e05942ac80c3072e04642bd88308187022405d804714f22bdc039817d098502ae1fe8072810b1804279828a8023022405d809b0022052412980c3114602140e38267154602ac0e38a93063e380c8bc87d8815713641454085811200440a480c30176026c00f88a304f2027c1f8862908ca06a2008c02101a202ec04d801f04f202ec04d80d30516021402382db22a23c2c227828302ca1f5c2ac8ef1022a004405583590ffe25dc8e540d38176228c042884f05b5021604280cb236a0a0a042c0c30176228c069828b00a60212069c54d17c1032e05d809b093d022604480ba818f05943eb855904564adc01e811881870084068406d802e228c0684063847608ac64e81ea804343a40178063004221c42308437251211c423b84610176026c85e860100da0d4c8e6826080db05d401786bd011a498c06b402180c60f8c39180c7017605d44de80bb00c61c8c04d801f08c205d4017843708e221dc046928904d211d443883e3018e1fdc02392e1239203f486f802102e201b406180e10a59030e05d809b003e17ba036c0bb013642f413483e3003e192c913889303020e040128149025a17e2010c3e30176026c00f81650b6e16f446781250a5a224c0104063817600bc023806d08c210dc944847108ea025c06580630406083497080c30b82146433240c3817601b40178461086e032c0238471012e4a24031820325c20834294866480c702ec04d8471008e025c23a934d052a0f848ff85c90a2201cc85e826900c6030a065c0bb005e026c3fb8461251242f413480bb0136007c2f78109166d01b623080bb008e00bc0369061051e2aec0638175224e032a036c0bb008e418414784b101222aec0638175005e01b421b8477048e498c19040c78fee02ec04d801f008e21c423080f525c219646e2846101ea140429940c3a17a077205dc00104dd0286127828304aa01cc15983fd0856451415582a903161dac10d81f90796216a044c09b02e5021e15c824c810b02bc29f84d9241a15c414289ae810346d416d407f89b20bfa02fc5ed0a8101562ab8749091901263358c0c8083476414d403f8a760a0a013c6c300e5003e34d87550ae61774567400b87721ccc64a4009882a05ca003c42f11b20322001c52122f900060a5800112960a1a000c00f04c20004001400585e2147c427400380be09e2000c00100fe000c0028007043e0fbc8374007813e04fc013400580060024000807f02e6027c02a844f01b5000e0b98009095604d4000804500fe00140a4825905ca009c080800701d6000c09c817b06fe0e1c39e8357100e0a1c12a906f04f61f6a001c07f001200040028149000e03ac1728259095604d4022800b23ce0214044839d000600fc13e90f1234a075a002c005004f1174143400584c6002c1498287008241bc8f3919f032609c40978283089e09142ac8073058611441f3883101ca062c2e585dd05e20a2a000c00501a20d4c069800b004e01041a98049000201fc0408609010e015410f408788520cfc06280c7102603ac3f840818016009c0208353083a163c279842d085e473426b8001095604d419f88110916429c27c807318f21cec043808106ea040c2d7854a810f02248fc81310a95009e8cf828306a612ac043807f02a6002c2558087010a04bc024866b004e01fc069814907de0a4c04f824500e60284279828b0bce047c05d40a18c0210a46a591dd05150126335825b1aad00de38e871f089a0e72013c4ab23220b6a005c14703ce00260688005801200148a982928013003c02f80370016002401380e90092019419e821d00b1012600580ec804f003c1c7914105d50026002805f0011002e02f80050012124413c809f01d2474c227840b02ae0522004c99d088609e2002c3530296009c0248009000a039c03f805f014212ac13c8293006e218c074827100b2084c005862f04be07ac1cf82c080170f546a08072800b0024024802700be) (ReplayFast.packedGroup 6 0x16e05d89c9235d014605d8219015a21541b9404b815a0a1a011c023017501160a88f44808707fc4fa403d817601340af8090806f014405d4035817605942ac8119095e2344035823108a20d82010c07b0175006e074840a801f1a5484540038176012c130805b02e6006c00191810526012c02d8021001e034401a8287083a128c650911a801f006c068800f0036000c8c082930096016c0108035808a0a1c235803b038a420488d803709a5003e039800f0f0e000c00d91810526034420e8287094641fc88d846f0d560a842b187b4804304dc18282ff05f6028408e401b8096000c02d84af001e006c3a4807b0aae45c4004835300e63504130401b8006012c007805b00e21c8c1c58797268e003400d8035004246ec23a84910aca0024278907708be10ec26891370bfe18ec01e821102860d7201ec44d09460bbc19e81bf0761008623b91ba8007003c391804b095e01ec010828b0a9a48cc3a48797268e0034247854d095e01ec919838b00e2139c8e78003087a03e44e84021804200f402d832c807b00f40259181115213c402d833d043e047410486c8807b0e2c64481b280430a2c14e80b100960e2c0c3400f801e016c0b9400f80962ebc0ad85eb0b8644f42ab91ff00e24604149838b001e0bcc126803d046a008417d403d80962ebc2f587e3001e0b3c0ad85c3049a0bcc177913d0aae14e48ff936500e24604149838b00ca00ec20f908105f641dc11384d10a1602bc82d856d0ae21d541ec400f975e17ac89e8539090e4604149800f0112087411b80931e4201b41b2400f975e17ac89e855702b6170c03891ff071608d424387e326ca016c05985f5001e1a64865869c801f012c5d785eb227a155c0ad85c300e247fc1c58235090e4d9402d9181052612bc2fa800f0d321a7406882650efe4404381804301861cdc01e8bbe8187069c0aa831900420842059c13706060bfc18280a18ebe351a044cbaf02b617ac2e18501227a155c9b2805b23020e2c25781790b3202848d4808906920d040aa807281432bd45858a95162602845888b6b160602cc1b5827310522c14428839b0df21dfc3978b0e81671e943d48b0f160e1c0c3c140a18f420784934836a811306e4190404b871617ac044878f02b64d9405980a100e2012a044c15b26ca02cc050913d0aae1554025c04b011102ce00b91fb016304dc06840ab86020ecc0a440a1a3f6005c09b80d102b617ac9b2849900e20e2c83b815b00e212641c585eb26ca45ac9ba828f241e0284257845f2376109421d84750c8a07442e040a18bd64d94009907711fe1092025c04d001a00640ad85eb26ca12bc07d80a10716012a050c5eb0f260a648ff851725bd022600d800d20ee35548588424810b0f441c68028810310fc8eb87e280fb05ac61c40118f2e05ac00840318c5e00c48a1407585de0844335841f08dd01b601080b3033d018e03985cf0506010625780ba807b4d340da402d80c201ca013c4af0b3500461f080948003004416b80ad000208b200fc2e300020c62008c2f300220e3a007d12517be1a62003ca7115aa015c54a400580820a4c05d80470136007c0038149005a001425781650ab21f5c007802701a2228c01e829512ee0834031881700da0bc42c891250a161424331406d8ab2146c418815880c715640b284af0dca131c3cb85c8807b15640b284af008e4d1c40b4027813612bc02392e1102e4d1c4bb400f8a3e14342c84005852602ec00288a3001e0342002c02d004e0104149801f09a2001c0a48683007a0344022808907ee10bc421844f050646fc145811f000a0bc42e5806305de0ff48a282ab025e084c418878480c7034420e809f0c1e028201ec293001f1fdc1458293003e1344007402d805a0204141402d805a0a2c14980bb0fee03444518493003e01ec25785e700fa15342cd86790fa21272016c293003e134404282da804f00b414980bb008e39f4013402d852602ec01e88a301a21fdc020828b013600b41b983a5064a095c6a08376805b010414980bb007a228c06887f70516007c23084d1000e052403691bf0c5e42ac23a8283005a1bc4023809b02ca1f5c8ed829512ee018c1038cb703de0e4408a406d852602ec01e88a301a2118488982930176058c003814906b2228c068801f005a11d42188119022a009411f8cb6807b0a4c28a80d10082007c268842f0c02210c22780070292099401680bb00f6011c01e81cf00d90106149801f0176005c45180d10fee134404d8041068e112c1964041852602ec00b88a301a2007c3fb84d1008201d418e808505a901d614980bb002e228c06887f705160a4c00f804109a21ce4042829e8083010414980bb003e134400b88a301a21fdc007828a80830a4c05d80470546005c45180d107d6026c258855902ca1f5c00488d104e20a3c8e492e1042602ac1524027803e13448cd82da800f0a4c02080bb003e009c063801704c2027c0bc80c3089e26740688089003e13442178601008a107400b83f1005a02ec023809b06d208fc03a825501ca001c8cd80c50192062c0c1913b03820b6c05882e7025e1e145d28fb7256e1f5c04b8283092e1672061c01f01864bf400f40c79146030e27380d0804f007c2688027051501f603d889e80830a4c1c580bb00fa1fdc06888a3003e13a4270804105ba45f2020c01f0082)))) (q (q (ReplayFast.packedGroup 6 0x28ac23181f080730e847648370806b0b740d5401b817608e4000809d00360a2420382c8803702ec11c8001013a29bc0a78fdf053a1f3c165800300362eec1628271006a0c841bb83a506e201241b9403581760004537809d007a11c401883f8803702ec11c829d0f9e0004165814f013a3f7c00d804d01e602d404780e3055e02dc0db850f0669006e05d800114de006c31783f8803702ec0008003053a1f3c165879b001629bc11c809d19a61e040a78fdf059a0114190845f081e1ccc61992a6801702ec00d800101ee09c4001829d0f9e0b2c005401b8176000404e8bd108fe1f140a2400b84c20d4c039804905050006005801b00020a743e7802304c202ec00582d7015a021a011c021017622cc9748060803702ec01182ee801702ec005828d096200042a980350036016c35e867f0d7219141b18017053a1f3c40d80391d8e410c4e88427023e045a01cc0bb051a00042a980350036016c35c864706c60a743e7800b00ca272425886bd0cfe191400b80d1007227442048078807302ec000828d06c6154c01a801b00b61ae432284b10d7a19fc14e87cf103601b4005806502c6191c4e4805d002e0114227806b08120d0c3be8c850a0a14c42ba80190d46080401c406b81760a341b1829d0f9e12c403680010aa6002c032816320aa00d400d805b0d72191c4e4805d0d7a19fc03790e50586149c2878225154a1c3c03d400b81760a3425880010aa600d400d805b0d7a19fc35c86450c8e0d8c00b829d0f9e06ec40d806f00d601e40058777107e15d400c82a2801702ec2c1867f053a1f3c1468363096201b400b896d0efa02e421383590f0a143c005407993a21c2c31c864f1a7d01ae763862b0c9e01aa037c0bb000200d42a9828d0036016c02e84b10d7a19fc23b8363002e0a743e78155094e0284642904301a1017605d828d096200042a980350036016c35e867f08ee0d8c00b829d0f9e1c0c02e84a70ef901ae43f82c280b7225c0778064803702ec01a829d0f9e0a341b184b100da00042a9801b00b601ac23b86bd1ff2225c323864b0ca201940b1804480d702ec146801b00b60d8c2588001053a1f3c233867f0cfa01e402ec0bb051a0d8c000829d0f9e14443978aa500f5006e05d8021051a0d8c000801709620a743e7809b05260b8c05080d109ce123c22f87672626049c00d814880b702ec01a828d06c612c4000829d0f9e01ac03784670cfe427435c864700ba0f441b0840900b5017605d828d006a01ac00084b100de119c33f909d0d72191c33e855307ce0a743e7836300da005c04d8065025e058c4e486c70812052404285cb1036024402e808901a2273413680a30215024605d828d06c60a743e7850f0c9a2a9438b807a81130a4c22990710ce9021605d84b108ce19f433f829d0f9e01e640d920680df02ec01a806b053a1f3c1468363096201b4000855308ee1af47fc88df112e4274323806501121b1c070834300de47b42c3853080df02ec20481490b02484400c86a3250e0caa035c0bb00420a743e7828d06c612c403686a50002154c08080291866225c032816307da0f7c82a80890b0215e4035832315de2e745ba8b11169a1cb41e281f9050101ae56687ad16862d2c5878b7303f20dbc26f835480cb313c05d403581760a3400084b10aa605942f388f90fae21243c78019006900a61ee80290f5e1eac5c54029971a1ec45da4001804202ec00084af02ca15640258017051a41841698019022600a40688495027a021405080350f2604ec1ac85c90f0214446194029817605941469061001a0a743e78559095e234403680bd014e1af40b480a4800317bc000802900f201bc039402980d6000605d8001021217bc14e87cf0962005c146836300da08cc03286b90d7a191c23b8093060e102419c80910f020524014928710bd028610880710429024e14e87cf0642100c0968bc681230c1c20483390f020524014812b0781019605d8021053a1f3c14683630962005c84e889707ae0cc4044818f08120ce424a814900ae0af405183c080af02ec146836318620f0c1364023815a0842000c001062604cc1888079002e0d44120875f07d24774038846d09a2034462483d50d1900060398051012204242f7829d0f9e01bc000815507ba0ffc24092270e8201ec18b870d1839000605d85ef00de014414e87cf0e5e000444b80230f2a1e6403d81630dd23112011ca3d112e1ccc02886e50aba1d2403290dd0a0a022405d802305ae0a7402b82b90125022605d8749053a1f3c2588ff90f22191c02d40578176117c32880d11ff2022416b4001804202ec39785ef00de042402b8b9308be12542b484210962000202bc0bb0bde04240488a8501360a4c02b8b0b14aa194c15a86b90141024605d8091051a012e025826080f301e405d404b809602ea048c0bb0bde026c03980b1012201e4050c0a1015a0982058c1090bde0f740aa9227062e0c1c07f40a181760b5c108806f010d024e08485ef05e60e3c1d8837b079e0bdc177875f16922e0c5d08b95049a0fec1df844109ea1fb45d381f90ca62c32048c0bb01360d2c028829d0f9e12c403680fe810f02ec0438022811302ec01182b900e2093203dc0bb0dde25b43228ff880e302ec04d927b052501b605d830b062e057c8d7406b81760b5c01182b904c1019605d815f2095) (ReplayFast.packedGroup 6 0xffc3654001802200b40098017007a00c404285dd07fa043400880410002049400a89fd06d2011403e8339068a27d44fc9107140d00c60098017004e00440188001142900c600885ef02122892009c01105160d4c00982790e7200f2009c75f1232004a013ca05004e00b6008828a804f00c414180270b9e14ec2b684d126d23d7c068402780860ebc1d18031006e00b401340578022015c002813305c214ec2b793690ebe03442b68055005e01e415b405780220504084402d805a1d54087402d89421474624800a804f009c01640318022000c03b402d8062002a013c01114aa04242a780238006008c2488009165a002c01e847105560aa41098271159a0ea402c862f2519008e008802d0929007600e85690f5e1ea45dc401d8ad22e3c3d08b8c80230224247806f0046007403980090022139c018800b145201442f6841b166e2a9c59f81a10f522cb2008c5e70a9a000c020801d00e601bc0118051006e009c52a848f09ce238c0918011239e0e9c52f87a914950076037801d00460144004806b01a2139c2479203001628a200ec0890716139c24785ed008e008c763845f0c3618ac00e805f0aa2015c02e89d081130344011806a80df0504037402380e60e2c011406f800a09e2022c06f008901f6037807c810f2d6c3e18b8a80a70cec0ef803a80a3014c028403b80a600ea034c0690525019e033829280f31184149402f805e0a4a019c033052500e601c8292802b05e400a4023802e008a03bc077025900460088078810b30ac01e4083803e0532040c0470d7501fe00f8412804b000c0128e7e80af011c02b407d8682011202ac0050699004602a8010805749c4969802a806f01ac0684001800200da013c0810175004600880ba8043008401380ba80ab008402a40098002002203bc077017501ee00087e880f3008406f407588aa02ea038c021260101be17480ba80db008406a406b8176000409b4065a52602ea02ec0210d29016e010917080b3452405d4057804225d2028c0010151013e83080ba809b025c05d404b809e02ea024c04d0175011e25880ba808b000420c4043800209aa01fc00104cd00f60008172807700041244039808e02ea019c099017500ae04a80ba804b059405d401f829e02ea00dc08d0175005600084170f7e04a2005c269000302ec005801b0001003e17e83130a8a0ab2000c0bb0016003c0008a6f013d00060008352801f000400a800f06a6055c7af814909a20b9496140158016000c01683f90015000600a8001050e0b6c2a28f2104c10056005801380060a0a005c2790016003e00082da8017002c00b804a80170d4c0258013236a02ec04d82930016061407480af1f2202ec04d8293083e00ec00740138096002c8da80150026034200ac0711f21004e05d809b0526064497a400f83920162005c0bb00a20a743e7828d0016003c0b48ff90c8e0cba007c0bb053a1f3c028800b00260a3400b800f065e08c402786f30d8a191c0128015232a11ec795401581760a34028829d0f9e002c007832f0c8e08c433e867f00260344377872f0cca197c22792c6801f02ec33e848708ee0a743e780510016004c01c84af0f2605ac42485c90bce13f42878511001e199c15f8001024a033400f400f8042014414e87cf0002003c0928035003d004e05d801322d605a40068d54802702ec14684af065e08c48d7831b009e1b140f280131aa9002e028829d0f9e0c2c18387330486002c015845f0cca325432280148057002c26880d113ba00aa005c0bb00a20a743e7801701360a4c00580d10056113c100834d23fa0d72015c0bb04860a3401580d10e660c1c185829d0f9e014400b809b052600043328c950c8a180421686d9159e114c14d86751c6608b42f3815500521e3c03c400b81761ccc183830b095e117c64a862b0066002c6aa910912d900ce05d845f0e660c1c185828d00021e3c0419195003203742db9060805702ec1218733060e0c2c14e87cf00a212bc20492990056117c3328c950c8a18ac00a81210a6613f42d9896d0015005605d913708620052015c0bb0812005c01c82bd0256000418392990486026c14980d1005613440918223108500ae05d829d0f9e014401c82bd08120c1c94c8339007a0004121873306120c2c00b835f02560e24015801901162e945318aa301822a6a015c0bb002e00040a4828d095e418441a800b0cfe00ac019877d02460caa019c00115bd00ae05d8021013600cc015403d8176090c399828d095e18b425f88c1232a41844b68835001500e605d8051053a1f3c1468017095e000404d829317f201f41dd86a3065e30c4872824307a64a6419c826d00ae4a340688601085a048c0214035a3ea2ba200dc29d0349002e05d828d0d79000605d8001006a02ec00d829d0f9e0004165800b000620f401e80e500720c647d681270a76103403a84d100fe3d7c10a4039817600f4005800102920a743e7814f013a3f7c0018039241e0a2404a828b00c600fa01ec0730176052414e87cf00020b2c005814f013a000c01c803d036e172c01f82f3166a0c740308f5f017e05bc208851d09d642bc25a403f8002000c0a48763007e15ba01ec0bb0002000c005801b029200e414e87cf029e02747ef83e7081e101c19087f3009a02d4238847d08fe023c08c82af069e456c1ed869f06fe)) (q (ReplayFast.packedGroup 5 0xd42011c011007a06fc1454021802200dc000805105c20d340428067196a050a00fc011007a006c1fe806b000a000437e8029003e0084028819b05c20d3404280690a6613440a14021805200240028001000600cc0d18897076e0ed419d805303be437c102865c803f117c068401b803600f40028213005219645c68b81170e0084008803d063a150c2e7835100060d3200dc5cb0036134428e85070a3e004400f8005171a2e2c5bf8a81019e008c18e835d08822e243278b87066e15b4426853b0a7a13da011c011007a084c3af822d08822e243278b8700431a1c155401b806e006c0048001004210ec21a802f00460142010c01100120da400280010cb2078c619802123ae0ecc1da806d0346066c29940218cb2078c01e8213004209c484880868043011c0008021086e11dc327808080430034017806500a1007e5bc801b88be00da00cc315040602043cd4009829200f4129803d07e622d40024007803e000c08d807f112e1e543cc8111003201d2002c00908be0004002803d000e1994333801b0c36068c0d6803520be11ca00dc005000e000401481a123d900260028003008900160088007006200e40218005008200241708c5b06da002c026827100361e8c3d7875f00aa005c1c7802101a24da423483bc804300bc03c9289092210e427180210c3d006e008800505c200e4021804100120134138800b010a0db462d8bb50f4e1ec42b7857308d211b426c86ab223e03441c78055005e01e40384013806200e40218041001201341388005010a0a9c01e400b807200f402180050082021402682710551001e000800700160654009400b8002001c00d803d00160634239400b80860004003805100130044097800505c2491c0124007800e017402b8009002e23b43ca88230e96011400884910c4e3d7c31a805b0d421344015803f023600b400780630ad90026008828b00ba0a0c008805d000e225c004803d0002015c019800b04e2082c0a483e11246020c00782a7043a00dc2e78c550ada06441b2400b8016013c003805d006e012c024805f0e6633d202fc00d0e420c3c3c88d550102192c22f8645226e10ea005c05d006e001c44b879b0f2a208c18a830708be1b8c32486610c5e437c00580aa800f001c02ec00300af09e40008051000900ae2918868804f00f4958809e800f001c013802b000201440d08014800f00742928529000d01160308036800f010c00e80010346001c0154043805600c602880008057050402b4027802200040d685ee802b2b8457587a115d9004e1a2807a800300040018013002e0054141878904c1005600080030026005c0138a5f0056) (q (ReplayFast.packedGroup 3 0xc000875512320a0a000c001001a0f9c0058033004e0014005800d000206840d691ec800b002c0078037000a002432d91b709a2001c005800d000206840d68014801f002c001800f0c6a0182007c005001a0d04000800b006600ec10181950096013423f8003001d002e006800506820f9c03d80310015003600282130026000c006801700c200647af88ed1866147400e4019801a003e2088060800f00440018006801b00dc01e801b07fa0014000801f0692196432d86530042000c019800f0b8e10ec21a803b001a11c423b820300b200640328014801f0044001800909a2147400e8007800e003c011831d114a) (ReplayFast.packedGroup 0 0x1cc008828b00ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34030 : (runProg 6 (evenMask 217) (s34030,get4 s34030 0) p34030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h10 h14 h21 h38 h52 h56 h70 h74 h85 h99 h104 h108 h116 h120 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u14 14) u38 38)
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
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s34030 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R Z7745 u104 104),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),(R (R Z4759 u8 8) u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1629,(R Z6028 u128 128),Z1629,Z1629⟩,⟨Z2541,Z7068,Z2541,Z2541⟩⟩,⟨⟨Z317,(R Z4008 u8 8),Z317,Z317⟩,⟨Z1173,(R (R Z5008 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u101 Z1897 101),Z6380,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2748 u85 85),Z7308,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z618,Z4252,Z618,Z618⟩,⟨(R u27 Z1369 27),Z5317,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2203 108),(R (R Z6569 u99 99) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2955 57),(R Z7466 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z796,Z4516,Z796,Z796⟩,⟨(R (R Z1523 u14 14) u158 158),(R (R Z5734 u56 56) u120 120),(R (R Z1523 u14 14) u158 158),(R (R Z1523 u14 14) u158 158)⟩,⟨Z2370,(R Z6784 u99 99),Z2370,Z2370⟩,⟨(R Z3208 u128 128),(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7784 u99 99),(R u65 Z29 65)⟩,⟨Z1006,(R Z4803 u8 8),Z1006,Z1006⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6158,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2574,(R Z7094 u128 128),Z2574,Z2574⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4058,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1206,(R Z5092 u14 14),Z1206,Z1206⟩,⟨(R u37 Z1969 37),(R (R (R Z6415 u21 21) u85 85) u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2804,Z7357,Z2804,Z2804⟩⟩,⟨⟨Z713,Z4310,Z713,Z713⟩,⟨(R u91 Z1393 91),Z5443,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2263 108),(R (R Z6598 u99 99) u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7501,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z817,Z4584,Z817,Z817⟩,⟨Z1539,Z5821,Z1539,Z1539⟩,⟨Z2389,(R (R Z6807 u21 21) u85 85),Z2389,Z2389⟩,⟨Z3267,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3833,(R Z7815 u104 104),(R u1 Z101 1)⟩,⟨Z1032,(R Z4843 u8 8),Z1032,Z1032⟩,⟨Z1773,Z6270,Z1773,Z1773⟩,⟨(R Z2618 u52 52),Z7115,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4126 u14 14),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1248,(R Z5128 u14 14),Z1248,Z1248⟩,⟨(R u57 Z2067 57),Z6454,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2858,(R Z7402 u99 99),Z2858,Z2858⟩⟩,⟨⟨Z738,Z4368,Z738,Z738⟩,⟨(R u91 Z1425 91),Z5508,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2287 37),(R (R Z6627 u104 104) u128 128),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3132 121),(R Z7533 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4652,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),(R Z5923 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2430,Z6829,Z2430,Z2430⟩,⟨Z3337,Z7650,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z172,Z3880,Z172,Z172⟩,⟨Z1134,(R Z4905 u14 14),Z1134,Z1134⟩,⟨(R u108 Z1859 108),Z6338,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z7143 u99 99),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4170 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u10 Z1319 10),(R (R (R Z5174 u14 14) u56 56) u120 120),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2144 108),(R Z6497 u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2938 121),Z7434,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z763,Z4444,Z763,Z763⟩,⟨(R Z1495 u85 85),Z5608,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2329,(R Z6740 u104 104),Z2329,Z2329⟩,⟨Z3173,(R (R Z7567 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z921,(R (R Z4714 u56 56) u120 120),Z921,Z921⟩,⟨(R u91 Z1597 91),(R Z5993 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2457 u44 44),(R Z6858 u104 104),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3510,Z7695,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R Z7758 u128 128),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),(R (R Z4766 u8 8) u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1643,(R (R Z6117 u21 21) u85 85),Z1643,Z1643⟩,⟨Z2558,Z7077,Z2558,Z2558⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4022 u8 8),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨Z1182,(R Z5065 u14 14),Z1182,Z1182⟩,⟨(R u101 Z1902 101),(R Z6397 u128 128),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R (R Z2774 u38 38) u56 56) u182 182),Z7317,(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R (R Z2774 u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u141 141),Z4268,(R (R (R Z643 u5 5) u14 14) u141 141),(R (R (R Z643 u5 5) u14 14) u141 141)⟩,⟨(R u91 Z1380 91),Z5375,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2251 108),(R Z6577 u99 99),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2976 121),Z7480,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z4526,(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨Z1527,(R (R Z5743 u56 56) u120 120),Z1527,Z1527⟩,⟨Z2374,(R Z6792 u128 128),Z2374,Z2374⟩,⟨Z3219,(R (R Z7595 u21 21) u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7789 u99 99),(R u65 Z33 65)⟩,⟨(R Z1015 u52 52),(R (R (R Z4809 u8 8) u56 56) u120 120),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1726,(R (R Z6241 u21 21) u85 85),Z1726,Z1726⟩,⟨(R u116 Z2580 116),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4078,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),(R Z5100 u14 14),(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,⟨(R u37 Z1973 37),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2829 u56 56) u183 183),(R Z7365 u99 99),(R (R Z2829 u56 56) u183 183),(R (R Z2829 u56 56) u183 183)⟩⟩,⟨⟨(R Z721 u70 70),Z4326,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u27 Z1397 27),Z5453,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2268 108),(R Z6610 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3052,Z7506,Z3052,Z3052⟩⟩,⟨⟨Z821,Z4600,Z821,Z821⟩,⟨Z1543,(R (R Z5847 u56 56) u120 120),Z1543,Z1543⟩,⟨(R Z2403 u175 175),(R (R Z6812 u21 21) u85 85),(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨Z3274,(R (R (R Z7622 u21 21) u85 85) u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3840,Z7835,(R u65 Z116 65)⟩,⟨Z1036,(R Z4852 u8 8),Z1036,Z1036⟩,⟨(R Z1788 u163 163),(R (R Z6298 u21 21) u85 85),(R Z1788 u163 163),(R Z1788 u163 163)⟩,⟨(R Z2646 u99 99),Z7125,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138),(R Z4134 u14 14),(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138)⟩,⟨(R Z1252 u120 120),(R Z5139 u14 14),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u121 Z2100 121),(R Z6458 u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2925 57),Z7409,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z749,Z4400,Z749,Z749⟩,⟨(R u91 Z1429 91),Z5570,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2296 37),Z6664,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3142 121),(R (R Z7538 u99 99) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z885,Z4666,Z885,Z885⟩,⟨(R u27 Z1566 27),Z5970,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2434,(R Z6840 u104 104),Z2434,Z2434⟩,⟨Z3347,(R Z7657 u99 99),Z3347,Z3347⟩⟩⟩,⟨⟨⟨Z184,(R Z3974 u8 8),Z184,Z184⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z4910 u14 14),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1879 37),Z6353,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,(R Z7149 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u10 Z576 10),(R Z4182 u14 14),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1329,(R (R (R Z5187 u14 14) u56 56) u120 120),Z1329,Z1329⟩,⟨(R u108 Z2155 108),(R Z6536 u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2942 121),(R Z7445 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z768,Z4462,Z768,Z768⟩,⟨Z1500,(R (R Z5634 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2341,(R Z6747 u128 128),Z2341,Z2341⟩,⟨Z3181,(R (R Z7572 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z930,Z4724,Z930,Z930⟩,⟨Z1608,(R Z5998 u104 104),Z1608,Z1608⟩,⟨Z2465,Z6869,Z2465,Z2465⟩,⟨Z3536,(R Z7703 u99 99),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R Z7767 u128 128),(R u65 Z21 65)⟩,⟨Z985,(R (R (R Z4780 u8 8) u56 56) u120 120),Z985,Z985⟩,⟨Z1653,Z6130,Z1653,Z1653⟩,⟨(R Z2563 u52 52),(R (R Z7082 u21 21) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z348,(R (R (R Z4036 u8 8) u56 56) u120 120),Z348,Z348⟩,⟨Z1194,(R Z5073 u14 14),Z1194,Z1194⟩,⟨(R u101 Z1937 101),(R (R Z6402 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R (R Z7324 u21 21) u85 85) u104 104),(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R (R Z2779 u38 38) u56 56) u182 182)⟩⟩,⟨⟨Z665,Z4280,Z665,Z665⟩,⟨(R u91 Z1384 91),(R (R Z5413 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2255 108),(R Z6582 u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2980 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z808,Z4544,Z808,Z808⟩,⟨Z1531,Z5768,Z1531,Z1531⟩,⟨Z2378,Z6796,Z2378,Z2378⟩,⟨Z3252,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R (R Z7796 u99 99) u128 128),(R u65 Z71 65)⟩,⟨(R u116 Z1022 116),(R Z4827 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1755,Z6250,Z1755,Z1755⟩,⟨Z2584,(R (R Z7104 u21 21) u85 85),Z2584,Z2584⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4108 u56 56) u120 120),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1230,(R Z5115 u14 14),Z1230,Z1230⟩,⟨(R u101 Z2000 101),(R (R Z6429 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2845,(R Z7371 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z726,Z4342,Z726,Z726⟩,⟨(R u27 Z1401 27),Z5463,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2272 108),(R Z6619 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u116 Z3093 116),Z7512,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z825,Z4616,Z825,Z825⟩,⟨Z1547,Z5861,Z1547,Z1547⟩,⟨Z2411,(R (R (R Z6817 u21 21) u85 85) u128 128),Z2411,Z2411⟩,⟨Z3283,(R (R (R Z7632 u21 21) u85 85) u128 128),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3860,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1108,(R (R (R Z4872 u8 8) u56 56) u120 120),Z1108,Z1108⟩,⟨Z1819,Z6310,Z1819,Z1819⟩,⟨(R u116 Z2681 116),Z7132,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4146 u14 14),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5146 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R Z6464 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2930 121),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z753,Z4424,Z753,Z753⟩,⟨Z1450,Z5587,Z1450,Z1450⟩,⟨(R u101 Z2310 101),Z6678,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3150 121),(R Z7544 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z896,(R (R Z4678 u56 56) u120 120),Z896,Z896⟩,⟨(R u91 Z1580 91),(R (R Z5977 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2439,(R Z6847 u128 128),Z2439,Z2439⟩,⟨Z3437,(R Z7662 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z189,(R Z3982 u8 8),Z189,Z189⟩,⟨Z1148,(R (R (R Z4917 u14 14) u56 56) u120 120),Z1148,Z1148⟩,⟨(R u101 Z1889 101),Z6362,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2712 37),Z7160,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z596,Z4202,Z596,Z596⟩,⟨(R Z1354 u74 74),(R Z5191 u14 14),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2170,Z6550,Z2170,Z2170⟩,⟨Z2946,(R Z7455 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z773,Z4472,Z773,Z773⟩,⟨Z1505,(R (R Z5689 u56 56) u120 120),Z1505,Z1505⟩,⟨(R (R (R Z2354 u14 14) u38 38) u174 174),(R Z6770 u99 99),(R (R (R Z2354 u14 14) u38 38) u174 174),(R (R (R Z2354 u14 14) u38 38) u174 174)⟩,⟨Z3194,(R (R Z7578 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z934,(R (R Z4733 u8 8) u14 14),Z934,Z934⟩,⟨Z1620,Z6008,Z1620,Z1620⟩,⟨(R u57 Z2490 57),(R Z6877 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3564,(R (R Z7733 u99 99) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R (R Z7773 u99 99) u104 104),(R u65 Z25 65)⟩,⟨Z995,(R (R (R Z4795 u8 8) u56 56) u120 120),Z995,Z995⟩,⟨(R Z1657 u128 128),(R Z6139 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2568 116),(R Z7087 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z384,(R Z4044 u8 8),Z384,Z384⟩,⟨(R Z1198 u85 85),(R Z5088 u14 14),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z6410 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2800 u120 120),Z7338,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z670,(R (R Z4298 u56 56) u120 120),Z670,Z670⟩,⟨(R u91 Z1389 91),Z5433,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2259 108),(R Z6592 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7496 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z813,Z4552,Z813,Z813⟩,⟨Z1535,(R (R Z5784 u56 56) u120 120),Z1535,Z1535⟩,⟨Z2382,Z6803,Z2382,Z2382⟩,⟨(R Z3260 u128 128),(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3786,(R (R Z7807 u104 104) u128 128),(R u1 Z91 1)⟩,⟨(R u116 Z1028 116),(R Z4836 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1761,(R Z6261 u104 104),Z1761,Z1761⟩,⟨Z2592,(R Z7109 u99 99),Z2592,Z2592⟩⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1238,(R Z5124 u14 14),Z1238,Z1238⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R Z6441 u21 21) u85 85),(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,⟨(R Z2854 u120 120),(R (R Z7376 u104 104) u128 128),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z732,(R (R Z4356 u56 56) u120 120),Z732,Z732⟩,⟨(R u91 Z1421 91),Z5492,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2276,(R Z6623 u104 104),Z2276,Z2276⟩,⟨(R u57 Z3110 57),(R Z7523 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z829,(R (R Z4634 u56 56) u120 120),Z829,Z829⟩,⟨Z1552,(R (R Z5871 u56 56) u120 120),Z1552,Z1552⟩,⟨Z2420,Z6823,Z2420,Z2420⟩,⟨(R (R Z3290 u56 56) u192 192),(R Z7643 u99 99),(R (R Z3290 u56 56) u192 192),(R (R Z3290 u56 56) u192 192)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3864,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u6 Z1112 6),(R Z4893 u8 8),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6317 u104 104),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2688 116),(R (R Z7137 u99 99) u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4158 u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5158 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u10 Z2135 10),Z6476,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2934 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z758,Z4434,Z758,Z758⟩,⟨Z1476,Z5601,Z1476,Z1476⟩,⟨(R u101 Z2317 101),Z6734,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3166,Z7558,Z3166,Z3166⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R (R Z4694 u56 56) u120 120),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u91 Z1590 91),Z5984,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2449,(R Z6853 u99 99),Z2449,Z2449⟩,⟨Z3464,Z7676,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z193,(R Z3998 u8 8),Z193,Z193⟩,⟨Z1158,Z4957,Z1158,Z1158⟩,⟨(R u101 Z1893 101),(R Z6369 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2732 101),(R Z7166 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u108 Z609 108),Z4226,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1358 u74 74),(R (R Z5218 u56 56) u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2194 u44 44),(R Z6565 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z7460 u99 99) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z777,Z4488,Z777,Z777⟩,⟨Z1513,(R (R Z5713 u56 56) u120 120),Z1513,Z1513⟩,⟨Z2366,Z6779,Z2366,Z2366⟩,⟨Z3204,(R (R Z7585 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4755 u8 8) u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1624,Z6021,Z1624,Z1624⟩,⟨(R u121 Z2516 121),Z7056,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3574,(R Z7739 u99 99),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R Z7746 u104 104),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),(R (R Z4761 u8 8) u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1634,Z6106,Z1634,Z1634⟩,⟨Z2547,Z7071,Z2547,Z2547⟩⟩,⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),(R Z4012 u8 8),(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R Z1174 u21 21),Z5011,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1898 101),Z6382,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2753,Z7310,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u141 141),Z4256,(R (R (R Z639 u5 5) u14 14) u141 141),(R (R (R Z639 u5 5) u14 14) u141 141)⟩,⟨(R u27 Z1377 27),(R (R Z5348 u56 56) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2209,(R (R Z6570 u99 99) u104 104),Z2209,Z2209⟩,⟨(R u121 Z2973 121),(R (R Z7467 u104 104) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z798 u8 8) u14 14) u144 144),Z4518,(R (R (R Z798 u8 8) u14 14) u144 144),(R (R (R Z798 u8 8) u14 14) u144 144)⟩,⟨(R (R Z1524 u14 14) u158 158),Z5736,(R (R Z1524 u14 14) u158 158),(R (R Z1524 u14 14) u158 158)⟩,⟨Z2371,(R Z6785 u104 104),Z2371,Z2371⟩,⟨Z3209,(R (R Z7591 u21 21) u85 85),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7785 u99 99),(R u65 Z30 65)⟩,⟨(R Z1011 u52 52),(R Z4804 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6162,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2577,(R (R Z7095 u21 21) u85 85),Z2577,Z2577⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4062,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1212,(R Z5093 u14 14),Z1212,Z1212⟩,⟨(R u37 Z1970 37),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2805 u120 120),(R Z7361 u128 128),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4316,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1394,Z5444,Z1394,Z1394⟩,⟨(R u108 Z2265 108),(R (R Z6600 u99 99) u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7502,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z818,Z4586,Z818,Z818⟩,⟨Z1540,(R (R Z5833 u56 56) u120 120),Z1540,Z1540⟩,⟨Z2392,(R (R Z6808 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3268,(R (R Z7618 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R (R Z7816 u104 104) u128 128),(R u1 Z104 1)⟩,⟨(R u116 Z1033 116),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1775,Z6282,Z1775,Z1775⟩,⟨(R Z2619 u52 52),Z7118,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138),(R Z4128 u14 14),(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138)⟩,⟨(R Z1249 u120 120),(R (R (R Z5134 u14 14) u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u57 Z2070 57),Z6455,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2916 57),(R Z7403 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z739,Z4376,Z739,Z739⟩,⟨(R u91 Z1426 91),Z5529,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2290 37),(R (R Z6628 u104 104) u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3136 121),(R Z7534 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4658 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z5930,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2431,(R Z6830 u99 99),Z2431,Z2431⟩,⟨Z3341,(R (R Z7652 u99 99) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z173,Z3881,Z173,Z173⟩,⟨Z1136,(R Z4906 u14 14),Z1136,Z1136⟩,⟨(R u116 Z1860 116),(R Z6345 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2697 116),(R (R Z7144 u99 99) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z560,(R (R (R Z4174 u14 14) u56 56) u120 120),Z560,Z560⟩,⟨(R u10 Z1321 10),(R Z5175 u14 14),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2145 108),(R Z6498 u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2939 121),(R Z7435 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z764,Z4448,Z764,Z764⟩,⟨Z1496,Z5610,Z1496,Z1496⟩,⟨Z2330,Z6742,Z2330,Z2330⟩,⟨Z3174,(R (R Z7568 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z924,(R (R Z4716 u56 56) u120 120),Z924,Z924⟩,⟨(R u91 Z1598 91),(R Z5994 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2458 u44 44),(R Z6860 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3512,(R Z7699 u99 99),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z3615,Z7761,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨(R u91 Z979 91),(R Z4768 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1644,(R (R Z6118 u21 21) u85 85),Z1644,Z1644⟩,⟨Z2559,Z7079,Z2559,Z2559⟩⟩,⟨⟨Z331,(R Z4024 u8 8),Z331,Z331⟩,⟨Z1183,(R Z5066 u14 14),Z1183,Z1183⟩,⟨(R u101 Z1903 101),(R Z6399 u128 128),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R Z7320 u21 21) u85 85),(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R (R Z2776 u38 38) u56 56) u182 182)⟩⟩,⟨⟨Z647,Z4270,Z647,Z647⟩,⟨(R u91 Z1381 91),(R (R Z5399 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2252 108),(R Z6578 u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2977 121),(R Z7482 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z803 u8 8) u14 14) u144 144),Z4528,(R (R (R Z803 u8 8) u14 14) u144 144),(R (R (R Z803 u8 8) u14 14) u144 144)⟩,⟨Z1528,(R (R Z5747 u56 56) u120 120),Z1528,Z1528⟩,⟨Z2375,(R (R Z6793 u21 21) u85 85),Z2375,Z2375⟩,⟨Z3234,(R (R (R Z7596 u21 21) u85 85) u128 128),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7790 u99 99) u128 128),(R u65 Z34 65)⟩,⟨Z1018,(R Z4811 u8 8),Z1018,Z1018⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R Z6242 u21 21) u85 85),(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2581 116),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z406,Z4080,Z406,Z406⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),(R Z5101 u14 14),(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,⟨(R u37 Z1974 37),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2830 u56 56) u183 183),(R Z7367 u99 99),(R (R Z2830 u56 56) u183 183),(R (R Z2830 u56 56) u183 183)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4328,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u27 Z1398 27),Z5454,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2269 108),(R Z6612 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3074 u52 52),Z7507,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z822,(R (R Z4606 u56 56) u120 120),Z822,Z822⟩,⟨Z1544,(R (R Z5848 u56 56) u120 120),Z1544,Z1544⟩,⟨(R Z2404 u175 175),(R (R Z6813 u21 21) u85 85),(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3276,(R (R Z7625 u21 21) u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R Z7836 u128 128),(R u65 Z117 65)⟩,⟨Z1095,(R (R (R Z4855 u8 8) u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1789 u163 163),(R (R Z6300 u21 21) u85 85),(R Z1789 u163 163),(R Z1789 u163 163)⟩,⟨(R u116 Z2675 116),(R Z7128 u99 99),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4138 u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1253 u120 120),(R Z5142 u14 14),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u121 Z2102 121),(R Z6460 u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2926 57),(R (R Z7412 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z750,(R (R Z4406 u56 56) u120 120),Z750,Z750⟩,⟨(R u91 Z1430 91),(R (R Z5581 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2299,Z6665,Z2299,Z2299⟩,⟨(R u121 Z3143 121),(R Z7540 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z887,Z4668,Z887,Z887⟩,⟨(R u27 Z1570 27),Z5972,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2435,Z6842,Z2435,Z2435⟩,⟨Z3432,(R Z7658 u99 99),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z185,(R (R Z3978 u8 8) u14 14),Z185,Z185⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4912 u14 14),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1880 37),Z6355,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2703 37),(R Z7150 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u10 Z577 10),(R Z4184 u14 14),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1344,(R (R (R Z5188 u14 14) u56 56) u120 120),Z1344,Z1344⟩,⟨(R u108 Z2157 108),(R Z6538 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2943 121),Z7447,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z770,Z4464,Z770,Z770⟩,⟨Z1501,(R (R Z5648 u56 56) u120 120),Z1501,Z1501⟩,⟨(R (R Z2350 u38 38) u174 174),(R (R Z6766 u21 21) u85 85),(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,⟨Z3183,(R (R Z7573 u21 21) u85 85),Z3183,Z3183⟩⟩,⟨⟨Z931,Z4728,Z931,Z931⟩,⟨Z1615,(R Z5999 u104 104),Z1615,Z1615⟩,⟨(R u108 Z2468 108),Z6871,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3538,(R (R Z7704 u99 99) u128 128),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R Z7768 u128 128),(R u65 Z22 65)⟩,⟨Z989,(R Z4784 u8 8),Z989,Z989⟩,⟨(R Z1654 u128 128),(R Z6134 u99 99),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2564 u52 52),Z7084,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z349,(R Z4038 u8 8),Z349,Z349⟩,⟨(R Z1195 u85 85),(R Z5075 u14 14),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1939 101),(R (R Z6404 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2788,Z7333,Z2788,Z2788⟩⟩,⟨⟨Z666,Z4286,Z666,Z666⟩,⟨(R u91 Z1385 91),(R (R Z5414 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2256 108),(R Z6583 u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2981 121),(R (R (R Z7492 u21 21) u85 85) u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z809,Z4546,Z809,Z809⟩,⟨Z1532,(R (R Z5770 u56 56) u120 120),Z1532,Z1532⟩,⟨Z2379,(R Z6798 u104 104),Z2379,Z2379⟩,⟨Z3257,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3780,(R Z7803 u104 104),(R (R Z87 u70 70) u74 74)⟩,⟨(R u116 Z1025 116),(R Z4828 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1758,Z6254,Z1758,Z1758⟩,⟨Z2585,(R (R Z7105 u21 21) u85 85),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z417 1),Z4112,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1232,(R Z5116 u14 14),Z1232,Z1232⟩,⟨(R (R Z2009 u99 99) u104 104),(R (R Z6430 u21 21) u85 85),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2849,(R Z7372 u104 104),Z2849,Z2849⟩⟩,⟨⟨Z728,Z4344,Z728,Z728⟩,⟨(R u27 Z1402 27),(R (R Z5469 u56 56) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2273 108),(R Z6620 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7513 u99 99),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z826,Z4618,Z826,Z826⟩,⟨Z1548,Z5862,Z1548,Z1548⟩,⟨Z2414,Z6819,Z2414,Z2414⟩,⟨(R (R Z3286 u56 56) u192 192),Z7633,(R (R Z3286 u56 56) u192 192),(R (R Z3286 u56 56) u192 192)⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u6 Z1109 6),(R Z4883 u8 8),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z1822,Z6312,Z1822,Z1822⟩,⟨(R u116 Z2682 116),Z7134,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4148 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5147 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,Z6469,Z2122,Z2122⟩,⟨(R u121 Z2931 121),(R (R Z7417 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z754,Z4426,Z754,Z754⟩,⟨(R Z1469 u21 21),(R (R Z5594 u56 56) u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2311 101),Z6681,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3155,(R (R Z7545 u104 104) u128 128),Z3155,Z3155⟩⟩,⟨⟨Z898,(R (R Z4680 u56 56) u120 120),Z898,Z898⟩,⟨(R u91 Z1584 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,(R (R Z6848 u99 99) u104 104),Z2443,Z2443⟩,⟨Z3439,(R Z7664 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z190,(R Z3986 u8 8),Z190,Z190⟩,⟨Z1154,(R Z4918 u14 14),Z1154,Z1154⟩,⟨(R u101 Z1890 101),Z6363,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2714 37),Z7161,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u108 Z598 108),Z4212,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1355,(R Z5192 u14 14),Z1355,Z1355⟩,⟨Z2181,Z6552,Z2181,Z2181⟩,⟨(R u57 Z2947 57),(R Z7456 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z774,Z4476,Z774,Z774⟩,⟨Z1507,(R (R Z5702 u56 56) u120 120),Z1507,Z1507⟩,⟨(R (R (R Z2355 u14 14) u38 38) u174 174),(R Z6771 u104 104),(R (R (R Z2355 u14 14) u38 38) u174 174),(R (R (R Z2355 u14 14) u38 38) u174 174)⟩,⟨Z3201,(R (R (R Z7579 u21 21) u85 85) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z935,(R (R (R Z4747 u8 8) u56 56) u120 120),Z935,Z935⟩,⟨Z1621,Z6010,Z1621,Z1621⟩,⟨(R u57 Z2493 57),Z6881,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3568,(R Z7735 u99 99),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R (R Z7774 u99 99) u104 104),(R u65 Z26 65)⟩,⟨Z1000,(R Z4800 u8 8),Z1000,Z1000⟩,⟨(R Z1658 u128 128),(R Z6140 u104 104),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2570 116),Z7089,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z385,(R Z4046 u8 8),Z385,Z385⟩,⟨(R Z1200 u85 85),(R Z5089 u14 14),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z6412 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2801 u120 120),Z7343,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z700,(R (R Z4300 u56 56) u120 120),Z700,Z700⟩,⟨(R u91 Z1390 91),Z5436,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2260 108),(R Z6593 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7498 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z814,Z4564,Z814,Z814⟩,⟨Z1536,(R (R Z5785 u56 56) u120 120),Z1536,Z1536⟩,⟨Z2385,Z6804,Z2385,Z2385⟩,⟨(R Z3262 u128 128),(R (R (R Z7607 u21 21) u85 85) u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3789,(R Z7809 u104 104),(R u1 Z92 1)⟩,⟨Z1029,(R Z4838 u8 8),Z1029,Z1029⟩,⟨Z1762,(R Z6262 u104 104),Z1762,Z1762⟩,⟨Z2594,(R Z7110 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R Z455 u74 74),Z4120,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1239,(R Z5125 u14 14),Z1239,Z1239⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),(R (R Z6442 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168)⟩,⟨(R Z2855 u120 120),(R Z7387 u128 128),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z733,Z4360,Z733,Z733⟩,⟨(R u91 Z1422 91),(R (R Z5503 u56 56) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2278 37),(R Z6624 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3111 57),Z7525,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z830,(R (R Z4636 u56 56) u120 120),Z830,Z830⟩,⟨Z1553,Z5890,Z1553,Z1553⟩,⟨Z2424,Z6824,Z2424,Z2424⟩,⟨Z3331,(R Z7644 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),Z3873,(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨(R u6 Z1114 6),(R (R (R Z4898 u8 8) u56 56) u120 120),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6318 u104 104),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2693 116),(R Z7139 u99 99),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4162 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z5161 u14 14) u56 56) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u10 Z2136 10),(R Z6489 u128 128),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2935 121),(R (R (R Z7422 u21 21) u85 85) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z759,Z4436,Z759,Z759⟩,⟨Z1483,(R (R Z5604 u56 56) u120 120),Z1483,Z1483⟩,⟨(R u101 Z2320 101),(R (R Z6735 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3170,(R Z7560 u128 128),Z3170,Z3170⟩⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R (R Z4696 u56 56) u120 120),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u91 Z1591 91),Z5986,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2450,(R Z6854 u99 99),Z2450,Z2450⟩,⟨Z3483,Z7685,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4000 u8 8),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1167,(R (R Z4962 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u101 Z1894 101),(R Z6370 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2734 101),(R Z7171 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u108 Z610 108),Z4228,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1362 27),(R (R Z5231 u56 56) u120 120),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2195 u44 44),(R Z6566 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2951 57),(R Z7462 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z783,(R (R Z4498 u56 56) u120 120),Z783,Z783⟩,⟨Z1515,(R (R Z5721 u56 56) u120 120),Z1515,Z1515⟩,⟨Z2367,(R (R Z6780 u21 21) u85 85),Z2367,Z2367⟩,⟨(R Z3205 u128 128),(R (R Z7586 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4756 u8 8) u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1625,Z6022,Z1625,Z1625⟩,⟨(R u121 Z2523 121),(R Z7059 u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3575,(R (R Z7740 u99 99) u128 128),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R (R Z7747 u104 104) u128 128),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R (R (R (R Z4764 u8 8) u14 14) u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1635,Z6110,Z1635,Z1635⟩,⟨Z2548,(R Z7073 u99 99),Z2548,Z2548⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z4014 u8 8),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1180,(R (R Z5038 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u101 Z1899 101),Z6384,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2758,(R Z7312 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u141 141),Z4262,(R (R (R Z640 u5 5) u14 14) u141 141),(R (R (R Z640 u5 5) u14 14) u141 141)⟩,⟨(R u91 Z1378 91),(R (R Z5359 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2222 u99 99),(R (R Z6571 u99 99) u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2974 121),Z7474,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z799 u8 8) u14 14) u144 144),Z4520,(R (R (R Z799 u8 8) u14 14) u144 144),(R (R (R Z799 u8 8) u14 14) u144 144)⟩,⟨(R (R Z1525 u14 14) u158 158),Z5737,(R (R Z1525 u14 14) u158 158),(R (R Z1525 u14 14) u158 158)⟩,⟨Z2372,Z6787,Z2372,Z2372⟩,⟨(R Z3210 u128 128),(R (R Z7592 u21 21) u85 85),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R (R Z7786 u99 99) u128 128),(R u65 Z31 65)⟩,⟨(R Z1013 u52 52),(R Z4806 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6166 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2578 116),(R (R Z7096 u21 21) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4070,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R (R Z1222 u8 8) u152 152),(R Z5095 u14 14),(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,⟨(R u37 Z1971 37),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2806,(R (R Z7362 u99 99) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4320,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u27 Z1395 27),Z5447,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2266 108),(R Z6606 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7503 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z819,Z4588,Z819,Z819⟩,⟨Z1541,Z5840,Z1541,Z1541⟩,⟨Z2398,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2398,Z2398⟩,⟨Z3270,(R (R Z7620 u21 21) u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z113,Z3837,(R (R Z7817 u104 104) u128 128),Z113⟩,⟨(R u116 Z1034 116),(R Z4847 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1786 u163 163),Z6285,(R Z1786 u163 163),(R Z1786 u163 163)⟩,⟨(R u116 Z2621 116),(R Z7119 u99 99),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138),(R Z4130 u14 14),(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138)⟩,⟨(R Z1250 u120 120),(R Z5136 u14 14),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2086 u169 169),Z6456,(R Z2086 u169 169),(R Z2086 u169 169)⟩,⟨(R u57 Z2917 57),Z7406,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z742,Z4384,Z742,Z742⟩,⟨(R u91 Z1427 91),(R (R Z5538 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2291 37),Z6654,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),(R Z7536 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4660 u56 56) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1564 27),Z5958,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2432,Z6836,Z2432,Z2432⟩,⟨Z3343,(R Z7654 u99 99),Z3343,Z3343⟩⟩⟩,⟨⟨⟨Z178,Z3883,Z178,Z178⟩,⟨Z1139,(R Z4907 u14 14),Z1139,Z1139⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6349 u21 21) u85 85),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z7146 u104 104),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨Z565,(R (R (R Z4176 u14 14) u56 56) u120 120),Z565,Z565⟩,⟨(R u10 Z1324 10),(R Z5176 u14 14),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2148,Z6509,Z2148,Z2148⟩,⟨(R u121 Z2940 121),Z7441,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z765,(R (R Z4454 u56 56) u120 120),Z765,Z765⟩,⟨(R Z1498 u85 85),Z5615,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2332,Z6743,Z2332,Z2332⟩,⟨Z3178,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3178,Z3178⟩⟩,⟨⟨Z926,(R (R Z4718 u56 56) u120 120),Z926,Z926⟩,⟨Z1603,(R Z5996 u99 99),Z1603,Z1603⟩,⟨(R Z2460 u44 44),(R Z6861 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3514,(R Z7700 u99 99),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7762 u128 128),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),(R Z4771 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1646,Z6125,Z1646,Z1646⟩,⟨Z2560,Z7080,Z2560,Z2560⟩⟩,⟨⟨Z334,(R Z4028 u8 8),Z334,Z334⟩,⟨Z1184,(R (R (R Z5069 u14 14) u56 56) u120 120),Z1184,Z1184⟩,⟨(R u101 Z1904 101),(R Z6400 u128 128),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R Z7322 u21 21) u85 85),(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R (R Z2777 u38 38) u56 56) u182 182)⟩⟩,⟨⟨Z648,Z4276,Z648,Z648⟩,⟨(R u91 Z1382 91),Z5401,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2253 108),(R Z6579 u99 99),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2978 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z805,(R (R Z4538 u56 56) u120 120),Z805,Z805⟩,⟨Z1529,(R (R Z5748 u56 56) u120 120),Z1529,Z1529⟩,⟨Z2376,Z6794,Z2376,Z2376⟩,⟨Z3237,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z7794 u99 99),(R u65 Z64 65)⟩,⟨(R u116 Z1019 116),(R (R (R Z4822 u8 8) u56 56) u120 120),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),Z6246,(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2582 116),(R (R Z7101 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4100,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1228,(R Z5102 u14 14),Z1228,Z1228⟩,⟨(R u101 Z1998 101),(R (R Z6425 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2831 u56 56) u183 183),(R Z7368 u99 99),(R (R Z2831 u56 56) u183 183),(R (R Z2831 u56 56) u183 183)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4332,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u27 Z1399 27),(R (R Z5460 u56 56) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2270 108),(R Z6617 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7509,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z823,(R (R Z4608 u56 56) u120 120),Z823,Z823⟩,⟨Z1545,(R (R Z5849 u56 56) u120 120),Z1545,Z1545⟩,⟨(R Z2406 u175 175),(R (R Z6815 u21 21) u85 85),(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3277,(R (R (R Z7626 u21 21) u85 85) u128 128),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R Z7841 u128 128),(R u65 Z125 65)⟩,⟨Z1106,(R Z4857 u8 8),Z1106,Z1106⟩,⟨(R Z1791 u163 163),Z6301,(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R u116 Z2676 116),(R Z7129 u104 104),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4140 u14 14),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1254,(R (R (R Z5144 u14 14) u56 56) u120 120),Z1254,Z1254⟩,⟨(R u121 Z2106 121),(R Z6461 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2927 57),(R (R Z7413 u21 21) u85 85),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z751,(R (R Z4408 u56 56) u120 120),Z751,Z751⟩,⟨Z1446,(R (R Z5582 u56 56) u120 120),Z1446,Z1446⟩,⟨(R u101 Z2304 101),(R Z6669 u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),(R Z7541 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z892,Z4670,Z892,Z892⟩,⟨(R u27 Z1571 27),Z5974,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2437,Z6843,Z2437,Z2437⟩,⟨Z3434,(R (R Z7659 u99 99) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z186,(R (R Z3979 u8 8) u14 14),Z186,Z186⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4914 u14 14),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1885 37),Z6358,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2706 37),(R (R Z7151 u104 104) u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4186 u14 14),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1348,(R (R (R Z5189 u14 14) u56 56) u120 120),Z1348,Z1348⟩,⟨Z2160,Z6546,Z2160,Z2160⟩,⟨(R u121 Z2944 121),Z7450,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z771,Z4466,Z771,Z771⟩,⟨Z1502,(R (R Z5659 u56 56) u120 120),Z1502,Z1502⟩,⟨(R (R (R Z2351 u14 14) u38 38) u174 174),Z6767,(R (R (R Z2351 u14 14) u38 38) u174 174),(R (R (R Z2351 u14 14) u38 38) u174 174)⟩,⟨Z3192,(R (R Z7575 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z932,Z4730,Z932,Z932⟩,⟨Z1616,(R Z6000 u104 104),Z1616,Z1616⟩,⟨(R u108 Z2474 108),(R Z6873 u128 128),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3539,(R Z7709 u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R (R Z7770 u99 99) u104 104),(R u65 Z23 65)⟩,⟨Z990,(R Z4787 u8 8),Z990,Z990⟩,⟨(R Z1655 u128 128),(R Z6136 u99 99),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2565 u52 52),Z7085,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z350,(R Z4040 u8 8),Z350,Z350⟩,⟨(R Z1196 u85 85),(R (R (R Z5084 u14 14) u56 56) u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z6405 u21 21) u85 85),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2797,(R Z7334 u99 99),Z2797,Z2797⟩⟩,⟨⟨Z668,Z4288,Z668,Z668⟩,⟨(R u91 Z1387 91),Z5431,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2257 108),(R Z6584 u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2982 121),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z811,Z4548,Z811,Z811⟩,⟨Z1533,Z5772,Z1533,Z1533⟩,⟨Z2380,Z6800,Z2380,Z2380⟩,⟨(R Z3258 u128 128),(R (R (R Z7603 u21 21) u85 85) u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3782,(R Z7805 u104 104),Z88⟩,⟨Z1026,(R Z4831 u8 8),Z1026,Z1026⟩,⟨Z1759,(R Z6257 u99 99),Z1759,Z1759⟩,⟨Z2586,(R (R (R Z7106 u21 21) u85 85) u128 128),Z2586,Z2586⟩⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1233,(R Z5120 u14 14),Z1233,Z1233⟩,⟨Z2016,(R (R Z6432 u21 21) u85 85),Z2016,Z2016⟩,⟨Z2850,(R Z7374 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z729,Z4348,Z729,Z729⟩,⟨(R u27 Z1403 27),Z5471,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2274 108),(R Z6621 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3105,Z7519,Z3105,Z3105⟩⟩,⟨⟨Z827,Z4620,Z827,Z827⟩,⟨Z1549,(R (R Z5869 u56 56) u120 120),Z1549,Z1549⟩,⟨Z2416,(R Z6820 u99 99),Z2416,Z2416⟩,⟨(R (R Z3288 u56 56) u192 192),(R Z7634 u99 99),(R (R Z3288 u56 56) u192 192),(R (R Z3288 u56 56) u192 192)⟩⟩⟩,⟨⟨⟨Z149,Z3862,Z149,Z149⟩,⟨Z1110,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1110,Z1110⟩,⟨Z1825,(R Z6314 u99 99),Z1825,Z1825⟩,⟨(R u116 Z2683 116),Z7135,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4154 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z5153 u14 14) u56 56) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u10 Z2124 10),Z6472,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2932 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z755,Z4428,Z755,Z755⟩,⟨Z1470,Z5596,Z1470,Z1470⟩,⟨(R u101 Z2313 101),(R Z6706 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3158,Z7552,Z3158,Z3158⟩⟩,⟨⟨Z901,Z4688,Z901,Z901⟩,⟨(R u91 Z1585 91),(R (R Z5980 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2444,(R Z6850 u99 99),Z2444,Z2444⟩,⟨Z3460,(R Z7665 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z191,(R Z3990 u8 8),Z191,Z191⟩,⟨Z1155,(R Z4919 u14 14),Z1155,Z1155⟩,⟨(R u101 Z1891 101),Z6364,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2722 u21 21),(R Z7162 u128 128),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u108 Z600 108),Z4222,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1356 u74 74),(R (R Z5204 u56 56) u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2188,Z6558,Z2188,Z2188⟩,⟨(R u57 Z2948 57),(R Z7458 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z775,Z4482,Z775,Z775⟩,⟨Z1509,(R (R Z5703 u56 56) u120 120),Z1509,Z1509⟩,⟨Z2358,Z6776,Z2358,Z2358⟩,⟨Z3202,(R (R (R Z7580 u21 21) u85 85) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z936,(R (R Z4752 u8 8) u14 14),Z936,Z936⟩,⟨Z1622,Z6018,Z1622,Z1622⟩,⟨(R u57 Z2497 57),(R Z6882 u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3569,(R Z7736 u99 99),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R (R (R Z7775 u99 99) u104 104) u128 128),(R u65 Z27 65)⟩,⟨Z1001,(R Z4801 u8 8),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6146,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2571 116),Z7090,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z387,(R Z4050 u14 14),Z387,Z387⟩,⟨Z1201,(R Z5090 u14 14),Z1201,Z1201⟩,⟨(R u37 Z1961 37),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2802 u120 120),(R Z7353 u99 99),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z701,Z4306,Z701,Z701⟩,⟨(R u91 Z1391 91),Z5441,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2261 108),(R Z6594 u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7499 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z815,(R (R Z4574 u56 56) u120 120),Z815,Z815⟩,⟨Z1537,(R (R Z5812 u56 56) u120 120),Z1537,Z1537⟩,⟨Z2386,(R Z6805 u128 128),Z2386,Z2386⟩,⟨Z3263,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3805,(R Z7810 u104 104),(R u1 Z99 1)⟩,⟨(R u116 Z1030 116),(R Z4839 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1763,(R Z6264 u104 104),Z1763,Z1763⟩,⟨Z2613,Z7112,Z2613,Z2613⟩⟩,⟨⟨(R u10 Z463 10),(R Z4122 u14 14),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1241,(R Z5126 u14 14),Z1241,Z1241⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R Z6445 u21 21) u85 85) u128 128),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,⟨(R Z2856 u120 120),(R (R Z7398 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z734,Z4362,Z734,Z734⟩,⟨(R u91 Z1423 91),(R (R Z5504 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2281 37),(R (R Z6625 u104 104) u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3112 57),Z7529,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u1 Z833 1),Z4646,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1554 27),Z5894,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2427,Z6826,Z2427,Z2427⟩,⟨Z3333,Z7646,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),Z3875,(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨(R u6 Z1115 6),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6320 u104 104),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7140 u99 99),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4164 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5165 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u10 Z2137 10),Z6494,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2936 121),(R Z7426 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z760,Z4438,Z760,Z760⟩,⟨Z1489,Z5606,Z1489,Z1489⟩,⟨(R u101 Z2322 101),Z6738,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3171,(R Z7565 u128 128),Z3171,Z3171⟩⟩,⟨⟨Z910,(R (R Z4710 u56 56) u120 120),Z910,Z910⟩,⟨(R u91 Z1592 91),Z5990,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2451,(R (R Z6855 u99 99) u128 128),Z2451,Z2451⟩,⟨Z3508,(R Z7688 u99 99),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4002 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1168,Z4981,Z1168,Z1168⟩,⟨(R u101 Z1895 101),(R Z6371 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2738 101),(R Z7172 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4238 u56 56) u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1367 27),Z5237,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2197 108),(R Z6567 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2953 57),(R Z7463 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z784,(R (R Z4500 u56 56) u120 120),Z784,Z784⟩,⟨Z1518,Z5724,Z1518,Z1518⟩,⟨Z2368,Z6782,Z2368,Z2368⟩,⟨(R Z3206 u128 128),(R (R (R Z7587 u21 21) u85 85) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u27 Z947 27),(R (R Z4757 u8 8) u14 14),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1626,Z6024,Z1626,Z1626⟩,⟨(R u121 Z2529 121),(R Z7060 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3577,(R Z7742 u104 104),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3593,Z7754,(R u1 Z15 1)⟩,⟨(R u91 Z973 91),(R (R Z4765 u8 8) u14 14),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1640,Z6113,Z1640,Z1640⟩,⟨Z2551,(R Z7074 u104 104),Z2551,Z2551⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z4016 u8 8),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨Z1181,(R (R Z5052 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z6392,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2771,Z7314,Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u141 141),Z4264,(R (R (R Z642 u5 5) u14 14) u141 141),(R (R (R Z642 u5 5) u14 14) u141 141)⟩,⟨(R u91 Z1379 91),(R (R Z5369 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2250 108),(R (R Z6572 u99 99) u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2975 121),(R Z7478 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z801 u8 8) u14 14) u144 144),Z4524,(R (R (R Z801 u8 8) u14 14) u144 144),(R (R (R Z801 u8 8) u14 14) u144 144)⟩,⟨(R (R Z1526 u14 14) u158 158),(R (R Z5739 u56 56) u120 120),(R (R Z1526 u14 14) u158 158),(R (R Z1526 u14 14) u158 158)⟩,⟨Z2373,Z6790,Z2373,Z2373⟩,⟨Z3211,(R (R Z7594 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R Z7788 u99 99),(R u65 Z32 65)⟩,⟨(R Z1014 u52 52),(R Z4807 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1712,Z6233,Z1712,Z1712⟩,⟨(R u116 Z2579 116),(R (R Z7097 u21 21) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z404 u104 104),Z4074,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z5098 u14 14) u56 56) u120 120),(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,⟨(R u37 Z1972 37),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2827 u56 56) u183 183),(R Z7364 u99 99),(R (R Z2827 u56 56) u183 183),(R (R Z2827 u56 56) u183 183)⟩⟩,⟨⟨(R Z720 u74 74),Z4324,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1396 27),Z5452,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2267 108),(R Z6608 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7504 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z820,Z4594,Z820,Z820⟩,⟨Z1542,Z5845,Z1542,Z1542⟩,⟨Z2401,(R (R (R Z6810 u21 21) u85 85) u104 104),Z2401,Z2401⟩,⟨Z3271,(R (R Z7621 u21 21) u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3839,Z7834,(R u65 Z115 65)⟩,⟨(R u116 Z1035 116),(R Z4849 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1787 u163 163),(R (R Z6297 u21 21) u85 85),(R Z1787 u163 163),(R Z1787 u163 163)⟩,⟨(R u116 Z2627 116),Z7123,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138),(R Z4132 u14 14),(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138)⟩,⟨(R Z1251 u120 120),(R Z5138 u14 14),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u121 Z2093 121),(R Z6457 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2918 57),Z7408,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z747,Z4388,Z747,Z747⟩,⟨(R u91 Z1428 91),(R (R Z5568 u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2294 37),Z6662,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3138 121),(R Z7537 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z883,Z4664,Z883,Z883⟩,⟨(R u27 Z1565 27),Z5966,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2433,(R Z6839 u99 99),Z2433,Z2433⟩,⟨Z3345,(R Z7655 u99 99),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z179,Z3884,Z179,Z179⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z4908 u14 14),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1878 37),(R (R Z6350 u21 21) u85 85),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R u116 Z2699 116) u120 120),(R Z7147 u104 104),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4180 u14 14),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u10 Z1326 10),(R Z5177 u14 14),(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨(R u108 Z2154 108),(R Z6534 u99 99),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2941 121),(R Z7444 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z766,(R (R Z4456 u56 56) u120 120),Z766,Z766⟩,⟨(R Z1499 u85 85),Z5616,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2335,Z6745,Z2335,Z2335⟩,⟨Z3179,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3179,Z3179⟩⟩,⟨⟨Z927,(R (R Z4720 u56 56) u120 120),Z927,Z927⟩,⟨Z1606,(R Z5997 u104 104),Z1606,Z1606⟩,⟨(R u108 Z2462 108),(R (R Z6862 u104 104) u128 128),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3515,(R Z7702 u99 99),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7766,(R u65 Z20 65)⟩,⟨(R u91 Z982 91),(R Z4778 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1649,Z6126,Z1649,Z1649⟩,⟨Z2561,(R Z7081 u128 128),Z2561,Z2561⟩⟩,⟨⟨Z347,(R (R (R Z4034 u8 8) u56 56) u120 120),Z347,Z347⟩,⟨Z1193,(R Z5072 u14 14),Z1193,Z1193⟩,⟨(R u101 Z1936 101),(R (R Z6401 u21 21) u85 85),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2778 u38 38) u182 182),(R (R (R Z7323 u21 21) u85 85) u99 99),(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨Z650,Z4278,Z650,Z650⟩,⟨(R u91 Z1383 91),(R (R Z5412 u56 56) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2254 108),(R Z6580 u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2979 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z806,(R (R Z4540 u56 56) u120 120),Z806,Z806⟩,⟨Z1530,(R (R Z5749 u56 56) u120 120),Z1530,Z1530⟩,⟨Z2377,Z6795,Z2377,Z2377⟩,⟨Z3251,(R (R (R Z7599 u21 21) u85 85) u99 99),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R (R Z7795 u99 99) u128 128),(R u65 Z65 65)⟩,⟨Z1021,(R Z4826 u8 8),Z1021,Z1021⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),Z6249,(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2583 116),(R (R Z7102 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4106 u56 56) u120 120),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1229,(R (R (R Z5111 u14 14) u56 56) u120 120),Z1229,Z1229⟩,⟨(R u101 Z1999 101),(R (R Z6426 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2843,(R (R Z7369 u99 99) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z724,Z4336,Z724,Z724⟩,⟨(R u27 Z1400 27),Z5462,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2271 108),(R Z6618 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7510,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z824,Z4614,Z824,Z824⟩,⟨Z1546,Z5860,Z1546,Z1546⟩,⟨(R Z2407 u175 175),(R (R Z6816 u21 21) u85 85),(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3280,(R (R (R Z7631 u21 21) u85 85) u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R Z7842 u128 128),(R u65 Z126 65)⟩,⟨(R u6 Z1107 6),(R (R (R Z4864 u8 8) u56 56) u120 120),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1818,Z6305,Z1818,Z1818⟩,⟨(R u116 Z2677 116),Z7131,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4142 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5145 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,(R Z6463 u104 104),Z2112,Z2112⟩,⟨(R u57 Z2929 57),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z752,Z4416,Z752,Z752⟩,⟨Z1447,(R (R Z5583 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u101 Z2307 101),(R Z6670 u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3149 121),(R Z7543 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z894,Z4672,Z894,Z894⟩,⟨(R u27 Z1572 27),Z5976,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2438,Z6846,Z2438,Z2438⟩,⟨Z3436,(R Z7661 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z188,(R (R Z3980 u8 8) u14 14),Z188,Z188⟩,⟨(R Z1147 u70 70),(R Z4915 u14 14),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z6361,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨(R u37 Z2708 37),Z7158,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4188 u14 14),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1351,(R Z5190 u14 14),Z1351,Z1351⟩,⟨(R Z2168 u74 74),Z6548,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2945 121),(R (R Z7453 u99 99) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z772,Z4468,Z772,Z772⟩,⟨Z1504,Z5661,Z1504,Z1504⟩,⟨(R (R (R Z2353 u14 14) u38 38) u174 174),Z6769,(R (R (R Z2353 u14 14) u38 38) u174 174),(R (R (R Z2353 u14 14) u38 38) u174 174)⟩,⟨Z3193,(R (R (R Z7577 u21 21) u85 85) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z933,Z4732,Z933,Z933⟩,⟨Z1617,Z6006,Z1617,Z1617⟩,⟨(R (R Z2485 u104 104) u128 128),Z6875,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3540,Z7724,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R Z7771 u99 99) u104 104),(R u65 Z24 65)⟩,⟨Z992,(R Z4792 u8 8),Z992,Z992⟩,⟨(R Z1656 u128 128),(R Z6138 u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2567 u52 52),(R Z7086 u99 99),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z352,(R Z4042 u8 8),Z352,Z352⟩,⟨(R Z1197 u85 85),(R Z5086 u14 14),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1958,(R (R Z6406 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2799,(R Z7335 u104 104),Z2799,Z2799⟩⟩,⟨⟨Z669,Z4292,Z669,Z669⟩,⟨(R u91 Z1388 91),Z5432,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2258 108),(R Z6590 u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2998,(R (R Z7495 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z812,Z4550,Z812,Z812⟩,⟨Z1534,(R (R Z5783 u56 56) u120 120),Z1534,Z1534⟩,⟨Z2381,Z6801,Z2381,Z2381⟩,⟨(R Z3259 u128 128),(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3784,(R Z7806 u104 104),(R u1 Z89 1)⟩,⟨Z1027,(R (R (R Z4834 u8 8) u56 56) u120 120),Z1027,Z1027⟩,⟨Z1760,(R Z6258 u99 99),Z1760,Z1760⟩,⟨Z2587,Z7108,Z2587,Z2587⟩⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,(R (R (R Z5123 u14 14) u56 56) u120 120),Z1235,Z1235⟩,⟨(R (R (R Z2032 u38 38) u56 56) u168 168),(R (R Z6438 u21 21) u85 85),(R (R (R Z2032 u38 38) u56 56) u168 168),(R (R (R Z2032 u38 38) u56 56) u168 168)⟩,⟨(R Z2853 u120 120),(R Z7375 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z731,(R (R Z4354 u56 56) u120 120),Z731,Z731⟩,⟨(R u27 Z1404 27),(R (R Z5490 u56 56) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2275 108),(R Z6622 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3106 57),(R Z7522 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z828,Z4624,Z828,Z828⟩,⟨Z1550,(R (R Z5870 u56 56) u120 120),Z1550,Z1550⟩,⟨Z2418,(R Z6821 u104 104),Z2418,Z2418⟩,⟨(R (R Z3289 u56 56) u192 192),Z7640,(R (R Z3289 u56 56) u192 192),(R (R Z3289 u56 56) u192 192)⟩⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R u6 Z1111 6),(R Z4887 u8 8),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z1831,(R Z6316 u99 99),Z1831,Z1831⟩,⟨(R u116 Z2687 116),(R Z7136 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4156 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5155 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u10 Z2126 10),Z6474,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2933 121),(R (R Z7420 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z757,Z4432,Z757,Z757⟩,⟨(R Z1473 u21 21),Z5598,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2316 101),(R Z6711 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3160,Z7554,Z3160,Z3160⟩⟩,⟨⟨(R (R Z904 u2 2) u146 146),Z4692,(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R u91 Z1586 91),Z5982,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2445,(R Z6851 u99 99),Z2445,Z2445⟩,⟨Z3463,Z7675,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z192,(R Z3992 u8 8),Z192,Z192⟩,⟨Z1156,(R (R Z4933 u56 56) u120 120),Z1156,Z1156⟩,⟨(R u101 Z1892 101),(R Z6366 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),Z7165,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z608,Z4224,Z608,Z608⟩,⟨(R Z1357 u74 74),Z5213,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2193 u44 44),Z6564,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2949 57),(R Z7459 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z776,Z4486,Z776,Z776⟩,⟨Z1511,Z5708,Z1511,Z1511⟩,⟨Z2365,(R Z6778 u128 128),Z2365,Z2365⟩,⟨Z3203,(R (R Z7583 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R u27 Z938 27),(R (R Z4753 u8 8) u14 14),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1623,Z6020,Z1623,Z1623⟩,⟨(R u57 Z2499 57),(R Z6883 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3572,(R Z7738 u99 99),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R Z7782 u99 99),(R u65 Z28 65)⟩,⟨Z1003,(R Z4802 u8 8),Z1003,Z1003⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6150,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2573,Z7092,Z2573,Z2573⟩⟩,⟨⟨Z396,(R Z4052 u14 14),Z396,Z396⟩,⟨Z1202,(R Z5091 u14 14),Z1202,Z1202⟩,⟨(R u37 Z1962 37),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2803 u120 120),(R Z7354 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z707,Z4308,Z707,Z707⟩,⟨(R u91 Z1392 91),Z5442,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2262 108),(R Z6595 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7500 u21 21) u85 85) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z816,(R (R Z4576 u56 56) u120 120),Z816,Z816⟩,⟨Z1538,(R (R Z5813 u56 56) u120 120),Z1538,Z1538⟩,⟨Z2388,(R (R Z6806 u21 21) u85 85),Z2388,Z2388⟩,⟨Z3265,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R (R Z7811 u104 104) u128 128),(R u1 Z100 1)⟩,⟨(R u116 Z1031 116),(R Z4842 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1772,Z6269,Z1772,Z1772⟩,⟨(R Z2616 u52 52),Z7113,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u10 Z469 10),(R Z4124 u14 14),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1244,(R Z5127 u14 14),Z1244,Z1244⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R (R (R Z6446 u21 21) u85 85) u128 128),(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168)⟩,⟨(R Z2857 u120 120),Z7401,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z735,Z4364,Z735,Z735⟩,⟨(R u91 Z1424 91),(R (R Z5505 u56 56) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2285 37),(R (R Z6626 u104 104) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),(R (R Z7531 u99 99) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z852 u21 21),Z4648,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1558 27),(R (R Z5902 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2429,Z6827,Z2429,Z2429⟩,⟨Z3335,Z7647,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),Z3876,(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨Z1132,(R (R (R Z4900 u8 8) u56 56) u120 120),Z1132,Z1132⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6325,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z7142 u99 99),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4168 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,(R Z5171 u14 14),Z1307,Z1307⟩,⟨(R Z2138 u44 44),Z6496,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2937 121),Z7431,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z761,Z4442,Z761,Z761⟩,⟨(R Z1494 u85 85),Z5607,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2325,(R Z6739 u99 99),Z2325,Z2325⟩,⟨Z3172,(R Z7566 u128 128),Z3172,Z3172⟩⟩,⟨⟨Z920,(R (R Z4712 u56 56) u120 120),Z920,Z920⟩,⟨(R u91 Z1596 91),Z5992,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2455,(R Z6857 u104 104),Z2455,Z2455⟩,⟨Z3509,Z7694,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z300,(R Z4006 u8 8),Z300,Z300⟩,⟨(R Z1170 u21 21),Z5002,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1896 101),(R Z6372 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2740 101),(R (R Z7294 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4240 u56 56) u120 120),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1368 27),(R (R Z5294 u56 56) u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2200 108),(R Z6568 u128 128),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2954 57),(R Z7465 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z787,Z4512,Z787,Z787⟩,⟨(R (R Z1521 u14 14) u158 158),(R (R Z5728 u56 56) u120 120),(R (R Z1521 u14 14) u158 158),(R (R Z1521 u14 14) u158 158)⟩,⟨Z2369,Z6783,Z2369,Z2369⟩,⟨(R Z3207 u128 128),(R (R (R Z7588 u21 21) u85 85) u99 99),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u27 Z953 27),(R (R Z4758 u8 8) u14 14),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1627,(R Z6026 u128 128),Z1627,Z1627⟩,⟨Z2537,Z7062,Z2537,Z2537⟩,⟨Z3578,(R Z7743 u104 104),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34030 ok34030)
