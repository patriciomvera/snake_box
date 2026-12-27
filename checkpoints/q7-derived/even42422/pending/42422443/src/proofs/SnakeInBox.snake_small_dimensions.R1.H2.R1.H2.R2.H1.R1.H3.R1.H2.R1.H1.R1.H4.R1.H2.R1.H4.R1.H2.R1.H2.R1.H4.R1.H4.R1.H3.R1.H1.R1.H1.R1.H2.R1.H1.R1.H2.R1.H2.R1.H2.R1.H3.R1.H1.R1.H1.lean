import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s40628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195229) (lf 122059750096976) (lf 57349)) (node (lf 15503515783) (lf 136352529055856) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 9150593972437638709312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144045712696983726) (lf 8781289767206029213708) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9740205152083657170950) (lf 10604339230) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62126769446953) (lf 105564793733166) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271053890756686) (lf 1153019920293822476) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8523849851) (lf 8191020979543525720078) (lf 8523849851) (lf 8523849851))) (node (node (lf 1237015) (lf 126454307315814) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1008898685977493544) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 1153057307447263300) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889590849) (lf 8781532965983954173972) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521357582479) (lf 1116994971498381370) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325087) (lf 138548935098480) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 8781289765007005958152) (lf 1876069) (lf 1876069)) (node (lf 3293467) (lf 7674737344151785357360) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3424613) (lf 15973843054) (lf 1204359)) (node (lf 828759099802173576) (lf 105563317338136) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512069) (lf 1144030862041284692) (lf 13490512069) (lf 13490512069)) (node (lf 2023635) (lf 87970325725196) (lf 2023635) (lf 2023635))) (node (node (lf 17985536013) (lf 13087801408) (lf 17985536013) (lf 17985536013)) (node (lf 417811) (lf 136352327729216) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 1112485874916261908) (lf 1744981) (lf 1744981)) (node (lf 8658067579) (lf 8781442890692871716878) (lf 8658067579) (lf 8658067579))) (node (node (lf 18143619768329) (lf 1144001176099864606) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466222637234) (lf 138548935098412) (lf 104466222637234) (lf 104466222637234)) (node (lf 53332690001951) (lf 13959618640) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224751809) (lf 9445732846229017837588) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 53330676293657) (lf 1135014321366990912) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268019740704) (lf 95665028186156) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13208400242012120989734) (lf 87970057289736) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3211569) (lf 1153051258791133232) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350157) (lf 15436316774) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925325) (lf 891811141637423112) (lf 1925325) (lf 1925325)) (node (lf 8389566517) (lf 7674728317161321299980) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 138553498501216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248573974) (lf 10737836064) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089087) (lf 114358739402766) (lf 2089087) (lf 2089087))) (node (node (lf 10805780629) (lf 7516741676) (lf 10805780629) (lf 10805780629)) (node (lf 11658630518499585720364) (lf 954865386053599290) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1843297) (lf 1933431) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 7674728328156437577760) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079192) (lf 1117009265149542484) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197630113) (lf 1144024264971190316) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846266603) (lf 107761266884616) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 1062958376864497732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 131404458745999) (lf 105564391079976) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376005711) (lf 1112497969007476748) (lf 6376005711) (lf 6376005711)) (node (lf 974951) (lf 9445669791436188024844) (lf 974951) (lf 974951))) (node (node (lf 99516071190675) (lf 1134990678310223896) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023615) (lf 783709905562746904) (lf 2023615) (lf 2023615)) (node (lf 16711950551) (lf 882808893070671932) (lf 16711950551) (lf 16711950551)) (node (lf 9445881521099733975230) (lf 87970862596116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103914386137229) (lf 1008905281906409524) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898681500) (lf 1117009266290393172) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 123710025113761) (lf 6936606350433440595976) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260687) (lf 9445669802431304302624) (lf 3260687) (lf 3260687))) (node (node (lf 125355601182852) (lf 1117015862219309152) (lf 125355601182852) (lf 125355601182852)) (node (lf 55530236715013) (lf 1116988373153480750) (lf 55530236715013) (lf 55530236715013)) (node (lf 62129856897071) (lf 1062971566977695752) (lf 62129856897071) (lf 62129856897071)) (node (lf 3260747) (lf 1153051260133310532) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286727) (lf 3342685) (lf 15839395920) (lf 286727)) (node (lf 31339370061833) (lf 139651063988336) (lf 31339370061833) (lf 31339370061833)) (node (lf 127008023044231) (lf 1135012667536048192) (lf 127008023044231) (lf 127008023044231)) (node (lf 70926083956785) (lf 6936642381429482881036) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 110512261243017) (lf 13087604776) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124835161333678120) (lf 109963242962996) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123159329734856) (lf 882803942785318926) (lf 123159329734856) (lf 123159329734856)) (node (lf 8255266875) (lf 9445399576558056931342) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838725143) (lf 136349911965816) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 1134999475544096808) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867118911640) (lf 13289021510) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926621089889) (lf 108861583835156) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 122608365609119) (lf 954868683447631936) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 1144052854287220860) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681093) (lf 7305577260705321746440) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277089) (lf 8781541988576371720240) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 7181131821) (lf 10604478494) (lf 7181131821) (lf 7181131821)) (node (lf 13490512009) (lf 1144037459111051360) (lf 13490512009) (lf 13490512009)) (node (lf 2056371) (lf 7231916387398939181068) (lf 2056371) (lf 2056371))) (node (node (lf 112159649513604) (lf 14228676692) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466515) (lf 126457259802696) (lf 1466515) (lf 1466515)) (node (lf 12544308434414017740820) (lf 9932529684) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304224768237) (lf 7305793436785970806798) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10330428900450345598996) (lf 864783496760524840) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 137451705688242) (lf 1008901984512376878) (lf 137451705688242) (lf 137451705688242)) (node (lf 12913153249393488019486) (lf 135805525426256) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1157564759124410560) (lf 1071986463619268628) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 106113677910173) (lf 1008916277022687304) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 1008905279020367916) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 7231916385199915925512) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473717) (lf 8781532987974186729532) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 61027123601455) (lf 17046929534) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925339) (lf 1112511162878771208) (lf 1925339) (lf 1925339)) (node (lf 16980582645) (lf 8781532961585907662860) (lf 16980582645) (lf 16980582645))) (node (node (lf 679955) (lf 878294296514854936) (lf 679955) (lf 679955)) (node (lf 974871) (lf 16912449648) (lf 974871) (lf 974871)) (node (lf 14967038103) (lf 135805525032992) (lf 14967038103) (lf 14967038103)) (node (lf 115457138711704186634616894) (lf 122055320911886) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101715631349897) (lf 864786795295408174) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557187741) (lf 1116994972639232058) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329681) (lf 16577839214) (lf 70925010329681) (lf 70925010329681)) (node (lf 3211529) (lf 8781532972581023940640) (lf 3211529) (lf 3211529))) (node (node (lf 811043) (lf 1144030866671910996) (lf 811043) (lf 811043)) (node (lf 9445602264933595480224) (lf 1144031961552699436) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104127590605) (lf 7674737322161552801800) (lf 139104127590605) (lf 139104127590605)) (node (lf 3547567) (lf 114362363281476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410574) (lf 136350717116456) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731143) (lf 999897532962947084) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 9445732841830971326476) (lf 2023655) (lf 2023655))) (node (node (lf 86321931657349) (lf 92369446854696) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 963857192145567774) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 16577429564) (lf 16711868569) (lf 16711868569)) (node (lf 70927023841401) (lf 7231916391796985692180) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 103364831715468) (lf 98965375549492) (lf 103364831715468) (lf 103364831715468)) (node (lf 8523358271) (lf 1117010365802020950) (lf 8523358271) (lf 8523358271)) (node (lf 17248821409) (lf 8190984947447971807240) (lf 17248821409) (lf 17248821409)) (node (lf 3277077) (lf 15839002656) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 1144037459983581280) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 864790092018352180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438324271) (lf 130851011411976) (lf 69826438324271) (lf 69826438324271)) (node (lf 3244369) (lf 1062963874556936262) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 1153051260938616912) (lf 548899)) (node (lf 10920724719606218145800) (lf 1144052853146370172) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466154191170060422) (lf 9372081002112122585152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811091) (lf 81373255860236) (lf 811091) (lf 811091))) (node (node (lf 7379454317793297612932) (lf 11678081070) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105564995961000) (lf 109963645616186) (lf 105564995961000) (lf 105564995961000)) (node (lf 5839167571) (lf 1112503466699915278) (lf 5839167571) (lf 5839167571)) (node (lf 16980598971) (lf 8781370833098833657870) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429659287) (lf 864777999202385950) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 102265050841132) (lf 16711622809) (lf 16711622809)) (node (lf 8389402709) (lf 129755661099078) (lf 8389402709) (lf 8389402709)) (node (lf 116061638510497148122693696) (lf 8191291198819703324692) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 999887088878010510) (lf 1008911876090257472) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 35738221944865) (lf 8264925063722461151272) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443613413) (lf 1062930885046861832) (lf 16443613413) (lf 16443613413)) (node (lf 3424553) (lf 8781587024572645507120) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (node (lf 1342104577880981538) (lf 12080873524) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14027399305) (lf 1144050653250650224) (lf 14027399305) (lf 14027399305)) (node (lf 9224480056518695862450) (lf 96766418878476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1216014783430647814) (lf 15033983072) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11363716797751741530132) (lf 139651399532616) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16443416773) (lf 129754385776660) (lf 16443416773) (lf 16443416773)) (node (lf 141304224719037) (lf 8781532962685419290638) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88520954929301) (lf 92368305782824) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723839311931) (lf 1116988375569465390) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 14899634270) (lf 140202833862815) (lf 140202833862815)) (node (lf 1157563659344150720) (lf 7674638256163890004000) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 106113677893785) (lf 1117002668079775816) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171361) (lf 1135009369000722476) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 1062946278209880072) (lf 1925227) (lf 1925227)) (node (lf 3408183) (lf 122058407919676) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 7449468943) (lf 105563719991326) (lf 7449468943) (lf 7449468943)) (node (lf 14027432133) (lf 1071955126732570632) (lf 14027432133) (lf 14027432133)) (node (lf 16980549861) (lf 108861046964236) (lf 16980549861) (lf 16980549861))) (node (node (lf 945853788350218387) (lf 878307490654584856) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1515687) (lf 139654889193596) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 891809491229130800) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358887647) (lf 130851414065166) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6789122479188201341064) (lf 95665028358190) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115557138589) (lf 105563586166848) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510223393) (lf 17181892736) (lf 6510223393) (lf 6510223393)) (node (lf 3195149) (lf 108862389141536) (lf 3195149) (lf 3195149))) (node (node (lf 15369314467) (lf 117660831318102) (lf 15369314467) (lf 15369314467)) (node (lf 581699) (lf 136347495825452) (lf 581699) (lf 581699)) (node (lf 138554371817676) (lf 8781541966586139164680) (lf 138554371817676) (lf 138554371817676)) (node (lf 3260741) (lf 122058944790596) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365801) (lf 12885426220) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731087) (lf 12013633548) (lf 7449731087) (lf 7449731087)) (node (lf 13872528070710259515448) (lf 1071986463082397708) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117110136316053) (lf 107214061928494) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 1134993977985957918) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 936856486645727300) (lf 16711852233) (lf 16711852233)) (node (lf 70927023808625) (lf 1062946279015186452) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 2214846479) (lf 1135014320561684532) (lf 2214846479) (lf 2214846479)) (node (lf 4228243487) (lf 1117015863360159840) (lf 4228243487) (lf 4228243487)) (node (lf 7181475939) (lf 9445363544462503018504) (lf 7181475939) (lf 7181475939)) (node (lf 3424537) (lf 103365904662576) (lf 3424537) (lf 3424537))) (node (node (lf 11342766243) (lf 1135032463510175844) (lf 11342766243) (lf 11342766243)) (node (lf 8412634141899923931268) (lf 8265042167208377647162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110621361578709332299202606) (lf 9445804897225986129928) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3391829) (lf 1062971571138445382) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 140752387571806) (lf 1204357)) (node (lf 12416589993) (lf 10200907800) (lf 12416589993) (lf 12416589993)) (node (lf 40136939708425) (lf 9298167929425630068808) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 6493974566855176880140) (lf 2007267) (lf 2007267))) (node (node (lf 1171595) (lf 13087703092) (lf 1171595) (lf 1171595)) (node (lf 12886352040) (lf 109964048269376) (lf 12886352040) (lf 12886352040)) (node (lf 14698602707) (lf 1071955127135223822) (lf 14698602707) (lf 14698602707)) (node (lf 16846250171) (lf 7674638246268285353998) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429708439) (lf 1008893187278503966) (lf 14429708439) (lf 14429708439)) (node (lf 499771) (lf 125354795368492) (lf 499771) (lf 499771)) (node (lf 23354900564) (lf 1153030364848906310) (lf 23354900564) (lf 23354900564)) (node (lf 141304358969569) (lf 9445669795834234535956) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1318945) (lf 107215269527616) (lf 1318945) (lf 1318945)) (node (lf 70922862469153) (lf 9298167911833444024360) (lf 70922862469153) (lf 70922862469153)) (node (lf 1892455) (lf 7231844327605877866504) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 15839133744) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966965370914) (lf 14228357204) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876611) (lf 806222407751811080) (lf 876611) (lf 876611)) (node (lf 8121131093) (lf 7305757406889440149516) (lf 8121131093) (lf 8121131093))) (node (node (lf 86871016292486) (lf 1597552) (lf 86871016292486) (lf 86871016292486)) (node (lf 12685058197) (lf 139652339056726) (lf 12685058197) (lf 12685058197)) (node (lf 1098995421161226388) (lf 1153057304226037780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153060609606975676) (lf 108861181181966) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10805780631) (lf 1144021519011135528) (lf 10805780631) (lf 10805780631)) (node (lf 35738221977645) (lf 864790094971142196) (lf 35738221977645) (lf 35738221977645)) (node (lf 1008928926708973726) (lf 1071978769118249054) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3252619) (lf 8781442900588476366880) (lf 3252619) (lf 3252619))) (node (node (lf 864779649745649816) (lf 963886877818667092) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197728417) (lf 1135012667535654956) (lf 141300197728417) (lf 141300197728417)) (node (lf 876643) (lf 8781496930589865377800) (lf 876643) (lf 876643)) (node (lf 3277117) (lf 1071986466303623228) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155279) (lf 10604118046) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758931085) (lf 806225706555179020) (lf 13758931085) (lf 13758931085)) (node (lf 16443547829) (lf 8191291194421656813580) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182981044251920580612) (lf 1035911486507892760) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466535) (lf 756688303235072024) (lf 1466535) (lf 1466535)) (node (lf 14430150857) (lf 129754386006064) (lf 14430150857) (lf 14430150857)) (node (lf 140204578824383) (lf 9445804900524521013262) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 155035032076306) (lf 878307492533633076) (lf 155035032076306) (lf 155035032076306)) (node (lf 864795044787683484) (lf 1117002669220626504) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15101321425) (lf 5239505895649074839560) (lf 15101321425) (lf 15101321425)) (node (lf 3326221) (lf 8191291205416773091360) (lf 3326221) (lf 3326221))) (node (node (lf 15369314437) (lf 1144031962425442390) (lf 15369314437) (lf 15369314437)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 62129856929895) (lf 1062963870396186632) (lf 62129856929895) (lf 62129856929895)) (node (lf 3227975) (lf 15839297604) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926082057) (lf 10201096216) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446959) (lf 917548) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 129754385711116) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114361) (lf 6493920524759159963662) (lf 16712114361) (lf 16712114361))) (node (node (lf 7822230220957885309074) (lf 116558702665812) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825541145) (lf 837761900137103400) (lf 3825541145) (lf 3825541145)) (node (lf 15101141145) (lf 129755526881348) (lf 15101141145) (lf 15101141145)) (node (lf 70927023743041) (lf 7674728321559367811092) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 2080563215) (lf 900822189384204346) (lf 2080563215) (lf 2080563215)) (node (lf 12953575599) (lf 1135032460892930148) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 7231763262812585050120) (lf 15369789603) (lf 15369789603)) (node (lf 3162395) (lf 8191237171017337569328) (lf 3162395) (lf 3162395))) (node (node (lf 11745419427) (lf 1117019164512288870) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 9298276008120105762874) (lf 56630687899719) (lf 56630687899719)) (node (lf 139654017663206) (lf 7305550241306580729868) (lf 139654017663206) (lf 139654017663206)) (node (lf 3473751) (lf 140750776959046) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 1062971571809534032) (lf 155653)) (node (lf 8486285992611741450374) (lf 138547794247792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 9298167925027583557696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 70926084202577) (lf 9445372553860781031436) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9740205152083657170948) (lf 10603749406) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11215908654132681343016) (lf 11677859886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513271053890756680) (lf 1153057303689166860) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8389615723) (lf 81373390077966) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910035) (lf 126456924700774) (lf 1677910035) (lf 1677910035)) (node (lf 12416622745) (lf 1035920283741765672) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253227672) (lf 936857586157355078) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889525345) (lf 9445615752638705991700) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 122606352326807) (lf 1144016569262653498) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325179) (lf 139648446742640) (lf 17114325179) (lf 17114325179)) (node (lf 195720855199842) (lf 5903624711100845686792) (lf 195720855199842) (lf 195720855199842)) (node (lf 3326235) (lf 8191246178216592326704) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3457381) (lf 17181802624) (lf 1335431)) (node (lf 3959808045) (lf 109961363914776) (lf 3959808045) (lf 3959808045)) (node (lf 110514274869385) (lf 1144031961552912470) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 1062937482385162252) (lf 2023603) (lf 2023603))) (node (node (lf 147337511018500) (lf 13422911560) (lf 147337511018500) (lf 147337511018500)) (node (lf 1482931) (lf 138551351017536) (lf 1482931) (lf 1482931)) (node (lf 5704933445) (lf 882803943187972116) (lf 5704933445) (lf 5704933445)) (node (lf 8658067573) (lf 7231970431693979353102) (lf 8658067573) (lf 8658067573))) (node (node (lf 18143619751945) (lf 878297596123529256) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004373065261234) (lf 139648446742572) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 16577593424) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224555201) (lf 15838904340) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1297089471455674392) (lf 1144019867797536832) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 106115691421873) (lf 1116988373152940076) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 1062937482116726792) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309873) (lf 7305793462074738245692) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3473779) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1278064) (lf 1433647) (lf 1433647)) (node (lf 1679499) (lf 1112497968739041288) (lf 1679499) (lf 1679499)) (node (lf 7852564565) (lf 8191237151226128269324) (lf 7852564565) (lf 7852564565))) (node (node (lf 1543675923) (lf 17046790270) (lf 1543675923) (lf 1543675923)) (node (lf 466983) (lf 139653010145376) (lf 466983) (lf 466983)) (node (lf 14967038163) (lf 12013797408) (lf 14967038163) (lf 14967038163)) (node (lf 70927023726687) (lf 1062963870798839822) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 101715094446217) (lf 13087146028) (lf 101715094446217) (lf 101715094446217)) (node (lf 11658900736126696767532) (lf 1008908581582143546) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 6510338129) (lf 2023660) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 8191237162221244547104) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062808) (lf 1135023663659057236) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7121298999747529801888) (lf 963886874261880876) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040943843) (lf 1062957273326321672) (lf 16040943843) (lf 16040943843)) (node (lf 3440961) (lf 8781541999571487998020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (node (lf 855780697969049742) (lf 109962437656616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449747535) (lf 936847138179645452) (lf 7449747535) (lf 7449747535)) (node (lf 974935) (lf 122055186694156) (lf 974935) (lf 974935))) (node (node (lf 99516339626131) (lf 1135014318682636312) (lf 99516339626131) (lf 99516339626131)) (node (lf 1368215) (lf 1008889886931681304) (lf 1368215) (lf 1368215)) (node (lf 15101255833) (lf 12616958003) (lf 15101255833) (lf 15101255833)) (node (lf 9445881518900173848766) (lf 1062937482922033172) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 846764701413179532) (lf 1008913530995081268) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592315) (lf 1135023664799907924) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490593) (lf 7231754255613330292744) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326223) (lf 122056528871456) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682362589316) (lf 1117015865977405536) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 11953940565910847266882) (lf 1144009971320356910) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 69826572574767) (lf 8781650052977196253192) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342667) (lf 9445804930211334963268) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548871) (lf 3162463) (lf 130855843250256) (lf 548871)) (node (lf 10920724719606218145800) (lf 1135043458626453624) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035945575462789314) (lf 1144019866925006912) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1657395039200722992) (lf 7305577262904345001996) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 756688309476966532) (lf 1138732) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11216124835161333661736) (lf 123157382692916) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027423944) (lf 891811142040076302) (lf 14027423944) (lf 14027423944)) (node (lf 17114833147) (lf 6936696425724523053070) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893331) (lf 136352529350776) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 1144006674798854184) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 13288529990) (lf 14967070931) (lf 14967070931)) (node (lf 70926621089857) (lf 1062958373643272212) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122606218043535) (lf 954870336271843392) (lf 122606218043535) (lf 122606218043535)) (node (lf 9371810785588751483038) (lf 963857187447603230) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906676963) (lf 7674512142180183867400) (lf 15906676963) (lf 15906676963)) (node (lf 3326241) (lf 8191291214212866113584) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 3959808035) (lf 11275567144) (lf 3959808035) (lf 3959808035)) (node (lf 14027399365) (lf 9298276029010826690656) (lf 14027399365) (lf 14027399365)) (node (lf 1859795) (lf 7305703363693911605260) (lf 1859795) (lf 1859795))) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 13422690376) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 12013699092) (lf 14295916741) (lf 14295916741)) (node (lf 141304224768189) (lf 7674728318260832927758) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10330428896601853558792) (lf 878307491728326696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 1026916383021891630) (lf 1548349) (lf 1548349)) (node (lf 12913288357932668928030) (lf 1071971072536854608) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 9482770506747171569856) (lf 1153051256912085012) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 123705863954589) (lf 1008916280780783688) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 98963563118636) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108012517094375590) (lf 7305703361494888349704) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506485) (lf 108864268189756) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 92369580261406) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794187) (lf 12013600776) (lf 1794187) (lf 1794187)) (node (lf 16712114405) (lf 9445615748240659480588) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 810731505138958360) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123072213014) (lf 17046683760) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430036119) (lf 1071955128343183392) (lf 14430036119) (lf 14430036119)) (node (lf 115457138711701987074490430) (lf 1062971567380348942) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10805780617) (lf 900815592314437678) (lf 10805780617) (lf 10805780617)) (node (lf 139101174472891) (lf 1135009371148746810) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332689952801) (lf 17180917811) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 9445615759235775758368) (lf 3227913) (lf 3227913))) (node (node (lf 1368227) (lf 1008923973604081750) (lf 1368227) (lf 1368227)) (node (lf 9445602264933327044768) (lf 123152819290156) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1135037413930598604) (lf 8191246156226359771144) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3178821) (lf 1062963874422718532) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 11677319212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302181903) (lf 999876091076919308) (lf 5302181903) (lf 5302181903)) (node (lf 2023639) (lf 15838838796) (lf 2023639) (lf 2023639))) (node (node (lf 99516339658901) (lf 107213659275304) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 1008893188419354654) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 129754990010428) (lf 15101239497) (lf 15101239497)) (node (lf 70927023841393) (lf 7674638249566820237332) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 103364630315148) (lf 107214464221236) (lf 103364630315148) (lf 103364630315148)) (node (lf 4228341807) (lf 1135024764311535702) (lf 4228341807) (lf 4228341807)) (node (lf 141302345375905) (lf 76974940848136) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326229) (lf 130852622024736) (lf 3326229) (lf 3326229))) (node (node (lf 3154452519) (lf 1144037459110920259) (lf 3154452519) (lf 3154452519)) (node (lf 112713432342661) (lf 9298167918430513791028) (lf 112713432342661) (lf 112713432342661)) (node (lf 69826438291503) (lf 140746616209416) (lf 69826438291503) (lf 69826438291503)) (node (lf 3260753) (lf 8781587036667273412678) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9445804936808404729936) (lf 9518817198302440767492)) (node (lf 11879653543) (lf 1144052856904466556) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575395639430) (lf 8412724213885960978504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111830139851395718072385586) (lf 1062930885315297292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 900812294652502150) (lf 11677491246) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879694504) (lf 123157785346106) (lf 11879694504) (lf 11879694504)) (node (lf 14430150867) (lf 12013649934) (lf 14430150867) (lf 14430150867)) (node (lf 17114816747) (lf 9445453619753585475598) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546515) (lf 900806796221415454) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 105563585773612) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 191323345518676) (lf 129755660607558) (lf 191323345518676) (lf 191323345518676)) (node (lf 141304359002361) (lf 114359142055956) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 999903581619609750) (lf 1008913531800387648) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 70922862567473) (lf 8265006128515753967656) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906676933) (lf 8781316786604770230280) (lf 15906676933) (lf 15906676933)) (node (lf 3457321) (lf 122057602613296) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3260783) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966160048162) (lf 12483526714) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 936859236700815496) (lf 1144052852273938544) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007157) (lf 1062946278478315532) (lf 2007157) (lf 2007157))) (node (node (lf 1216014783430770703) (lf 15302418532) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685090997) (lf 123159530176596) (lf 12685090997) (lf 12685090997)) (node (lf 14295802005) (lf 129752305164308) (lf 14295802005) (lf 14295802005)) (node (lf 141304224653501) (lf 9445615749340171108366) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84122774184073) (lf 107213658914856) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064504365) (lf 1135002774078980142) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 16577708126) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 8191147090228696973344) (lf 3162371) (lf 3162371))) (node (node (lf 123705863938201) (lf 1135017070347386952) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197728441) (lf 900825483422728236) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449960547) (lf 8781442887394336833544) (lf 7449960547) (lf 7449960547)) (node (lf 3506487) (lf 15839232060) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 109961766567966) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513101) (lf 1112519958971924488) (lf 15906513101) (lf 15906513101)) (node (lf 16980549845) (lf 1062958373106401292) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 900803497686532120) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 85772107874328) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 1112503468981616688) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358887615) (lf 140747018862606) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18924945426) (lf 107214061568046) (lf 18924945426) (lf 18924945426)) (node (lf 139101174472885) (lf 1116998271174115392) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838113) (lf 130857722863726) (lf 8657838113) (lf 8657838113)) (node (lf 3244301) (lf 1062958374448578592) (lf 3244301) (lf 3244301))) (node (node (lf 15369412771) (lf 1117010364661170262) (lf 15369412771) (lf 15369412771)) (node (lf 811075) (lf 138546787516460) (lf 811075) (lf 811075)) (node (lf 1135037413930598604) (lf 9445624753240890982408) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3342661) (lf 1062971571004227652) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 13422362668) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 9396215820) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583224) (lf 1153051256375214092) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 117110136348821) (lf 98966516621364) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543145) (lf 1144001177240715294) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 1112503470323793988) (lf 14295834777) (lf 14295834777)) (node (lf 70927023808609) (lf 8781442893991406600212) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6375612447) (lf 1144013270727770164) (lf 6375612447) (lf 6375612447)) (node (lf 8523341871) (lf 1135030261869674592) (lf 8523341871) (lf 8523341871)) (node (lf 106993846205060452603936802) (lf 5460875831733246869512) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3473689) (lf 1062952877964099632) (lf 3473689) (lf 3473689))) (node (node (lf 11745435815) (lf 1144039662764933220) (lf 11745435815) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 900822187572265018) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411994799) (lf 5460875833932270125068) (lf 131407411994799) (lf 131407411994799)) (node (lf 3359063) (lf 8781650087062056714310) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1071986468585324638) (lf 1335429)) (node (lf 11879653513) (lf 95667712540696) (lf 11879653513) (lf 11879653513)) (node (lf 44535120453641) (lf 1117002666804641864) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007251) (lf 7305631306099873546252) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 12483387450) (lf 1155085) (lf 1155085)) (node (lf 434227) (lf 117660629778496) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 1153057303823384590) (lf 14430134419) (lf 14430134419)) (node (lf 16846119099) (lf 8191147080333092323342) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 1035914785042776094) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 126454307012652) (lf 516155) (lf 516155)) (node (lf 191323345518676) (lf 999913478498795600) (lf 191323345518676) (lf 191323345518676)) (node (lf 141304358969537) (lf 122055723565076) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 35736342749209) (lf 1116998270033264704) (lf 35736342749209) (lf 35736342749209)) (node (lf 96716463925156082222497824) (lf 9371954888128416448552) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 61029808365639) (lf 7305631303900850290696) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309867) (lf 130853695766576) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 4094042157) (lf 14362574934) (lf 4094042157) (lf 4094042157)) (node (lf 181426532761666) (lf 806225706286743560) (lf 181426532761666) (lf 181426532761666)) (node (lf 8121131061) (lf 103363488743436) (lf 8121131061) (lf 8121131061))) (node (node (lf 95667109314694) (lf 16644137080) (lf 95667109314694) (lf 95667109314694)) (node (lf 16443220149) (lf 126458870415456) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 882803943993278496) (lf 1761367) (lf 1761367)) (node (lf 1153060609606910140) (lf 1062958373240619022) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10268893321) (lf 105562444922924) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 900818891990171700) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621479582) (lf 1153057309192093790) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3318163) (lf 8191201133424225517600) (lf 3318163) (lf 3318163))) (node (node (lf 1008894837821505688) (lf 1008922874092453972) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115288670369) (lf 1008916274136809516) (lf 106115288670369) (lf 106115288670369)) (node (lf 1007723) (lf 7305793433487435923464) (lf 1007723) (lf 1007723)) (node (lf 3309885) (lf 7674737355146901635140) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 131404458762415) (lf 139648580960286) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906480269) (lf 846775145632071692) (lf 15906480269) (lf 15906480269)) (node (lf 16443416757) (lf 114358605185036) (lf 16443416757) (lf 16443416757))) (node (node (lf 10182981059645083369476) (lf 83572212760600) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466519) (lf 783709901133545496) (lf 1466519) (lf 1466519)) (node (lf 16711868629) (lf 129754184212528) (lf 16711868629) (lf 16711868629)) (node (lf 140203773386943) (lf 6493974571253223391252) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521223348365) (lf 900818890849321012) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671898730676) (lf 1144024266984898632) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 17248821471) (lf 5460866824533992112136) (lf 17248821471) (lf 17248821471)) (node (lf 3162383) (lf 114359947362336) (lf 3162383) (lf 3162383))) (node (node (lf 15369412741) (lf 1144031966183538774) (lf 15369412741) (lf 15369412741)) (node (lf 1859779) (lf 864786793483468846) (lf 1859779) (lf 1859779)) (node (lf 69826572574827) (lf 8781587002582412951560) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342663) (lf 130855037943876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061028098481635332) (lf 13087473688) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416605737) (lf 16643981356) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716473473078771784) (lf 129751768293388) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 17249018041) (lf 6936642382528994508814) (lf 17249018041) (lf 17249018041))) (node (node (lf 7822230218758660702340) (lf 116561320050772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639529) (lf 864783497901375528) (lf 8120639529) (lf 8120639529)) (node (lf 16711950489) (lf 1071964475467087940) (lf 16711950489) (lf 16711950489)) (node (lf 70927023611969) (lf 8191237155624174780436) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6375596055) (lf 963872584167505978) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 1117019161895043174) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 8190993954647226564616) (lf 15772475619) (lf 15772475619)) (node (lf 3195163) (lf 107763951239216) (lf 3195163) (lf 3195163))) (node (node (lf 15503515811) (lf 1135033563021803622) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848834) (lf 8265042170506912530496) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131407344877742) (lf 7674485122781442850828) (lf 131407344877742) (lf 131407344877742)) (node (lf 3490135) (lf 1071986466974711878) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3277149) (lf 8781650092559614853200) (lf 286725)) (node (lf 1384489) (lf 138551552344176) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9371954901322555981888) (lf 127008023060679) (lf 127008023060679)) (node (lf 70926084202545) (lf 5903624713299868942348) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 92919001325703) (lf 13087522846) (lf 92919001325703) (lf 92919001325703)) (node (lf 11216124826914795126824) (lf 102266661453876) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123709085556937) (lf 806225706689396750) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389615675) (lf 1062930885449515022) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080579607) (lf 10470121584) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 92369446633512) (lf 16711622837) (lf 16711622837)) (node (lf 1117010369560772760) (lf 1112503470458011718) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889525313) (lf 7674737328758622568468) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 105014166282383) (lf 1144021520219095098) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819226783) (lf 1135043456009207928) (lf 12819226783) (lf 12819226783)) (node (lf 195719848542276) (lf 6493920521460625080328) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178785) (lf 108863462883376) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3539301) (lf 140753461313646) (lf 1597575)) (node (lf 3959791651) (lf 10201464856) (lf 3959791651) (lf 3959791651)) (node (lf 14027399367) (lf 1117015860944175200) (lf 14027399367) (lf 14027399367)) (node (lf 2056419) (lf 8781370831999322030092) (lf 2056419) (lf 2056419))) (node (node (lf 85771370446980) (lf 13423370312) (lf 85771370446980) (lf 85771370446980)) (node (lf 1532083) (lf 139650862661696) (lf 1532083) (lf 1532083)) (node (lf 7852433477) (lf 891811142442729492) (lf 7852433477) (lf 7852433477)) (node (lf 8658067517) (lf 103363622961166) (lf 8658067517) (lf 8658067517))) (node (node (lf 31338296188937) (lf 810740301231980584) (lf 31338296188937) (lf 31338296188937)) (node (lf 1126004373065261234) (lf 837765198671986734) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364418591) (lf 129756332187728) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956119745) (lf 130851816718356) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1297089473536073758) (lf 1144021520621748288) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 106115691421857) (lf 837768490630152236) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 8781370829800298774536) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375413) (lf 107764756545596) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (node (lf 3288719375) (lf 16644276344) (lf 3288719375) (lf 3288719375)) (node (lf 1794243) (lf 936847137911209992) (lf 1794243) (lf 1794243)) (node (lf 7852564533) (lf 107761535320076) (lf 7852564533) (lf 7852564533))) (node (node (lf 172051) (lf 17047249022) (lf 172051) (lf 172051)) (node (lf 466967) (lf 15435956326) (lf 466967) (lf 466967)) (node (lf 14430134471) (lf 10738393120) (lf 14430134471) (lf 14430134471)) (node (lf 69827243663455) (lf 8781587005880947834894) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10268876937) (lf 136352529055788) (lf 10268876937) (lf 10268876937)) (node (lf 11658900734477227950124) (lf 1026922980091658298) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8657838175) (lf 15972810803) (lf 8657838175) (lf 8657838175)) (node (lf 3383707) (lf 107762877497376) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1135023667417153620) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 1008923970718318636) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16846282987) (lf 8781532959386884407304) (lf 16846282987) (lf 16846282987)) (node (lf 3506497) (lf 9445624786226239815748) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410598) (lf 123156577386536) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465167) (lf 1112503466565697548) (lf 5436465167) (lf 5436465167)) (node (lf 2040055) (lf 1062971567246131212) (lf 2040055) (lf 2040055))) (node (node (lf 117108525670547) (lf 1144021517937393688) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023591) (lf 1143997876692451352) (lf 2023591) (lf 2023591)) (node (lf 16711868617) (lf 12617932860) (lf 16711868617) (lf 16711868617)) (node (lf 9408965512754617893054) (lf 8781370836397368541204) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87971467526284) (lf 1026919680415924276) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362592303) (lf 1008923974744932438) (lf 4362592303) (lf 4362592303)) (node (lf 17248821457) (lf 7305541231908302716936) (lf 17248821457) (lf 17248821457)) (node (lf 3178773) (lf 1062971568588308512) (lf 3178773) (lf 3178773))) (node (node (lf 125356406489220) (lf 1135030260728823904) (lf 125356406489220) (lf 125356406489220)) (node (lf 11953868501719538221060) (lf 9297996781644673400884) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69826438324327) (lf 9445732839631948070920) (lf 69826438324327) (lf 69826438324327)) (node (lf 3178833) (lf 8191291226307494019142) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3211615) (lf 140751448047696) (lf 286739)) (node (lf 1333096279248805926) (lf 1144050654123114616) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 963880284776317062) (lf 9298276011418640646208) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1657386792661942320) (lf 7674512144379207122956) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 900803497552822404) (lf 548908) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783081) (lf 12080513076) (lf 106114751783081) (lf 106114751783081)) (node (lf 15034097868) (lf 1112497969141694478) (lf 15034097868) (lf 15034097868)) (node (lf 16980599019) (lf 87970459942926) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671562903) (lf 138551552606332) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 95667980976172) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 16577511494) (lf 16846151899) (lf 16846151899)) (node (lf 70926620958785) (lf 8781541973183208931348) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122608365592719) (lf 963875882702389312) (lf 122608365592719) (lf 122608365592719)) (node (lf 1581121) (lf 1008893184392396830) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 8191020976244990836744) (lf 15369789637) (lf 15369789637)) (node (lf 3375401) (lf 114361021104176) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 7181033507) (lf 1277996) (lf 7181033507) (lf 7181033507)) (node (lf 114912455598217) (lf 9372063005305799114848) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859763) (lf 7674638245168773726220) (lf 1859763) (lf 1859763))) (node (node (lf 1215997190170861574) (lf 15033524320) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11363716799950966136882) (lf 136352864600136) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916693) (lf 9933086740) (lf 14295916693) (lf 14295916693)) (node (lf 139105067180221) (lf 107761669537806) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330428900450345598984) (lf 954870334661230632) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026805) (lf 1035923582276649006) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862875) (lf 1112519963803762768) (lf 140202833862875) (lf 140202833862875)) (node (lf 1157564759124213952) (lf 7231916398394055458848) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 106113677910169) (lf 1035937874786959432) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 1135006070465789996) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365720617126) (lf 7674638242969750470664) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522869) (lf 1062958376327626812) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 3154436111) (lf 10603560990) (lf 3154436111) (lf 3154436111)) (node (lf 1925259) (lf 16577003528) (lf 1925259) (lf 1925259)) (node (lf 16712114389) (lf 7674737324360576057356) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161191059) (lf 837753102903230488) (lf 14161191059) (lf 14161191059)) (node (lf 1515699) (lf 138555109113976) (lf 1515699) (lf 1515699)) (node (lf 122609976631495) (lf 1153057305031344160) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358985967) (lf 8781650056275731136526) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12416458905) (lf 963865987097739310) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021045) (lf 1144016570403504186) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 17181335680) (lf 70925010329633) (lf 70925010329633)) (node (lf 3326217) (lf 7674737335355692335136) (lf 3326217) (lf 3326217))) (node (node (lf 1859747) (lf 1035945571368353878) (lf 1859747) (lf 1859747)) (node (lf 9445602263833815416992) (lf 1135030259721961516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 138554371817700) (lf 108860778528776) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195205) (lf 8781587035567761784900) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 12080021548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449862223) (lf 1112511163147206668) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 130851279847436) (lf 2039929) (lf 2039929))) (node (node (lf 117108525703317) (lf 10470121516) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639465) (lf 86871888494622) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 891820490371940420) (lf 16711950549) (lf 16711950549)) (node (lf 70927023841377) (lf 8191147083631627206676) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 846764701413179532) (lf 1116991672963498036) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4228341791) (lf 1144031963566293078) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564843680) (lf 1062926487000285192) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375385) (lf 140748226822176) (lf 3375385) (lf 3375385))) (node (node (lf 6912548903) (lf 125357412712548) (lf 6912548903) (lf 6912548903)) (node (lf 125908377247941) (lf 864793390553235514) (lf 125908377247941) (lf 125908377247941)) (node (lf 110620845065368920025317422) (lf 1071986462813962248) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3293521) (lf 9445669823322025230406) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 15839510622) (lf 1106053)) (node (lf 11342766217) (lf 10470227992) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 1008916275210747976) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 8781316788803793485836) (lf 2023669) (lf 2023669))) (node (node (lf 900812294652502148) (lf 13087653934) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12886352046) (lf 12483166266) (lf 12886352046) (lf 12886352046)) (node (lf 14698586323) (lf 9530433550) (lf 14698586323) (lf 14698586323)) (node (lf 17114816731) (lf 7231916388498450808846) (lf 17114816731) (lf 17114816731))) (node (node (lf 14429642899) (lf 954849991749959710) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 116558702215212) (lf 1531963) (lf 1531963)) (node (lf 23354671188) (lf 135805525344326) (lf 23354671188) (lf 23354671188)) (node (lf 141304359002337) (lf 1062963871201493012) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 999903581619609742) (lf 1026926277485690944) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 70922862567457) (lf 8265042157312772997160) (lf 70922862567457) (lf 70922862567457)) (node (lf 16443547845) (lf 6493974564656153624584) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 1062971569662050352) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 1342130966965370924) (lf 12886179904) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 647235) (lf 806221308240166920) (lf 647235) (lf 647235)) (node (lf 8389599349) (lf 8781442889593360089100) (lf 8389599349) (lf 8389599349))) (node (node (lf 9961593105864873598982) (lf 15436636262) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 103916265447573) (lf 14227996756) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416725) (lf 135805524934676) (lf 16443416725) (lf 16443416725)) (node (lf 139104664527037) (lf 7674737325460087685134) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893333) (lf 1116999921246863400) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 1144009973333737518) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 129757271711838) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195139) (lf 96767761055776) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454621) (lf 1144024265844047944) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557105825) (lf 1008911876090232876) (lf 106115557105825) (lf 106115557105825)) (node (lf 8255299691) (lf 7231970428395444469768) (lf 8255299691) (lf 8255299691)) (node (lf 3522871) (lf 130854501072956) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 117658348077086) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432077) (lf 1153057303420731400) (lf 14027432077) (lf 14027432077)) (node (lf 16980549813) (lf 8781541968785162420236) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801155093) (lf 963853892469833752) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023609) (lf 837755302798901272) (lf 2023609) (lf 2023609)) (node (lf 9076798001593970114710) (lf 12013928496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358756543) (lf 1071986463216615438) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18925174814) (lf 1116988374428614702) (lf 18925174814) (lf 18925174814)) (node (lf 139101174472861) (lf 1135012669683630144) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010214945) (lf 135805659873390) (lf 70925010214945) (lf 70925010214945)) (node (lf 3260685) (lf 8781541979780278698016) (lf 3260685) (lf 3260685))) (node (node (lf 12148088965) (lf 1135024763170685014) (lf 12148088965) (lf 12148088965)) (node (lf 1614019) (lf 139646433361964) (lf 1614019) (lf 1614019)) (node (lf 138554371768524) (lf 8191291192222633558024) (lf 138554371768524) (lf 138554371768524)) (node (lf 3162439) (lf 8781650085962545086532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 3309953) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688749) (lf 14362001452) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 16577036300) (lf 62127843434569) (lf 62127843434569)) (node (lf 1693423836756623416) (lf 9445804899425009385484) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 6641530511650192507012) (lf 102265051504698) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 92369446076456) (lf 4362543129) (lf 4362543129)) (node (lf 16711852185) (lf 13154803780) (lf 16711852185) (lf 16711852185)) (node (lf 70927023808577) (lf 7305757411287486660628) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18144022421519) (lf 1144021519816441908) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341855) (lf 1144037461124431968) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 5903597689503081414664) (lf 15504023779) (lf 15504023779)) (node (lf 3490073) (lf 7305793455477668479024) (lf 3490073) (lf 3490073))) (node (node (lf 11342766215) (lf 126456924340326) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172895966150788) (lf 9298167921729048674362) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773485231) (lf 6493893502061884063756) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408215) (lf 15839313990) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1153051261878141022) (lf 1597573)) (node (lf 12416524425) (lf 98966247473176) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 1135017065582559304) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007219) (lf 7674566187574735667212) (lf 2007219) (lf 2007219))) (node (node (lf 17985282052) (lf 13087752250) (lf 17985282052) (lf 17985282052)) (node (lf 483379) (lf 123158187999296) (lf 483379) (lf 483379)) (node (lf 14698569875) (lf 806232304161914900) (lf 14698569875) (lf 14698569875)) (node (lf 9372081034554964132026) (lf 96766553096206) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7895918115861830975622) (lf 1116979578335592478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1007675) (lf 10469900332) (lf 1007675) (lf 1007675)) (node (lf 1826911) (lf 1112511167710609488) (lf 1826911) (lf 1826911)) (node (lf 141304358772929) (lf 1062971567783002132) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 53328528793625) (lf 1116999922857476160) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288241712) (lf 810743593928343596) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 61029808136231) (lf 7674566185375712411656) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326251) (lf 140749300564016) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 3288702989) (lf 15033663584) (lf 3288702989) (lf 3288702989)) (node (lf 1679555) (lf 882803942382665736) (lf 1679555) (lf 1679555)) (node (lf 8389566565) (lf 8781496932788888633356) (lf 8389566565) (lf 8389566565))) (node (node (lf 95668115988618) (lf 16644595832) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702859460757) (lf 15033303136) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672278) (lf 891800695136108576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1139548161054703804) (lf 8781541969884674048014) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88520954912905) (lf 107215269134380) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311917) (lf 1135006072613863476) (lf 68723839311917) (lf 68723839311917)) (node (lf 1144037465621446814) (lf 1933363) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326211) (lf 103364830920736) (lf 3326211) (lf 3326211))) (node (node (lf 8265006124671624773784) (lf 116557561593940) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695665) (lf 109958679560236) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040960235) (lf 7674728314962298044424) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 8191246189211708604484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221903) (lf 11274649640) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027648652) (lf 1112496869495832588) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 991351) (lf 1062963870664622092) (lf 991351) (lf 991351))) (node (node (lf 10182981059645284720644) (lf 107212585173016) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564839) (lf 864774695634173976) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 135805525164080) (lf 14430150809) (lf 14430150809)) (node (lf 9445881521099734106334) (lf 7674566191972782178324) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103914654638229) (lf 954862086377865268) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 1008922875233304660) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15101321377) (lf 5903588682303826657288) (lf 15101321377) (lf 15101321377)) (node (lf 3211535) (lf 1062963872006799392) (lf 3211535) (lf 3211535))) (node (node (lf 98967322116228) (lf 123154631360608) (lf 98967322116228) (lf 98967322116228)) (node (lf 1613893) (lf 8265042160611307880494) (lf 1613893) (lf 1613893)) (node (lf 62129856929839) (lf 9445669789237164769288) (lf 62129856929839) (lf 62129856929839)) (node (lf 3162443) (lf 140750642741316) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143286557491204) (lf 1278091) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62125695672361) (lf 16912449580) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513262256791076936) (lf 135805524869132) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1153058410315284664) (lf 7231790287708884205582) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7822230220957683957892) (lf 117658214293590) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639513) (lf 900812294920405032) (lf 8120639513) (lf 8120639513)) (node (lf 16711753881) (lf 1112519962998456388) (lf 16711753881) (lf 16711753881)) (node (lf 70926889590897) (lf 107762072190996) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 6375596047) (lf 102263910432826) (lf 6375596047) (lf 6375596047)) (node (lf 17114341567) (lf 1135033560404557926) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 78074452492296) (lf 15504007331) (lf 15504007331)) (node (lf 3244315) (lf 1062957276010676272) (lf 3244315) (lf 3244315))) (node (node (lf 11745419399) (lf 1144040762276560998) (lf 11745419399) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 900825486107148352) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139654017663150) (lf 78074720927756) (lf 139654017663150) (lf 139654017663150)) (node (lf 3539287) (lf 1153051260267528262) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155655) (lf 3293533) (lf 9445732879214366670928) (lf 155655)) (node (lf 26940786663433) (lf 139647305891952) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007083520135) (lf 1116998268758130752) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129856716849) (lf 6493920523659648335884) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 110511187370119) (lf 11275427880) (lf 110511187370119) (lf 110511187370119)) (node (lf 11216124835161333678124) (lf 105565196386356) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123159329734856) (lf 846775145766289422) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523833403) (lf 8781316789903305113614) (lf 8523833403) (lf 8523833403))) (node (node (lf 5838675991) (lf 13087506544) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 1116985077034582056) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253129368) (lf 1112511167039520838) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889394241) (lf 8191246162823429537812) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606352326799) (lf 900825487919087680) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325167) (lf 1144050655263965304) (lf 17114325167) (lf 17114325167)) (node (lf 195720855199812) (lf 7231790284410349322248) (lf 195720855199812) (lf 195720855199812)) (node (lf 3211553) (lf 1062958375522320432) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 7181017123) (lf 136349643374616) (lf 7181017123) (lf 7181017123)) (node (lf 114912455614601) (lf 1135030259722092640) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056403) (lf 9445453618654073847820) (lf 2056403) (lf 2056403))) (node (node (lf 918820095354028164) (lf 14228217940) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466531) (lf 123158724870216) (lf 1466531) (lf 1466531)) (node (lf 5704818709) (lf 1112503467102568468) (lf 5704818709) (lf 5704818709)) (node (lf 14020102025499227619388) (lf 8781496933888400261134) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10330320810210796666888) (lf 878300894658461736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 137451571470514) (lf 900815593455288366) (lf 137451571470514) (lf 137451571470514)) (node (lf 12913288357932668993614) (lf 129756331696208) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 1157564759124410592) (lf 140747421515796) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1297089473536073752) (lf 963880280748900424) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 141300197744829) (lf 864790088797028396) (lf 141300197744829) (lf 141300197744829)) (node (lf 1108016365720846534) (lf 9445453616455050592264) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391797) (lf 1062957276815982652) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 16912711804) (lf 7449485359) (lf 7449485359)) (node (lf 1925315) (lf 1112503466297262088) (lf 1925315) (lf 1925315)) (node (lf 7852433461) (lf 1062957273594757132) (lf 7852433461) (lf 7852433461))) (node (node (lf 188435) (lf 85772108652568) (lf 188435) (lf 188435)) (node (lf 516135) (lf 16643981424) (lf 516135) (lf 516135)) (node (lf 14967038151) (lf 16577200160) (lf 14967038151) (lf 14967038151)) (node (lf 115457138711704186634747966) (lf 9445669792535699652622) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12416393365) (lf 139651063988268) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187765) (lf 102265051283514) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338081) (lf 15973376110) (lf 6510338081) (lf 6510338081)) (node (lf 3178761) (lf 1062957274936934432) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 1144030862913814612) (lf 319523) (lf 319523)) (node (lf 9445602264933595545760) (lf 117655261069356) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104127639781) (lf 9445615746041636225032) (lf 139104127639781) (lf 139104127639781)) (node (lf 3522881) (lf 8191291225207982391364) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 1071953480082833550) (lf 11275206696) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6375989319) (lf 999876089398845452) (lf 6375989319) (lf 6375989319)) (node (lf 2089207) (lf 8781650055176219508748) (lf 2089207) (lf 2089207))) (node (node (lf 117110136283283) (lf 86871888715806) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361316282518) (lf 837756402578964510) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 12617441340) (lf 14430052505) (lf 14430052505)) (node (lf 2105473) (lf 9445453623052120358932) (lf 2105473) (lf 2105473))) (node (node (lf 103364831715476) (lf 1035926879670681652) (lf 103364831715476) (lf 103364831715476)) (node (lf 4362592287) (lf 117658214072406) (lf 4362592287) (lf 4362592287)) (node (lf 15101206689) (lf 7674476113383164837896) (lf 15101206689) (lf 15101206689)) (node (lf 3227925) (lf 9445732852826087604256) (lf 3227925) (lf 3227925))) (node (node (lf 125356406538372) (lf 1135030264486920288) (lf 125356406538372) (lf 125356406538372)) (node (lf 11953940559313576148996) (lf 8265006135112823734324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076833839) (lf 15838806024) (lf 61030076833839) (lf 61030076833839)) (node (lf 3211601) (lf 114362497499206) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 1071986467645800528) (lf 548883)) (node (lf 1333096278779019272) (lf 1144050657881211000) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1035937878814244998) (lf 9372062987713613070400) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 958563) (lf 8191020978444014092300) (lf 958563) (lf 958563))) (node (node (lf 900812293645844612) (lf 1597484) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105564995961000) (lf 105565599039546) (lf 105564995961000) (lf 105564995961000)) (node (lf 15034097864) (lf 936847138313863182) (lf 15034097864) (lf 15034097864)) (node (lf 16980599003) (lf 1062937482519379982) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893319) (lf 810734803673841694) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 98966515908652) (lf 16711622825) (lf 16711622825)) (node (lf 137453853434066) (lf 129755660206131) (lf 137453853434066) (lf 137453853434066)) (node (lf 70926084087873) (lf 9445624759837960749076) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 855771900802154638) (lf 1008911878976176192) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738356162593) (lf 1144001175226777630) (lf 35738356162593) (lf 35738356162593)) (node (lf 134706081079493) (lf 81372987424776) (lf 134706081079493) (lf 134706081079493)) (node (lf 3408169) (lf 1062963873080541232) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (node (lf 7181131811) (lf 11678220334) (lf 7181131811) (lf 7181131811)) (node (lf 13490495625) (lf 1135043453861691504) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 8191147079233580695564) (lf 1728691) (lf 1728691))) (node (node (lf 1216014782356905990) (lf 15033172035) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 93091568025198314593337364) (lf 138551887888456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 129752304607252) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224719085) (lf 1062957273728974862) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345582600) (lf 1008898684836642856) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026797) (lf 95667981516846) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 1153057308252569680) (lf 140202833862871) (lf 140202833862871)) (node (lf 1157564758855778496) (lf 7305703374689027883040) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 123708011454623) (lf 109964249923656) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171377) (lf 864793387331960876) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870067985174806694) (lf 96766150443016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359031) (lf 114361826410556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 4228243471) (lf 102265185058846) (lf 4228243471) (lf 4228243471)) (node (lf 1053962173263921290) (lf 129754385678344) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16712114357) (lf 8191246158425383026700) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161207443) (lf 864774700667502616) (lf 14161207443) (lf 14161207443)) (node (lf 1564857) (lf 139654620758136) (lf 1564857) (lf 1564857)) (node (lf 122609976631447) (lf 882803945067020336) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304358985951) (lf 15838855182) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 12416393353) (lf 95666840666158) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021021) (lf 1008911880117026880) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838161) (lf 17180917879) (lf 8657838161) (lf 8657838161)) (node (lf 3178765) (lf 8191246169420499304480) (lf 3178765) (lf 3178765))) (node (node (lf 12148088995) (lf 117657073221718) (lf 12148088995) (lf 12148088995)) (node (lf 565315) (lf 1144037459110920236) (lf 565315) (lf 565315)) (node (lf 130307833233612) (lf 1062958372837965832) (lf 130307833233612) (lf 130307833233612)) (node (lf 3227973) (lf 9445669822222513602628) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 12482723884) (lf 1450033) (lf 1450033)) (node (lf 6375989263) (lf 9395658764) (lf 6375989263) (lf 6375989263)) (node (lf 1693423836756623476) (lf 140746884644876) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 99516071190661) (lf 95667981738030) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 1116979579476443166) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 1112497972765573188) (lf 15101239449) (lf 15101239449)) (node (lf 70927023841345) (lf 96766955749396) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1302559) (lf 1135006071473012788) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 123155772211296) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 8781280757807751200776) (lf 6913040483) (lf 6913040483)) (node (lf 3408153) (lf 1071986464424575008) (lf 3408153) (lf 3408153))) (node (node (lf 6912598055) (lf 1117018061242564708) (lf 6912598055) (lf 6912598055)) (node (lf 7822338331541218279556) (lf 9298023806540972556346) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 110621361578709332567638062) (lf 1153051256106778632) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3342673) (lf 122059079008326) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 130856782774366) (lf 1138821)) (node (lf 97318121824393) (lf 92369177608216) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 9150593976835685220424) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056437) (lf 9445399575458545303564) (lf 2056437) (lf 2056437))) (node (node (lf 1155211) (lf 12080734260) (lf 1155211) (lf 1155211)) (node (lf 105564995961000) (lf 138550948364346) (lf 105564995961000) (lf 105564995961000)) (node (lf 14295916691) (lf 16577052686) (lf 14295916691) (lf 14295916691)) (node (lf 17114816699) (lf 7305703364793423233038) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546503) (lf 963857191004717086) (lf 10671546503) (lf 10671546503)) (node (lf 4228358203) (lf 123155772080172) (lf 4228358203) (lf 4228358203)) (node (lf 23354900576) (lf 1071965574978715718) (lf 23354900576) (lf 23354900576)) (node (lf 141304359002305) (lf 8781587009179482718228) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 999903581552427150) (lf 105562445316160) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35737953509409) (lf 1008898683024703528) (lf 35737953509409) (lf 35737953509409)) (node (lf 1099008066820260036) (lf 6936696422425988169736) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195179) (lf 8781650074967428808752) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 1342130966965354530) (lf 13423050824) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 876623) (lf 1112466082901360648) (lf 876623) (lf 876623)) (node (lf 8121131109) (lf 7231970430594467725324) (lf 8121131109) (lf 8121131109))) (node (node (lf 96217938911367) (lf 1138800) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416622741) (lf 123159664394326) (lf 12416622741) (lf 12416622741)) (node (lf 134704470204565) (lf 1071955127537877012) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609606975724) (lf 8191246159524894654478) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88520954929289) (lf 1135014319756378152) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860077) (lf 837768497206870068) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621479638) (lf 135805525540958) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227907) (lf 1062946279820492832) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454617) (lf 1144024269602144328) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728433) (lf 105560632983596) (lf 141300197728433) (lf 141300197728433)) (node (lf 909419) (lf 103363220307976) (lf 909419) (lf 909419)) (node (lf 3178813) (lf 140750105870396) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 123155906297886) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 806222408020246540) (lf 15906480325) (lf 15906480325)) (node (lf 16443547861) (lf 9445624755439914237964) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182836929063844724740) (lf 1008889888743620632) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564851) (lf 85772108431384) (lf 1564851) (lf 1564851)) (node (lf 15101255893) (lf 129754183655472) (lf 15101255893) (lf 15101255893)) (node (lf 140204578824415) (lf 1153051256509431822) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 18925174802) (lf 864790093830291508) (lf 18925174802) (lf 18925174802)) (node (lf 139100905971869) (lf 109961632677960) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976450596896) (lf 1153052355081461870) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293453) (lf 9445624766435030515744) (lf 3293453) (lf 3293453))) (node (node (lf 15369412777) (lf 1135024766928781398) (lf 15369412777) (lf 15369412777)) (node (lf 1630403) (lf 810743597954924590) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 114358336749576) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 9445732872617296904260) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 10201686040) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 15033172012) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192783) (lf 129751767736332) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249018101) (lf 5903624714399380570126) (lf 17249018101) (lf 17249018101))) (node (node (lf 7822122132367603810436) (lf 105563586388032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705081) (lf 783718704608559144) (lf 8120705081) (lf 8120705081)) (node (lf 16711950537) (lf 16577495108) (lf 16711950537) (lf 16711950537)) (node (lf 70927023743073) (lf 103364025614356) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 52229017165839) (lf 864793392365174842) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575611) (lf 1117018062383415396) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 6936615357632695353352) (lf 15772459235) (lf 15772459235)) (node (lf 3522841) (lf 7674728336952530599984) (lf 3522841) (lf 3522841))) (node (node (lf 15503532199) (lf 1117019160754192486) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 1135009369001164858) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 6936615359831718608908) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424599) (lf 130855172161606) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 9445804944504986124382) (lf 1138823)) (node (lf 101716705222793) (lf 102264782405656) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614661) (lf 1144024264971518024) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056439) (lf 8191075021639542636556) (lf 2056439) (lf 2056439))) (node (node (lf 147337511018500) (lf 12886040640) (lf 147337511018500) (lf 147337511018500)) (node (lf 417827) (lf 12885819456) (lf 417827) (lf 417827)) (node (lf 8043744303020015894674) (lf 806241100255068180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072701) (lf 1062946278612533262) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 1134993976845107230) (lf 1253401) (lf 1253401)) (node (lf 138001528627387) (lf 136349911810092) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701911) (lf 13960110160) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224751841) (lf 8781650059574266019860) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 53330676293663) (lf 1135012668542779456) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288241696) (lf 1008901980485435436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13208400242012121219110) (lf 8191075019440519381000) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178801) (lf 1071986465498316848) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 4094009357) (lf 15302099044) (lf 4094009357) (lf 4094009357)) (node (lf 1794253) (lf 1112496869227397128) (lf 1794253) (lf 1794253)) (node (lf 8389566549) (lf 7305793435686459179020) (lf 8389566549) (lf 8389566549))) (node (node (lf 783713206178758790) (lf 16912572540) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16443154581) (lf 136354475212896) (lf 16443154581) (lf 16443154581)) (node (lf 12618104419007622332438) (lf 1112497970349654048) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153060609204256956) (lf 9445624756539425865742) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 101715631349909) (lf 9329049644) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570810925) (lf 864793393506025530) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144036915530088606) (lf 1933491) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3416479) (lf 7305793446681575456800) (lf 3416479) (lf 3416479))) (node (node (lf 1008911880453079196) (lf 116561319690324) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695649) (lf 1117002666804314156) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906726115) (lf 8191237149027105013768) (lf 15906726115) (lf 15906726115)) (node (lf 3375425) (lf 108864805060676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 95668786282536) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465223) (lf 891811141905858572) (lf 5436465223) (lf 5436465223)) (node (lf 1040503) (lf 8781587004781436207116) (lf 1040503) (lf 1040503))) (node (node (lf 86321931657363) (lf 1116976279800709144) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564823) (lf 83570400264216) (lf 1564823) (lf 1564823)) (node (lf 15101255881) (lf 1071953476324278320) (lf 15101255881) (lf 15101255881)) (node (lf 9445881521099734106302) (lf 8191075026037589147668) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103914654638221) (lf 963869285632622644) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135011022429913244) (lf 116558702444628) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 141302345490641) (lf 6493884492663606050824) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244303) (lf 8781587015776552484896) (lf 3244303) (lf 3244303))) (node (node (lf 125356406538402) (lf 123158389456992) (lf 125356406538402) (lf 125356406538402)) (node (lf 55531042054213) (lf 1008901981559586862) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574823) (lf 122054918258696) (lf 69826572574823) (lf 69826572574823)) (node (lf 3195211) (lf 1071986466840494148) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205152082650513412) (lf 1597596) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446957) (lf 17046683692) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271052884099144) (lf 1071955127001006092) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056315) (lf 7674512145478718750734) (lf 2056315) (lf 2056315))) (node (node (lf 7822230220957885309060) (lf 123155772432480) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 954855490448949288) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 1153029268759904324) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889590881) (lf 1062957274131628052) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 52228882882575) (lf 107214866874426) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 136349911810160) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 1062927586511929352) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277083) (lf 8781532981377116962864) (lf 3277083) (lf 3277083))) (node (node (lf 15503581351) (lf 136348770959472) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 1008911877164236864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139654017630382) (lf 1062927586780364812) (lf 139654017630382) (lf 139654017630382)) (node (lf 3178845) (lf 9445804931310846591046) (lf 3178845) (lf 3178845)))))))
set_option maxRecDepth 524288 in
private def p40628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26b615787a70e7e212c33949a785f6197414d863b130719cc15689798f56212a4b9c97313ca1c044c749738dfe1c344cf419586f6063a0c8c19105be06524b7c1a312cf1d444b2c8590f0d257e32a86b8929b195446bc68b0d710e6e3fe839b119b1d0c3e347718aea165a096c771025920b61bb83208cf3196c1a986b885d322ec33288d7121e0ba432684ed0cfa19e44b042e991ae0ba444388cd1059245634586b6905b243c4b08665105a19f433cc30b0cf2255a416c64912de1c0c4b447f98ff220f441648cd921e257425d84430056007c00b84fb09ee024420683ef1196256c03c88cd12ce246c48a89649237199432588d505a219f248ac3df1b81243e332864f060a19f23b7c85f0edd20fe3a2883f0c252386851876c91af0aac46b48db8f561dba46bc029002e077246ac5750b5523361fc8dcc8f831f043d5c85f0f4d1dd634b86e08e831d143d782ca85d319944438027003e005c3ba867d06220c1417484ed09c213dc07d89b912be23544d3809111b50ba633287750cfa0c2c17484e50e810ba633287750cfa0ba4188830b110e007c00b80910f56136c3a04791909e1e423d5c6650cfa0c141888027002e03ec3d589611376235c46d89a88f57199433e83110a020c1418582d3059e02643d588cd12ae232c37d810512e642ac48748cd802e009c332867d060a0c4407d830b119a2624467898711b7035486348cd802e009c332867d060a0c4407d82d3059e026437d88db020a233448a90ab138d23664348826919b041406a88cd218e26d2466c68b0dc214d486389128f57026447081050f5614444cf891f0df6065c29a8a108f57270c38389888eeb00a432780170c96078a174c30b05d2136c2768741931a272c38789ce85d31d0418582e91372262427089bb0e1e26f23a0c3050616255c4af84e112c219e6387896885d3009c00b8305062203ec17488db01aa32b2174c30b05a20b3c44380990eea0ba44c6891b218a07ac4a6826d0bee273c37c89d885d3221c46d80d5004e005c182831101f60c2c00f84e50122432400b801f0622139404884e1110e1dd446d80d50c8e009c18280fb05d20b4c16882cf0cca026401586790c4a16ac84781970f561c3c38387410d16280a3d5c9a91ae624623a0c7070df61d043488a108eeb23340138017060a0c4407d82d3059e02644bc819711b119e616782cd0652138446d80d50c8e0ba433c874113d21be44ee474185361bec0d0898302520cb43ba82af0e821eaa33cc2cf059a005c18286790cca00a437084c30c6215d40f148db86220c2c46788d509c2235c38788da919b009c00b8305062203ec18582cf059a07b486590c5119a246e16782cd12f60ca434b869113b21bbc4ea48d9803e005c46c89cd123603542728091135a35ce03c8d7292f3009c00b8305062203ec00f897911b2273406a84e50122431c4d64979804e005c182831101f60c2c16782cd03da432c86290cd119b13844bc88cd11c21a44194497981aa25e2866c2d3059e0b34225809912f60ca434b85370a7e15740c7497986220b3c166801f002e13942708091218e26a44bc86fb06521a5c4da50cb86220c2c00f8017131a233c27280d5012243264c390c780f2363a862c64705360ba41b1832d05961ebc3a287a50559430e09482cb20b21db23b8c771109e1f0a860c6490cf920ee41e883aa17f0d540b450bd8c520b9a85dc68b0c6142e62258099005600a400f80170a7242040d6818ea16f025c013801706a203ec0b24d73813235cc0be8d8ca16b199c1c386e10dc618a412b82e6a16713ec45d50b182960242857c99b0e1e2782856c7410ee942ae29a8196a0730a9481c50a9854a199c34b863091c3235c4708707119d429e0a28090a0731a5c81c50a5904e21a43c650a390d21fca134c68b0dbd099e13382dd04d142860e582028ed31f4435fc8350ed11aee35f86170d75427e1528691064d42761528320985f194c35e43cd8cd207ec2be85a887930f3416783c8980f301c61786ef1861426e38e837d0dc142661868220a12f013481f509582b6424e04b804b014d42461de83ab05cd423e263840ca11b025c22d804d01511f3e42387cea1170c1c110908985ba0f12260c663098140ce0279032881f0f5c2075087812e013c22c80a8a10b0c1c18681c0a10707dc2d65081821a042c29c844b006541fe04c80baa0fb07fc2ba85a8a0f70a1483cc75110b21e8283bc099017202ec047808d02320e14186903aa07f025c81f507590ae1e5239cc09f0ea61ce43e783e6a0e70bfc1e350718a2e41be3aa879b906a201239dc73b0f3541b62de844ea0d704f407a50698a1618c2833c5bd0b9d1e5e42c8796a0cb092c05850638b6e091c119506186120f2a82fc4bd20bb184c3fa905b90be21023eac8570fa9416643487aea0af090c14950558436023a829c123034541463ca88570e9d413e02f80b0a09b114c24540e987121a2c074504b886e08ca824c74f208f215c3ad5045826e0b9a821c8570ef141063bd88590eb940fe22a80a8a07b124425e40e98cce14c438a86e081bf037c0748032a07719a40fb82e6a0730e0c194503787061a5c192503583a20764019503388b20fc2818c367033e0e82817c1ff0b5d40b60fb85a8a05715bc2c1502985d60cb41ce50278ade167a5f0c27f04e62f82337c65d0cdd) (q (ReplayFast.packedGroup 6 0x278616982cf031d26c604c89b092e706644f78f9d0dde27844b988c293c3278444049ef93c2066404c88810ab606424f4c86910cd27860cc809702de0d9c4f086e712ae21f40b481650656034c07580ed112e229c1758647120a1f041ce49e19f3a1c040b790b312ad277644089d9813205cc0b88e9a93ab05f40a949d3836a0f224e7c0c502a527364ca809e9383027400181528f9b21643e649b186f60f2c169818e935b054c4d1d0430e9d266e04e83e5132b1d643de87d2931b0e1413182e3031d26263ec88470ebd261e40588570fc91f1e3e387c910c926060cc802b0052005c00f809912da064429a8389031e420445681a110ed25b6440819f1159255e440819b10ed25560a2808c929f035448246758cba19d24a4c65103c924761c28262922f042449d48fd83ae0d6246ac34d213d233e13988908fe73e347c284171ef51e9e18082208e8b07dc2d542e985d222da33cc37913990ba61cd88fd05d10e6e1cd82e9055e110c0158027002e25744cd865d0de2268c333868b01d2244433c86190c66194c32a86511312255c1fa899505e219cc42487450fe61e9c370894905ba16ac1fb88d5131a137c2718987119e03ec1ef88df81aa3bf246ac109092212fa3d3c51d0a5e1e9c4c646798d16199c4ae899b089a110c33c88df0dc2252416b82dd11a9237e32e80970aba1ae419588f702ca0d5c06989ad12ad1ebe4bc89048cf313ac27c88df0aba19e43d748df89d600ac013844b09be127c4d8439b85d20abc225802b004e1c2c4e786670d1640e44a7898106c6245c27584f909be270446f89d3093e0bd4083866309222754370894905ba0e241c3891d12aa066c4d882790c3219542d5896d07ee0cb41cd84be93ab025c2ae867913a926c6333868b089a110c370894905ae18c42ba868b13b9245e333894f0d16113422189d903ee245c2ae86e105ae0e2448e89b111ab1adc2e7802b003e15d446a8631098a10324d8c9b10886026401580170ca619444e083ef13de0f7c756817d1fa1245e4ec868b0cce00ac013801f002e25cc48e89e1211e1034370890109ae138c26282d70b46270446f8631033619544b680fb01aa245a4f0c5ab11aa1864226844313bb173c35b49d9929215742978531003e103c04c89b113ee274c48e83f91ea205c475c49498d16199c226894893ab059448449cf8df21c2c157895d14190ba615782e912ba24ba4e6c1f3051a098a174c2e9055d272e3048605201d270e00f8017137b052c04642e9860e22dc17489978cca4302174c2e91175263e4ff8a0d0dee27824bbc29b0c7625da4c1c4c70a7125f60a581bc92f707cc13149778cba0bc44c14969804e005c4b0c14101e92576332894f861e43024a4c6e1120224c61c385fa925f24bc4ee899713fd24be857892f0e12263a497c70b0e1a27723d6c2dd059e088239fc9bd138519f6332830f0cf90dae332867c85d31c2445642af85d20abc4e787ac855f0ba43d686f30e121cfc49782af06d60c244988a0706fa0f1c195835312d124ee32e8639207a19cc494c9bb0fe5249610682cb20b21e3239fc73f0f5b0abc456473f85d21cfc4e747a7821240f239fc36b036221f2157c36b05d2025c43e81b302ca06cc27780d301d60abc31c863b12b90abe49288970536197404b867310961cfc3d382af065605a23a1c7430f59249617d82f11249241614d82ae9203199c34586dc918f23dc385890486d70dac46388c291ff214c09548c785d2231c37488be918f23fc46388fd90fa239e0da88e691e70a8c1a982ff0caa0b02473c097217d232e33488d4918f227c1b582e90dea230a33cc097004e005c07b80fb06ae05a21b5c2e911fe24bc04b893b0aba24fc1b589290cf205a4474467986aa23a21b5c2e911fe24bc49d855d0a621474297893f06d61ebc33c89cc8f5f025c0b288f68cf319e44ab835711ed19e619589a686d71a2c33c896106d519e604b867902d2231a33cc32b06a6269c465436b86d6194c33c86b90656269c44b436b8d16199c1be86df0bae239c17d8027002e23f41aa835301ee23cc1b5829b0c7617dc3d7890091fb1a2c32e809702d21ae4319867310921d143f988f9207a23f21b5c09702ca0d4c1b5493f8e1622da49dc68b0cce426c3708383070e24ec385897d129e088c49f493b92ee2524111893a922f026473b817d1dbd209e0b2887c8f5f19740f6867310921d143d787f3104e0b2c2cf8611097a25ec1b68916937721a4424421185f619741084793907a1e4a4b9c0990a620642473c2a50d2e0ca21b5c8f305fa197414d863b11de23d447381eb06d6041416587af0e8a2124339492f925e0ba24b0c107020a245a497c8bf0dfa22da47fc8ad05d21c2449f82e9139626ec47f89a30e1a27a247fc2e9139625cc34589d5125e263c4ec89610caa1ae41ab88fe93cb1f0c426c84f1099276619c89a693ab0ba44e7c709132f1c344cb49cb85d2272c4e789dd0dfe280a4e7c6fd0e1227924e5c2e9139600a400b835303b925a64d389610e1225a24e5c8ad0e121bfc37989ca939b009c00b868b0d72194c32a80fa939711342218a0714061aec34585cf138f194435c49c393ba1bc44f449bd8e121bcc5034853a15a214a4ddc6f30dea263a4d6c29b05e218ec4d6482d854a20b2108c2110ce626e63c9883d10a126d615182ff0581) (ReplayFast.packedGroup 6 0x1e140d24083a29e458c11d917302de09bc041869f224a09e43cc5173a2e6458c137855b013202e400a8021017a098436880830a7610fc28680a721f230bc0b383c306120bfc07d5173847645c60b48a2ca2c711dc403d16322c111de8a7826f08be11dc866880722c145be39d8780a2db212433747b585961f243da50f98e5a43e4397516b8d4a40423bdc8590ef545a601680faa2cf0c1c1e14965909a19ba400c965100143563c381a6900f3d4c1c8855b01061a7c28b880710221eec86a51659396404a7fecfe90c123ff28b1c469201545867f484631ff5457e1ea845107dd45763a4875190b21d428a7d14f1f65456e2ac8486a2b30f5402a83f0a2af0e647db5037854a40da21ac041086a129c28c83e5100b201441a87d0a2ab1a5437050b3806e42ca8a9cf23094e3f628a8c38704c9453e11d8a78a0f341e4143514d81f605aa8a5c063008a022a8a4c6d304c217f28a3c309228b44740a84325854a0e0419251438cf6051c28150e7812e439a8a0c319151d44fe31285c50b56180289ec455091944ee5528a9d0de62a8289cc6a50aa6145a89bc77901b2215c3b25109830e158c04c80b900d601b436890d30a7a19ac4fb4d29813202f413080b900d601b46928d2905ce1a9489b83bf2021434e04c80bd04c202e4035806d0ac61b44884853d0a1a434a89bc099017a098405c806b00da3494694901105ce158c0a681c09057213c4155135837e06ec18483c4a2670054894513182ae003411b512f892618c2896c21d0286022a420c8410c25449618c9124a2573fd422f9008a253008c0ee5127848605bc88351258686055482187b6a247119c80040838da2020a890c515223f435c3f340838e5a1c9c18583c3031a098429d84490bf9020604180010101447616f83c2a2371d543c481a68ecf211c3b35119818a055a88bc77910ae1f2a3fbc84f0fed44560f9826486470a9419151138ef2215c3c2511186220b9a868c6d121a1443e0318043011d1e2e3de878aa21b18c484e869ca21717142e18630a213061c5065107813202f2867c39103491e6686783190f321dfc0aa5105802a008c0f0510387aa012421783f0a203078c15b82e6a1ff1fc47f5846d1fc91fc623184611fe51dbe3b787f0941b158c50650fd8db614ea87dc6d10bf943e632486bca1ef1a4419150f587b618c2879c30907851e5618c90cf06861e5442b87b6a1e3151428b50cf886e433a877c2b701f543b64fb81c0a1d715ac24650e9827a0232873c04d014d439642c88010a2d438e2a08516a1c3018c83f50df894203ea86ec55f09191ee641a87b88eb31ef43ac50db82de416286cc11f00f91e2641a8788a1af216440050d586320d0a54bc319152d434e33581c109d2053439582e70c3a1af2868c55b0a75433e18c8234a19b08ec7d650c9812e4322865c0992193018c05c50c7806e027a862c43f218319ac3338536a1730b6431685a8a16f087404850b3813a1d3c3a8885710b21de43a48153000e01fa857c421211d42ae01b807ea10326ec06289ac8eff20d43bf5059863205526b9c4c70a6d28460c3853a941b1b4429d46b180920242355c6ab0d6218c2503c0690846103a501c67b0a0d27fe0ff826493ef0eb41df82e693df10f422189dd85520a9c01947a390221e8a4ecc8090a29266e01f899a937700f404e49b183020614173499f83da409a4c6c5510905260602a83f292db112429c47758cce0e0c3ba46e18cce1b824abc049085e0fca490c30f0441247e340865f0dd6178c3634919854603ac18182c086430a94190491180fa1d6e3ad88570e8d24160a081c291cf0b4c16781968fc71f8c21d48c38f9a1f9a45fc03f114f027c44bc47d11231d643de87ee86430e04190487786fa0f12434c09f0ea601fc3a5c8470e951f0613181ff0bf10e6e43488bf10fa0e6c0cc835507921f041cd81990e2e21dc4b647c190d222fc3e0839b03321c8c4d888808f8321f44ec839b10d21f040cc8877117e0d5438b83c88f830e6c43488e7117d0e6e3e081990736225c22685fd1121219e4dd8866912306643e08897112202644c042e98dce0ba244bc09913191f061cd88690f823e7444b88a705d2267a453cf9d10d2112c45389d90a7e138c4ab48a785d2247a44bc7c11f3a0e6c225853b13b2246448886fb12411f061cd844b0f8214ec4b647c1913e255c37388690332025c440887d117e0d9c0b28169069e1c7c06980ed01d60cac44d88bb114e225c17b863920521f04482439b90d2230c45b88bf0e2a0e6c7ce49819d3a09447cd497381320dec08c818e9187260444f48778896026429d853709920652434c8690332026445688c310fa25cc43b819d110227bc1bd83c3031e0d24171888b1136098c111889092e725b44618869115a25cc26e8511114d25ce22590b906fa14da4b6c199013206444ee48c390d202640cc88ad0d3e112c44f8707130225b40d08f9d0e56064443b84e90a6d21a64b9889f1186276443489f70332112c4ff83cb06fa14fc50183c910fa135c85b4a0393ee112c46189d910d206644ff83cb06fa138c29f49ff90d23e7418382ae918727dc440486992e6227c392871d0dce27dc0cc80971102230c45d81730cbe0dd434086350d92219c434885b13fe05a443e49ff86561a9a4fbc199013206442ad819912e626c444f49ef8132))) (q (ReplayFast.packedGroup 6 0x262482740f981fe006407c52378b7608d291ad0c722ba42aa919c14d038548c602d80370e9e1d4c3ea874b0f9e0ffc917c1df07ce0f94414c56f03da167c32188291016160a916c05103c200b407b5227a44e0272915d15d013948a6253899aa44f1d4c3a5807ca44b05f405752238e9e488682391faa43f0fc41f7844f0b12163c24a850d0c61487625380d8a31b05bc8c6521ba092413a8e4c04923914866217808ca42f1abc31840098eae1d3c39d90470011485622b84230b2642e2828d05120c5484e024814b2391484625383e4a41f47ec906c75d0ea20282905c5690e6148263a780a2a40f01542c983f4a40b1cc439792038d161b92900c3830d2e1b928ffc5750b5147f62c1881f0fb947ee122904ea097412c49251f98e261ae28fbc47104a224928fac9b10172441c035825905cd47ce05c806b05cd47c625983f4a3df1a7c28c519588e246528f6c77f087547ae2c085cea3d3011c031821b23cf052c04551e58b8216fc852c4ab096218c254bc04704360a4c852829904ae2a5c822c1492089478e269811ca3c31f4c8efc7590139477620a89bca3b71d3c04e51d987fa0f943ea87caa3af132c08e51d58852023a8e9c049096646c28e8c7950fad473e32986b8a36f46dc4e751cd809a02928e5c49701a1472621180690119471e3688536a38b0b9c8e1c113022e00ca8e0d047015d46fe3bf8761015d46f61028296a3771d7405751b98cae12e28dbd117230546d6010808ca3671cd43e551b1885e0fba8d7c069006546b62248a0ca357137420651a9898e102a8d3c01104651cf639e87e2a34b45cc1f351a388320f928d0c14b0125467e8cc8232a33b1ffc28a519ba0b6022a8ccc79d0fc5465e22c804f014d465602c9064a3270f040dc51918aba14e28c7c4bb0805463612180bea317072c0195189895e18c28c3c03d0145461602983f48b2b16342ca8630a307129c1f451818da21cb28bfc137109d45d60289174a29f410c8a78152a2fb410c0ab914f801e1cd289fc0470436022a87bc3a9229d41de01b809ca07b097483f502983060b9a813c059015d2a5e8a7808a935b04c409f82e6933f0974883492580b202c243ac06f017d217e125904e90bb05f44ea8859800e02ba42bc02d01e9213e10b821f05cd211e03780b8801302c40048232908b00dc492484380c641da420c61f227d1ce601f8738907b00f44d6482388be2a5a3bcc45f0ef12086330899e902f198481345a18cc216822cfc6610b3d0f961e783e487d30f3c1f443e3879e0f8a1f3c3cf07cd12f633184bc8d93198c81e46718cba19c2339c65d0ce512fe33184be8cbf197c36446cb8cbe1b2a363c65f0d8d100e1e8840287f70f441fd440187a210021ffc3d107fd0ab614d82ac85630a6c15843fd87a20ff23f8c36320511f2615290f688ef11dc22f87f08eef1f243bb47bd909e208239ec7bd0e791e763de879c8f071ef43c1476b8f7a1daa3b1c7bd0ec51ece42c87b28027216400947fb902e1fea40fc83d1045206e42f88409023217c42e480b90be207a2b9c8110ae51f8640888748f7720443dd4737908e1cda3ecc8470fb11cd642b87348e67215c39947df90ae202a309c8450c251f7642186128ae7206c2b9443b8fc210ea3d9c7df08751cd63ee843a85971ecc16540138e6a004a39ec73d00251cde39b80128e671ccc009517b81320642827c46b209d42e602483f092af0f544ab491f86e6247a3a2c6690e8909a6333826893030f544c0509b8cce426a83ec66920f9420e334908288270f5c209440b87ae102a05fc099017d1b7633386dc86530a941944327854a0c9a372c6670dc91b7e33386de893f0f6424f40a5812e02921f7c3d507dd1b8e33386e281a30aa406842c185460b022d5c6690b5540be334902e8b5f19a42d745a78cd2169a816c669205916a633485a88b5b19a42d6441187ae1042206c3d7081915fe1ed857e87eb0f541fa43f387aa0fca1f8c3d507e102e604c80b88153025c05440a7812e029a26ac66b09a940ce31190b8855f1b9c157483587aa40ca419c5ef0a5620cc407c835101d26b606289ad0145080e2d28202a2f301a409e804522ef10a4046517585ce04fc15b80f4a2e71f343a4516b84aa42828b2c25505cd20de4088836a2c71b0c2f7516184ba17ea7fec13d1ff9453e1dd905aa24701440f0510980be0f443a4875d0fae01f403f80af01620ff4083837103d6249287fc7490eba01f4057811f21a705bc0dd505b80ca416a852c3a904b60a5a82dc06705cd3ff67fe80f6924b42ac03e82f912493ff6010808a9f5b429410648078942201a694c417007e1ec423f4a97806e2a5a3a6c7bd0e992a5e3d88778900f12ec08f85008f631f9c3cac75101391de620d847e812b3ec42a48fae8127024c00a809483bf016c85540838106077c7d741e78596184c82d87b083bf117c7d640bd83ce006c0ef40bb813201b412f80ba8107020c05e9123017a3f9a23bd0ff08ce11a480240bd88be11847f84083a29e020c0c384771ffa117c23491650d7634a404c80bd04c2427454b44778132020c0c380bd048611dc40390d3047634a41c6879488ef020c22f91611a224422041d14f01063ff422f8f5d072209bc1e484770d762a8a23bd14f01063ff422f916a810711dc8b9816f010615047ae8391063205543bc8857224b) (q (ReplayFast.packedGroup 6 0xcaa05c3e7118611f2a04c41d007601f2a03c03f013d501623280b09223119402c89110161500e625841d19e950063f2847e90bb410c823846f10b94ffe3bf87eaa7fb016402f8d64a4ef00fc93b53fb822a00ca9fcc77f0eaa028a9fbc46501654fd602f846b01694fce232847ea7e3112421f85caa7df18ec97248658e8621924e6c03f139a0f929f6c45f08fd4fae22493e98cd2199c2fc53e780b201fa9f2cc931a624f8465553e380a203d2992c0cb01e91ce61e78738a2570a1c89587a326494f86062926913ab41044ea531580a203e407b82a326294f7e82d8090a7bb006400a811ca7b713542028508a38301648e0874ea7b305bc29c485990b2054a9ebc751272d4f56021808ca7a726ec9e8d06f0a294f3e3f387cd24214b4e0b992d30e9d4f3621f93c18ab64f029e5c4610f654f2626d840ca78f017c1ff53c583fe4f0e1c28264a783131c8e353bf88aa122a9dec08d011e07cc09d53bb80864e529dcc6c30a554ede1da8294a76b017c1fe53b38092108c42153b1a232036c19a8518a75f201428c53ad8ad20ee40e153ab8f0620229d4c13f0776070a9d3c3e5274b201428a53a38d862dd29d0c89109014e7e01b8059124a02bc855807d06e2041413881eb10894e7620b9330a737016c1fe539991860f929cbc03f01394a2609180c501b21d948219288a72b116c054539388520244274840c8bab243c0ee45cd8b9a11042ea509b83fe16a2297c68b0a5e426a40cc77710314e4601989dd03f20b9a9c7c68d0d1e113a94fc05308424a7a9c6c015004607929c5c261271306148834235848e08d29c3c41708f94e160da8351078d4e0e0cb938180de41fa9bfc6810d8d4df6034840d09c60232429c6390252214c338537b86d20e7a1b3c367073d4de622890b8a6ef0d5c48c537581aa04a29b9c46508fe4cec05853718b7a17429b7c68b0dc14db62298486a6d7000404e53698a8611ea9b3d3290ef14d963d89330a6c70e2437253618a9e180c23d535f8b621a7c2e8535d809a02a29adc60b107220ac3fb859f0c2212f20e3c1c703de08ca9acc1c9038e1e3a9abc5bd0b951e3e106878f0b054d560c381c0a6a71b4439753518892173a3c7c80b0f1d4d3e0359090a4eb19c44f2839ca31300e493a44b7896e46229a6d07711224cc29a5d32f08f904e60a6813905cd4d268e08746a4af17542e7868d24ad4d1e39b8752a68b061c05c53438782070a9a0d04923ed4cfe1e08298a67b47043f253358aa205c4232933508f94cee3b187eea6734cc499bc7350fc94cd63f29047204d004e0628012a66705c405753318aa211f2997c74d0fdd4cb6368853ca457016c01b922aa657164c1fa91e50b9d4ca63ec87e8a47f16f412e80bb247e173a993d11f0a354c963f6847ea647224404f5321830e267a3cfd0470f3d42de0a190b6a63f11bc0bb80b2a63b411c97e531b8042024298cc5bd0bf94c5e3b187e2a62b032c1735313a3da055a988c69f0ba54c3e08f80faa61b05148a5530b8066038c0f25309840a0a4a983c46924894c160c580b8a607008407d53018f9a0f9a97fc50d0a164b3a97ec05f08d602ba976d2ed00064b0a97dc90f0a054be640987632509053e259814ea5ef43241c290e0a5eb063486452f38a5212ec20652f1849602ca977c42910854bb697383e4908701a4207884308194bae03483d70852423a832c47120c94ba6253921125cf201495952e585e219c2971c251209d4b861718264a5bf131c2d48412a5bb4b7406c52d58082016c20c92d4a5bb001c03e52db818a4aaa96cc69707061b7a96bc05900824b5693a91732423010490852d38fbe14a2968c5a908154a460bb854725214b3e2c4858f0c614b3686b92b2a5971e6c21d52c9a5664a14963c76310114b1601c805924ea1d243bd9288a37705c4813414f88420fba009c3d100be05c400991ba8277053c09d82e6a5874aac2a3904323394b062368734a2cb02e48b2907ea57f0c0c16052bd84be098417352bb82e6069295cc063227d4ade0c5818d05cd45961c29164a56b011c0319054a567151c28a52b18e924abe3a89076a55b074c01952ab82e6054a915d22b24e943be0a390eea553132c17352a780d601b4173527b88ae49ea952d259089d4a8e22b91d2a543014c94fc45709660fba94ec17102a6444e88981a2a53705c48df8152a533008c0f15297828e04d4173529587ae41b2949c17703454a4694281a30f121d82853c045214d4a3e023808ca51b04cc173528b80e60b9a942c46f25094a260b889cea50f031406c528582ee02ba941c4c3093d4a0602f846b24ff05c493ec0af2092027293dc59320cd49e602c807ca4ef497404e5275824601f218ec043014d0c6e18d831d03cd49ce22d90e6a4e326548c1526f8d7e1d52936c17d107949ae92d904ea4d311bc0be80b2a4cf073c019526581ea196c07b43258d220c92931c1872195498605d89b12195497e0a5913ea4bb26541f3525b8eba1d4404f52598b82495e2df8630a4ab47bc2e85253818a2752928c1dd03c21644160524f87fe493612185990bf5492e11e85b7218e49263ac87e2a48f08f486352458b6e1eca921c7b3101949061ea8457089d48fe46585faa47b081403f512388ae448a912c46f244948ee2629239819a127a8acc02d03c1448e2c991589313448c16040ff87fe) (ReplayFast.packedGroup 6 0x553e0338065208a213c049554d8a8e4f4a874c04521d1552e09e913ea0ab011c82a518f8b32463c29c5549932a461aaa3d4db112202824dec063137955160349176aa87114c24650ff80b243faaa0c0e1006554fe230854308f954ae230952aaa7b016494250f587b243d296ec4250915276628b85b126211dae2a8841d0076129c09189d90e9a1dac96e553b80de42ba984c243261154e61e884670e6954de2fd85ff0712171429886e0a3e3014c8f855358b3251b2a19c51508c21e6ca19553388de4bca903c457240d54c6024842307dd54be3e587d30f9e411c3a687e9016201fc13b847eaa5b4844094552b8a9611f29dac419276952be0bb846f0a8e52baa94c4c70a01549e2329330aa4b159c2475523885a1144245550d80c640f29dec06321964ef487052e5835a50aa494c10725ca24a42604979aa1a25e49f740a788b6029a989c3190b6e4c4a8c5c3d700e6462a1f6c3ed097117d62fa844e9e7705f479d55218a4204baa8fc65b01e24afa39ec0eb0e7954760f785e1102d546e19e86a6aa330bec338551785f619d2a8ac34b213d25964b288608f83113404c87c104cd544e08c8196825b041417a812d06cd54462b3848caa070e7431d9502aa1f0dfc13147c78c6a19c21cfc2f70c6a0cc4342839f0f8e1a9aa86c63b0559058e0758162aa17086c0f05509870e1b8aa83c37f065154161bf85fcaa07279497251c1a38241da83ad075208608c4006815692e702640c8844b12e61c8c38b8536931f1a1c32f473f8e7e263a958c03700b24ac403f504b8e9e411c3ab873b2095540618282c0a49f11ac92743458632028c1a287b98f721d52a7fc44d08861742463c8c7121153f69a09076a9f7196c07989b4a9f30dfc84e473d812e05aa112c22504521cf2a7bc00b0161483e11e920e915b22c44568032a28b0c240d89144a9eb109424753bd870a4ef24aac04512a952bea578528a2df1d8c4094235863252848b78234a9e74f643f254f187261a9438854ef808e0acc10e81dca9db010ca4f4285850a0bcc14354eb84820282a74c55320a5539e063810502a553960378032a9c7132c2d282e6a9c35254a00d0472801506623794188f3f52543cf8284a9bf091414254dd88aa4252a6dc5510901536618c94a1001a51daa6bc38d06c10d0e1c98342846b16dc11a532f80b6106c99754d580de211c20694d382de534625d8528a99f159c24454cd8ac21222997d32f0ef142de02390b68be301bc2f854cb863208daa64c4bb0825531e9c08432a2fb0c642db917ca98b047c0d354c388c6153c3529361223f447c28b5443924a07ac02c80af006e01f408283712885530612e938082eb4cdc23d405d80ba05d405754bf828a024aa5ec47f29774abc3f34fa7847e3e9aa5cc023079a103aa5bc6fb0bdd52d6234946ca96701a420754b18aea169aa57c8130ec602baa56c11f0a820702a55c46500b211fc997d32f00fd52a60b88154a07f010c81f507b849641ec05043438d4a0d0aa53c23d1c8d529627580928873003c21c94a106321e04a51c73b046d528618c8156a93f057c052549d85720772a4dc15d07720d82a4cc21503960772a4bc0cb026603eaa4ac2450161524e10d8298a92316442c58630906702e483f816f048620caa47d3a1137517c63f687e5106e1f7c295852702de12ec05f8413048616642f8548d8356211aa45c54329131184240548788c611847ea5351887e4d42a42c04907e5520e231921111864d82a40c06f0b46103a9ecc46b27b151fe231847ea8fb08f404f547b8b6a47f2927c05f208e1f5492780b0a8f30aac18a869f06bd518e218804326fa518a8d8c04308b246c2a3bd04320ea05548938230a8eb00ec20e83e4a8e7438497b93bca5e71f7c8238547250a05dc02b92f2a7b31f54823805f276a02bc25d93d8838f071c40b547193620702a37c425091151b602d83fea8d72014289546981720704035806d13ed519e2b2848ea8cb186425c546388aa109c24454618a2e517e8ef8808a8bb114c2af8486a8b7061c42350af87ae42ba3d3c1e103ca07dc3d353c5908e41fc26393c5082551664d1809ca8af01bc847c3d7211d515635985cca8a70ebca28c21905314dd69e880a0858b0bbc9ba412f82121b22093c12f058a049aa20c03728814a2e038928aa89f11641f7544d85c60882a25c30d02a151268049447882e3fd2a22c41d00b211943a78753208e1d2c05880af00fe5024082837103d6510e17c90c2a8830164232934ba69601f2a1fc1450a1150f602d841900f950ee016801b01f545a6028916903c950e61069437937219caa1ac41524ed50ce3f5847c912f225c04e543187ae113aa17c06f081950b620e8de6a8570c241e35429883a11f294cc0152531509e231860708fd50964bc82b0a847014407d802d03c550861978a86a83f11ac9da541d942a28c406a8a38a837119423e541982fa409aa0bca3714720f7c51f54158c7219c29fcc3890dc54d2653b847914e531a62ca83f580aa0fd2589cb11161e0cb45894bb980b24d2403f4bb1847e3eca5d7c0c5007a4fe40ab4bad85462c3c5d6833516412eb61528b10974f31a40be8c56974b2e945dc8bad065a2ec25d2cba5175e0cd45d34ba586620cec5d254139a46343620b8d0ca82340dc2fe540f821a065aa06c03b234a5022085c10f0216)))) (q (q (ReplayFast.packedGroup 6 0x17943e787e9158a54ac80a4ac5958a0f7487081f3260a4bd4031963e958b438497a804300c6443cb20825f2c7a3e622f2d0c91ed23fd4b218f9908be010c1e7962b2b7e2aac3f2963d2c92420c56287df08be05bc80a90210e6a152c2f2852aac97058405256499556018c04584f9157a591e2a59014ac7b58ac0318043013222e44ee83dd25ea4c1403b9637011658f453384f909fa07a455e8ac70aaa0bec10789b90ce9590eb218f98ac8b073c019843d0151590eb21964525ee02ec021806307ba58f4044816f0326044cb238003202a54ac3f3877b02a5591e1f284a1202a152ca9587e70fde1dec3c592db219e3c8c7d982b901f5590e97b80bb00c64c14b2156458086018c04c9473114a2772b21c3dd2c7d59060458d3f027558fe021963d2c6e27bc9ae563d811604ecb1dc2a3054e1874316859703c558e60228133019603daab5c6092ad558de10e821505cd437e28a80c121bd58d63fd86c8ab1b062cac64b9184f609cc5c85633821a0b9ab18c2b727c558be15c9496ac5b05cc867562987ae583cb14842928e558ae3039020ab1b56340c9512d86323cf20c5c04700c6062c89656299c46018c421842925d6103473284bb08c2152ca9587e50fbe585a2f6c5b70bd9586e023821d2c35589e01681dca25b44b41734d0d831a310e13088748e57310c43a837b07121caa621c38706f21caa421c8431a1a57cc6218c4708323412621c41d082e310a686c8431a4619ac334841500c61044686521d8076048c062921cac4b105c72848439086347c1ee841728063424031809907ae27740218c70ac47091c2f7562185720d6ab0fc261031a02fab0ec3990a9a06928cec547094e4672b0dc2b703b9586609192db018a44dab0bc1730a5158563618c0aab9f129c95953c3908e4f0c9c045ed848e17b2421c843082a573c72d94732c273f9c20c8dd6ab9f105420e84171b9a3944a39c063008651ca421d613082a01bc9c08847070a103408c88432b9d584e20a942d1087011c42155cfab9e064ab08c553072a0692b07c09900c6011c4ee560d84b2441c1bd8294a55b076c956560b817a23cc14c515980324562b04c2a3054e0792b03c219056e02f291ec057247a4412b02c03f0a2e580e83780a2a60b01ac98256018cce19ac0c3853eabf70ae4afd55ff847e36e2afdc15d2bf557f61eb8433114957ee1da8360abf310fc22485d0a3eb01448fa80bd271a079410982192be20a9c8f951f585460adc8fa82e322cb01b48b255f784b2441aafac06f108e06048b255f38cd219ac0378412a74b129c9d29210a94700fc18c94a3014557c612c8185017d57be9089117139d57b62a1854f1bc9452e09e914aabd70974acd938b0b7a17f408b82950c520f043705549aa924842af4c03f26474c8c23f4da78a9e369aaf3cda50c06369aaf2c5310a6a140aaf1c06b03161324065813502393d9e2a1854f1ecd57863348412abbf423c6ef55dd88d24e6aaedc25d2bb316f487d55d7847e36daab7d56f2a5557566c592db1ba9574e2308734aba30ae48b480bd023e081404055cf882a375c20c94571fcd57362db92c0ab97048c8c4800701ad572610c9596ab8f05cc0aa55c585460a941af55c388c63c92ae0c113021a4f8a8b9c41d00a202f40f28205005a4f8c07e811f094202048b99474ab7f105c23f55bd882e4fb2addc0a30f720d02adcc21d011556de20a94ceab6b0ca41bf907e8513090c14455b380c643a2ad8c03f2b5f0f9c3e9875928f952262a59488ab5b05bc2a890ceab570f94461c8c3090556a60f2802d02824f8aad3c03f28f9569620a908eab472244a3e55a18f3643c2acfd3a1013956762628630ab37061c8835599803a00c40ee5597856602f2acac32906b5564e1948358a3e726c48f9411784ba16f48b0903d0bfa0a4c14a9107022e0e24183903aab2319ac08c82e6ab1f1acc9b7516388da458aac6c1332295562e3618acaab1354e43f2558787ce5616461953eab0710c482655818b0255fe34f85ccaafb0ae405e45e9886e17a21a2c23f0689004e2358012a36f01048db49298c7624a2a8dc63d2a3504b60cd812c846b08ec11a439f8e020e7a9cec45f2739503620e940ca72701a49c9485385fa214a9bec42926f94d862319360853700e414d53b588d64ed24bcc2f112f11f1e37e87c68873004421c538580820272944c039251148a617f9384a3c701c48f14573879e48a21e9c3d30ae5460e0209182a5cb0dec9725497808a525aa4cc04729314f1e23593c6931f0dbc4c7557b88aa439a941c50b2505053e029814ea9f70d44a7d544f809e513a9bbc65526ed55e6325867c95a32b3c552870115a155deab7847eaaeb0ed414c4989931202f2ab9d0f7038555c6034842720a955be46183e6a9471d5c2db94a2aadb1584aa1556b87320a1aab4c37904d5559e12880b0aacb1d3c3ef852aaac7178c29545e98a8617742f4948b2ac3261c29553a38a8a4e8a9dcc54527715566028955893474e5c4d182a1053a055a9a3c2a1053e00fc9a39396926324c42fc550b808e542aaafc5752059557621490a6a93b0144a4e5271807e49c44dd555b8a9e1202aacc2b92316555e4d693e2aaab0f3c4cd429b85420a6c09180d6aaa7108c85c5379885a4de2aa8c05b28114f3e9e79330aa9f117c20d946ca2ff553c046917f011d) (q (ReplayFast.packedGroup 6 0x103c9d5d38103fe4f0a9b4c2b501f1020e0419008a193011c4de4779830e02fa041c0831cd643243bc50eda19a4eac4e750c9883a10546f3804313791de60418e6b21921de47cc50d98a864e927d0c8052199336627981c28ef333647d0962b08c211fc3f287df0a861de403790d88ef3118423f87e5079e57343bc8ffaa1b3211c9c093c302de07fca6485289f43336401d83cf1f4258ac0c3945b0aba4d14acd8ac500ae01b4132847f06f21fa40e0874b21b13e8680d8d3788c6509c69ac5b7266d336602680bb271634d466e8cd9027234dc7ca85431f421f443cd90cd1de2056c05250cd894e145280ec56921d93e8605d8cd9271633748f9947524221284b2e8ef09a6f02ec66c938b19ba47cc09c81870aba07041df83b11f421aec7b9909d2ced34d605d938b0bae0f3c86686092b5634d42a1953f0fce1f949b487cd0fbe02e4a3a816f094259e48118569279616c49f489b1027219ec281846129a134d605d938b1a6e34d480e813923e615a41df81c1038605bc0ad95ef1e3956ae05d818728b615749a2930500ae56fc7fa845f2b5556fe01d87470f9601f4908811f038206ec0ad8cb5196227dc79555ab830e1f549cd84bb0a7210fc054536980761f9c3f287e90f9a1f543a5947524220f9c25084a52c8a5a0a866c5d700761de4866901508c2150c9b495ab2b7e1f943f484a10fbe1d2cb3f96838042015c037807d1e16047c0ad80f6acff128405c816f2cf214a4b3f80b902de14ac05d938b033257cca6a8139157a28940d784f7020e2a7c56386f510a559fe05d938b1a2a3c2c09c89b12cbb056c895c2b701f1433605d938b030e516c2ae959b1a22345412191f3027207041c683b1219a44aa3bcc8290ef143260418e6b1f325974864967ead03118c6f1567f879e5a046e78ded28b6181cb3f8de0ad030f3c9318043137a58ac2148ff11ff659fe9b495cd0fc943268648de6acfb19ac333853cacf702ec9c582a305fe47cab3ac7e72a7d5976b3a8de7079e4324b15902126d24c1c3f350c980c6052c021808b137a43240b796791a8657bc9308f2306020c1cb2e567993de57bc84a8cb0acbb056cb2e56778a9e1a9418c8bf4aceb379c9319014ace71ecc418567191e6078ab32c1872cc959be0a0966d82ba0ae407c566b8ffa1ddca965669820e1b22a3dc5b328f5599e20985f70a794da62309368accb1b44263853cacc71c5c1345661808e0524adc565f82ba0ec415a965d838613ac07c565b86f20f12b2cc6650a0d595e9318e62acab0de4132408381064022b29c77b2555593e1e78734ac9b00b49f156498ff604ba82fc4a50946417a3b4d2110ed24872657c37d0dc5210e03e807f023e0814a11418b895a32ba041c18b1086020c73555ad88c63e6a7d6c7e71319208641081ed024a3eb2a9ad5350bf1071e36487f9038d4a0e90884a728d548f62618630a2871a641934fb982e614aa041c0831f3134362d2841299670c64ae3482980b6117c01d87e70fca1fa43e687d50e9651d41f3946d105201fa657c0cd2505020e0418f688493128403784c71a7e40848a98413131a3434af185a50c120b9c1249022851305bc0cd82888f4f07342bf42498ab6450a041cde701060924b15898c849358ac1244289851221d2124c24900761f9c3e683e728ea190c3f7878b0fd21d2c3f287d50fda1e8c3d38463079e49123d3cfb907221544867816f04760a1cb22824310ea3fea124c03b0fce1f341f3858128ea12843f4874b009a574491e876b1e5232bc65982491e16593c2638413079a1e9a3ccd4272041020e6f3964d2b5a54ac30490152c92408c7d986d10ab64cc404184c7238e14f411d844902de17f41218798aca31284a1156498ed658c479156478986471aad6c6090076175c3f287d50fd21d2c3f387cd07ce51d432196450fde1e2c81196491f66591c368855b2b5959364c6964d0ed61fbc3c5964f202a152cb16d62d1f65593e3f387cd28ea00ec1f386430b0212841e7883f195e32cc78e84a3279616e42dd91fcac9b1dac3f387cd28ea00ec1f384a12c9a1b9c1cc964f07921aec7d986a51811593e2c0883f1e4559363f387cd28ea00ec1f386430fde1e2c3f4874b0fca1f542eb96492c8a408c368855b1f6656b67fa84c72b5a14f2b24c7e70f9a51d401d83e70b0212841ee883f22a5591eb23962d2029591622f805b28da01fcb21c20725d958c6026964aac53150c6cf558d80de131c209555188c637a2987c6d70d3920fe026883ea5ef16041f1483f82c20ae407e86c5805a07922cec2b72845092601d94270fce1f341f383e50c861fa43a587e50faa1fb441b860708c65544a36939b0b3616742c181250242124440e88250f6a51ec851883f049217bc36284bca5eb190c976d02b102e236440e52e183460304987418b9a86062a2f2c6bd0e51062e2f288432c864bb40c590e125c258a2976d0e1219205bc97a818b04ca07cc986963083173d6c0c596491a3e4bdc05d90c90086018c04c96292b1a044cb22949709424bb480056499e264ba4800418ba5ee02ec86496491a3e062ab24d0c902de58c6af78f128287050cb1856438bca396a970c2df25c159061238a82ac7f26e4338563d85460a9c0f15629a5ee064c86455bf8082129cad545e59cd658a442185e4a21f181c45c4ac588c6117c7fd45e59ed2) (ReplayFast.packedGroup 6 0x3684b628e8ca4f3338cb8a971908a600fc93c8205294a36849f387490e8e1f3482383e70b02419cb8ed1f71ed549e6aba92791b415c6674683b5052a0ae4afd83590d5a541ab8acce31ed252961da890499c7338cb8a94a5007e5be404e874f250221747f392eb200155ce0b88152a94b5c54671803f079e52947d78f3d133649dc04e874f0ea2411c3ea87e722f2506c9f98fab0ff35bcc3fc4ffd827a01140458ffd2ae55296b8c8f5b02ba04f41da81c304363ff609e8045294a3ff2b8cd7192e2e00fc93b809d0b021d3c3a8885d0fce3d8ca0d92eb0a823d449a893d8ae37051407a57199ed25c5e10d9574ae2b338c75296fd84365bf2461c8c307cd45ce04590f70531338e01f8ce322e65b0cb7c8dd72d8b49dc9588581040a55f2b61c03f079e35f493b809d133616043a984a10e965742aabd57f0a2d45ce01f917319c73ebc6db8ea519c6339caab53098f961f4c823874d261145ce01f91731d1a3d6c6d08cc51982555e23293018f2a5b128b9c2b902ba57ec1da83592d864c0435997150d2235f47608c9722e6524414c8295019a084caab5715ae2a375c93c820525615c560ae82b9007e56a42c083e70fa61f3c3a687e928365c5401f9279040a4f9aad4c0512b514c0601f8de71a7a35048048ecf22e611942c093012d895c562a78deaa6134f9c9848924ae2701649f38465261202c2b88d04712495c0610d9700ae1f00fc940555d80d25572b86d70705260a641bc909128551fe69e3941f25fa413c0f788170ff25482b85c37d0bf95bee12b96faac8b0aa4b2257098862122ab55c03f2d555c1e15182a703b95c162189054ae0705bc97e5701886252fab7fc43122b55bf6abe858124ed5bee12d82e6adf3549cb7bc891272d5bd615c938d250221746e684252bbd5bce82785e1278d071e235805f278e507c971805d250a071a880c0512c7a008c0359100ade3156424756ef848617f2a6cd04329b15bb62b294f4add71594246568785465a1a93cc03f2afa0ae4a4e8581005a0f9c9f187d3023e1d3493c56e988d2593a8b5c06f042616948b556978ab6471aae5c09f0ea21f9c3a7904708ca5af4813819d2835020601f8123137649dc3a985810e961d9c04096972b955b9e2c09104adcb0c2c1e34ddd8d8244ec37a86fb157d374e6e98fed083237726e9c417083a374ab71cd1f082e34222f2c6150c3e199c2f256e1aa9232aab6fd5cd241159ce21892b4a2c759cc8b15355ab3609642ae81872cfa4d140369354a8730beca1c5355827247cc1dd9354adbb152423d56db9bd65b6620c8ff8932b461c4ca9182ab43431cad08754adaf11bc39a56d58fa21afc06e56d38cb24afab68c43b0f361462208c0690821497e10d910524bd5b3eaa48d8ea36746cc908425384a60272625cc4d18960b9ab66d28b09a6104a482c56712095b2e33385fead93153c28b564d85725932b63c02d003603f2b62c7490eba4e7ab1ac541283520beb1a882ead870a8c1528358ac9b5934a4e56c18ac2123ab5fc2b72515555e1bf9556ad7b431c8ae9278ad77086c8d056b98cca199c39756b788ca4c8a3eec83b0fb9094e23880590e9e1d4c823874b015e02c4129807cad6b1cc4396867b0da64a2ca71c40d29c6103ab58d6b103855ace945908ead6304340df56af867629b2b56c24320e95aae23882510013002404f56a980ae423a9ccd39908fd5a9e3e490370e595a96168826cad4705bc4c14253820a0dc41298844a0eb0c6483a9208ad4310f4246561d82e65872970d2ab02e64b821e9c045277907260e483d2aca31604b28569f8146160492e569d8a8e145a2cec59d05cd5a6e1dc872cad330c6483a526180c659849305697840a0aac05e56958ad21cb2b49c0cb03250d2e1a587c8ad175a2c78956918832077ab47c4bb0a055a3641e8f12a1df0144877568b9fce3d6c9158dd6ad1308f441e56858eae20dc2f65459a8b24aaab3bc16f2101599e1ed81cd0065591615180faa85b156c99653dd882a15ca969c2b305cd132626493dc8107020c80442498bb6149a041cf99049210746f38249082a4324b338249082a50b4975901508ea11e4041803f00c6103425d8f6925a651f2a16c2492c8a1054864942caceb105c20e8dccaccf511c12456458492105c20e8083007e379c11e809f0ea21f9c7fa92eb202a52247b455bf8ae63bc23ccd14905cd09261248f988ef317dc29b42498492020cadf8779047a00fc3cc4779847a1de4b3b9645202a00fcb32c09f0ea259d2b22c5692cc91de611e806f007e027caf4875108c21f9c2418541202a061c26396670ef156fe04195bf2c565a12adfc0832b7e379c11e85d7007e027c4e6874f0ea61f543a587cf07ce190cb228ff4ad0f0bfc1734249810600fc124823d0f33027c3a887e70f315a165629231807e568c23f4249ab7e020c91895f30bae00fc1ee8f69047a51f44e687510fce54ac1249014a46348c4041568388be34a2918c5d71bce3fd422f923120ed59fe25c8504ab7f3e64adf967f08524322b3fc0832b7e498c11e8ff508be22fcb2ec543202956fe041965d2b7e00fc9758f371f2a1ec4a95567988c2406aadfd65d25d6020c80a84612b7d5976b2e8f98acef1824811565d81063fd422f8f69047a154445f55bf9ed2405411e854b117d56aead193eca9a30134a4f54c980de))) (q (ReplayFast.packedGroup 6 0x118c2308e6687a710c41e94211ace60842819c16506c12aee6a98d5505cd08468f48210956719ac2814211a1c2096412a92b52a1a01dc13793012572011c10d970709f213f481984f30276348c2a88a65157e2aec55981ed0c7208429d0c16514594c0610d80472e0e4ae4870825904aa4c029c3d6f7273940ce3349032a603331c09d50bd86f6064a819d03302753ff69a48a7899d3187c85e4bbda742027a482c15d05720d62414ca43146a1be4524476d85924562165c15d12090b2610c821305cd094e0b8885880bb01744148ffd04a6552401f809f0ea61f3c1f38581134609bc1648f1308a60b2cb8496ce859300fc04f87510fce0b24825953f19d25b3a129cffd105201742b98bbd1e26094cac18d8e84a72ef47898cad134641dc93b82530e9e160423590470ed92ef62b98bbd2df23b844d19717195a11941298d8e9ffb01747fe5279a4221f443cd86bf094e57bc06290cd02de52b406c50e98ae63c4a7fec5731d053486213904c9a1715247b14ce99e124bac78d4bbd847e3bda417c069084e1032414c05d0ae63c8a3eed2eb1fe9183622f93868b6b4e440fe82e686e30a441688ffc84a700fc98041e788be50a40e3c45f007e1f9c3f287cd10520f9c1f2964f0c86128ca3d410382e202ca02ec25303ce040cb80805c825f01a421390e880bb268c01f812f013e27343ab874f0ea61cec82387d50f9e0f9c1b88d211eb616d47f3846b00be4f1ca0f81c700ba4a142b78ce88b6b4bac214953320010dc601f809f0ea21f9c82595272a7e3d449758f6282f301a421480910cfa1422097d179134600fc137809f139a1d3c3a990470faa1f3c1f383711fce04bc97e904f278e507c42e8179049a20bc40b4371939a00fc04f87530f9e0f9c321874f079e5adc232904b117e342c2a784a3049e1cd430585710b761f72097c4711a4200fc1e784a3094a028c3a790470faa1cd49e3941f0b6616d42f3861327ea1fec0be812e8207094c01f969f03ce040c12980d3007e183422982cb192a368404f83710e9e1d542de879b0b961a7cb4e8ddf0ab251bc9278dcc8597268c01f96bd218e1d3c3a989cd208e1f543a582cb0edb114c64a805920ce574421284870ab25c7494291f7202d18360f3810304a600fc1e7809f0e9e1d443f3860d1bae119445f854f2a7e37ac6ef873528aa16c46db837120ea1b44b77460d81a6094c08181e7007e027c3a9874b0e9e410c82387570e76268c13793e7040a183493c95ca8c1b09bc06989a3059200fc04f87530e9627343a790470faa5af41658fe71a424f9c17c811f0f9e410c2508199178e11c423790010aba131c28194e70cda54b43b68773214620ec260860d177957468fb8ff6ab970b247ad8faf237645fe18c954486e3093c6f442cb807e4f9c17c805908d64ed4a3692fd209e198c08381ed06e22f1c16592852c913ff6167826c859300fcae582c899d316ec82f4bc785f2016449280af03d633a25decbbd17a213945e342c9807e027c3a9874b0e9e411c23288bf2d6e0f3cb5e93e72186249417c82c902521dcc41d854f0c16325e2ee873483cf040c64b958303cd325e12981e7008a3b048bf8e8d027a3ff4752821b192e324c01f808b21ee5ab414b517f8aa222fc230845f1d924bac75c4ffd83ce325c6498045027a05741da8ffd261206e414a8385109e45fc2759638aa8b10dc8985357808a58e407e82a905cd079e08181e708a6094c01f83cf013e1d3c3a987550f9e1e6c1f38581192a3a34aa28ec92d3a573434f93571da15516129810303ce00fc04f874f0ea61f3c1f3858108a6156424384251d72173c83385b12dd23b42a94c5cd0d6a495a64ac5672a85079e0818253007e3b0404f87530eaa1f3c3cd83e70b02079c7468c8d8aa2555a0f3c1031d8235f4129803f013e1d443f387530f9e0f9c2c0874f2086273464a89a3028254fc764855d191a079c7524c8d83321284069815d28aa03e44878c8ca94b00fcb018868a61305741da81c2a4f3173451683550531323658b8ad3163e153ca73885290d31a9487842378aba54a20f3c9cd094600fc04f87530f9e0f9c321874b0e9e410c3ab873b20ea528418c800d000e031c0aa823700fa21a41b885bb0ae20be40f581e69917322c6468630a2e75bec2fd4ecd88c63b32081c25302060114767814522e640242188a72a2e7412caa28ff4a09700fc04f87530f9e0f9c3a887e70e9e1f5482389cd2d6e1fe4a0d4845a08e1f543fc424f8b6e5aaa081c253007e0f3c1378d3d1a823b3c6f396bd218e01643a78753139a1d2c3e793e707ce0be432193590e66412c081824d049e2112861d0c7007e572ca224fb58ab2260a674c10506e2430a673cc150e0a2fea129c23f04a5338e022813d22e5094e01f8ce319d249e42298ea504a636dc93b809d0b021d3c83390471f6a413421392e31f55094e67389a308a600fc13792770b02419c1298fb4a4f33ecc674d6fd19d2338c01f83cf2d86266c93b809d094216043a787530e965744b7a4ce9a4f24c2479e8045027a33a4672821b22e54c2693c9309040a36dc9588ea4a61349e498492791e794c26671803f079e36dc7528fb308a655b41498fb1048611bc49293090eba0f9c3d985810b62173a93cd279043655d40228cc3198e0a4c14c83a3075e466c09982e703f2527293cd27902ba) (q (ReplayFast.packedGroup 6 0x15c0b880af943602ba55dc2d905b64eec027809707aa277403a805708b62aec99887e90e9646240a78c84957746ec50dd0470fca549a43cc41d00b91e5610d952c8103330c66a879510f20204698953b14365d1c20d8d0894370f54108809908e6286c02989dd00ae2aecba08c4108be0f4499887e70fca1ecc3ea85b107fe16648b04abb94360f5404c805313ba015c638805305460aa401b84b301f6047c9134a1b9a12286c02d8a1f18b24624ba68746943f117c9a64a1b842230d461d8c4108be154444b408190f2335450d82112806084467a8081186a1dac62c408199ea02042a8939724ee1d542c0879b2aad02061088c79189e02046584a1b90f21e5466a8c7119ea084416c82d7059a0b6c62583cf083a15449c39397269a266c93b875508c612842c087890f36145c34f8a1b0b9a344250dc69f054601bc50d825d10ea05bc0d181a5023e0e3407c82a505460d6c0b44a1b8c5a0b6496f8d3890f3335455d825d133e40f49c0816f002a21e4843939505b20b5c16682db196a4e54b258ceb1a2233e418c939d27fe055243cccd5210e084416d82cd01a6054455d903d00ae09749c0887918825ca461e4879854a00e40918879143e286c6288ced018a106c11596f498a3048c239841d0866288a55dc62d05b20b5c16d8abb02de064c628806f25bd31462399741196e4ce46288ca5210e1dac6764c518096314265bc4732e82345c20d8cb70096354a65bd7411a2e016c65b91890e921dec4e74abb85b20b5c16682db28b202e400a93951575354e9ca8d52a8b3211c239933901720054628d3951a211e563ca8cd48d1305cc2a58461006e574ca2c800f0192031c83b874f0eaa1d4482187df0e6a1e243f395c72c2e14ac34481a52a5652241b186f90d8e106c43687f7097d1e5616b82db0a3a064c108847329aa5d14ba8974f10ea09741eb8099054e0aa40378033006a08440b98c512e920f5c2a58461269a10543ca4c518a963144ae98c34aea311cc16b82db0a3a064ca6a974504225d0c1fb8461083654fc9a687e52e9b1f54ba6574f8a9611841518c4118be4d3483b841d0e9e1d5467690430f12014c25992e0ae8b012c4cf8847272a34446a9d3391aa55d061088c5126723102a6ac2112e860b6c16b851d032611ccba094d5133e211ca9f87e70ef64b6c65b933919495d06108854b08c25d143c387e7101a54ac20a841b02e65d02ba2c7510ef65d1496d8c58ae9b11cc62f8c792672553c63f85992e9709742de85faae93026415382a907ae01bc019804b18e15d1e1089742a9ab10542a5846108361074a6a908719d9535604c82a705520f5c03794d5108e00cc409816f009e1e2c8298ca2ae8b26ec83b8c3a8f2b026415382a9285e01bc25d80330a5200d43ca880cae870b6416b82cd05b6312aba0c52920a612eca178ca4912f00f444b51af854e0aa41eb91aeae7f0f5c15382a9008a46bab4fc0632d3d2d565aa8335167d5cf602281452c895cee062929aa94700fc11f80a329461d3c006904329415ce611f96deae6f1d3c9cb573380de57cc10982192e655cd63c281a2ae5f410cb975733a56e02e2b97d2c1001e4aaa89bd137139d5bbe2bd85a8a9af0aaca6b5205a12248129e7d6ef279e012c9ca93391ed15bbe99c82111b424ce49e796ef2e5a3da2b77d339279e5bbc20d8e212e5e3d146628cc11ed2071c0f393612a7e15047b68f63031608fc79e82b928aa1acc1db85910b160d6c854872cae631d3c32184a328f61cd2b97c037083611a41e8809f26461d3c3ea954f0bb21cd2b77cf5b26735bbc9e7804b272a4ce41088de6addf5bbc99c93cf04225cb46f356efa6720844b779715270e3702a05c58128155bbe99c96eea107420ca5883cd03c14ce6b939339279e40247e4972d8b265c6622b91f090af215ca4e5339883211a4b8c9338ae574c1c3f35339a67242348045673ace64cc299cd72b0b6e106423483d126715cae2db84691cb6593e9cb964f0e9d47b68f695c6ae53105c95a5727883611a4b8cc3d12d1716dc99c530787a24c1a9e7d3cf211a3da49e7908d1e464f3c846968b04225c646f357258942513ab45d3cf0422421cb928f132d163d6ab92c3f72c263f22b45cfc90ed2375a9e7d3cf2d16396ab8bd0a507dd5a2e9e783f704225c5cb09968aae2f4f3c1fb82111f92402489184152d154c069808752a79f5c5cb92841708d24f3c7105725ae2e4e1cb91c4172e3f15cc770571784225c5cb8f8d6b1c225c6620d805b08d25c62b8fce212e2f0844b8f97171b824cac6f357218ba61a7c28d532b8b260154b048457189a4caab8fcf691e8a331c661971d80aa115c99553cfa79e3842b8cd1890e961fa49985717883611a49a6550d82e6543496d5715842235aab84c5550c061202b83c41b1f915bf620c922aadeb1ccc3a39188addf08446eb4239801a08e2b74c2fb04195b3eae687ff2d395b16194835cad870c647d956bd809210bc4de56adab9a1d3ab55c41529a95a7e1ea804913b959ce8be87e4aba705cc2369459013a003c3a787510fbe574c3f3852b0bb65222b24c42f12a9589621893bcac071e0c4094ad586322b52ae8cd4323e532d665a8cb105cd572e20b8ff6aa5b011cb83550d8ef6203429554ad879e573473153018f9e0fa295cd6251cb5387e2a885431c3d4ad62a893a4a3d3) (ReplayFast.packedGroup 6 0x4b6c821919ca81b10aca67540382fa273c82092fca3fb12cc8af45f38be607fcb7751dfa5664b24404800123bd15c62b891fc92df25bc4dd53ff82ee150c28a87ff10121e6c823878b0fd602cc0d2827929154f962b489f72d694f262ba90a4a70b16042e6521f87aa005400f921ea0f3091c11e879d073241e29b3c75d0fae1f9cb7993f2a127058484953578f061f8a9a4d4f928214ce68239494a63b158c8c05317a9b61f9c3a8879ca4db1acc9b846838ae21a0c8fe52278c0e118c240518980c602fa2bec1fb0afa16aa8a0c17125f9266e1e79397133630b6b989276967f0bbc06a82b096732e0c5bf86f316dd2c4e5898b3f166e0cbc59c4b3f86720ccc59f4c0fa282303c60086f91859303e37b870f181d450638587090de23012898c05105720792087c10d021e02e2872c6e91545430e6ee8ac28aff16fc2bf509589e24f22838d07f070a02e2835c52d089d354e0ad831c9a731564a7a4a1f8836287a68bc49b022a0342688c43f2a2129865338a6104f2297a3cec23d01411e0e3c1879d226133e69b3954e99db0df41bb869c99d71adc1ad4ce580de103a670c5990bd9322e16c82cd0442322a152c7a1054a33d2554c2a3055225824a5d4270c0e1f9c9918797000b0014831491388ca2492469c04520d50a9669f88d31552339467087a11a7e234c489823f1296244c01f8473054a017418c90751522090ca634ce18f4234fc469894b1226270e108805c92972aa46728913082a020423994032dc608444e1973f25d608fc649894b19552aa6489803f01020a9415183b506b62aa434f809d0eaa1e6cb648d4c996b1c2c4bc4913a11a31c2469c8d312260b641668221191631c2489c8d305b20b5c16682db1896234c66a841d196a0b641668221054e244a65ac03f0b0256ba658c2d9059a0884153c2a7054601440f14c9f88b64252645c2a7054601340ee4c87a6764b8a642c15f24e5316e11e824e974f0164a70495b81320a9c15483d729c9234e02388d2929749b469848d39a7e234c8468cd518e2324cb07823d111d234e69f908d01020a8c15488d3027a03d40ae8cd518b631c401f8ce5048a41d2489c5731955234e69f908d11a631c46558913270a1d3c823904f1a11244e1228cd491a7321416c80ab05ae098c84683cf01020b6c15191af1296321c21492eb0296256c0cb88d301aa244c4cd8ba6990f091464f494ba35e10a44a54c85815611ccb718cd5048a4bac9f24c818422020a62fca9315160cd45604aa9854a0a8c6454a8195222a241968a9894370b6416682a718bd1e8602a8a1b1a7d155655485df156111d604c969e810334fc0408cb114f1020604086091a9a02043038d4708ea16f42aa84610bfa1b4469845558aaa1d443f38cc32662020423a841519622a042de93490e3a17f22aaccb51962028223accb11986020412184750d3e32042aa956b21ca1e82640cc8508ea1acc34f8cb11986321c640855120e2028223accb51962028423a8c850102090c65882a505461d5c3d18287071a0d6a23accb1190e11d467087e70ea202846384475810209bc16c82d704c602646588c8708be11d46388d0907ae01bc4ee8ca519ea0144b704ce19986154423e808104de0b6416b8263013232c46438c7101421d543cd8ce1194a33d4a01973f19564bacae78d3099c3026423982d905ae0b3416d96e31a1233d420d969f189532160408cc319ca0e446424cb780b2525262dc23d0476316a658ccb1196b321c6384cb1847a0202652c0551435328e20e90c2990f423469f40a9808602a2642c26f05ae0b341e182a5228124f61c8893c95032a046428a7104f229e2642c27504e62a7a540ca6b150209fc5414c5f854608840ee4c57958e25dc5464a4f88364622526ca87151e0cd45514081810234fa441c4b3289d2166643809c8c5f411c42c4623882e0172040ccc30102335416b82db0c5e063c3118c57190a05c423282a5110622045278a2902ca5cfc62f8a4d25fa08a498b4c858c46315c0b8846505ae0b6c0c782a5186a220c52790270ec6293411487e28c47188c2328c85190f0004001929a990b027461cc74f208e410c12946238aa2321c6428ca50942188c0b48ca32e7a30e2651c551054a0a8c83b87550f121e6c28b869f06b60e340d3811f2c8a014c6514ca58a2a20243ac90770f2a30e2311c2d905ae0b3431182a3055203f49ab80531872328e43c8c88990f034c06289bb02ca1d3c3aa90430f36528428b8c870d3e571264cc7050349322e359835a98b308fc1274abba63a1d3a50dc2a70546164c0f2462f8102330c9dd8a1b157631643b5862f014e012c99a8c848c5f154401d845b012e4e9c2509335190a012c0b09645190e047c651862f0fce1fa43bd874b2942001ca04462f8aa218b4314861d0c5e4e74a148c8b08c64a5464c4ca3888a277402b940d0b024d4262ccc3918a31194627d52718831f9c3f2877b208e094a55dca1b07ba2aea50dd3bb08b6025c16c82db143630e461e846507aa013c4ee805700ea053cb9d8c3a9437286c20a93bb192615442328c4102e2409c3ae87610ef61e248298ca30096029c0b08ce1063252a2620c45b012e0b6416d83d5009e513c4ee84a100ea053c9448caa95774eeca014a1ba776286c64493351879286e50d84651925286e9dd8abb1872013c04b83d513ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2ade0d8815114af086c882905487570c0c1608141075514965618ab70a4a295aa8bcd6b083a396a896d41716b73e947a28ae71d5926e633286670e4d0eae18182c1028a0eac4dc4b4796b60cdc5a48b25168e2be25adcaf5161a2c7c5a3c1eb15e52ce63528fb2964f2e045c286f117112bf659c8afd0e061bac5ba4afd970a1c245b949b98606545ca15837906fa20b4160891901de09bc1b58afd21ce425c9398883088217f44dc8b65297207843b8840b09c65b0cbbf902295fb0c0c1b5942b06fa20b448c838d023e2bf45a38b2706323cf471d911b1b6d2d1e5a38b490de22d325abce212f1a3cf2593c5410aa644b4bbf4afd9eda37ac737911b0a821544247900c93732d5c57e8b2716b22d6c0f586f11371545ea158379105a2464a8f81d707ea4734a0b978e87572464181951f071a0a8c1d5951704365c1c164551787560c0c16089192a3e0e34a8b81452e0f331c33282e50cd6047c62584ff0a82446c6a1927318e9545e18182c101c2246407782a32f2242424dccb5915fa545c4dc96e896cb584c5b297071f7d5e460e5829303c207f443f92ac95cf0c640b88ae6af1f3e94722978d863208fc588578ba31616a2bc4c53d15d23ec2b1fc66706fa5a1a105c2fb2c7e082abc3c3790cd207fcb4357858c2a5e0e0a082c080eb0c0c0a880e109f210ccb50848d088601d21fac21b060605440708213039e07541ea83f507e6108422184f900eb00cc03a960d220e2e348628192af030b0430d80d0aeff2d0c5a486f316992de65bc8b45066e2c625b6c1fb16d95df602e8eac96db0804aa04b65ac263702579d6e90c6a26e43374aeb8ba2165a574cae915d62d942928b7495d7148c2908b6c95d32bac574851f15e51ee603680b886830d043dc80a0aef7291c51e851114715de6084893b85f624eaaa0c0ef2a815c9620a9724a88700ec23792b10ae602743a9874b0e9e411ca215777829610bc049517780d2052c8bb57758a865d729eac14b00d210a49ea57738b8a113a966d2cd2ac705dc23285510eba1f9c40680b32ac6536abb8d5cf10121e2c0d1576f8b62174abb6c7632a7959ae8249284a4b700fc92d9284a83f11aca0f96e1097611248e345d98bb251b29a5c45f0076106402d860d26961f9c3f287e90f9a1f543a583e5273601fc251810705f259ac25e576b80ba38ea92ec03b24ba431abb4c5bd01760974ba588cb220e17f407485ca81ff017c23580fea237446c83b52f182ee4bc2bb3c4650f961f3c82387d50fd25d9697e941f0a4211f2bb1c51107c515e62bc80328ce319d452246378c6e19c21b9c5e30de20dcc33888670d955d8634986dca43f42bc210921f00e65bbc8d4543f896650fabafc3cf2b995d7625393d2a64f15149e9506d83e609aa427c09920d91326215848a843f15449939330842f052c8d0821f042e13240c481832b22596442744c9a342052cb3e81c121ee0ea404684c9109d5d6e2189466aeb354e43e5575786323e9279dc62b0c4a143a745cf3b1d1521be41d886eaeab0c647db52a587aa4bfc952575186322be2694c45f007e0274aaa92771a521d444229750aea74bf499d860caea31f9c306574f83060624b1b51d1806e47449e3574d8b7a4902ba4c5fd0bf207fc2d5574788ae54c2ba2c4bb25e711bc9795741aa665cfe3a79076aba7152c01f95d2aceb2174b9b525380be59d2820d25320825062b01c9cf2c0614a2113c737044e10eaa66c4510856456a901c05b26954726224924e98671154a664845908a1d3a5e4c4a72a992f16049808f00ce04ea130c261017d2e3e0b789ce971b0a8c18082e6967b0e1c9014b378e2624023d7c7af06660cfc5a547af966e0cdc59e463b8c761ebc9f74b8b97162f145c68525179d2e2e5e48b8b0a3e2e3a5e4c5210a462f225f2c32f067a0ce45f24c07981e30346038c331815104603484230092472404784dd2abe1042b3ad52b26764a12b0cc049084601a4048511382e6444a919c56924653dce11f8f72981b1b0460652ef92b64bbab09d6752c2557d601c96189ecf15447b34b3fabe657d21cfc363073d15fe2c5857e8c8f191c59f53b388ea4eca0e4c5b903911f1e17d87c69a4b0a94692510988d64422419c46d106555660ae955886370a7418d45f188da17c2985c05126155cf6349844e99cf339c60c57318aca121a979d2f3295e1d3c9b556f588b2053ab71c42912a94cf62328059267a50a2b70c05f0da203fe2fe85f90486166407f56c98ac244f2005c46f208e1cd40059284ad3f02ec9c591f2a2274b6c2a58123222548ce1df9232ac971054206514f884a515a42cc47102e2453c3a7885887171b6c1d4838a9ee708f47b9564587825a52825c4172095571e8468c80900b0f9c40285168aff07342d1857eab5f056c8e6556b8842448a91fd03d00de48fa9a7d03d01764d3a9a5c45f08364d2aaabc93104c554b62fc893122a953e626b942ea9cb15949b654d58832493a8fec05323f95036228940ca5e311c4978521980924862a67c04124f146d600c91b4a98f3de40be8e948037008c00d808ea92b41c413250e586f20e140e04c0d981a301c61990e4981b1bc437c86eb181930ce38586f50e0230ca980c28d060e596a5e9cbb717a61bbc5ea51e1807e4c0405143e9807e47841f45459886254928fec42b23f905860b09272a823) (q (ReplayFast.packedGroup 6 0x58c416830305ba0f0c0d683c5036206dca8f8a470e2e28f41d585e283eb0c0c03a816305ba0f0c327978282c701d419b88f3068207d443381632a3e0eae51c863914890d06390834083eb01d419b887110de219c0b181f506f658fc4168a3d0c660eac5194871836e1c8c1e4486f90ce058c52245e3946618cc52283ab8a4a292219bc86702c60eacb1f8075105a0cdc2c08a5512162bbc43881b7079217343738af10bc63dcc71945e396462c742f1891f10de182a438d51f1302242c438851115e32d2c1118b2095df0cdc52a823b15dd1496379852495df219c0b18a2c95cf291c52486e914892ae659a8b310de62ca252dc271145529562c085cd1f650d060a083c8866f219c0b183ab00ea20b419b8f7114b6075c1a08a551619296e5a28b2b04462c621a0c23d1c750cde4338163105a0c0c5bc8659058205040eb886702c607d41bd963f00ea0e3415583c9066e1c94274853d15d2398c7c9824106320d0219bc0750792547c416886702c626041d5890912160cdc5c28b0912062c8219bc6e7168e0cdc52acaf504ee2c7219bc33704e22be2485cb2516660cdc58649098c7218fc5c241638362058a481c2712f1923ee17d941490cf219c9bb91cc90cf01d443383c90362547c51c83c9036206dc51e8511148d23e65c28af116122dacbbc8b6291d3505c7ec4871968621c45b94867854607d417089f72f32473239ecfb3047638ca336c5470a863cc2319ca3d1452148c52445258cde219c4c743f5887e14ea1f5c52507d6296c28f8a54812b02547db43eb8a42148c55c41f5860601d40fa43ab80ea0c0c1bc81f587865e14b4340878172098a03ac3ab2f3601d421f873d09ce07d40ca853907ea0de4043963f2d0e03865748d32810f5e6c1fa91cd06f201d421f83ab09ce1cf407081f5032a14e404384fd087a110c20a830305ca07e49c895410cda0fac47983c1216a2bf431943f587ea084c14943f587ea0a4a336c3032a8200cc023815083eb021c83f979b06f209548e688e8810f0eac27e84e70e7a01d421f979b105a0a8c04391cd03ea01b4b1f853703fa441c5749789048623ac3368c4911e300dc477c23f20e907f60d690bc83eb01d422081f506f207f447593e904d907d61d5979b03ea13f4137951f2e0d23ae1bc81fd2d0d07d60fa83f580ea10fc1d584e70e7a58fc29b979b239a0a3420a882d2a3e075c474837b0752583457483f511d62d6a474c075087e0eac273873d2c7e14dcbcd88e9035a064a070c30301c25e020cac1ad032923ae02e8e6290e30cdc58b481b80e634323fbcfdd138639ba319cae90a7a39a402e8fd681df2c9c37e86e9170501d631983ab09f20514246807507ae0f54219407581de4b94319814101c206541d584f9091a026403a814509ce547c5b692ad2f2519b6636831921225dfc73440ef8c6601d4a8f826f2f361fdc41683ab082a47340a088eb1036139c27c866d06f218cc07080ef2f364734181887111d358fc5c5978890e30de4172887d272119b6a8f826f2f361fdc41683ab082a4734319814100ea23ac40d84e709f219b44749541039621c4b1f978915d214f411f8e6291d70a340eb80bf230a5e7203ac633028a0504077979b239a0eac20a882d2a3e008c475828d03ae084c8c28b572f1e01d403781952ed6017457348eb8c6605140a083ab09ce13e43fb866d01de5e6c8e682ab11d60de40fe942b2e1a58fc393869f11de02dc0ca48efacfa5e245748c4918da00dc1a248ebaa3e5e6c3fb866d04de5c1a40dc8eb11f6206c31c9787287207b4481487195ea2c54a1b8b0c90d70ea4b43481b91e223aca1b88fa8fef18ccbcd83ab105a547c27c84e7028213f45b88b6916c22d24438963f170e147c3fb860f0c862ddc0eb8b1f160e206ca1596870dce19a44c78b7f16f621b42ef81ed1056167a40dcb4906f2088c59847f7af360eac27e84f909ce21c4b1f882d16921fdc1bd83192f111fde416979b075613f45a488712c7e2e1c34384f916e2139c5b4851f053a547c5b084910cc6242c484814101c250acb4386e70cd2263c5bd886b10da206c3fb856f2a422ddc57792ad03ae065405b829290e320b4bcd83ab09fa2d2448589092a3e2d842738b6909f22dc40a082dd039650acaa086e700da065457795210a421fec438898f170e1c5c2888b848c675e6c8e683ab04de20b4a8f830305460b0447986150c3618cc30b864f18d25e7c27c815107520f0409c82c903d223bc47c8b850a222dc247cd43915f22c2457a8b01066e1bfc7db48ef96ba2d8457f8b630dfe2bca474c8f9121223a4a1b88eeaf3f0eacbcd882d0296084420a81952f3b2d6cbb5805d15ce2d5abcdc1b12f3303ac0b34b6d854657cc0378b6d08255e5e7108e5b1cc6494c7285795842237f44e18eacaf2746142195791839607825b6cb6d21211cf627c83ab87561cf443e578d83d650e2b83ca2b147228bc522943783d65ba417d8639286d5b0e9e78d9a95cf2b9c6fe4b8bac7e5a1c335967d1a6631d411f8b8aa25b3e946db841d2ed52ade5168a33066e291a4c0cb1516820cdc5b143ab87561964416951f06060afc4c08ab72d8606dc89656c385460c0ca8f882d0756185432a864f0cb20afcb6183a92d0e0b241e08ab70c2e5c1c2e68afd20455c1e36f825705255b0e55b8981225b054410881952259) (ReplayFast.packedGroup 6 0x58ca323c64106760ab2162c64711b60b1258dc50d0a6d2c661ab895e96171c5c1a983c49613193ca80411b82364fea581c10b00cd2bde083812a95eb041c24880d5097e2384095434f869e1f22578d76112021742577c4630c06556a574c0f701f60ae40b44ab98f42296e47c8cf4931f1064a3649658b6e11a43f149178246031494e48f9875623e4481c5592a8634fa47dc41500b923e647c8cd50c5a0b6447d8415084a16ac4818d3f1a620174ba58d4712135d7cb9f4903a12e31c247dd04d1a7d23e6430974291d3493c3a748d388625bc2430c79519a9216e25091de9077158424644c988a21322408c54328c11f1e36890f88f3f156c6b9468189e213ac398466da58a5c9494443a785b20b341d341eb80b207aa32ec265220d13d62a38528813f00dc27a809e8b1f092c238879e89eb4574b4844ef883a52aa1f5c2a30552234a1d5c2a51a3d0e9e110963a86df086cbbb436d82be465a115c24303d7411ca0240f1806e4c8a077c58f254901d62a785531e81019e03a835100ce0c0c042815101e203bc577408580ea03bc04284dd15e1021604281d700ea06b427a8351068e0d4c5238a45146628ac51d8a29145a18d432e82fb053a04241b686731206212451787412f0e07b452041958c6a50e2070c6ff0ce9019e0a5807506a20d4c077806709e65dea033c08500ce076c0eb808e814b19b47994067860601d400983a701de0d44151806700c6416cb1f81950cd659f40704013860601d415c808503b60dbc07784f506a20d1c1a982a3014a137427981eb011e065403380692c7e14f4574801307460fac5e24013a39a0f2c1bc820b1f3a3e0c7178eed1d363cccbbf8ab9007a08ac009420b945e296c516417b87b20f5425c40a580ea0d44052830300ea02140ed836f01de13d41a882a302f60de41e5820b082a10bc3fb8a45147a1c24521420b89fe19ac5e2417b80ea0dbc03b80ef09ea0d441a9817a83d7084459383ca82f728bc5158a470756291451e8a2d04e207ac37f820a81df02140eb80ef00ea0d4427a8a4481df13d403a835109de0d1c1a9832b121203bc5848af9160a1bf44b2883a81df01d41a9835109ea13bc484830302f6218447d83470d022d2c5c087c701de2e24a8c885b10911f1e0db83790796138c3e390b50a3a23e2340c2fb00ea0d4c1a884f5036e13bc484830302f60de41e5834706561a04b1f84e30f8e42d40f4851d10221bf45af8b67122e2bb2408c2fb04de5464428879304191a0648480ef2a321a0442588111075218603a8351131e2bdc03a835306a22ccc1a38b250d0a13d45988635036e05ec195830310c2212c40888e904de0f2c1be8b350dd21a9a474c07506a213d45988353166618d443088510f260bec0bd820d06a60d4459981e903da58fc5968b350cd21ba44749686931f23ec03a8351068e263a484c9090c6a2d8a4c7c223146523ee03a83511459218617d86728f8f14c40fe436f83ae02120bdc07506560d4437383b7074e0d4c1a384f509de1c7434087c716fe2c745c18b810d0a05ec4248b2882f70dbc32e829d13d2088c4c786c7165e14742eb81fd04ca2bb40f481f302f62c1417d87408f8f01d41958353068e0d4427a84ef0dce1c7434087c7163e2c8459186350d0a0dbc430884913d21b1c48f85df161a5e1c58d48618cde2c7a3e3c7c700ea0cac1a9834706a213d427786e70e3a1a0441d8b8516c62e24484916d10b71a1c1b789e904461b1c59985df2f0e2df241dc6850d4e242431a8b608f8f01d41958353068e0d4427a84ef0dce1c74340886110c6213441d885b15ea23ec3e3822316625e1c58148fb80ea1b9c27784f506a20d4c5c288fb16c52c0e13e87c716f62e1c2ef860a95eb2c7c3e38b2090b7216c4f482a3060601d41958353068e0d4427a84ef0dce0e9c38e868116162c0c5918af506de4dfc81d85df16352c2e5848b8920760dbc34386c70bbe2df2581c85b13d201d41958353068e0d4427a84ef0dce1c743408b2b16162c641b7937f2f0e177c5814b2b90b627a4151830300ea0cac1a9834706a213d427786e7074e1c74340903b16562dec5c3836f0bbe4dfa595c861109a2ca631a866e8d032d2c5a68b4116921a0448489650d4d2c661118af689eb13ec03a84f501e22bc2416c37d0dc113d604284fd00ea0c0c27a882d02a12c061be871b0795219e0209183094e5b52416c1db03ae19941518bc5074e243a27acb0100e90cde34a9068810b20b427a882d01e2128419b807506a20d4c181811f239a02140a884ef07720aac5238a45147a1bfc79580dd1ce5021603a8351105a03c4279886710fa472c43f808490e3011c4384aff887e0dec1be853e91d30e8c7ce40a58086029206ec03d01b920b603a8303163206dc416807506a22bfc19b948511d12c9e1bd837923112c66578807496030ee44874aff80ea0d441a984f92ef52bce0418f7c95e30d44577c3532ef5295622584450065242e95c8e4490e30854bc84085808e0214933486f82fa43b2433c047220a023a1f5c6650cd60fac69d834186822912416c2b902a118ce17291648bc7151cbb84341947a1bfc52340dd937649bc06e433780ea0d4c2e641f5883a57a20b1c8b9112a09dc4444075860601d40b182dd078606c4a8f8a39060601d40b182dd078606c40db81f50a2228f20fac1f500ea))) (q (ReplayFast.packedGroup 6 0x98420a8051009a164c2c08b6924e233dc5e14c3b80a201342c9869f0b02384461d8e449def1184b6e4e099e3215147884df3a6ee232c2fc426184c2014402680350b261a7c2c08c358a8230d42a09460986b384472284a728d6460a130c051009a164c2c08261186930ee2538c3a986b30d42478e5a986b123c61a4c459cb630d678992711f9109861308051008e013401a80150b2616041528df3186a31146458e091c22391473684a7083a118c2aa93989c13322c2398e091dfa3f6c4dd87510fce423c7df8b65143e4d9ca138f451d5a4d547bd4e09883a49da6f9c69f191632d665a8e111c8a398c25391830a8651aa65accb510223f4265ac41d24e20f9cac28f1a991735ac6e092711b1d311613085c7186a17e261dd3af230530d63348bc3803a005c2e385c9089e4e3c5acc50b29212cf6286949096773dfc1228eb089ff199427f4b379f6e09047ce4b23a4ee3efa535d77d1d391a3e272849e8a6729e452e827714d510d61c98bb684c3164c2c0853304c210540238435187a322c55c443580a2011c02688f9191630d45ac8c3a84c314cc20a868b0cce076c028804d003a00d400b80150b16164c2e385c90ca21604a48949b166e113c3478495086a45545918389070e098402881d905221054023859316762cf46bc8d871b7e49bc6d44b3d9d5a3f448208efc96770144023804d006a171c2e4858124ee0f9c3e587d1208e1e6c92a84a71ab637cca0c8e0e886b1a7c35987150e2e05ac81b8b131f6210d471b8811091a3eba21ac3cf24ee382421a880516e646cc8db84a7045214845e14b3780a2013448092010d661c5c0b58b131f4a49dc71d453383b601440ec804d0b2616042998b3b0d661c5c59b8b3d24020a440b58b131f4a38ec77b8f7116b308f44ca4b3796761c542e4848707562cec38a85c9090e14cc345866703b6011c2c585930b8e1944a488b372a3e2d9259dc5330d16199c0ed858b0b8e172432886e105ae5244a908b368a67011c026801d002e00542c585930b8e1724328858120d62cec36d86d126da113ca808533054a318c678840d188a23e4b0994329677171c2e4801d002e1a2c3338b3b04d20b5c5b5949096771b5438b86b30b8e172400e801720d6014402685930b022cecb5381db00a201340b58b1296773e9471d92711ded2cde028804d16b22cdc48092010dce1acc38b8b3a96b332d437386b30da61c4caf44b3b82d62d645898979167557a63e48a8915222ab4539833312f132d634595010eea20b4167899715122a445568a9914e62aac1998cb4aa5f0b742d58930aa430e1c16e801d002e10545b58af12a3e16ac2fd551f802e00542068499252954069b7801d002e526e3338337089d322e03b826f191631c467a9433847a49725b4ccab18e215cc67a468f8cd61a3c5b450f9a1f2115c1f8457987b615e22bdc5ab0b5a15ec36d85fca2db01a410085aa95ef59ac4dd49e5879e1f8a47fc30d22d91af617b863713ca50ca339c6910d790bf617e88ff0ce51dbe1bd8379220d19ce31c86728953124457b876f095151ce3908b24a487490c295434f87020d3aa1cc569121d50de0d890f2a8670d941ce542baaf21732358c42f0d61505e9458412a54f4a9c05f54158262019a9fdc66903fe0b9a9d8c90b2f2d4dfe21284c7211e01cc9bf96b302720c2c283537f83120df429e53778bf207fc2fe4c1d88ae164c2e74bf397fa30741988bf2a6bf1b448e384e50e5d4b9622b83eea58b15f42d583db00654a9623285512ac64f2c2ee85db253b02cc944d16f0a55428617382c9214207ec0ee4c4188ca3104240509387a632020fec10d03f9183e22c90928b0f1d6c9f345858b0a183c2c3526f848a4f82933c2451ef548ee218848ea3d70cd458751cb8092457a8e4c04722ed47163359658a34b10fc24446598a86118412e86590a5605bc05f805707fe4ca4a9f4659901e19624b0d491019a25828cbc6b30572526a8b6c1f311b5309e0c381bc977b11945de4c25984a309c3808bfe881719ac334840aa2cb0c341878506a22f171c2e4844ea1f34bfcba6509185fe0c1c0f15075888e10f47d6cf730ba118ee178863a9f071aa435790f49ee71ab435a90f49ae719541604d3b818a129c90887cb0fa2410c35f879b276134ce22f841b266120162e885cf0d3e160440245eb83de17ac40b4d0daed63e92636c57f247618c2057c465015d31263e9874d0f96411cb894803894e0f3c28a87ff10061cd43e785b123d6460a5c5d0d70f664d7c28b4b898ab2550a5c3d1c71f6d085e2ae821694af150ca1946598fd654fa00dc21b14ae006c04981dd0cb224625c2c7cb23922dda5c0c7511f592df629582430d8217f25bdc05908ca00ec20e952e96f30cf428b4b77882e1f2c3e793d90fd215043064b73a232445c8c14b6d8936104a5b5c50b089d2da624c949096cf10ac8914b63948609fc51a46838c7a1a0a5b0d07103252d7e229906696bb00ec8d293e696b70b3c1354b4d80e616942074b49885e51ca5a3d12108f52d16a1392ed2a9d2d0eb42947c968301a4214905490cf0aac4334b3583260e242ff8b338bfa15ec2d54b3188a6550c12e93812ed1001611e800528f92cb601f93a696571ab43184b29a0fe01ac149960d05912c9e5158a43050228d2592c30b06d52c8e1be9154963f0e148e248db870a) (q (ReplayFast.packedGroup 6 0x283a509ca1f0df21c145094a1f94121bbc50249a5934a1bc44ce493d927a268437e899c927b1c2c3828a0a8fef22f437e88c0863b0f547ee91831cde1fdc18e8447087a3db46a68d5120463eb449e47f79a521fdc666831d201a3db450f8dea9a5334a421e848a9a530f5c66696db088e10f41ed83d5004a10cc811805d0ba241fc8388b31117209a4817937e99ff05dc93e4ccd8fee333467f80252e0933fe66684311f3a33fc7ce9255003a009459b8ed321c2432c046808f1aa2353447f4b37847a00fc59b4cffa4aa33341ea801d19fe3404b1293ae966f0914935493d966e24f2666d00d23060c748358e271eae0f547a58ccd0102111c21e85731dce34a493b90931d2541ae806831d23060f5400e802f20d6392c9de8551273a385c3f3814521ae14542508ae8a0d740349c3906aa12716042e79092927b3e7418e8fb7079224f2a35c031003a009401788aca867195c45453bd9c4e5ca473053b1a19a4a1c0ce89cea75f483c75953238c0e4c8a9bfd26f20494c0e82387d52de5496e02f925a8b5f07dc2d7526f916a177c4625255a30639ba803d2e9200d4776062846b00be4a6a8d9c32d1f6d460e21e935c988315446204f57863a0f541eb8f57082e3d2a875c8a111820cec44c4dd3882e34a23fbc3d71ff10c76835843d26ba43ac6e9831d1f3a437c1ea87f7230543ae86f900c9ba7437c1ea83d721d6374c7e2841b1b8d43ae00e802523b9354e1ea83d71a750c7686f83d507ae43ac18e8d3b96ca57f218ed0df087a0f5c835900d1cde3fe418e8d53082e057c69d8f26a1d70f547ee90df07aa0f5c87580772db257f28c1c3d507ae374cafe50eb9bd60f6c1eb90df003a00948f387451a9a3fe46a8803f21d609bc223843d0bf6090c81192611da649ac59b8f7326e143ae80688b90c0e409286fc5672a86408a835c3d51fb93e8683785189a773edc671c0411a75313e328859698770264286977281df115c0774b7384a24fda5aac6031f3d26a65aa832d06762d2a40cc819024d0c5618a8e630b2639141e7858107a638448c187cb1352573473684a70fa21e6c5b9937108a6396c2a190cc96e71a7c35985130a8a39ba18acc7518e216042c983d313520c54a48850b1c2239145b9816f098614e42a08c359f42460a5b9c5810b260f4c70891b71c890c567228e110b821ab418a91830f961f4435f879b16e6398c286869d0d9e1b5c7378e6d0b6e129c02083cf18ea31c406290cd01b61cd42a085530a9e0aac2348e211cb60d6c9bf8e5096e71704baf8e6d16e61a7421f937096e71b34737854521990c567088e45062a2dca4d4c3d31c22164c7228581135238ea4d5c6cd0d3926a618c8b72931b0c6447a485788a643aa23dc0510572057442b43d398ea164c7228c710b020f4c6b5803b08f638844d589a91cb60f9cab787cf1cc61fa40c594910a1a549c4c693311a6637f42318e511cda131c36b93190a6e09742ad8e310c1239ba4d4c9a91cde1594aa149a993520f4c6b584531356164c722803b186a171c2c988051c8930d622989ab0b2639141e98d6b00760f3c2c083e70f9612342ac8e632b9a4dc47364b6988a64b724d5c3d31ad6164c72295170832114c96e8e50935311ec2a98e209187128428a45d5aaf2175223dc5931c8a31d40a083d31ad600ec638858108f639bc4d488c307ce38c43e587d120861e6c4d584a1095a52445b486ad2bf52da671d86a50a3126ae02889ab01ee03e406082b9294238ea4d5c15d1c761a9443485171cc6153cab68e5a935335aca8b841908a6159ca378e509187164c722847b1cde0f4c6b5803b0b0226a4731956d1cb6153c30488c29353166c64a8e5a88f711ec73183d31ad6164c72285690b02166caa18e5a8b3700ec20e958688f7465c2b48c7518e216440c592592922143435486cf0d3a1cb41d6909c87a731d4638859108f6062c9759259292239442868c3507a61574a2c92631cb637f422f859b0a9e39bc4d48e312dc239b442f933b284d26a610d8ce28b37498c6fe94f328350f4e6388c7508f630d40c594910a1a164492c85931c8a38841e98e5b08a610c42ac945d1cde154c4d489ab089d0f4e9758e510b020f4c6fe846b189e38821e9ce210a1a19fc9758e510a3a31d46398c6f18e20f4c72d845f273a1f9c3f2877b0f9a1f541f383e30002000c1fe83ff0976054c0b781090a7e417c36b859b1cd911ee63a85931c8a31c42c08e63186a2da461d84a107c61f3c3f4847b1c420f4ca958e5a88f708447188e6318ea31c4ad9945924c210a472d8e6d08ee150c303847a98772da40318e63186a164c7228c7518e230ec8a5966103ae0854a4b907105cd30ee63a8c710b0238841e98e5b2ade000c23093312ca61f9a5b4ce63028a37f4835945908622da47108e5100be024c0eb8c3a96d310c45b4506b9bfa398c0a2859320d6396c2c98e450a8645e4728817d2ea541ae9d88cb580d210a49474c358b2630d4975890b08a65bfa61ac593186a51648bc890a986b398c20a814500a2388461a81d7196a37f461d8057251d32d620a8c7518e24ef261dc54700a24a143ae90d70ef6437c9554c35882a52fa5e1d303214d2da6034895484c330ec13080510b2616045b494351df92da661d826100a2011c02680350b26172434f858116d24f746e08cb51f9230d42464b699876) (ReplayFast.packedGroup 6 0xbb4373920113da22720bfc85107aa228445c827912d60bb433383db07b205fa052c85107aa225445088b904f225ac46082ed0cce0f6c1ec80a502ff1b3c318855b05da00c400e8025005e1cc4456864d13b5029644a88a1117209e4176802520fe21442238031003a00bc052856b02fe22b41b185fb116a17847c885431f2d05fe2b482ec814b3a344e888511e6600c400e8025005e3cc40bf80a5115905fe1eb8f2f07aa3cb420b88a52ece1b9c2a0871909d613e4ba988bd115221ec0bf921110a527e6169944c85e30bc4a1293ee93eb0f641eb811909a927ce018801d004a00bc45088ad034221ea4f8c447087a0f6c1ea864b15d5275e1ea83d713ad27b619892748ad715acb5049e7867e25e2428c8c105da21444efc9d11aa5214610d88509287086c6a94923803a00944a148519182248c42888bc9247007401289231aa6250e4a1808e90a30bb4373888904de18d4a8c88510f262224018801d07ae5ba40f081e903da232c45a49db8a2222a24ebc43313a31594b5048e585b623924e4cca52e39271601d943c937f18245aa49b787b22daa4d9c37d161525961e889648027021400943378cce0cda4d7c45b0ba52696034840c934310bca1f499d842236da4ccc45328dd264e01f83e692ff0c2c58049758c9251ca216c42d239525c61be966292d723e466742ed8d3e0bb20e3c419038d079e20b81e692c700dc884494fad725ad249cc03b288924de23596e09267181483c490780da4402472c2d32d99238e1e793468fef118cb8445e58cca17923cad5cb201517560a0965e87db195c1f643f98f2a2a5a1b1c3db07ae1d12176c31d0fee238c276829d061619942ea83630bbe0bb450583c705ae0df487a864b09ee26da176c8e309ee238c276829d06c6177c1eb890712662ac44db89c912ea55e448d84e109f624e44fe89db11ca0bb41fc49078baa0a74471830b160219942ef826f11f241d4276898b116622941ef88a891c70c74471890f12c61c0c4b548e38556241a37fc363118917562ea86fe853b0a7445046ff853a228445e831d0dfe2376a3581b510fd1ba61bb82ff068e0f121b1c36311820c7437488bc86c71b0418e836312fe13b44c9893311ba25c42ef83d709c213dc27d89d71366238c1ef82ef13e255e448d893707f227ea499c4ed0546253a46ec31d0dd625fc27689930bbe0f5c4b584e109ee13ec4e889af11ba26941779579123624cc4fa83f980f20fe457a4993938a1bac4df497f92fe1bac37689de92ff281437b89e6929f19942238445003a00bc27d864f21ea1a741bb8347245203dc5844363853a0c744d086eb13310a76460831d13262674276829d063a1c142ef89a513d90a7618e870507b60f641eb95790c96246c27d8a13137e24cc46e89f509c242a431f82f30cc207b44e8897f020e0a741b183310e821e944a7890f12d526de4db89f307be27224f6c4f7135d26964f683df137d26764ce831c9327264c502870f13cd264e382870713bd262e1ed83d51315241e018801d120e07924c5c64b0b2d1756018801d0baa243c0f249158c9224524acd4a71ef924f61a99072926b111c496c3792e15248e21e96a1119313dc24545df8bbe0f547ec42bb87b60f54018801d0b2e0aec0ee45df87aa33d467b8923119208142ef892d20ea0f22496c43d2a220f5400e802507ae24ae8f38d3a924f0c647d7492391423d2c2ef831d07aa33dc67a8f7b1ee60e4c7d24269871209a246fcb3b04a2091c74a48d1854a33c2464c31d13262324468838d06160c1c4d28935126d234618e893d140224cc4958705126d23264c989230bbe0f547bd8cf519ee0c74223801d005e3dcc7d28393134a18147ed85f90d16257c8e788c9125625644c5830d11be2342464c3d5003a00bc1838309124e24b446488df81f6237a4d2c933060e26624cec7011179264e4918f4b063a177c1ea8f7b19ea33dc7b98fa50726265c6768999133a182430289a50e123f247ed868b132628244fc4ced87aa3e942ef8f7b063a111cb2d83c50bf60ddc7ed8605063225fa49ac6fd1269248e1ed83d70e8a16ac0ff892307aa177c012926720fe3ab2507c2d12111282622383db07ae54ba500c30f1a5127e62ac86e0930b199c34590f48c8f0bac32349539eea08f471f494389fa022a2efc943088e10f42ef85ce92870f5467a45df888e10f42e88943141e0f64a488ccd0bbd250e1ea8cf68bbf177c2eac031003a1752483d57903b9177e223843d063a33b42e8869107ae0f6c2d38a0f07aa241c4a185df2eae26124a1c9f90de227f22efc3d50bbe3f6a483c31d1286111c21e85d10d222804504897f0dea1bcc4cc89df0446254c1bc828d2b3248a44834e279fb609447564ced941e0c7422383d507ae4fa47138cf51eae3eb46f98ccd1dce278c49e8617105a0df46764fad887a419a7abca0f088e10f41ed83d705a216ac2fc8f4b199a419a7a5c447087a1742773c447087a43d434585d09c4f243c694830f2b3134a6223843d132e0dac32585ca99db15741e34ccd8d16271a507c3d519ee283a50fc13b227d283e1ea8cf520e9282e2238445061633b41e3493d927a2814500870113311fde3fb88b893c7282c4f189e70dfa277a505ca0f140a1c245054a0f8e061bfc5004947894225160a080fa9287251c4a186f1128926964d286f90e16)))) (q (q (ReplayFast.packedGroup 6 0x4554b9e86e0873b192c258948486e7064c953436988a210acb984365884a50ba1b1c0fd09e603d21a7c66b09fd0d2e0bb92a4863b150cba942fd88be183499483fe85f73fd47b48ecf202a494c80442f7aa7e0bcebaf87e485e307cc2fd42ed85a64472163c5511ea50b0e08382fc853b190432388650d4d0426125803f24d503562db964e814b3ebc20b8faa805f19e42fe402b866625da012c32f1ee10076015831d004a0424052801d005e0b0c45088b911320a7438580e9117a2214276864909f622a44c2887b01f60b5c06a819b26de157464e42c3814a0a8c32a8985053b00ac18e8109114222e437c88c480570094052844707b60f643738715053a00ac2cc85f905da0bdc17982a30caa0bc445c88c524de0da4161839d1a9218c434882c685871f0c426829d05860bb2178c2f105390bce01280a50e2a231414e82f111320a741b482ed05ee1b9ca818339111d0bb601280a50e3e22f2161c2f70dce19d2015c025014a1c5401588b482f70ce47b840e18cca2aca018c68b0c9247e2012c2ed2d42250c1ec80a5058619240bd831d0cca0f6c1378ab90d563e0c38988c502122284318867f06d21a4444e82fb11320c14018802f003a009445680e10cbe21cc466886d0f22222414b82f320620e84106888513e607a446d42c3806200bc00e8025115a0424450826f014a22f4386831d06962264151865505850d2e08488a1117a0bdc38680a527de215446690310fe2221444e834f10fd0bee1968fb285db0424450810902f60c74b5c80a507b60f541ec82f112d61aac7c182fb0caa19cc17642fb85e204240bd831d2d7202941ea896b1f0600c400e82fb1316079217dc2f102120c7405283d512d600c400e872f129226120bdc17b11610bc6447827f11710bb67b882c7911e0cbc44e42c3930a1cba15dc0d505e10a7608488a082f70424450870f1171042643f9183021242fc0524109835206c40cc80a506aa042445488dd10f6221445c94fb0ca605ec082889901a60bbc094877710aa0a7437386f7239e1a2c462429d814a0c749f78721117905fe85186c880570f6c1eb802b0b4d04260bf80a507b600c400e83d9004a00bc14e831d0576199c3458109115a22e416187090c62192445e41099172029415d80e9110a14bc455810906fa0a749b7851d0d16199c0bf83db07b20b0c3188649127622f2161c5df11f209f444742bb853a0c7405288c511721bc44ba88bc853b05fc0528031003a009401787170e461c8445c88c5115a22f417d863901c20dcc2928895113a0de41a540e181c20b0a0bfc0a507b60f54018801d004a00bc444829d12e205fc46288b924de0aec37387230e4222b445e86390cde212446c89e9058e22cc3288d471a923e0c2cb42c782fe22d40528971118a00942f58817112a0b1c146837920da1b2c07080b88577029418e86f112ba22f214ec889005624d414e8307014a111c1ed802507ae1c5c9b783cb268a19e4429429d888e0f6c1eb828d10a5058e20c816281c3147428f89f5115502961b28d5301c20a74052801d004a023c04589230a45038607082bb06a221fa15dc0e105fe214417683630ad60aea1b1c8770dfd0bb607082ff10a20f241e182df00ce111215dc0a501c2354c00e8025011604dc03341ef836e41820b1c4171b59038605280e1006200740f140e191820bb407080a503de007401289df01160c241b1885105760f0c1bc816286c70f5400e802507ae15ac49540e181c2029415dc447087a174415d40e181c2214428882ed06c62432288c4450a2221fa291c4f90e6114464288f7107ae43aca1b82dd126a3e6c465943706fa1442222c0a5087a0074012808b13ae122c6a94363863a0a744e989e28587148c442402b888e00740158025005e0f5c9bb92c50bf107be44488b905022282070c8c1014a0bb44e889231aa5029646082ed0dce02944f881d7117a223c4f38898814b0d944608447087a172c69281ef014a0d8c17686e707b60f6443d88a1116622d417a863d20562094405881f0e86212c43186470c6e226445e864f0cca18c4447867f2a350296223843d0b960d9405281f310a20f54070956901063df47ef910f1f95038646088b306c603820f7c365088e10f42e58d25014a21440f783790889038631e85d705da111c018801d004a00bc2fc88b50e361c7481588bd115a4bb440582c310960382288d26f117111160f98447004a021c88a93e911fd07be0128365088e10f42e58d25014a07bc33288ff017207cc42882631412099a0f7c365088e10f42e58d2511820bb405281f310a200943948667070e07ba1b2c8c113a20bb20f7c8ff010d029622380a50bfa05fc46088c5112a22e445a86eb123e21b4415884d2a3a22cc4f888bd27de075c44c40a591820bb4052871d0e3607ba111c24704a23a620f7d6a105da1b9c333802520fe11141ea8031003a00bc44a88b9115a22f431a836502fe088c45a86cf0bc207bc337884911b254742d088b30a2211e47688fdb16ee5d8a288c3db07b234ac318851128650d9622383db07ae214a111d201113a088c447417f87b60f5c2d740a591820bb4428844700620074012802f1142225445c8279014a05fc1b283630e3217ec45a96a1115a17847c8854b1f2d0d9644a88b904f20d9422383db07ae22f432688538e8a17ea326c2f70c6a) (q (ReplayFast.packedGroup 6 0x1d2c5278e11104239140928e6a910b090c88340658046019447581dc843f071c10f88b3038e087c84688951fb121de28685c5089d087e22f81c710ee221476785bd0b26448c903821f135d221643b81c70bae3b3c756888510434e743f4874b0fca1f543f387cd082e154402d8821007651d4aa783e700fe1294b214877a10e11cc43b8889ab8e237243bc1c70aa2175c22f847316ca4cc43f387e50fd21f343ea874b111221dc7ec88c51bcd2226846847305f7020c7ec417f9ef65ca477740818102117c0e3817f05f639ac7368dfd2246105444442fb810205fc0e38e6d1c8a37f4643939c82ff421c239817f211a3f6420b82fa82ff071c0bf88851fb222547674885a776071c2398d7d16ca31420bfc51d038e106c2a8817f1109049618a97188103071c2a88081024a11cc73693cf113b227471848c588e623140414125a10e049244ed72b244d04960e38473024a227446e95c7273a0bcc6ef489d838e15441e88d330fca573444e48cd807655ba44ec17f1fa104962398125211a22747ef41258aa2233469987e50faa553c3f4874b0fce435c2a892b32d3a18fc7ed803b0b4e04942cd45a78076106c22f932f03da169a466c17f1fa90206040845f07a2071c4668e6b1cda448c20a968a919b020472281c70102117c1e8939d0fce49147364081919a071c04088db11ba42346a18b491bcd23768468fd891b7421cb938fda919b071c2a884732b8e1474306817f0fce37a42db845f07a21eca0bfc60d0fd21d2c3f287d50fce1f3420b803b02fe51d41f384a50249231613788209183084471848bd86322a4245cc0831d9d05fe01d817f265d2276640889d010522d64398f9d072a3dc2459c55118a25c948a092c70a2922c675782111ef922ae12e86469153198433183fa914b1aec3528ac091434fac860489da79e37b244cc5bb0f65208620b805b0076480caa7807f10420f9a44ac41718a1223e00c931a843f128420a821e9113321c9984885a66a3ab243fd04725c521ee3c8878e90ef116c91f48738722455a436cdb70d4a37aa432c55b14791e3e9f49069089d087e34f821e8ae30f9c1f28643094615c2092c41700b6480caa7807f024a15bc0f692ed0c0e1e3a431c13b27bd071e0e38f50909310bc024884890ab52dc1434853847e0282428c5c52e2d17862f090fa909f1ab49b8484d8a9e567a424c4b3028a255c04991b503ae03ea422c7910a1d007600e8c3a9057007488b4825803a470a40ec01d163d16d600e85b4902f0074581411b803a046a085c01d0215202e00e95408fef007442747f1803a4ab23e1c01d2c1d17d600e85f48f6300744ee4791803a4e3a3bbc01d27211bfe00e930a8a3f007481a444f803a113a06fc01d01bd00ce00e8032838f147c0e38da1085e448c7b446bd8fca522a32cc42f22451676023949d00460514045456b85c6019ca4c451f838e11cc37f856b0a3e16747a3451f9e8a1bfc20b856b1386105c0e3851f00ba105c2de803f2e9609742cc85fd0d8219646cf95db1b4e1ec4306456b9ed215ac37f86bd1e8a5a0c3bb8f348f074e1493b4777847a182439c8f6d0b02515232dc0cf292115ae7a281c70dfe196c2b5459d9b463204311451f882e071c239851f00b915ae7b487770b3a15aa325c24311dd1676b918f350b7a00fc20b8081047a56acad386090e72273482587510b0212843f38e8d198e3db432591492bc61b440a2963726ee16722b5c03f082e117c7b5856b1e691dde01f841708be36546cb823d2b56273445f95a70e7221143a794d91ae91d0e011961a8cb7105c4e1865a8e67493c390c54f0fca183238fc41713851bfe37f8e208e371e0c4f242318c0e08c238cc9d52449056612281588dff3da49dd865a8463092c9b94159863205f4934875d0ef61e5c11881588d9748843f246bd882e3d12353c85d0fc919fe22f940123f519d62de8936863b05f418e46738b6e091c11d8235087200348cf4231801a08c2337caef0d4a153c88f4669a37e0552193c69b064d197e2a185168cb7071c6d0464f893a5242326c5b706321e0c4b2464baa7e3d8a323c6692d95071e0e38cc713923da231ec71726dd186e2a18896838f3d147b4861b038e3d4420d84730c7a4f3c02e8e208c7b106c7b58e210c7a1664ba5805c8c7b553c95787d68c731b446f94637a56e4a9a30dd08d1ed117ae12e8b288bc3112486845dfa5c64c1c3ae45af88be106cabb93992b7a33e4997856f0c861fa40f6874b0f1e0be44e245a7aaee4bd49cc41c79ed23cd47a8908d038e169c2de84571c42164c903823d218e12843aa85cb0f3647ba2d3c5a7006e38822d3c45f08363dac2b58e20838f3cd47a8908d00b6106c7108f45198a3304ad3823d24ba071c3a79235139a190c3ea8207168905fe22f841b2b7a55dc9cc8cf90fca1fa4321856f03da1f543a5858325da57744e2881d020e05fa2d0c61b0a1d15ae11e93228a5f44c427f949c8a4b142422385068a474f3c7a8451f84225b0c6d2451183c202f40e6865b0c610a862db824722c50a7e14f82a10e6513fe0fb88ca89e705f4237927c89db126424d92952f15111e32b912e888b3de40418e9a82c7058c7c0841d1b5510f602f846b2536000c94043dba6764bc21ecc54b2b3d0f5e3d887f687ab283cab442018e161af20fdc01d03f6080401943a1803a) (ReplayFast.packedGroup 6 0x19d49c38fda8e6722e47ec4675808e018422f83f70b7a049467b8ead1ef6154404c80630f3a08f43ab874f0eaa1d44aa387a320861e243f3860926623f7420a914912761c847d2867528aa3bf485396370196147a390d0cf07221b2e0b78885050519d62de94551be61b4496d8fd0824b4e1c030c3f7024a0664030460d8b7a17e22d7c6d71081144e2ad80e10a0619ec95b43ff82de2214143431da24613ac903420fa14a1b5c58d4125863a1b2c20b807f024a31dc63d8a972a7e1834732854f112a39ca092c20f0b7a0c7436583ff024a53543904125824a144c10785bd063a1b2c01d841707fe0fdc0e3807f131639a4908947507ce385c250858101fe05048b482b90b9a1b5c4af41258a260494107831d0d9609bc01d85af082e0ffc03f845f07a21b9c33a874d28ea0f9c9a58a050ff1144e10785bd063a1b2c20b83ff29aa1f94a9f431d8d96105c1ff812504de2ae41fb81c700fe1ccc63e8d6d063a399444a8e730a9e5d4c306816f0fce435c3e692111c26552c09e90f70a2606e244ac07f18fa1b2c20b83ff024a09bc55c820f07ee277c0e347338d96105c1ff8125041e0fdc0e3807f0b7a1e9c18e87331ad11e9e2de93e907f10c761ff831d0d9701fc1fb81c7041e04943d3841b0d951e9e1ff807f112a391c03f8c7d07fe04941378ab9041e0fdc0e3845f135e39942ae89df1ce6153c23e87e50faa4f649e3843f08921434285859918d216543d390a493bf15744ef49af935e0ffa44ac20f00fe117c93d85bd135e27d42a78894935f017ca9f87e5208e4892365c9af24f6317436549af9c8e0dbc6b646cba4f60fe46b143ff824a083c1fb81c700fe0ffcaf58dfc8cff1b5c07f451382ba2ce428b412b8a86144a092c07f024a04ac718820f00fe39ac20d807f08be47ec82386cb0fca398c49a86751cdd04ae03f8e310256049403f8a13041e19fc3048e6b1c8a26bc737467f80fe19fc509c47307ee242a095c07f025635aa502cc6718d628123e3c4b32cd91ac627f916d0d61049603f8e6b054a1f1c509841b041e16f42eb807f08be0f446398c6f1c62391409286091cde2a5ca9f8a051cc61f5c3689534952f106c22f83d1140a1f9a527c6ad06c1284e93d820e9293295c73147c78f8e01fc4a48dfc94170ae40ae93e301f200b425092f72261252610783f7038e01fc63a9260841f2524107807f0bbe37f2504c3152209281601d87cd113215c43d941a78b82069a44ec5bf0f4d083e44e807f1cda01fc20d85b7041e398c15283f7038e117c1e893551c624cdca13489d87ee22740e34a018b6e588a44ec07f113a595c3e3489d8f8e150c108807f113a39b24fec1fb258927ee0c3942c93eb390c33a8e4a93e7115c88149f19ade084470049ed88be1d743eb87e72ec9279e2c0899293c715a49a149df87821b4449b872f089217142e18677247a471a399c6750e6635c24eec26f15724d524edc6031579100e331840293af3b3c9aa901493ab463c2fd49d38d123f424e8c603202d26f68238bc68bb30f442ec49af8cea0c74731498b882e01fcbb38b851cd10ffe03f8e6a82a7150420b845f1da6150c76486d102a617e21fdced124c6150c80b41538b320ffc1fd80070976054c0b7853c930b1e6cb9046bda5821af22ecc7350faa17624b8d2631fa100163a88797000925ae2a8959e929301fc7364943830e4cb249dc2050502531404849358c12556a495c74f1375247e8d690fa921b09dc90d48bd8fce1fa43a8874b218e09f485548b1aa7e150c3f288a7208e09d405847c79ad601fe843807f082e23723ddd1231bcd1e4e4de8eac8f03150c88f948a8e9354fc7c946bf95e63a7a190c433064222f2113c8770f8d01fe843807e844b26746bb407f81360fdc0308781211a1afca68826f0f263bfc03f821b116203143dd875d20ae413a03fc7931dfe370c22f83d100b600e4062807f02be0894516407f8f761d243f3807f08fa08142a7933f1fc1089611291190efa1dfc11347bb8ef6247a3c0c90d0d7e026c22f83d107ee01843c08f991ef6481c2c984a1183a17342d8869f2da11e0684680c51fb20a941b68fb30476528418c864d0f021dfc3dd87610fd60d0c8fd953f1d9e350c8109023202a061c2b480bb271604e4a3449238aa2071a053c15f014d247ea508fb2921b1e4c8468f228d4f1a9ca9f47d184ee4f9a35fc09b07ee1afc030474d8f961f54aa7803b00b61f4c3a6807f03da502422f939b020e2dec981935a8d7f423448680412422129c0628ce30f961f447d990430d7e1e6c0af911901b651e428c490d8f263c8a3fcc75d0fae1f9c3fc95bc8e33017c38c48eb99c6533c1e083b51f6d236e6718f70918b1f2c90846cb8d9654fa459cc811d9d225623e924f0fc91e4e04d83f72b5e01823b9d12b2629169ea1c8504843f19d443b86b8841f5624a9f41a78a1a113a092c5a719f102061388bd880c3020410f812500c204ae2178105a24639aa030c125038e020410f847312160184628979480c339149ce87e5208e38c403091fb1bf90186718847301060c54031939d0fce435cb948e1100ee15440a280611c760ae4461916880c34e743f7878b0fda1e8cb948551219e08ec1c881a702de041405f824305060be409587730f26083c03081ed05f920861c49318824b020410f85d7038e35ac02d8d330fd2))) (q (ReplayFast.packedGroup 6 0x168435c413585fa11fc10683f71d5a324c74695831afa07b43b48e8302c2012c2de93e908b6025c2278b5f26e216442c58df3034e1e4435c863100621c5406684950932140c87781350b6a07ec173447f9bfa0bf617e847f0ae3425c735447f80c2402217ec2fd211a11fc14f41cd839a014404c89072cce078c40580e301ce1dca25ec1690ee511fe1e98b5e88bf08740e8881c85fb423417e441b8f221ae217ec29f16ce114c3fb95831a2239147088d6b25aa38820fdc1fb0bf50a7e0308e5a803b1fdc00e8b588453062ca48420d80c23b020f6c4191d59069e16e88cb1261055e2c98b5e80fb3974a2a8e6080c301840ab803700fa0a7c04e407d854a07b40ab841b08be018402d820d20ee208c03e874f117a509c3ea953f28da166476890211a92405c04c8593240e115c44e81a7214907b60ab81ed05fa0fdc106972d0452055c20d845f00c24d340e3805b20ee01f43a788bd0c121f54a9f9023273612ec2cf42fd87ee055c20d845f00c24d340e3820d05fa11fc4dd861b112e1d3c3aa854f0faa1e6c9cd84bb0ae212f42cfd01513f63b3a2b8d023097b481c22b84a10ae111fe106927b1e450bf61fb841b08be4d340e385931e46186c44b90151d9e153c0c39023141a1b442248df2845301844118157841a055c20a912305f9055e030847f02ae08a49b34157897a055c03f859f1bd912f60ab847f041a01fc03085d927da12f44dd874f2606314c4e48dec8bb301843f387e50ea2411c4dd847f02ae01fc9718d928b7705043e34157841a49ec03f847f00c2117c1e881570eba1f9c4f6904f25fa11f46f0824302de153c2f08dee8b3f5cb4106447f841a11fc3d0807f08be0fdc2cf87e70bb235fc998953f0b76071a2ecc20d08fe3074903845f08fa15043d0807f07ee4cc42a781c70bb20f04b5c89c88bb331548f2459f80c208a622f83d102af1dec3a887b3013a0284114800302ad11fe03f8de700fe36bc10692070942115c2c9847f0ea21f9c3aa879b00fe509c6f485718b7a47bc2e544bd80fe363a23fc20d00fe0184050809d007a11fc11e8db088ff164c22b91f10e650a7e030803700b6106c22f83d10e9e1d4c3a890470faa0a7c3a587e7209e22a4855847f04ee258a17ec07f1bcd08362b882fd03db106c0309077104601f448692b080fb018401b805b0836117c83b88230e9e1d4c3a887d50e961f9c9cd946d215601f4a9f81ed05f2041c106878d11b2428c25e86110bb2167a2ddd3551bc10bf603085710836117c83b87510fce11f42a0874f0faa4e6c25d882305fa0fdc9a6953f0a9e071c2dd841b08be17622ddcead1fa23f744a18fda8ae31e4c17ec061082e0f4422f93970e9e1cd401f87d511521d4c3e789a30b7615c20f3c05b00c2105c17e866103cd1e4e03f8dc08e6708f46c2471f8ac6089a311c0cd01f5054e15c815d27c5049618f869c80ff167431181250436011c03f842f096605148d0888f15d104962ce8211024a054c0308f231d9e1af601e809d10fe1d3a311c061024a188c2cec12502a6018422f83d10e663e62092c125082a448c38f821b00c201fc1fb8841234210f40e341258cb21c7c09286bd0b3a1c7c0a9806100fe21047d293670ea2214a2cec21b0b391c7e32c871e8e6716dc11e924901411c7e0a9847307ee1c7c20a84170fe6181c023806108be0fdc11e920f2a8e1e4c0e3471f82a6018422f871f02fe3dea38fc06107ee374cb4193970c0e1d4474e87e7273a54fc03181c7268a3e4a35ec9c300c105fe11e894a824b054c2eb81250cb20844030807f108205fc6e9803d013a1d3c8238e27209d05fe77e8dd31081049632c815300c20fdc09281c702fe1af401e809d0ea21f9c7bd86070e66522c4b88eac8d7b0fdc09281c702fe01841e88ee90c0e16dc90786bd1cfa498c77d417f80c2105cb4186070ae63bba092c061024a26ec3a887e70aa2489c0bf412580c2117c0928ee90c0e4c5a0a9c79902a6086c1fb871f2eee071a38fc15304221c7c3fc8ece8c470844311479980c2054c108871f0c47188c7ec471f8cb21e6403088510422018438f8eb090a3374c7ed484184225e5420b8eac8f331e641fb87a7038e1fe621e80608f330fdc3d381c7042201849c38eac8d634124a3e415382a619647cc873302a619647cc86b102a6196481046b182a619643588fb300c20904152804708be0fdc05087570eaa1d443d187890fce350c767806324c2071c998855129b6105449d87208d63054c32c86b1054a018422f83f7082a350c767806324c2071c3ce823d0e9e1d54aa390430f36182481187f91e460ae48e984b3214e42dca4b8441042a1e623fcc2a51a8649840e38551008e1fe446189568ff3350c2c687f91be6110442847f98da24b6c80a46b182a619643fc8f2305720a940a9804707ee474c21784b3028a11044ab80fb292e163444786b127d224c4b1b47f9854a018422f83f7007a350c767936524c2071a33ad49520fd0fee59b8f9882a719d41fd81528e67483c030467582a6374c03043fb80c2483c7bd415387ee19d40e381531fb6018422f84171f360fec11e88be82a70a94239873302a633dc9308eac82a716f4030845f082e00fc3a687f914d618242b98ed31d06465c752824128fa22fc3a790430faa054a3fcd68300c11d369f492608ceb0a9403084730e66) (q (ReplayFast.packedGroup 6 0x3eda526ca9314992fae275908e97cf4a5c07a4be599160c545ecd07714d607ae0f5874e978f2f1c93b8fd71e06186e230861a97332e145cc941a90f339bc6f588791fb92f1e7348e4b1ae200ecac34ad1981a2b425d4c2cf16d635cc5d2c1d70b992e6e10c928b0a3d0cee19d8b9b17d60ce46014b938a862e4a5cdc33f067a2f9a19dcba9179a0cec5da4b998fce1f943a89047280a000402c809d1ac12e4e2a78f211cd249c47eb4b859d4639ec9388df6970316440eb89b505312dde5168b5514620cfc1998a470f9228ca5b5c25b16d52a4e1c68be517492a465458a77067e0ccc56087c915252a265398a89067e0ccc55787c915212dae98c837d05212d86b5f87f096ab096c98c837d052920862de93e90c7a096c410463dab224a2c206422984ba21d498c838922d657ac04c85bd27d209bc55c863d0dae18dc11496068c7b01441c48193104a57040e981cf0b9a18f41484b53883a3e923adc05908de4f9c3ad80b0969313942094b458aa2369a59dc12300b24a42594c4a71ddd04ae095953e864740dca828322960f01bc67284df08252c160c486db0a792c065808b9295f73b4c79393e120312be65828af915f62c1c3859754963f1544b144b1b87124dba585ca6d14de0cb45384b038e9e3b0442e900096032e643778b9a85f3115c17c85ca95eb4ce43a74af391de36da4ded4191d3922c62328059006e33fc2a1841d0ae650a445894410fca26f4a554aeb88c2558423e490788ca241a559c05909e52ac655e86fd157d2a5e2b68a64943f05749b44a13a15e108400a801f21f1283649c9076940b016467f49fb82fa150c99e49f597024e5a4f6cb610171277e20a953e938708148a549afad5654fa4c5c5432c0525ee2a886090e2925c63ef96aa8c5f1e1c3c2877b0c5d258e82389629277103425d893b10261d8c4b1c24527ed252e214840c928710a4a59493b88ca05dc2a58528924f01a4b71490d98724e5a483c09d26ca1d3c20a953291b705dc4b748d9916a28d228dc4a70a3649c2405cfaf1d56249c7bb8fcf048a202a462c18323c5230eb3a8f92917b206c17348a990ba406244ac8cb0bfd223e2a191212915221e0b5887c80cb086c0238065143d2216024842f09564b9243fc3191015214e02882b902ba04c4992485184b60ea414a48438a8a4e92411c14b275918362b185bd21f61b4430681ff21ca098a095c7e721ae04aa405c23b06865a643db47f99eee1f1c71647f3a57239023e3c03f11dd1e662de85fb263215f4369882520751e4e41282e68f1f416c06780328f1b41bc32f4417882e49e2399c8db1cf1146eac0851a8e43129c73f413588d6017c09a47198e3221740019208886f050421b46cb97161e1a350c70916a5056611d81588c47154c35085168a5f27e4a2544b7a44651f217cc2f9230910de0a9802d22610be63c884b6853f21dc3c7425f8732154c0d2421f8a8a398204fd27b013e02ac03083f7053e087c297821f053e097c55c809f00be01847e489c3007e105421e8f5b042e13cc800421f85f2027c03083f71f92396c04b845b02c24eec64f906726e22d947ad85810ca21a7c10f806122821d7486b87cd2d3a0f9c01d8dd485f30a7c04f80ab00c20fdc17c84370a5f2d9425ec05d1f9110de17c829f013e017c0308fc91e2626ec93884a70e9e1d542c090470f36413c12184370f4e3d6a21bcaf72002576480685532afe146a17cc09f0b7a01841fb82f916ca3f241068f1285f301849dd8e5a853f097c0308f8c826b05c4334409fa4f604d412f806107ee0a7c7c68ec11f920844ba58dd716ca166425e8faf047e4e5caaa9277013e1d5c3a78753094a1cec3ea874b28da271421b82f926b2532a25ec0611d823e341fb974b08eb15f4297429f826a097c03083f71f1a3b047e48f1304222d942b9425fa11a097c907829e87ff1eb44bd425f84be1054891825f082a04d403083f716ca3b047e4803f00c6018468f8d230b7a49840238f5b047a51f43ab874f0ea61d543d190430ece1e243cd83ff201a12f47d7862308ea3c4a311c4a7276112f602380611a3e348c2de83f728aa16046f9927123c21b3478984a12922051415c862287ff3d6c03183ff0732154c0d2893b0d9511d685382050e41097e03083f71d82097c23a813500c2375c01b85bd08ae164c90385cb094251f434f8fa088eb012421789f325ca12ac23a425f826a01842eb83f71f9200fc2b98f1304be375c219805b047a51f44e6809f24ba1d3c3a984a1094a081c2c087d50e96210c97689c528da100408f84670976400428085050ab6243a12fc061026a3f242b98f13028a011476080631a3e348c04d85bd07ee49847ad823d2b6227342c084a10c223ebc3c6900d22921ccc12f84bc8f1b154c352960488eb115c2de87f708ea4fa46f9869525fe143a399d14901321cca390d149013201841fb87210722151c14182430bf643ec05f89fd2d263c42399c5fb21f602fcb4989fc8e2b02843ab87550f461e241cc8287231a0692308c2b922d10ffe7ad855307320ffc0d245e18282282a2ecc2e926e116d6066850e8b433cec227459f8d161c5435c447f910e22dc140889e85fb1c549b7420da49e23120abd5570bf504d617e8ecf05fa055c09a41fb834e45520abc157041904d623f845b0b7a025c17e820d089e344409a41ed8f22) (ReplayFast.packedGroup 6 0x80caf581012c0e4e3405e820504260b2456a89ad22d2128484a91d7035606a4a898821052a104c20a82430bee1cbc1f08e411b7a3aac7e380370eb50f867d78a912aaa06c20c7c169031d0bbe177838ba4ee0f8c72c92e71c390bbe7208eab1e82477c7e3421f8b020fa418a41b1843e39620c7c1b1031e0bbc5c085cc85df35cc4799450836304045bb8fae831f2d540808faf0b7a4fa41378ab90406063c0d882b7213a4a2c3f894ff11ea23b419788f7127a1c5c4b9937718a506c6028826f157216f49f4820301ea0d8c5a69296831f09bc55c85bd27d2080c02890670b9a4d44b03844304524a2c62e918b006606440c78119021a20843b98c6b2b8104062de93e904de2ae4177838b0b2204040b580510362038c07981d303ae246415b8b6b25161fc452a94ff18da1aa4345890f26ee0b9c8eb84cb0356140a0d8c2ef10a204040b5805105de16f49f4826f1572080c1f083bb035206c494591d72df642821f0c26f157216f49f4810102d6080c028838b05de1e9c14c821904260b245cd928b168e26b4a7f80fb066e1aa426582e9081a0474275816f15aa3edc10289e115210cde2569490855f475cb7d410185de0abc080825b07522ea498c90370f5d0406157927b0716164417787a7298209bc84e83e1213a04041c5859105de53042de93e904de2ae42bf87af07820eec5a3896105924c04269818326320cdc8c847af85de1e9ca60927b15250406157927b0716164417787a7298209bc08083e183ae26d495f829104861ebc51d83e12ea11ebe2c08be4855f01441c582ef1052074c1378ab90b7a4fa40eb8b6b04060adc94580330f4e530493d87af07820abc43c47af87160bbc41482c583ae0a62080c38b0b020bbc3d394c124f620a4080825b07524c6481b8b131f622e1451d86a682030bbc1c588290f4e0664a6085bd27d209bc55c927b213a231446383bb168e25840e881d905924c04080931926de20b4a7f8627021646e468687af13022c3c1628ad292c349ec5888960968f4a2c20a94e296434aa42064b118b9209844e3879115f300a40ee49619a1a25363d78b2123d62c42463c58104de2ae45898fb11f6e253410c81d103b20b24abc928b118e046c20684151a19253651d8960918b4274177838b10521e9ca6085bd27d209bc55c927b07822c4c7d888c50d52524457c894d05912be6130858103ba008c014882b0932592c4b048c585de0f041c585810f4e53042de93e904de2ae493d94ff118a25840e881d905922094085919292c30a4412185431731231620a8569129d20a62de93e904de2ae4028851104b64c6436c89608a2301441378ab9040603d41b18b4d13590e2e17785bd27d209bc55c90670b9a110c84f8511105205ac02896070716080c8c588c505cd0e2e12d818907152b5610982c9118b26b446248298a221734833844305de16f49f488290caa239456a89b528a235ca579c6d10ac61cba56ac26f15720144b038203231631740c19174905314442e6909f26a20bbca6085bd27d209bc55c927b271a02f4ad2882907520b24473c4d303064642414cb131a1914462e6909f05de1e9ca60927b0a2205ac473882907522a4e589912c91cf05ac84f826f161219544da92bf1ae6086447382910486464c57c887907c22a4c02e8bd91b812a4e7088e63108639121f0c16b14762a4c6458d6b1b820f845794a9380f22b5251dcb531b6d20a6288816b0b9a427c17785bd27d209bc55c80bd059225349b785fd051a2c4c4148fb6929b0f042b496b08a230bbc42885112c0e0144833844305de53042de93e904de2ae4101928b23161bfc17389ad23ae16f49f489ad25161e9c0b781ab0352544c4108299052a104c20a8205039e17dca1d84a109e21cbc4a68a910a9e2786af68543216639a24a6cfb11f6e11846078549168d14462e6876d0a22239612d93190da62532288d27b0eda581c02885cd213e419c22182ef0f4e53042de93e904de2ae4101928b18ba00cc8c5940f1042073c3b984f109d612b4288868b0d52239443c83192efd23967d88fb70a922dbc5b886f116e91db602886c518750bbe47292eb11ca0bbc2c8876d02d209bc55c927b0afe16f45c0888716ee0a7c6db843f0b922d4c51b84c713c228f427b855b152527862a0854f170d2396177876d29821fd60c8858102d249ec5c08a2916ee3a2c7d8817717090bbe3b694c116aa05a42de93e904de2ae49a88c6705de1fd410c82c909a6239429f85f70da20f1c14a47f5ac161732260c5f9080a14fa177c51d0b9a2d5404f89e1031e35cc08084d3021a2ddc51d8a15147e28c426082ef0c8a1fd43d582ac98cf17340b481912c1608646b98a2916ee3ec40b98e8a8edb53045aa81690b7a4fa41378ab90eda080c63b8c7304de2ae42de93e916aa080c02889e1031e4a2c17184d3021a57044108ae903a6075c3f88a5518ce53fa63bc19118e5080e0288021005a032c16481dd056e0b9cb7d820298e709bc55c887d18ba2e6c15b829906124f8a3b6c05129822d540b485bd27d209bc55c90672c0e17349a8844325161db48c5803318ba0b9c0c888212b220434ae08ae918d7073c633c29909d6471c49e476d81961db262ec0512316314e173928b09964a5c08e4c3b80a24f8c9c680fd187313741b1840c981b2e6c14c4a9396ee290c5238a450dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c77748a997da2fa419a8c088c7b2d3431e487d8e5a1cc436991108d8b0064362485194763eba425c2eb1f5d20a668b803290430e1462147f9984a1fe4615870b18051fe638287030dfa30023e0c70f0dee30423d7c6eb0e0630123d4cfdd083a37aa1cfca33148a291c1cf8a348f03104c26f840e8ce30e241d0465f9f3a08ec7db43df8a1a4c3a1a2c4b501f10c9633595e085f315b454b8a9d03c709ec53b41cb9ece4032073c92701cd03b60768333284103b65428339151d03a64ad926081cf039c2de93e9020232c407482df05ba0b3c1c28c4301da03cc075920702d2207c0e09439039617f4121901d068a2b4434f9351057e078c260823683c7050c17c839303c50afe54f8aa10de22a920f1c3251f5d072e2de8385059e0afc9f486d90396172c21f8c6c81db040407485bd070a1eb416780e700a24a640f1802d07be207c4a280ed0f5207020d5c5511a1503a60808cb101ce16f49f481ab01d20afc15b80eb251605a42e6860d8396167e9bb82fd810e17f20e5c9b30b3e0702074c5bd0202014465881cb01ce0f7c84e80e927d205040d5865f01ca211c131931905fa183436b91cf0b9610fc4c181b509d629347d78f7114763edc3048aaa85fb427417e87810ce1072e16881cb0562078a3c0c07123ad19c6173908501790bf625081b505fa29347d78a3b05d50d161a28fb68cbf0f7c0a091688a6b3f3c3e38e60868b37ac7ee8e6f007623ba0d5c1011962039c2de93e9068a0afc15b80f301d605a40d583e30a6a206c2818263121e4c64366803127e231b229ad5912a2614d49bb43e3817647ca1a2c10119620f7c0a081010cbe0f8c26d881b06890f8e1ef81010b7a19c40c3860d07c61a169bb82630bf90f8e36b83e28ce3039c32f810101d20f7c0d481ab213a16f49f4857f0ce227e40cb938300de090c2e683e10e5e1a147d787f91f5e2a440d8824116151a1639784a10d0a105417546858d0a3ff45488a8908f22a541998a8c8d0b28ec7d88fb70a922a9a1f0c5f707c2124c209467180a216f49f4857f03c60c4c0e589b104c612b498c83e10ce1197e08080e707be01442de80fb2846032c06682b105a20c3c32f8263032e579498c465f835206aca2d865f27b6140a32fd09d0b7a4fa4080857f0bf2197c9b786718ce229347d74671949a19c47d8465f8e621b3490b43df82d2039a1a2c92125324252073c92701cd0c963c0865f0c121ffc4548ed285f33ec443f901885e30bac72d95551f910bae4a4955514ae3f420a1ce311ef6230c74e4133839e00cc22185ce81cf050c2de80e7070a040409982b7057e16f42e68141037606e4391859f0f5d0aa61558a4314561734516869f04fa3dc46d78e311ef600ec1a241338202039c3d685bd070a211c5158a29148617348b8909f04fa2d5c0b88e9c81cf050c2de93e901ce557415b82a3251601440e796370266173c22180cb104a475a074c5bd27d215fc22b920705f2172c25783e10f8217f2073c0e702860adc15f82a30b7a4fa4080857f028203a406580cd05ce18c440d8b4d26ee1b341e284df038503a6080814305460adc07385bd27d24a2c02882a905460adc17585bd27d2050401481cb18ba098c2e6931901d226cc0e142eb8b7a4fa417580cb05ce4af42d285fa85d70264028918b13623172073c5bd0202050c15182b701ce0ac64fc82f10441039e0a182b7054616f49f481010bae0ac406580e705ce28e40f485a5147e4bd452042b1856e0f0c151928b00a20aa40148c5d0b9a45c41928025946628d45938024855321f401941438d0a050a0c7c3df1f91050e2de93e9028656a40c7414380a2050c10a821d05620b9c154971a856301a4175414380a258f40f1802d039603d40a1928c831f16f49f4818f0202459c158418f80a258f40c7481f875a596c1be93188f5f596c2fe4685859e0b7408089270f5d0a765188a33148e28d44d4868505390e161c483850bf91ebe02882212532078c01687abad8e30e407a47a989ae1dce275840c85e340ec17846718e623dc47db86090a9230921f0c65321750bae06584cb0266570408e42b181a60404157ca43146228fc51a864505d60ac43d487ab103e212c8158a410b4a2484522870b0ce1063e0f1802d03962f9a080c3e10202063c5b588e51749040608083e124f60abc37fc5811889134e7308f1924e23f3a157c2ab1f5e173434f8e5b1f9200fc1a2418f87c2063c2de93e904de2ae41018141056e4a2c26986ff03ae1d6c15782928dff09bc55c85bd27d20adc94581410406014483384430dfe462c0e782e723ae1d6e0d4829889a709bc55c85bd27d20f8415b928b031e080caf581011f5e4274269898d0fe1134e1378ab90b7a4fa415b820300a249ec833844318ba462c4108415097b12f472d43e1831e21441f043e38b9a473c8b443e1831e04041f083e302d6134a39fd2711c11134eaf58faf09a61f2439f8b130cf20f0466693188e7f1f2458883c11625134e84e894c87c70f840c795eb02023ebc2de93e904de2ae42e69351017a1f240b582c916260f0433c931911ce4dba1f0c18f020216f49f4826f15720144101851107c2050407d83e304320b245cd928b29fe425419b91d70d521a2c0d5873f20190f8e028826f1572077414c829300460eec0d482ae87c3063c93d85bd27d21e9c288826f1572) (q (ReplayFast.packedGroup 6 0x46bc019864f25290c9e03484290a12103424991b885db04ec0348325008e024420681d1023658da10fc927004907b602383c321e656e20dbc5910afe16f414f844b036e524207ec01900e3014407e836327c62d3484c81dd004646aa012c02500e205aa0dbc4cd0a71021e5e384d280e3040401280710b7a24b4a1b802b00a2286c0bd80872a2a0cb40ee802901cd021e01285bd020201c40288a1b02f6038c49693e900564dc42218b61004a16f4080807100a2286c0bd80e326e2110c8c58087125a50dc9f4802b0b26077407d8023094205a49a481a9036a211c8eb901d18be06dc32f854f043e202a0dbca7d14da0cd45374087804a16f4080807100a2286c0bd80e3125a50dc01585910b2615fc0db85c92a2a05a419681a9036a021a071c0e3003106de9b884432bf204040288a1b004a01c42de892d27d200ac8c581b70352211c5b0802b0b26214408085bd00e2014450d8025125a50dc9f480fb04c6128498c83370dae212a0dbc02b0b26214408085bd00e2014450d8025125a50dc9f483c905da5a1c07d84a1066e212c36b879e80e30094038816a8263134c3d48bc681e71ea42694071804a16f4015810100a2286c09882b701d6038c0db80f3269201c444d889f065e222a038c101143616f49f480250afe00ac2c885c902d21fc48c5882b10f601c494581ed070a4072079c0f301c603ac15b85bd27d200ac9b884430fe24a2c4988385080e10240b485a7038106de0eb85bd27d2164c7b8885108fe1fc49458931080e29cc531827d155504c62de934901da00ac09885c90202014450d80250b22164c2bf85bd1ee221440fe882b10f61e442da81b683fb227c445827f116d06de2bf802b0b2216f42e4816900a2164c43d8947109504c62de813126922932098d371088657e408080511436009401585930b7a21440c793490b7a4fa4015859302d24c7442584a1073e01448c580fb036604c443e40e780a216f49f485910afe1724415887b0f2216d419b80fa810f2144043844b053e212c25080fb004216d434a859e810f2144a18802701f612844c1884a804b16f49f4802b0b2204042bf80e70756221c01289b502f624b400c81b70b9209844ba882b10f62c443c881dd23161c5c3919491004617f424a8499010e07f428141b781ce00ac2c88025136a16f408083ab02f606dc160ca31145a0cfc52341b7836e3dc200cc0192c4d06de5168a4304fa28aa012c10101ce221c1d585bd005616442bf81b70582075c16783270b9220ac43d81ed0f9248cc012432780560cc40dbc10101ce221c01587ab036e0c9c41541b7836e18323d5c101162618367b882bf96c628b2073c5bd005604040288a1b01ce0afc9a4832d856e16f449683c3282a4fa4b4f928b0b221eac4d9832d0c191eae2de892d27d24dc4afc8443056e16f494583c50fe20e7e06689ab29210afe01580e703ae04041cf88d5057e14be519852f1459009601291708a5f0cbc51a439f8056039c198c1d7020216f49a482bf146628d41988a46857f2c9c7b840e78202014450d85bd01ce05ec0ee802d00461eaa0bdc7ad060e0ac2073c02b0202014450d85bd27d2164c0bd80e70b924d245898851053a52444b48790853b033407e8363092a228c41540e780560404073818f036f0e7c51a83391461063e7d78f711f6e06dc3049579153e29e413d8a6681cf16f4073417ba2e2290c51a8a3104fe05ea073d3490dce0a72044c0690852023427489a48057063c03480e7005602246b985cc8113011c10e8303011500ae04480e702d602f42e6895d0b7a4d245168a31148a00ac519418f81ce05ac0c742bb857e207c38586f9159d0aa65638a25151a0aec55a418f831e04043d682a90f9214ba40fcac70dea2b2a297c18f0b7a04041d587ad05620c04044833d2116290c51a8a45146228cc38591b28553039c0b582a889f7197c1cfca712d5e29f2154c1010112063c19e908b05522b4481b88d9073d0cf6490881b09ca2d32154cfb7146a291c19e8a2c836f3ebc7b88fb70c1206b65648ac70e022a7a0c7c08901ce04040c782a909f645140d681b70612207c89a44fb81ce05ac154810101ce02240c7852f037e13ec5938a3514862914305c70b1f3914be154810101ce02240c783ab0b7a04340a6852e85530aa407388c70b9914be9f4838505ce18f4273881a8553039c0b582a8865b4ddc48e85fc855304040738089031e070c080831d055202f20c7c3c902da2c9c51a88b51e690226297832d01ce4854023860b011201a4206814b02da137451b937d147e290c51e8a3908f2063a305c52f0b0b01a402391d48a5f0cb408085bd0a5e426418687ad05b20ac2297c5d70202039c373832d0a5e16f42c281ad075a211c2e687170d091616073816b01ce0cb42c286af257e02f22c2c5d70202039c373832d0a5e16f49f483ab0ad21cc4b58887d09d2206a297c16d147e451c2978a43164e36bc79a8f8d1dde182c3b588390f7a1612196ccb50b9a16f40738101065a2314473816b11c903b60768b0a91cf1c5c1df937704412396196856903850abea0e82ae918b039c0b5832d0b9a039c46281c3118f23cc05e48c58ad20cb62e686a90dce039c08085bd02da0eac50a88c30f5a0ac41878301060e29145188a3512f20cb41918a329187290c51588c304fa28b2461cdaf1e6a) (ReplayFast.packedGroup 6 0x9bcae4825b15722d1c173863109a2033c24f84a105e103963d689f9044240ec0f9860081a308f403e40338a8a153c7c5402f805a115c22d843f088600942de93e90b9a164401782a30566075c0e981db01a20d1c1a8892d102e4a2c01980e5022a0d7c41683cb0c4e0fb4bbd878107c617dc19ac143058b0cd429941b1948e291437e8a42822b4fa41db83b5164a15b4416862707da140c08a93db22e503962de93e926ee1a7432d82e681a300942e6802f03b6074c0eb82b3054616042de93e9005a115c22d844301ca06c41af877501a20b121afc6cd0da652449458033019e126c45e40d18b7a009422d8457005a17342c0802f0566075c0e981db01ca06c415193e90eea243c1ae80d1291a0d7c945878106c717dc17740d1a7d20344410835f870e0bbe0a181ef94c214cc138827d15050346221928b0dc200cc3138d1707da0344085850283630a8c9f493770bfa06c40f7872d0e5213dc03a837f058b05941ae41ef8ada243c6038f9d09a63d9c17c41b183621cb4a1c87288363243c08040e58b9a0b14017c0250b9a16042de802d08ae116c01783ab01ca05ec3d682b106c20d6c18781010eea482c0b241018e520d8a072c45b005a0eac01285cd0b0216f49f48457087e00640728101125a06c40f783b30d9a2d1ca4884c5282e127c2fb84a127020bac1774335866a299c1388a828683230c50a41ef8eea05941af41b18b7a0404496845b01ca009400c802d075617342c8858127d2115c21f832b26ee06c437383b305ce07bc3928075099613ac24f94910d3a0d24114ca3112f229120f7c3ab07660b9c94580190b9a1c9c84a84cb093e524434e83492ef506c62b68b2501e604c2080c45b01ca0094016903281cb009400c845b005a00bc1d585cd0b2216042de93e908ae03941d283b107720dac0d8877506be06d45a3808701fa04020d8d3e925164ddc2fe85f905ce090c0d881af03de475a0d8c2e7251601d42028139023a060457d80f384520402072c025003217342c8843f0afe0d6c07980e50d0215a439687310d1e42a2072c45701e61054012835b005e17342c0802d08b61dd40438ad109ee0d6c3ba84150b9a1604043833f17260d040d88bd3047a0392079c02506b603cc81c969481e72d34012835b08b600b401785bd08ae1dd407985fc86c72b4409840f386b60dfc1b080f3291a098a079c35b0eea17342c080f3010e339c1a08aaa81e703cc19f8341153e1c1c56443418e1e1ebc3e0433f953a2af437c8ac281cb1cfc7bb402f804a17342de93e9005a116c221826f1572039410c833f16aa2e6c164928b019e044c0b2949101720d7c1b08697005d0cfe0728213043200942e681d103b209bc55c85810b7a4fa4016845708b6110c1da83370bfa5bec40e82fd021610540e0964509ee0ce65688086866f0ed41ad83830d2e044217ec25b2df64a2c08d840c8453087c56586ed1591087e38486f7159d04461da959481cb00942e685910b0200b422b845b01ca10540888299076e2c942b681650682021a088d575004903f65c98c4481cb2d340128b6b04de2ae42de93e928a601d69458b20805b0094028843f0afe16f49f480750d6a1ab42e491312c1200b431884c5011312b424f40758b7a4fa4012808902ba0ae4028845708b610fc221832b0b9a160407284150222286c07e8349125a05ec071949d2316008c94b943b0942425427583370d3a1b3403a40fd804a02240ae811100a2286c07284150b9a164421f82b90b7a0d6c10f89f90f5a0ac40c982d1028e03f42de93e90572014407d8c6d00421a5c17e421f804a0ae41ad845b0112057408880511436115c07284150b9a16442c085bd27d210fc221832b0afe038ca4e918b004608a42509095043e1a0403ac075066108a615c943b18da0c7c94b411181ca105401285cd0b7a4fa422182b900a209bc5aa8ab90406462c5cd9297293a50ec07ec4a101f901d6088807524ee387c1c541119ece0e2c7e740fd8b02115c22d83d305d649dc7e440e5804a17342de93e9057201445a680fd14360394496817b293a008c206822928760c2408882e6845300942de843f011205742e680fd00a2286c072817b293a008c207840d06924fa415c832b09b60cdc34e84cb0bee27b4114853318ae0cd613e827514bd0cc655f8977151508a622d8457028504065588ac081cb0094044815d0b9a03f40288a1b169a164415c857f0b7a0d6c08089f90f5a0ac449090990452008406680e5081a103c85493db0e5215b2114c59100a2116c221857f0b7a147c574821f0e621dd42fc840922c9087e2b68729095a42a2080c02505720d6c044815d0b9a03f40288a1b169a16f49f480e3293a008c206810109d204444f684e30e621dd4a8785fc82030ae4028845b15d2136c19b8313063e132c67440fd969a16f49f4844304de2d5455c820317365274011840d05320ebc31e82e70222475a044c025057203f41af844300a215fc2de85cd011216449bb918b019a42a207ec025057217243b640898b7a4fa401282b92b8a0d84044817b01f9022601282b906c20d7c1bb95c50a22080c1d782290322314a012d08d004900ae7b38f611e32401c7e74025804a04042de802b125a01a48e481ec8057009402380892392087c012802b02da32d4b698a35145a28c4522833912ed0cb60348325008e))) (q (ReplayFast.packedGroup 6 0x55547ee402f805e2af4563870d153d00be198870f0e122a82016c01f08b60eac01590c5087e16f4016802f125a05ec03891c70a6e0f2c36b83092922062c0d8c165068101c6263802a805f172401283ab0056431421f84430b7a131c40d85390a6e0e1436b95950566074c0ed8792805b009400f83ab0056431421f802d0db61b5ca4884cd103614e40c182e707620094015801f075600b436d90c50dae5244266881b087e14e40c182e705661724aca402d887e16f49bb83f50bfa284448e401f805600942bf85bd04de2ae49f48071005e06c4427906729221644266850b053e009c00f802c836300ac1378ab900e200bc2de93e9004a15fc21f81b10b9a572435a86ad0c62133440d8b5525160b9c5f580cf093d06c6221802b04de2ae4038802f0b7a4fa401285910b9215745aa81b7076e0ebc592928b2d66131c5f584f910360b9c0d886d70a62524406791d683630ebc2de93e910360b9c94585c9087e110c19584c102261fc424f949107be0d240d88228836f2d542de93e904de2ae414c837703ae080c81940718b7a4fa404b845b252a21dc5ac9066805f009401580710b7a4fa41378ab90afe00bc427906726e252442c881b7099a142c14f83850a6e009c00f849f01120f8441383b50306096e164829080e30edc3599180805f0094015826f157200bc5aa843f0b7a4fa4195857f00e21734ae486b50d5a265c31884cd103614e4a0b853705ce044c2fb8089052a05941a98a43148a28f4518870912f101c601585bd27d200941378ab9005e01c41d794c116aa49ec2c88b250b9210fc221825b04062e6c26382930ef2505a12dc58102ca06c4073c87909a501c61378ab916aa10fc22185bd27d20a641bb81d903a20b24089811b0a7100be21f85bd27d215fc01785cd2b921ad43568631099a206c29c8b05205100be2de857f0b22172421f93e9005e4ddc1fa8537070a514cac8402f876a1b6c36b8337065218c40eb835d099a1d6c29c402b804a16f4015926d005e01c4073856d035e0e9442382fd04b50a7601d8041007e356a0d9cb4d081601d2073c071005e0094015926d0b7a0eac0d985d30d5a0d4c41680e7017906ce0128071075600bc015926d0afe16f42c88b2504b61ab41308353105a4fa4496817b03ba4ddc2fc86310d0a00a427687f7092a140c18481390795039e18380e480e300bc012802b24da15fc2de826f24f6213c833937107460ed41d78ab927d216042c8826106aa0d4c4ba8b470ada18c4939829d1486021c5228709147900be01585bd0b9e01c4012802b24da0c742b6908d0b0200bc1778131028224140a9869b0b6900be2c88025005e01c4015926d0ada42341d5831d0afe16f412d86ad04c20ba49f492950c6254b424e8499092a039c037948d10421fc4ac940e785d216042b6854106ae06cc27b84f9080e0aec28f87f10d8217dc0f780fb01cd06ce2068aab1532008c38581b3069a2ab4487835886af15b420a840d004606cc1a6835903ae243c1b182ba869b0d343ba81dd12ba0aea073c0e71eee531c5758f7881cf49dc9d28e0680e300ac2de85cf005e0094015926d01ce16f42c0859305de096c35682610a1e54b424e84950b4a423403842f99eda3f7495a8f2680e33e7409882b900e203ec0ae909903960be2177c025005649b42c982f10b0200bc7ce85bd28621fdc0148097010e227c445949d07fe233a073c02b0b7a039c2e740fda2763774861870d159d039e0178025005649b42de85810b26096c356826114364fa42ec9491252a1274a96918b05de01bc41087f12b1e03f494b80e681fb423407e833e85df09842c985bd272a0bbc4cb82cf05fb563c34242ef85764dbc2fb87ad05dd096e0159370805f0094015926d0b7a09bc93d884f20ce4dc455c93e929221604130802f0ada029c262825b004e112c17480890261096e2de93e920ce213ca48937124da4a54a96849d092a096c203851f0531096e2de93e929221314130840d004606cc1af85fd04b60bf419482b306b106ce1ab81b303ba2574282402fa11a00ba1afd36f0eea23f45b5402f8b7a4fa41378ab90056419c2c08025109e5244936927b005e0bc404380cd0b7a4fa41378ab916aa0a641bb82c908961344044402f805e09bc55c85bd27d200ac8338025109e52444979295093a0dda08ac35f02290dde2de93e904de2ae45aa8c0c805f00ac833802524da55e414c402b804a16f401786ad0b921acc0158353105a02f49bb85fd060e0a34110402b804a00bc359845708b616f4015936f10420e1c5aa8376870700dca30437fa0023b0478990411bad0dde3d6833486bf0d7c5bf870d16a10d7e38786a0822b2dc45b7870b169d00ae2de802f27d200942e486ad0d6a10fc2bf9377022a0eac318802b098a0bac4fc87ad171a4e3420684eb0d8a127a175c43f22b24414016c773093d00ae08a8025005e1ad42e486b3068e00b422b82eb05763e74178802b157a2a7413f8a76868f243c33e80bc85d7009401786b50b7a4fa4356857f022a0eac31885c9087e0bac07280bd22b244141ab84c5081a336424f42eb804a00bc35a85bd27d21ab42bf845b022a0eac31893770d66172422b959712ba426426291650a06105425082bb05d601f4aaa8fce85e31ea480641158b7a00bc2fe937727d200942e486ad0d6a115c22d843f0afe) (q (ReplayFast.packedGroup 6 0x52c15787308217004c2de93e90b9a005c9b882030d9a52440d384430216011c10d82f9032a0ef4032905b0bf627f42be80cd24a1065600b80130b9a4dc410182f9206e16f49f4810b0d9a52440d3845b0886160460e809f032a293412b80cd056e0bf218fcb09060a033417ed05b0fe10be600985bd27d2042c1fc85cd002e4dc410186cd034e116c1db819a855f19ec9ef419b86520d74b1081648217004c2de93e90b9a005c9b882030d9a52440d3845b0886307404f81b708660be40cd810b05324d3c09b410b802e07640e882c903ae13fc067810b2e9605a49f187f4833716f49f4937108b6110c2e685812bf2307400b809f076e0a640ec81d10592209408d80cf0216127c2508a991446294c157819b1e7d0be604f80170b7a30749b8845b05df06dcaf58136812b02541c982f918121dd43768c0a835718247f340bb847a4ae2009d08d0025020605d80811601004e00985cc81772f3c5da86ef179902065c8808080cf0bbc7b8823d1c71004e0f480470026026403180bb20fe41c405c82fd0cce04ec22f808a802707a4033801705fa199c0d5837d05d6011c17182d1042a5264009919a8357027c00b85810b2616443ba81ab013e005c0688ff885fb005c10142f9872622a2175c8cb05d50bbe11d823f1c550bb633386950c62126424a850485d716f40ab42af87d20e2c52b8e4e8553395c7e292711e1d095e7288fbf24e23c22101c5bd1be507f62a78fe683d306b42e641d389aa59fa0e5c4f1240d06de20a912316c906c66308cef1a0a009c68341ad813e005c2c085931fce37347f7859b1f7d05e65578aad15561bf47fc4067802e027c2de927b26e2173422d93e90b0216440d38df30dc21dd43138179008e086c1fc856d01d206ac0d6806500ce17ea032c25700c9019e2c5857d0b56077417182d100ce13541e3850308ea46e20d6c7f91ff106ae4878b25024a0d6c0cacfaf1c723ec47d1803f014a561a0bcd27b002e2d9421985cd0b164dc422d826f013e05e4af5974b0ada03a427f891b0b562e5460c8c1703d206520bccb65026d052608d84d4826f394402e8fbe824b243c5928a4c805f3ebc71c8fb11f46009e01f9586804b24b43424017802e10a40128027002e01a40239609064a15fc206802f0b99022654e8abf0e162af2017c6b50d5a5672015c069085242c2013c01725d600bc00b802b004a49b42de80270112086c10e892d079503a60e581ab0a8a154c7ac4027804a00ac936802f0ada005c03480470112075c0e8957901d20434196802722f622b4440889f1176067c3868f671ec10436356831f06b503a60748215043a0432074c04710c207f48d740898b0a005a017c01725d600940158017005e1e9c0238069064a03a41d28088821b01a4192842900e902262de82fd0ba100be00b804726fa0094015926d005e005a042c27f1f3900be2c8802f06d601a41928047242a15fc214814b02f20c9c20682b902ba0fac5278446805f011c10e9393043a0acc1d88149062500b609b808529324112015c017004a00ac023806913de172421f83250b7a10a45a68075081a1314a4886d9024900ae00e8016803f2ffc5e5827b172d007616782d1008e01a44f78443064a10a417640178b7a005c2e78025002e515400f802b003a01f401783cb098e2bfa00ec025003e0eac00b802d005615fc00e80890b7a4fa42e686b516550226266881b04420baa00ec017004a0acc9c6801f05a2565c84c82d508b60eac016802b0afe173435a86ad0c62133420684eb0c2215740b282ae802f007c0158025021a0eac04480250056007c08683ab24da16442bf85bd002e0dac14f81fd116e227c30588ba802f007493685bd05aa0b4416782b300e250c400b80291116227c13181dd119e24847ce893f11750436016801f005616f421f845b021a24b40d6855d07961c743cf41ad8b7a009400f83ab02f600b401583b1061206c41598019293a43bc0118bea821b172421f85910056043426393c1003e0eac2de802b036e206c110836b01a23e740d681ee836f0e1436d853e835b206c9f482e7282e4c142fb8684821b00ac9e6845b003e00bc01285c905660d841ad82cf05a216f49f483ab0b2200b4015851d0afe027c263810d21521a140b2806f285e4a5c5f584f701a23e740d681b704fe2b1c5648635055106de50c8a7b14ea24a453641ad95362a845438929144104360c5816481a306b406887050e162b32068caa10dfa2a8a017c02d0aba00aa016c5bd005a173c012802d003e00ac1d5802f011316442bf85bd02f6174414f835304c22be2017c025005a49b400f802b075600ba00ed5f3003900be2bf802e80e3142c59e402f8b2216f414f85d903fa3e72016c01f0056009421f802d28aa01c4017807d07960dec87e407d860e565a017c45b003e01c4012802d075600ac862843f0afe16f42e686b50d5a18c4266881b0a720e1401782b105ce55f408681b0805f00ac21f90c5004a007c22d83ab005a173435a857f0d5a18c4266881b00e251540db84570656565c1599099271a140c20684a1092e1054044802f1f3a0be403e8fcf01a227320dbc90f067a02f2038c025005a515400f845b075600ac8628457087e0cac2bf85cd0d6a1ab41a38631099a206c29c8b0503060b9cacb82b3076242649c68503081a128420a802f1cde) (ReplayFast.packedGroup 6 0x7c04f801705f2004c01380650176011c0148157023a00a602385bd0b1616440ca8df300ce4fa436b8029138e0d4ca7781dd019e0f2a05dc09f002e019401381b71ff210cc7df8fe71f0a39440fe860913ea2a9c2ae81c680cf16f42c585910b920a7a032c01f013e005c17c80130b7a24b49f48067008e086c3d38065127a17ec2be81dc804f027c00b82f90026007c0138115008e02ec0728157842a0c1c2de81e506a624b41e240e58176027c00b8027023a045205dc09f002e0be4009801f032a02ea013c01f013e005c17c80130b7a019c10d87a7004e02f4496893c804f086c023801f013e005c17c80130b0206549b7893d03ba15f42ff806519de504c17e401fa11a49ec013809f002e03940ab801f24c6018c7fc8f851ca208f410e401f82ae073c10a809f002e0be4009801f004e03940d6804703ca19547fc82bb0db61b5c35c8b190656098c15f8a35148a28bc5218201147d073e00b801f01ca04740ab41ad8b7a265c4ae82cf2b2e00c4342415781ca027c00b8115836e04520a4c2d505ca088208acfe71b9a3fe47c28e5103fa182424180372b45039600f809f002e0be400985bd27d2039402382110436542c4388b55017a15f432a85f911ae04dcacb841510c5039601385bd27d2027c00b82f900ce0974ba5829903ee15ec10c863680cf005c1574027a11a009c04f80170359009e174809f002e0be4009811512ba16f40138ff901ca019c0ab81cf0291055e4ae81b708661eb45df8bb326de1bd45e040e5804e027c00b82f90b7a03940ab81cf8e9a15b20abc027022a027c00b82f900263fe4188809f002e0be4009895d01f9052604f801705f216f49f4926101d20c4486140e5813e005c17c801305d204542de89f90f5a4dbc072830d002e10cc04f82f900261ad44ae85bd0bf21d1423a862b03a5009e1748115003e027c00b82f9002616f42e78443063e011c10a81e5004e195435c86250d1616ac2fc4027822a073c04f801705f2004c174831f042a011c4ae85bd0d6a1ab458c82b902ae1d1431581490972009c2b68ff902960aec58d81b8804f0c7c4ae802712ba052c28141e58b7a07942be8156863f25743d6936f063d0ba604f801705f2004c08a895d003e16f4137821b036e10cc17495eb04ba15b40748bdd0bfa30545dd8c1718262fec3ba8201065e2fc2174c017022a086c157c1b7013e04da0d6d123082a5cb40d5cfe71fde394430d8f08822b007c04f801705f2004c2de81b1055e06b40d582e9022a0c449bb85f90b560c9e30c86250d710c469b7838905df0e1c88341158d5a02f47fc856d16320452174c09f002e0be4009890f132e4a6416989ec8357007c15782990355022e023890f132e4a64188808a855f027c00b82f900261a7c0fad123082a481c2508fe702563fba0d8c45b0b9d06b614c809f002e0be42de81ad27d249847f38dcd1fde3fe47df8f851ca21824230823d03e906b614c801f0357005c04f813b023b011c2de85cf22b24414221887113fa055a00fc09f002e0be400985bd0b16164c2c885c9003e0a7c08e8099035613fc2fd81f302ae086c04441ab813e005c17c80130b7a17242c58591003e0a7c6f986d7023a164c2c086b90052527417482a8811306dc09b402781d2022200fc027013e005c17c801301d215b400f895d011302247fc40bb8b7a4dbc6f9402f99de504c0d8401f804e005c04f82ef0ada03a47fc8fe71f0a182400f4027802e027c17c801305de06b42e481fb004e105405d908d0b2616040178ff900ce3e140d584348177164c2c094ed055d009e00b809f05de164c0138ff91f0a3eac0d5839317fa2edc84682411215009e00b809f05f2004c17781ad0b9207ec2c9858129da3f9c7fc8fbf1f0a3ae401381fd1ca200fc0d580bb177907ee2de87f703f637ca18fc2bb1ff10bbea4982ee85fb33bc6828d07197e318401f956e85df164c2c08017013e06dc1778fe71b9a3fbc7df88cd1ea10bbe04f80170b26423417742f9854a340a067c21509fe19e42d786010db6033a175c06324c6587c03ec3c900fa0f2a12bc1872321033e06786308027004c2e6421d9ca23e147a881fd03561c52009c013002e027c2de93e91be61b5ca48818b0b16164408e85930b02095a08ec5bd012e116c14f40cf843a0854b1b974f20b6411426780cf0239080e0e38f4c83db090c7d58e510f8e3efa0f4ce391f4615cc77a419585ba0df41bc8894827706dc219810b9532298c55582811f09004e00980170b7a17349b8844304064fa40d386cd2922042c0f4804705fa04ec175819507860bfc0ee802303d9065622182030d9a52442c89261077e065482d89b5019a1fc2175c13b002617349b884430b7a4fa400b81a704061b34a4881e905fa116c2c095f9183a027c17c868105d61cc426f923904ad0bae17e831f09ca006424f4195a9320baa09dc0130b9a4dc422185bd27d2005c0d382030d9a52440f482fd008e06541d9905b011615ac09d40279fce39447f780271f7d0bf6023821d03a21e3cb1b4195802616f49f485cd002e4dc410186cd2922069c22d95f9032a0be434082fd09be139439842fda4720594b6242f983d216f49f485cd002e069c0238bc4832b07a402380130b7a4fa42e6801726e2069c22d8581183a027c9308195055f2c8c7278e4d0d4e37e20cac4150ad2)))) (q (q (ReplayFast.packedGroup 6 0x53fc1d4811a810f004c00b802f01ce32bc0438a0f2ad20b147ce8f7101e62adc37482c0810f00bc1dd83a9251653fc2e685910b1657e40098caf002e021c0ed89b5282a022492c910c810f00bc1dd83a9251653fc2e6858b0b26160400980e7195e0064149909b282e1e0420784cb082a1ddc028817b010d039e59285910b9900be01786650cce2b446a840958dc61b74167861706d502160e5912280ff047404a8032805f00bc2e68591002e063c03f867d03ae034427d407f8b9a005c017818f0b22162c009808501a2049496c807e810b00bc0098f9d04ce0b1203fc36b039a0b445ad402f8b9a16442c58593002e004ca7f9493005e081410c867d02360b7c03f8ad1216a0a5203fc5cd0b02004c7db82f1010a01fc93b8d71022e380a042c53520260944763407f9d661a9c7eb402fa92617342c88593002e004c14882432a1201fc167836b15a200bc7db407f8026173414895090486524c2c8801702022b447db8593005f21e429a4017802e01fc64285cd0b2616040738027005e16746798c6519222cdc669407f802e32142e685930b02039c0138085074a00b409e9637039e06c47fc807f09a5073e0658152836302142e68591164a004c0d6ccaf02f32b9c079c1b501e504f604283b1002e039c01383a5005a011c8cd4085990a005c07380270b9a16442c985810026021433e81d706b60d8496c815d15a20442042cc85002e039c01385cd0b22164c2c08085059e0dac09880d1022104c60ae813d2c990216642801701ce009c2e685930b02004c371808515a2052c23d811185521674269408581ce009c02385cd0b220daca77802323cd009e2e68013296216442c98b650866009c5578aab010a2a645928caf02f21554030900a810b1c1404240e78b9a004c64285910b261604afd83b529262d940d886e301ce19f419c40e78dc60ed4a4995fb02222b440734111876a0a44080d6a506d5005e64280170b9a164c205832500d2105417282e1190a004c080814904d6073a080c6670cca57ec1da8ad1190632e42b98d00802f17342c8858b0026005c22692590222099c08083b1074a4a2c09881ce820304440804131a05a2db428f4111802e17042e6859124b211342c58593002657ec1da94930362046c088829103b60acc84d826d2516104c24d918a802f004c2e681ad02620e9413383b1251632bc2e884430b22162cafc81cf03a240b40ec851f0826103c3c0849b09ce18c434e8349002e06ea0e7c5cd0b260cd2098c1ad020317342c8858b0b26004c08082dd059e16a41b582670262250c3d641318b020734900835b120a076c01580d1026104062e685910b16164c2c080130dc6099c0e6902d0cfa075c1b0815d128604020e6c2c51f3a2b44019836b067e0b4427084f725a106b62e685910b2657ec1da9493035a06c61da85cd0b020b3c1b581b10522075c19b810083630b3c16f83b5216a04020d6c5d1088617342c8858b0b261604009811b035a0a4208dc1d1043240b416481d90236505a0d6c6e304da426c1688073081e0dac20a83388357156cb2341978986095a0cac54f0a8a3f920bdc17b043e2b1c3798aca82f72b0c55f86f11579055e8a1934882771074466411d8e061f0208bc41d16b9019616c8064822b10bc1ce410b8aca2662072c58b1139033e02093b081770144574409f9426487a03ec66320bd019e2ad935e8037011c00d406585c618ca00fc2e505c2098c3234017904a065a009c09f002e0be42de8013003e019c032871700fa01542c985f90cb25cb42be817b2ce101f603e801f013e005c17c801300ca1c5c03386b30b7a45249f48df30bf215f405d804724c242441e140bb802e007c04f82f90026019438b85bd26ee17e42d58df303624fa48a48067036e05ec0e68fbf1ca215cc784407d803e027c00b82f90026019438b80670b7a0092032c09f002e0be4009801f0d6601f405d86590b7a06c4072809f002e0be400985bd00fa06c405d865900c902ee05d85bd003e01f40d88067013e005c17c8013036e042c06780bb0b7a019c3d6809f002e0be400f82b10602004c35986a9064606dc2198a811f55042e3d689f90e260c3c490903b03e617fa067d20722465cb4275872f0da206aa05dc07d021602ec4f980ce8177027c00b82f90026019c00f807d017616f40d886b315e605a45938f84821702ec00f8067013e005c17c80130d3e06dc09d810b240e07d42759352817701f405d809f002e0be4009801f0b7a06c43598659019e03960f695d8819f027c00b85bd00fa06c406740bb813e005c03381b70276072c085407da11a01f2044c0cd095a1fc407d4067a11a027c00b82f90026007c35786b30b7a019c38b83bd00fa17e498c857d051a2622033d27b013e005c17c8013003e1aa435985bd00fa419c221832327d2019c8a4821104ba06dc14c8219254e02ec3cc4067803e16f403e927b013e005c03386d10bf215f4a858088819f0be4032801281770754028816b162607a203ec01f002e16f431c8067813e005c17c801324f6019634f8fe71fde3efc7288029807e204200fd08d24f6007a013c1b7086629ca00fc01f013e005c17c8013004e026408b802900ce0bac0324029813e005c17c8013003e009c08b802900ca16f449693e924c201f2032c017013e0be40138117022900a62e481fa804f) (q (ReplayFast.packedGroup 6 0x458a0d6c18f00521b0c00b806f035a00cc2db8832835b01bc36186e7002657c43718aca832b192c9c0418f82f201fc014818f08da06b20c7c07f032a005c55c807f031d06c69c28992831f348c0c741ad9cb6116c64f854510063c4a0cacfaf02f20f3c014803f2e71063e0098101004d05e603f8fc8827b180c2a486c30be101fe03f813d00521524179922680ff04f42a4802908da1b0c00b86e7002601fc3719509030a21d43018061126a1f9c3f687e129e23e8c64280051c7d058e21494c880ff01fc014413d82c604f401486030d86005c3738013211a05e46af81b1159505e6846971482c7058c09e8029211a05e4714841d0c063bdc3f390d710d23dc20bcd08d002e01dc01486030a921b0c37380131c8a00ec20e8ef70fce1fb43e687e107ce16042e6869f12020c9c3888c29183e0e34219829521362c1a0b1c13d0052005c0098163190a180c15286c30dce06546af8063159641c43714163827a01dc64280290c060a9408d8e290076107477b87e70f9a0f9c2c09483086e381a08dc0170dce004c1da93b70202542433295f3036e10cc08d413d82f204f4014846d0a92180c044818f1ee200a400b86e70026058c3719509030a46246d741638c0615243618c2902c606b4864814b09ee13ac26f8ae5186230841618c2282c7180c2a486c3185221a43cd8b830fd652340b19360831f00a430186c30dce004c0c741b18dc654240c2918882f304f400b802908da15243018089036205e46d441b188da08446da85b7047e21a44a092ca831f2b2c6579509052904f609e818f005106b68648415290506561088c4d0201063e01f86030a9211b4acf413d8052180c2a482a508da005c044813d02f308447bd413d9b5230fc0804089806e567a014c029011103360669490805300a400b801302f211842a481950a921184304818f027906563048fa907264234724824109021f9c3f687510f46431c8c3828b1b8a270c78041798026005c014854908c218240bc8c85031e06546b78c852192052c20a8ef70fce1f349088a0b1c290656230803b083a166c9cc8581094e10dc70a418f807e568c2404179990a392424087e70ea201847e1806f19fa0a94a478f010572491c6e29661219652644d8402980520222080d3b704b20954a2991f28053005c08080288293107445f41379006364a014c0131fb604dc7b88029211a38d2014c6a5005104de09b813da11a39b209bc21108c215240888db92bfe5292088d4bb2851040600b8ab9002603b47cd85490026321473689a30422514c59f8de903ce3fda076c0131fb5005e08880ed0dce346c00b40ed8222040409e813701da181436182230dce004c6428faf07260524a8483d5181505265f18caf17b504f6088813701da04f43738149191e005a0a4c01718b6318a09ec6e711a2005a076c6e701d904de08886e7002634ac00b412b985232bc5ff4117800a1f9a088c6e7054a005a080c6e704de03b655c80168117378c78f841d19c50226009900a810f1a94a30407f8c06562a013c02701da3e32016c4a71e2d005e8468017005a0224023865922ee01fa00bc089002e021c00989010222005c04480870026240415d4087810e25740454087808e55e44cb890f010d03b6302900a81cf28c4519833314590226073802d0026099c00b89010112164c22b9207010a0c7432984af02f6495c7ce814905890226073802d0026099c00b80890026240408b82bb12ba265c48781ef059e04047b887c901d9039e016801304ce005c48080e7240e021418e8c1d02f63e74162814923c9039e0168013002e240407385810256022415d813706fd02261338f9d01124032095c649068d039e1338901188a039c4ba812b026f05ec01381b51485039e13380e7025702247ce40e784ce240415d802712ba265c5418a670a9e07bc0a688df01ce289414e957700f236ba092c037007e36f208ec11d006e00fc6da866f1b8904762a7946082372ff460d86f5183d03ce11f8e66805b004c00b8901005a448c9038085063a307434685bf239e0ed4079900d0026005c480802d2246481c042831d183a1a342df91cf076a03cc25084150d3e04ac80c40f3a1864294210819500c2348a016c12501e6005c08e802d24be046a016c261138e187c08d83a9077600b2092c0f3076a0476a49811b90f24032079c013002e2404079811792ea04460bd81b5148a290c3788a4881e7004c00b890101e60aea080c14108f503ce4ae8371132d039eae1975d23d1022604480e72c8102067f580811f99039e30380899a8a39d480f8ed91fc6355c4588df080ff3e747fc8061005f39847638b371f9d005e017801701ce01fa043d1292cc101fe0098caf02f201fa040ce5f166e3b12016c21b005a466a00bd08d002d01fe7fc80612019009e30486031f35005e01780170b9a164c03f8081004e03440098ff90cbe16748098ec71cc2093c7e740818b9a164ca498b65026e018425e407f8b9a1644009957906d60b44167814d010e004c2e6859106d60b3c37182d12af2243c00c85930b02009c135804703ba008c04884f109ee03ec088807f01020cec7b8408784da0a42017d08d2392004c00b802f01ce17342c08593010e022410281ad193634bc680811718a9022616a82e1078a0b94009826d0525021e2e6858b005e005c00980872116) (ReplayFast.packedGroup 6 0x1d47358de71d9e073601b8ab280eb079c80a900908c201d47b48e6b1bce41dc9a689710e9d01d6af990091a4a40540e6962b1cd6408c0e780751e45073e1dc861b082a15a40e741cda012405423081e709021f943ef87ed106e1e8c3f387971a4a108467285990bda50bc25d81992be60cac0ed85290a4e090c36081e9047a39c473981cd0ad25a6a0f4c375050e0a141b387bf13d21b1c343923683cf597480441e580c239420edd42f29a621d20e7d6b9039d07662a18abc80eb10842b4814f096605045a684410a12452433d807483ab5af49078ec283a708f4a6f401f803e18c488586cd0f220094396412babe6256c09541d18d56253a0e7c94f039b50bca4084c50d5504ae037942f19ca425426b84dd0aea04ac292417588b254c421188832aa6025c0ba41cb8a8e4dd20bcc0e9157905d6034840d00d2137468b851f2c31058634f872a827715447b1401d80d210bc20684cb098a102c00e84b109ba442cb0c88212c6d0076217840b169a54c44ab8441003a208403a412b8f22135c393869305da113a092c26717bd046e22b955308225d1a068c885259e27ca054ccaf01a1022e013808b0a920c7455e408b804e004c3018d491391009e013808b200102569cb906f0a35022e01380170dce03a42b6801313b6405a013c08b004e02547d788690ffe410c6594095802e1b9c2b6808b0a9a009c00980950152046c361846d024a116c0b08af1185218144018eea824b009c04580170dce15b404a80130152046c361854d024a04ac1cc80fd1c59049608d846d0d8615343028124826f028cbaf874e824b38b49eb81248237004c7c8811b1cbe04769cb87550f12587208dc01302c2504478b40a98a9a1b9c7bb8fcd0c0a0e64361812a812b005c373856d011615340138013012a02a43618fcd0236397c22d93bb02c2047208dc6c30a9a00fcb3a8ec50422376c83b94610eaa1bbc08d40a98dce04ac614838d120254243fc942b05210256045854d004e0254054845b2776058408e86c308da0f3c5c58125901a3ee208ec26f1572004c6968ddb1e2e573c9748c350ffe105420c8581208e3faca94953d098a50bc76240a9812a022c01380a91cb603f6baf97368153004c054854d1cbe00fc07e8ec50422376c83b94610eaa1c1408dc789257503f623781772aca4e5a054c54d0d861bac72f803f28c1025600b808b0a9a009c0098fcd0d8611b404a81612a1a3be204ac0130dce15b47208fcd08da1b0c2a686e70b6e02541088dbd024a41dca30874f0e0a1cd44f58caf132102562368eab02ee094494e408b802e009c7ad4089aec21b7434a844e80ff004c7b54027804e18242a480170dce15b455e4027802e1b9c2b680270a922af2013c0170dce15b401385490026180c03f80990112022c71a8f3908b602547b883c9116a1a94601890101fa192420d409588b605840548ef30ed636ca045c6030a92118404580ab012a046c84689f08237152423086e728521f9c86b811b08b62bc40bd960d2dca0cfa08dc8691c79025610880ab08c2152408d809513e1046e2a486e7027616042e689011cda49cc1aa833e8117389422d93950096200c77240898c0611842a486e71c923d2422d93bb272a3714578804b067e3c044578b8b071a048c86a407f8c0601fc30186e701120f3c3018549023604dc08e93bb1c0238f40bb808b2c2104de230854928521f9c3f290d7208e54f44348ea6823b11842a48db91ade36041ca845b02ee1b2c0d2411b88c2047408d93bb1cd90476230841d285204ec3f28581208e1734a9e869f1c024a0c0b08e86823735bc04ac45b02c204da044ce251d224eec4fd95e680ff11842a48eb11c923d240bb93bb1b8a409c3b087892c22414c7d481611e01009e2a480170dce004c2b680270d86180c6148caf120202543fc402788c2152400b801300fe009c044803f01e711842a4959e81133dfc10880891b89009e0098fdb004e08440098f6b007e11849b2841d1bd101fe009807e81172004434407f9fb64e5c3a7802990ba3b4200bc029002e01fc7e3808b211a3962045c08b1f62004ca51900481170f3c6428e59007e004c8028c851cb2022c7c586050dce08f42db824701461d5c3a787a30e6a11dc5d08b1d2a1252345ea81791795022e68e8d1b020101fe0148017002601fc04580f302363ec4123887e82374234733408b8026005c014807f1f6203cc08e808b0c06153c0098fb101164234231811b1c5d022e7cb8e670422327c045411da90e3f542a786a50a2e45f43ff40f39f6203cc12080a10ea21f9c577901681e73ec408e94a30136153c35280f32c0904767d88f7904221a9408e407f8052321403f8e6282370f3c1088d690b6e10740ba407f8052004c03f8609023600fc304823d28fa1d5c3a887a3106e1f9c80b84630b6e091c42a922682f31bec143411ba90e153ca478efb02ba290a03fc1790b6e05e4231807f054a00a408d964f1ef1046e08d801682f301fc1528029002e004c7cb811b8422046a03fc02900262742014c179079e00a40d6807e836b0f3c0d6c60508da0a820c7c005106101fe03f81ad036a00cc0c78029002e3e0423686c30b6e4c1c40688310a56449c2f741b5835a063c03f80290d86005c373801304223f241e781b51f5e10cc5b28c1f240232bc4808bf2836b11b49db82430b6e))) (q (ReplayFast.packedGroup 6 0x181c7fb411580c23aa475e96f7284d04269f987e70ea204249b58230821301849cb8fc2814f00a40128061005a004c93180a7000a3ae2016c025005a00a2073d2eb1f0d03869758f8481a30ec41d282e6814f1e547e1402d80c21f72012cf8d004a402402180a7002600b47d7402f881a52e4414402d84764f5407040259f1a396c01280130052498c0168ec7000a404a016c02d004a00a493185630d660ee44dc872d0d9e00bc97580d11a06483c647402f805e00b401286b30dfe1732017c23d021100b60128029022a19649758faf0482004c931802f230e1d3c823802d01cd04567d7824102130094951802925d600940099263021248340734109a5d6498c04092eb24c63b040848fe68103004c04040e79f9a04cc7dd40259f1e00a493180251cba403c0028ec2805f3c5c7828e7f02123be2012c0290aba22849759263005e4044368802507722bcc98e86770d3e349407386850c720e1458283f509ca42e408a8dfb1c9a1fcc49b411593761d543cd8519094e3f2a073c4490356442a012c02f01a605ac017802920223ebc2ae88a124c61b4401285c50b86039c2208049085e0fbc8528c2f18c608fc5d640e78aba498c3688025089206ac22681571f5e034c450845d044e0efc692910b0cee1c9c6b980e6804b1a14012838512f900be78a8029022a00bc7c64115808a1574975814b085e474c25989a107e6110409281150c720daa017c0290316157445092eb0296498c01786d1025a0ee40ae897d07d603d40c4910b0d0904b6014926325d600bc22e80450aba052c28e819900ee3ebc0b1812d04821cf20b1c55d1142052c931816321ca098c16c82d103e6466a0b1c91f21f606a42268226805f00bc7f6412d962e2b4c40c8556824b0114182830f178503d615e83448053093c846802881c33f9c326900a8123119476640098c0e3f6a002c24b08e216dc11e800500121d740964029849e196401480e11cde10a41278f9d002653240098fdd204a316c769402981c2093c0148e31030215a400981631cda398c3038dfd0a860492014c24f01c200a47bd818122f208547c94029849e03840c085690852004c04883b90d661cb436094c904ce00a47ed88df0c0e2a0a014d3970eae20dc014901708c603d2014d3970eae20dc3a78461005203d63038a008123093c07081810ad2004c0b180e1049e004c0488fdb1fa2181c0ec4091885201a40a5801322f2095c30380f51f620904764907b040a011c04840f5807e181c23180f484af405cbba8f248303396c7e484290026532401f8b030139038612780e1030206160308fbe830306042ce8f84830306042ce8e508303004c23b859d007e3fbc7fb860701eb150cacf40e1849e40342b4814b01c206141dc86b30e621cb433b80f51eee390477c81c102de5a2207ace5b1f1a03d40a58013038206049b1862709aa12e4280841521d103d600980f51d6a59d47f240f5a72e1d3c82380f50f0506167d7816b030a3ddc7208ef90482434c41e418582d63ebc0dd816f04ae06147c64257a572338c70641859f5e0904b4641339eee217c755402d9f5e396c7c682411fce4e5c3a7904701ea2734390885f005903d63ca885f1d8103862b4814b01c203d480040e198ca33cc66989b901c2471435984a1082a3ebc12089cc81eb03d40ae882281eb01142b4814b002603d412b8099261a018c3d88133038206140c0963682670eb40d49115017d044e3b193f481eb01142b4814b07d606ec0e19233075a416c8cd9637008a044cb1c926501ea12b40eb92590265095e7d782571eee39047dd8eab04821c6212bcfaf04ae37eca518ec484af59d472d425595760282127c01d1f31088e02192ee843f01a44a5421da08e26f210ac5432eba3bba100c14102ba070a0fec0611f0907ee20e90fe82870f740a141f7abe633ba0fac599168507b601d84ee83d3047c0f3c54b11b507462a581d0824f05cc6ba401d803a049c7ec412584960492093c083202a40242308543024e079c0f48d7f1d1e1074a14876b269a1fbc7428dff0f1658c4b1641e98a863da40bb933d1bcd079e45c8127202a402400f842900d23da40bb893a83a30f6c913412d80024192093d0152012020c0938ecf13f6379a093c127201204ae9ea801e824f4054804801f0a8639acbae91791e4501d623781ce803b0074804801f80c23fd200ec01d009e116404b9015201211842108835289e195c250801f1ed2408c09593ff1d9d007e00e8421289e20d432b804f08b2025c6929009202a01d4b1590230ad204ac210944f106a195c255809708b2163400f40758842513c250888e803b39ac804812700ea108c0348d25202a04b4b158f69081a12ec979801d1d9d04b62a1804926fa2af2093c0752012349480a8e6b084601a4093962b1a86408c2068a070b462d342b484c5099627dc4a781d10d3e3ecc3c694ea824f150c2308481291e1f9c3f287510fbe53ac7d980770296049c2dd8f2a824f06642b483b917fe2b8c096812705ea14ac85687c526f5073e01b8a0480eb402480a80751f66073c2308e6b1bce3b3ca75805915e9073e80480751f66079c6929015039e211c7b4816f1cd6433c4b394ea839f57cc7d98461039e58ac73590231bce090401b9461114e1a7c20a942f169a132c9f241cf88c212043f387511f6653ac7354075a02a) (q (ReplayFast.packedGroup 6 0x3c720ecc84702de02ac231828520ee0a4c3a787df03b2275a143d3810132426c2f9828684db12cc146842119ca175c02983f3285e132ca9d826c851b2cfc0a68a1e823304644f642859cca580c709413d8bae04f4142884702de0a34148429f9c46384c8898e6485271f9c3f287510fbe41dc0e98e64852339ac791826b1ed10a36210942f09963394a9d80990517064c16e85a92dde0a1e79d9240850b1084a1784cb19ca54ec2eb805309660fcc136c57504da064c16e85a884db108467285d700a612cc1f98575213621d2135c551024625ba08cc2e30232104c2d496ef0b41098e231967284c323c4735413d80de175ca2d8b3f2be24e041dd909d08423394130816b246614bc7db8fb1027a2bba130c42100a612cc83e83f283ef10840fb90ae820b421c0824257884242bc263855d2352102c00a807323fe16a41f88625087e260c29b81890dbe5acc09c8a02820b027c12b84210209095e210912304ae47dc7674257a55e1d7204fcab9013e421c12b8e6b18ea272212bc06108c6095c0e3934d082a448c7fa4257a6aa018483b874f0ea21f9c5778fef1ff216dc2a192c10ad222ba04fc09f04ad0906a9387e50463411c080409fa0ee01843a7904723ee3ae2014c0d7013e0904014823120ee54ec80b87510fce1d3c3ef81d8805309040144257a10e0792120c195013d076e2a184610e9e1d443ef87e713be076a118d0871cd907662308543135d074e23085430a51065603094c108e6076204fc0d7210e027c0ca81d31cda015401b806100b211947fb820f0842157485791a900e647fc1f8927d087e5a8a107c4f3202d074e0e9809f006e016455c84730026018410784f32029083e7fa816382c6108420541d388e6004c8438e6a82c710845a6855d098e46a458285a30272083c11b409fa10e2ae40ca81d304621194030824102c6073c9a68415013e3fec9508f0c813f408422b809e848301640308e551ce2115c94f8e1502464a4404f423180b21194113803724fd089e2398215802639aa0fbd1a900e647fa0f0c421289e20d422c8097235221dc9e441d980263fd20eacebd00263aea0e9cf6b033711cc0098f68813f40846a4809f202d06562398ed100263b3a0c0c179285d035e46e80d682f301bc26584c713d9052e22d939521ce012c0b3400f88c616dc080875d0ef61ecc00794a082030164128940481db53049c097332b1a0f3483e81e081af035c55c80ed1c8a37040bc81010296074c0a590770e9e410c3ab873b08e63f6400981811f524d3411f917e829701847df814b0bae01840fb8f4500de2cfc8fa93810776086409f82b720fa0c4c5a48ce48297018401b814b29823efa0a5cfc3032a3ea2076ce4501da05e40808dc081db052c77e40d781ae066c72280ed03aa04046bc85b710b10406080907683ab370407681d508e600aa0ead0770e9e411c75884652375066e7228ab901ae03b40cd8dc103a7118c9a6818188e62d940378180833711cc0cd8dc50026370a0cdc0ed00c207dc7ed8fbf04ba45ac43a84730026117483b87550f3602642a881990d12145c7e8869f031a4adc43b83af033503b672280ed1e8a3704afd83b5120a1a44194838102ba05e4a5d8aef10f205048c9417988e600ac7ed40ed9e8a57ec1da89050d220614a83938081af391407680d71dfa118c2eb8551007a225c1eb81791b8226ec3aa8789082a1544030847320a605bc7ec8fbf05e2339443a907d28a906ae17891ff28a90606ad289d281af11cc06b81791e02004c77f41799b823ab40b1c5510246446c1c689bb0ea61d2c3a79047007a0164489807b048646f206bc1990aa2018423981651dfa26ec3a987550ece1e6c06b801304ba42040b788751f81035e01e8dc50246031428b911b01ae1a7ca6b40ed9c8a2ae4076414b80c23efcb3b884681db03b47ec41018e9e411c0b140ed81da3d14080814b13761d3c8238dc102c747dc75640ed88e603b20a5ce7d29fa361a080c06103ee0402099c69b089d04b62b681788257004c00f41258ec65c0a08ad3d1272d04262318ea081c31cec8219544814f38ec0ac8e6281231184048402d80263fda015c0131fb100962c083e8802f005c01592150059005e016802b004a4bac00b408180e220aa016c02b0cb200b40158013004a005c040908d24c601847ba8e971f1238ac2328603007e2132040cf8d005b00ac32c802b0026009400b9263005a18240308267150609141238ebc805b00ac012801724c63b04015908d004a005c72d908d24c60014040402b9f3200ac9098025014e1824015802d004a029c01586092d7a01847298ebb08ca153ca4788491e1500b61b6802c814f3fa401590870056075472e402d8dce1aec7d986a5159100ae804812b1f3240240128609008e00b472380611f824bac214802b1fa6432410284610a923abc24087ed0f46074a016ce6b1902402401280a711724bac304823d0059029e03086091d761194a239230805b00fc5de8549202900960128043272a00b2014c0611fed00960128029005a029c32c926325d601840098fff1f3a395c7e28c5b1d7d029e0128061014e038401440a78052009401682a5014e10bc22b804907e2162497285630296471485286cf0d521c9c396867b075a416c90c40a780524bac01281e500520094030802d0026498c05381150212) (ReplayFast.packedGroup 6 0x21cac68f88810f153c15040318a9e021a007c029011606540078473002610740188e3505ee38ba018c08b0052003c20e93970ea21f9c3a4400f801e018423981950116061c2b180310d663e1400993811306563421f81ff013d00c60078195011600c42b1818700c211cc0098e2b00de131c9c0853d08261b544ff40318116158c007818700c211cc0ca80130052107455c955524ee12842c0814308c63e24263896d0061050e014808b272e107493b85812aaa128c32184a10e9e06544d1800f00c211cc00983cf15721cd42d8803119a251ec7c440318ac6061cb3e806f098e4e044c1853d082610fc36a81ff0b9604e40188502801f065404580290286158c23980130212107400783b9040206e40fd94cf1cf107ee20e83cf00b252f49cb874f208e1cd41308f9a801f10741ee800f14d637d2007c1991ee211cc0098109083a0f3c02c800f134615cc9cb874f0ea224e482387350fce07ec66f400f88e6004c0078e3483f750142ee93f2832b022c014819508e6020c0a141958052022c20e8563032a0ee410095bf0373533c7034195805211cc0458083032a00ec20e873302d607ec59483e4832b022c239802903320f740698e330d7e336c66b8a0c820f180c7fc40ed84b24e2204fd1ff0be6172a04bc0131cd9022e0458195005200ec20e83cf08e6018404b8013133e530481e8d0f1a2605bc02b809f1fe211842a1953f0fce1f943f487cd11321ecc3ef874b07ca16e42949409094a128c30981070ff612fa04fc99f298211cc009841d07ba4c84118963106423eca04bc06101160654014841d08e62ae40768241012e071c23b92b526621f9404f9395009606e4baf8f06813f01841608ffa812f03b404f80ed083a0abc04b82630561025e07680970096089a131c263256a4cc41798f1c84832ae4014808b032a03b420e82bf04824234160424180c211cc23b8ffb1fe6116c01d841d0a86561c2c082408583018417b8ff0857f022c0ca8ab9167e211c8e682190eb5027e22d809e81db018420e935501da071c15f814b1f663fec5629672857f071c95a83cf2c6206e4ae1968a85633ca43b58f6e81db0134076422780de211c0bc89ed08260f3441241b980c2071c95a8f0c832b11cc11380131d9e089c045802903720652131cee321b23d92118c061038e4ad4785419588e6004c01d841d032906e60dc841d18a2066a0dcc04b007611cc009841d02b6527c0fd83e5094208c40a080f713c603e401080cb0d760c94bbd85410f024cf42d2816f10d606e2118c41d007607ec1f284a100c227ec0a08ff113c6157435d977a83f7119401d841d0f9e1f343f4963503f5089e0458029044e08c47684241879e50a412087e684633b3c22d823108c600ec20e83cf1d1a154499887e70f9a0f9c2c08241a1ae27643d94231883a56bc741948311d5089e014808b044e08c420e8c511ed508e620e8c511edd08c6014808b044e107411c8241083a3b8490882310f9509862ee9404847300ec20e83cf04720f941f384a10b0220fc120800f1e7908e602c84650f961f3c82387e9280a325ca3f42278076107484695af032b31249088f22811700a420e808b044e065402e4227844e022a06bc5b7063208e4989408b81ae00a455c808b04c2098c158841d007602743a987550f9e1e6c1f38581191a3daa158c41d04c64d54a5d953f202d098e23180d484c3408420e8463269a3da400f9381048610742b982612aaa12841468f2284c309847d9408b81ae00a40458e6d00c23944231841d04c6387c160942884c7118c1e7968b0561022e06b8ab90052098c0308ab91ca24d54af9806f167e57c415f808a858352b43f242bf85a20b4c2b4867b2409098e030803b083a394c7388463057e388c95a93311c261f9c3f287cd07ce160416097332afa098c7d942c1aebe399215fc0611ca6516c17b8e6481af00a420e805d1cda00a420e805d0052118c1e780d7057b49143ae42b1a8b63882157c4632cf10aa6900835a8543118c301959e811711cc731808b1cdd0406359964481af39b40808dfc805300a406b8dae843b0154634859509b20fc20fec603049d035e01481fd01ae00a47bd40d78052035c10e829e830310840c0412d849e1b9c096429f8842532210ec47302c7004c7cc40d78052421c06b8e311d3a00dc232805924fa05c479a40d788e6058c00980d71d3e0734719416381ae058c83b821d0e9d058e28e8df502fa50643ae90470ef61f944e7948b1c0e4a7c23989bf049d0426232810881af2ae40b18f92805300a406b8292820b411c082429380c23732135c7510ef6270206bc0d7005209aa148cde113163642145c5b7047e0c6421c935684af004c6f3416382c6095a143c2251882365a142cd7f1882368a136d0471b42377c082c177020a002a093c17d024d09ae21087ba83b3150c6ef413da08e0944a7b95cc823305c484041058bd24fda014c0d7210e00a204fc84700de026408c402981ae00a4082809f157204f413681d883a7261c0e941d995720764a9d85d7050e0a7c83b874f0fbe175c1438421285e12eca9d828502de074c7b4826b1e390a16210942f0996339455c887504b20a149fd41338d3204ca143c421285e132c672953b01320a2c42342858bae41f4ae441d9884250bc25d8ce52a76175c143884702de07642a18e652102))))) (q (q (q (ReplayFast.packedGroup 6 0x242398013053d00be210929f00de02640174033aa760026004800f1fb10026846800f005209bc00480331c8e2564757824503d6431a019c00f005200242398013006609bc46f82671c8a118c449924a806709bc46f8eb11c920164a0280370d61002600780091fb100c62318607012205fa004c00f08e6004c7ed8009001e00a40198463082a33940188e448067003c014846302fe3912018c599006e2d0a004c4730026003c0048028801f00c46f3800f0062012c04580330196107402c846529c200ec20e846500c2182411c80af04ee4f9c5dc874b02de1fa4a0d82c7098e50b481140af80b2119448880b1208e1f94a0d8f69033a02ba025c00f011600c402580cb88ca10740688ba68097003c0458031006601847fa84731a4a15745bd947509420f7426380cd20422c1440d8d430272454c281815b009603dc07c80cb060a0b9a066cb7b28ea34f46a08e6b094e033465140d184de11cc304801c811700c4007847304de22e2019c0310116379a018c03300c200c46e64091882a33846724031a11a11cc00980331bd200cc6b58031006602440ec8117244d024601f860708c601cc20a81f5235100ce045908d006611cc04b408b801e10741e78d368067003c0308473002600cc0458ff68067003c019808b047a0242066c03b083a119406693f303da1f941389710819b09d413e85871249024620e90c700761d3c82387530e960244b5b87d11225024623980131da100ce0078033019a08f401d841d08e6004c04840cd883a01cc0074091acca405a045c41d00e7118c0bf403388e6003c137806f00264f12018c029001e00c40198073001e379a039cd6b00e611cc6d08013007e4e5c3a7808b1bc6241c6c0408b84da35f2039c073082a36842398013163e37a49cb874f285e12ec037803f079e118c4b595df010f1f7c048407388e6004c9cb8891022100ce018808b001e00a40198073082a515c84780571ada00fc04e874f208e368c6bf8465266501ce0198d6b08e6004c1ee803f013a1d443f3807315de37a2039c473002610548478073035646a2019cde708e6004c0198d5d1ade15440ed403388e6004c9cb92770ea216043f39455168a554423e40318062003c14940318116534400781fb011600c40078029157200cc0438d6d019a11946bf40cd81aa37b2043c09928b657cc0378847167e41c46f0816f08c2033420a942f0976021c14840cd8432572415980190b02556414e9586810f057409f82b52752135c07c4033811600c4007802907ba11cc55c814300661054066829d01a2423c8d480731bd235ac04381aa819b050462695fb086e054c35680cc8287211c0b781431ad642046c74143967e0ed410085d529f20a32068cd7d1bbe03446c74127aebe1ffa084c1050fc90386baf919c81af4f2cab1409184924b02045c0e1001e022c0188029024e07ec0848195079e035c0488fb1044a36e41a58286812302441e783190286378c8f685b10291050e18c85b7262647b43f180071af61d8c9994127801e11cc12b8029001e00c404580e102120f740938a3b0305049e1e780d700c2049c6e88d81063211946288171082a5aa43344127879e118c98985b7000e1ecc3ae93331af9035e6ba8da51b2e119412885b72332035a084c061133a052c08494c11b9d04266d18ded0aa201842318dcf22fa0c642db88470f0a1ffc38d816f16f20692070c00f011600c4014816901c2049c084825d08e6004c0a14109815606e41e781091ac235a44f891e9063216dc8f64109a72e1d3c82181091b7232cc6f1410988c6574c8be8fb081c3022c007802903f606e407081691ad6154401f9461021221b20fdc47304ad03862a881db1ade36e401f9397063208fc9b2875701c21d3a0edc3cf08c634d423e41b99aba3694a518d96832b0f3c6d18d7f1bda0a141a58de08307365c6288224829311cc0098de908b62c7c6d08473002602442e88b8b0d3e1d743f3880d0a2e536c3ff90430e6a094c2ed8fb91af5049e0c88a29024e367c0b88d7a828735b403093971bc2076c6e74111963e54fcb40847c8213290c23c88648117003c0458de681a3150c437408ba11a003c6b5800f157200a4018808b07ba28ec239800f002603446f4409fa67e278cb5c829511fe06fa045cd6b0116027c7d8803f08e6004c6dc975f0e9e575c051409f8116027c045803f08e6004c0688de311de0c6411f846101461c6c3a7822d28ed0346231828a811711cc00980d11ac235bc0458109298635c2084c1410aba0f040e0818903060f042b1933f2d720b22068d35500b9027e02e8d590d4e35a2045cd6119c6356a019c05d1ad500c66d7800f81163e64846808b001e00a4718803108e6020c20e8f352df23a72018c4730026107479a95ad2699003e045800f006200cc719808b1f3a00a41ee8473004d00ce0458473001e3e74018803300520f7404f80d108e61194230844481a310741ee8473029250a43f287e9208e1d2c35f8cdb19ae4e7a04fc029011611cc0078f9d00620f740134031811638c4045800f1f3a00a420e85730a9e00c4777855d013e057451e409f9f3a22947b840318a9e00a40458473002600c40848110806300a420e8573011600ec01880871de500c60458029007615740c380311ee259f40308ab90282578c0ae8c2701a20e941d892a703fe) (q (ReplayFast.packedGroup 6 0xb4239801b002600c4736801f1da20024108823d1f3500c601684730036004c004801f1da201841118ff6805b00cc016804f006200cc021803f005a11cc004826f002e181c231896b038d013e0198043007e00b40308473001209bc00b860708c6007c7468eb925d60f647644043805a00cc00f800f1d5a00c4027402d806611cc004802d0086084400b8f3500c23e1497595d31f25010e01680330136007c00780091d3a29ac42084151d725aec00f800925d63b2401995d31d1900ce23980090066010cae384730012022c13780170c0e00cc231801f1d1a536c03087e51d724bacbaf8ec8808711cc004808b04de005c3038463008638842a8806129b639443f292eb08521f7c731942f012312ecb0b408b806611cc00480912b8e022a048c0091182010a045c01b00124eec021c01f1bf900b6004802d042202ba016c0f1003f00240168927001211cc0168069008610a4947811f25d6007c045801b0026405c0f38f24803f11cc004809104de005c045801e8123010c04584730036004c0048091005a01a49758429251e047c04a8551272e1d543c49293202d0256021808b08e6006c009800f00123dfc10d80ca805b0184045802c8123022c004809500d210a482a84730036004c0488008812b010c030808b0012011c23284730036004c0078fc31f12572c0e3803f04364cfc8f38fff220a153ca054091802e3ce2021c00900364eec021808b811602443038c40811702541e7808b012201840048f8525d616dc06b8f92812b022c048800f00123dec02792eb03a23f42045c08b0012086c0558473012e017420a80952aba429c011949d18b2029204ac0970116006c004809103324e5c3a78755208e1e6c04a92eb16e605dc09d851b1e35025603081990036248c04a8f08812f022c004821b012201840078fbf25d655747e88efd007a241a045c033079e002400d93bb012207949758e630696022a048c009012e071c034809108524a3c0a292eb013e3d8cbba8ee0813f025c0078f44812f024404b800f08e6002400b821b267e018402382a52d7645dc20a91e7020e33bc9f9805721ee1f94115828e812f00fc2398009002e086c99f8061008e1194b5d9177082a479c08396e72aed024600484730122005c00d908d1c41024600d908d0012011c10d8b41038e28248f34033801200cc00d408b9cc60424a44407f8782027a016c473005a006a021c473012e006a019d3bb0115007e03f801b8122007c021800925d6006c068901500665222021c01b08e6002413780cc80373e6400d80f3001211cc6408ecf01e6002402192eb2cea4052021c0f3001211cc640944700b9006e00d806100863fd407b80088087010c048c0f3001211cc459404381e6002495a84151cd6010c048806925d6023480a811f02ee178a07bc9271e450246a2380f280373da4079800908e6320400d80f700ba105415282172892405449397751e45006e07b800900360414a688090820b002410d80f31c460ed40988e1300822d0420b8e528037002407b8e6b0036041421481c6820b002400d84151f6656bc7918ce301e503de0048473002e3cda079c00f1fb100be01783c1087e1c7a078c00f1d59032e0048069001e4bac214955d1faa4a3c0f48f00815f003c7bd40919682071a045c00f1c89006e00d91cc80cf0e1c1fa404f801e0612017c3c100cd003e239800f0026002405780910116013c0178063019608f44bd801c819b005c7b440cb815e11cc0b1800e812302bc030808b012211cc0048017001e004c2eb8e9f1d1e075476580d1084601a420684bb02e6032a045c00925d6022a065c1d3291502be239800f002600241088ecf0123002404580690846003c20684bb009e11cc009802f25e60242017c00f005e066a048d2eb2029022e0078473025501ce0b881a2809f421c2398215001f003c32c8008805f0024239802986de005a007c01f0012003c08d804e801f003c08d8008801f00bc007800900523e7c80d80d12766522476a80338fca05dc4b14029801e00bc014847303f900a60078033005e00a2025d1312abe5272017c00f006600bc0258f6b0012084490a806908463b5480d97450819012e00492150096013e0198f688097002490a80090422003c7678551001201a4211928f023e405408281772e6900be004802f1cda002401780331c42003c004802f042239ac6fe80092e8e12849668e628067484c004402f884620d4208944e805311cc096400fa5d6002603080091b9a01840048ff5211a11cc009806100123fdc0179123082a003c0148061001201cc728402f8012003c014806108e638fc0098fc308c6181c13781b712a603c2004c033211a00bc004956b001e00a423980131af2358c0028dc4805f00bc019c0091bcd00be0198473002600bc004800f1b8100ce0048de708e6004c0078029011611cc009800f0052358c6e28031831e00c2004c009009e012c019800f00520a942108ecf08ca024420581e101a232dc82387e529164052048c00f00520024019804b009e3b3c210883504de11cc133962b03ee00741229015204225440d6404f801e00a4019804b1d9e119465b804f0eb9012eab580088067002484380330096003c014826f08e600740688e6b202a00dc079404f9cd61d44923402f809e00ba045c26f053d012e007802904de) (ReplayFast.packedGroup 6 0x83422980ff22b610c42ac946f1b76017c235973b1b0d03fe1068139002603fcac18d8681ff083409c801308a616f407f828f28b2159c120946f082a0a546dd428f81fe083409c82c51b7e36640bb828f13750b1607f820d0272004c2188f450272090410689bb0e9e0ba47e840ff841a04e400980ff28b20acc6b140ff841a04e400980ff058a10c42128dba81ff083409c80130b7a11ac02f82c5082a10c407f8dbf1b321b0494281770a8e4a22162c2310271083609c820d057f0bac009420d8272004c1068567047108361068f1b057e0b14106846f039e3b82162c20d0272004c162820d05be3c6a178c6832d390b7e237820d057e04e42de801308a60be4702953d02ee151c3af87610fb2203c29586c10bf216644c792dd1c15083616f820c85871a7c12c420d8272004c22982c30ace0acc120946f082a39442de820c85870afc09c801305e20bdc17e8415084a0b0c7a742fd848215044378f6285f3425c00942f78b7a106410642f182720afc11882c7882a1da215fc139057e0b1c178803f0026114c2ac915b05ee51bc2188d892502360a178c1390026114c2ac915b086244f46ad42c7857e04e416382f105ef004c22985bd28b2159c120946f082a3624179d24f0f96279c12942f18272004ca2c82b31ab50b1e15f8139058e0bc4179428f8a8e0a3a179cd8d1b06151c0bb828f272d0bc609c82edab06004a163c2bf058e0afc6c742c78272004c21893bf1c210afe1638139057e004c2b393dd04810afe16381390026114c2de94590ace0acca378241057e3592163c13900260b1c175c55904710ba62a0817704f90b7e09c93dd0026114c2de82410a82129c93889bb0b0226143aa42c78272004c1638231082a10c42128dcb25d2366a142c5bd04b20a1412942c7827216f411882bf882a083209cc1391fb10ace22a9510854b0afc152844905650a56927892a82733c8c17481c7052a0b7c09c85730ae104e62b0841505ca2d346198d431a7e131c8478e6b160a06cc09c927122ca141c2c082c685bf0ba40e3829505d615cc1728f69098e0b7c4dd843f0eaa3ed4b4b878902de53a481142eb85d2071c14a8e6b08aa0b7c17282eb25ae3d4a175d2d51ed10ba6791829520824052172c4191fe90b7e2ac946e858f0c1494c42c58ace123422a8e10858705f4af74295852a379a15ac0ab056a017215fc55927b20ad620a82a4852b0a547ec42b3882a493a14ed4af2522201c9644295852a0a7415982b5057d0b0623781770a8e2df498f42bf857e516477042bf9e1600fc235805f11a633fc78d42b5853a0a5415a82b2854b15648ad843f08820a9215ac2b528b23da215ac9bb0eaa1e6c15a95cf11a63fc215ac05f15ee234c80a42b383b60a7414a82b3012226ec3a79047209e091406b42b3853a02ac02e829528910ac6065970f01210a7614e81c6855f19ec28442a580be11ac82387d525fa413c0b7824313a90a7ea2c8e20853b40fc73542959bce3f6414f829d052a0a94a2c92eb007e0914a3e874f208e405498f8f68854b4bac150d6751f290a7614f82a11b8610946b58455054a368c6c8829d22b63782152c4550ace51ba150c2a128c6391a150c42725d6518ca2c8e131cca0a74711429f852a034400b842925d6052c0ca818f03560a76a99919c852b071cab88de6834f37cc0d383a0852749344c741258da2157c09242919dc641047b2428f84fa1d3a146c5bd050a0962143c845089d0a166f981a726dd09f623790470fbe02cc29582430d824c6213bc767250d05a60b48a3484eb2964525828114a104d618c8134824b24dca0f84490fb6049429d42718b8a19fa039c17104d61e1c039426da41e0522134c2050b1d099e47c8c3c84c71d8c059401d93960072007c547001d0876335821c827b11c409e401d84de0072130c4492a59065e285819680cb0b440324259844a4dc212bcb310025094e5af8012849308943fb4241a6da004a11cd543002508c68268012819f129c067422da6820272115c3d108e202748e8874f208e1cd42f38924844b114c0094223837219b40c7401b803614e2004c0092ba907fe0048d2683fb002480741fb8012402a0fbc009188d07d60048fae83db002472f41eb801239720f4c0091ebd079e0048d6683cb002470e41e1801239820edc0091e2507660048d2e83ab002469641d3801234720e8c0090aad071e0049008837300246ec41ad80123fa20d5c0092005066e0049010832b00247ae418f80123c520c2c0091eed060e0048f9082ff002472c416380123d620adc0091ba9054e0048dbc829700247e5414980123eea0a1c0091f8d04fe0048fc8827700247a0413180123be2096c00919e504ae0048f108237002478b41178012362a088c0091c1904260048ca6820f002476e410580123baa07bc0091f9903ce004900481e3002480940d780123e32068c0091bad03360049000819700247ad40af80124032052c0091fd5027e0048fe4812f0024782409580123722048c0091fcd022e0048e4c810f0024682406180123fb2027c0091b39010e0048dac806700247204031801238b2016c0091cb5007e0048ec0803709a429b400f879e4e5c043874e801300b4239801b002600c47368009003e3b4410880171ed601847fb800f1fb600cca03874f25d610a43ef9017285e11842a580908067))) (q (ReplayFast.packedGroup 6 0xa60149459018e02546e040c7818e2d9c014c0d1012a00a409f40c7818e02540dc80290295031ea2c8de6814f00246f440958156025402e84152a4a029c0684095814e36bc62d8094814f029c09c40ad8b02219c0ee40a78156086c47d91a0812b02541ee802b28b207ea04ac3dd005637a2040c1fd279e06b203ac52303d101ce3ac89648007091c11a800311dd014e11e803708da492ca3e801120a100260158009006b5034147400980560024a6680cb006a00ac00494cd002607fc0b8843d04d642040d6875d0f0e063c21090af25d6131c8d480530966053c02b81b90b320fcc21f80ad20ee1604b4b87570e9e1d540cd824d0392410c3cd85532ae652a428b8073034a032406386a305ea0c6a01ac02b0012533401690870055002e09183992235002603a802b001247f421584512a46121c2a0800b006a3b7c6cf803d28c21a7c12c8290806b11bc0be885d23821d3c4dd8d828017002401584510856121c2a0952300ea026c1b491fd015606440b2800b006a020483b87550f121e6c0b8851719322bb2040c1191b1900d608c8f20801700ac8ef800b09421d3c8af8035013901d603a802b001210ac1188f6880eb00ac004836923fa10ac055819100561144a9193bf090e05c40b2854115da01d470789171ad101d62378075041a0204a9e8b3b0ec2385c40786f91f7102066b88d5b0df2543203acd6d1676384a005d0470fbe029c0054009819603340048081002601d40dc40818012004c21e81ad005610bcba2821e8013004c0158009005a11640a781950056183c0fa8013026a06b2004c0090102032c03b8013044600aa040c11103ca2cec0bf400980560204210809503ce013c0ad944f09424acc3ff904300110256015817504290206040815b022e500c04a4081805608548d884a10102041c101940302c5020604092c9000e4b0a040c12b23ba027a017c46f2eda2792015c081005634e40d1402b837a3f4401781cd01fe00ac0d1856701021094120812f037a370a0d1c1bd027d0496b3a8de0805702040de802b1a7204fa015c1bd1fa200bc04081bd024a00ac21297411e8904960178125037a020407f80d302a636646df842502ee151c8ef92f32a661e143ff81a50346073eb4e82f50c7e12a20dec02f01020a3c69c8425007e06f404e874f208e506480a82410a8200fc0e741bd81020a3c0178d39084a00fc09281bd1bc209042a081cf858651820ded675005d0566518897714890496040892701fd020609280811f7d05560388252810300bc0aa8125010216f41188415249e1d3c0abd0771b8104960408013192a020400982eb02ae020401789a302aa08c420a8159024a3fba0accd9b197a510c7a74125879e04920abc081005e055c20a823082af16f4179415585da0202092c1252e6d02060aa8081005e3f049078f7c82ab020401783fb1fe904e6a2c8016824b1f7c82396d7014f16c41604081805e02ac04080a71f7e020409281c70ace1234220848f082a03fc0a09309015600bc0538fa71b8223a48634125810251640e340a780ba1054a929448810300bc04080a702aa049409c874f054a3efa09cd0771b85049601780ab0271029e040802f015601740538b6502ae0ad4b9b40a7805e020446982b0810300bc0aa8081014e11ac092415785ca373a040c0ab010201720aac0ff005e5c040aa813b087a05220aac0ab2892017209ccb6500ba3f62092cf471fa6073c6e140a79e7e3ef403a8dba81034e5c3a79047010221746f04081a83210647f8402f805e03fc02880a702720a3c2b39459028222840408425098e08dc8d48241211e2c1428384b50ee20e9cb59830f220902060538139051e159c450802f01fe5164a6e8155048210540408157024a00ec7224125a9ba51642b38241082a055c72885670482105422985bd29ba05041528271024a1d1c9f38205062a172c8e7895f2845055e6af8d611aca0a94092823b06321edc1a18d70810301440ae82b9086e2aa412c89690101055607f813905260a3a017c0a702720a3c2b388a101fe53740a0883b2ada123c0c48d11088600bc0ab86bb1ce63ecc18c86a517ea2fdc5a587090e1e2fe45f784e5035214e2053c1bd02720a3c2b380ff29ba029c7238e431c52114ca37828d02b238da053c0ff037a04e4147856728b25374149845328de0a3405385bd1c5e357c7b881551c550a3621b919705190a4ea6e8e6a837b04e4147856728b203fca6e81412a8653d4984848d0882391c7328d6d1ca63ecc0aac46f063205f40aa877d0efe1f643b0829327e906261378ab902ba0ed4429964d037a0624164428f8026071a09cc139057e0a3c09ccfd902720afc13e4295828a0144b1b90a70e864f7a09cc27d211a09f40098453027202ac0c896eb25ba388400984530b7a05c4440844f04c21664731846f2a7a1d7c3ec898f1ca10a3e00984532dd60a1696e828484fb39ac12fd097038d04e609c82f902720bb46b5420d848215040bb827d224904e60e39097038e04e46b68e23086205c47198e6518f2151c237885d0c5e1ffc12f81a52d3a39cc1c6869f0aca253c14e805f1ca504e60e38d6b2e0203fe09c801305d608341478efd208203fa147c20d1fa103fe09c80ff041a004c22985bd0ab2456ca378415086236ec6c3924f0e9e0a3c6cc96c91376358a147c1390026) (q (ReplayFast.packedGroup 6 0x402f825108e200942298001000a147400485592dfe5334a3793fd01621d743af874b0fb238847288471000235ac637800d1c89001600280011cc500363e683d100761064014898f276a271444c83e50ade048403e40058b6e00340158b3b005e0094000800523fa3842015c0590b6e09442388025000205f405a876313ca3914000940d1c4100360128001001a05dc14f802a801b013c0128001012a5d6c0068d64812b094402780950002003472b409588e24ee41318812809f16dc1288471004a0004212810b1a42549404a8d5d1ae205dc0274095804a042c238800100b202c43b08763101e27947108471004a00040bb8b3b2772385c8fe8e4a809f4ee4027881280ff0f042b4933f00fe05aca2a81010d66075c154404f8ec64c7a012c025038d00a620c83e6804b423401440098012013c01440098012013c06b95af004a013c0ed4025804a002447c804f0aba129c02080a503ea338c20a8217012a584c4c1843f26b90256012804f0aba129c02080a503ea031404a8471079e066428e816f21da273c8db877d0efe410c3b3843b0ffe036c2d985190c821a940e888150f7a160a052c0c502be0ed40df81c302de047c89b4095809e03fa004c04f001207ec0528025079e0252052c04f04de04e4068409588e20af48ca404fad92013a034c6c911c204a202fc0091cd9013eab68043800239aa015c0011ad5009601294cd004a421c014c0010059009646e80059c8a000601580010052363c021800500be000405380ab018e105402e8001004a316c6d74043800a47f40008dc0800b00a40ed8001005607dc0128471014e16dc002828b10b2010c0fa804f0aba05040c4405f805600046f3402b806e08b4012c0090002029c07f85592a864082000c009004a07ec000821b08e200942db802b2aba017c42c85df0405017e0a2821b08f6015e14581f48057009401481da804b516421880090052009401592eb124e20bc78f97451dc900ae012945900123fdc21e8f6a804b0004b80802500565bfc22980291e4500ae014802b1e3600ac7e8843112aa015c23893970e9e411cab3402b80be5d6ca2c80290056052c77089271ea1017e000975b28b200a402f802b00d25c04770406988e205dc942916f277100ae7ee8f6d007e0252012d459005247f477091fd299a10b4250802923be3c6a006c25102262592000c00d00d210a44aa8000801b0034000c00107ba00ac0148f2518b63bba006c00d014a114c21881390002009462d823d07ba00ac59b814f0166456c7f94025804a04e4000803f07ba00ac0648f8925023ce2064cf7118b20002052c02500020f7401581f5014a31640c140a5807e0f740158c5b096e0292012c1450272000404d82b9004a128430880bb0b0250d48da4025804a1054aaa4025a51e00949c6400d8272003479b8001007e0a8494080e6801b003462d80008167501c3a7904707ba00ac92d931f048a3e22006c00d000200fc1ee802b1fee12dc7cd400d924e00040148ef118b60f7401580c8800300a400080b328b204148fe9379085a12ac00688611dda0494650839b01de3bc208bcf4507323f72082cf7b001b001400640b38052041409880b303090416014801d909219640c7400d8012000400680f3002e4bac0f4843d014900360048029001a0074229800900025bfc7ea401d80123f7c0048029001b47f479240018a3a00a40048001002e0034082813b020e08f40f491d32c9210bc0a2845700ae024c00e8268820b000401481050262477c2509207031d04160068001109202ce493826c801b0004014810510920612000c00900ee00a4a2c800d024a05dc08b91fd1efe477c2a38095025e00043c287ff295e4a440e781a4801b516400680b328b247f4002813c801b147411e80a7001a002401491df014212843a7842d025e3c02006c00d23fa10c4004823d02ee028412a874f2a663f0a006c24b25e21d743bd87970b6e08f4119800d2555049676d91fd1e59045e0148ee910b610b2059c0291dc1029e0598037045a029a059c12502b6029c0be81b90b6e0944014811708e202cc3b1972d13ca054a092c175014e11c40928dcb084a04d4a92890d1b3d05d6b3a8135826a049405391fd1b8636fc6dd842502ea54946cc41758216371c0a5c6c308e205dc2a680950a56000497c4125824a04d48fe8dc0824b04940a5875d0ea24e5c0b8cb671b81052e97180a6826b00a46c74119894259ba053c0a7001200dc02c820e819300a47924095826a0272014c1190296025401480c916ce3d12064c3dd012a114c064802902e251ba0a7c0091ea903260048029023203247b5413d80563d22064c0c9023204f40148d9b0052002435e8da4827b04f404a9379023200a40a781718a825d747a2414fa476025209ec095086204f421684a1091e15049e9413d801204640148f6b012a04f41e881190052052c22996ff029e3d0cb5689ba829f1604938414b80523da209ec581023200a409e92711e7d04f60148119012a114409e96ff1e9d04f6014811913761d3c004813d1ea904d63a7812fa08e094498f41038cc2100a04ac00903f6025401480ca812b26ec3a7904708e209440814029812a002401481fa81ff00240fd4095812a5492014c02901934d044dd40c788a6456a04ac42b00564f7420a8029007a10947df822b1fb5) (ReplayFast.packedGroup 6 0x264a070c0d11b42000c2e6859108a61744afc826f02ea4cac1338dc102ee03446d08003001a30dc6b4954324b2038427584df2472356a0bbc5cd0b02105499592771b8105d60688da11712000a0b6c0d11b4202c40014137847a04da068cc9501a105ae0588de882cf026400293e9034e09842d1959d06c902c605880990b7a114c96e82392dd615640d3825282c324cc6f2414d807e028c477874f0486410c86d9106827b114c86e40698412539c0344067817e04f2010c02100ce55b402c4067803e00864ee80212b3615840c3814d00ce20ea038c03b08324762010c021030e01c44ee87b922a2566a038c55d142214340c3853d032e0fd40b0821d089259f44ee82fb00e2173a0b0cab904de0b5c0a6d59b030e1ee40108264806b00ec20c95dd245e1002010c0350042004c0b04021804210fc41d4021a68a005401081872c0205ac0b38561227a0014b4f814d03760704b3d83b1229905ae2ae81870a721364b6081678492058699082fa82b700141d54153835242f20a7c3b105950456171806b0ce904460c695f681d31b7c0c682ee81430284837969c813f4574ad3400592060014088809f091610c42128415099204540748cf5007e053c3a9947c829f0b64166826f04420b5c16d87cf132616046258cc31a1248ac1538caa82634fc412441158ace00142468111844a34fa074c0e9056631c2074cc71013e09bc002862d0c52187416b82cd227a115424596eb25ba13dc37083cb2e9216f435b8ad11a99027e002862d05b21e8466a88f9026209749c085ab19aa00143d088f90262097431482d722c217fc22096eb0dc1001655c82d904de0b5c1328005013e438416c82cd04de0884316861d05461234229845120fe165c94c400589920b5c31486e51a6200142b28d4c800b159c0028ab9199606d465d400594b615942b382d7059a09bc1cc83cb000a33ec074811d18fd03a622a809591920aea000c4150856000200bc095002d03060fd8053019902fe20c857281670e1c1d040ad8cea01ac0c9865c814b425c00f40958422007a045c023015a4412043c62b28c901ce3aa879b009e573c021401d82ce4732001c0d1003e02cc0014011a8be4aca001c02d00060044068808b003e320409f84b3011612840cc818f012a4f4a008c02d003a034400f8003190204fc04584b325d6063c0fe81ad00e626ea001c19901a200b432c8087027e000c0fa801f0f86022c25080632aaa0fa49cb84150b021d543cd801125d64254a1784cb09ae045428c80a502c203a2008c0d10cb200b40438011000607d40688659027e007404584a107d2160443885ad01ca007c3e184ad096a18c435685cc810f04fc04584a1003e57cca099554803b034400f8013190204fc00e90870059007604380d1003e004c640801d027d021e068808b13761d4c3b387550f3600f425092870a2a0674840400380060342020d5f3010d000e020808b0966007c108813f2b8e035c001801e808301041958199017e05b451640bf803e02ceae380b28083007c1088031008202ca018c23f047600c2001c13f1902004c00140b3a10e04fa020c3dd002304fc008801f03b6129c06292c300820344060921d0ed201bc3b29043139e05bc05f80b30026097404140b3882a02ca020c4a71902004c9dd804103d9030606896130ed100462eb813f0182034400f8011190212849dd814f0a8e4acc0b9880921da1d649cb8110829f0304068801f027e32049dd814f022204ac9cb92eb0eb2259404b414f8182034409f85d7002212840a7804180824e5c84093d30ea6067413b414f827e0304068801f19024eec01640c1827e01dc06081db2bea1da420a9613003e515c06640c1818204fa0a5c76903b500060008a6a827b000475d413b80023aba09ac0011d1d04c60008c88825f0004744412980023a12092c0011d01044e0008e76821b000473c410580023a4a080c0011cf903fe0008e8281f7000474340ef80023ac2073c0011d29036e0008eb681b3000475c40c980023b5205ac0011da102c60008d7c8157000475640a780023b5a04fc0011925022e053801f01620042025c8ef231a4162008c01f0422035c055802d011616dc05380ab000607d400f8211002e08f405a80c90f3a1d5c3a787530eaa1d6439d90430ece1e6c4b29063002207149608143013e033c214812b00963392064c13b02c600fc09b40b5a5d6029c3ce8759016a25940a440b5803e08f43ce87570e76418c0e287a30422005c12380ab016a059458a80c1894e076a05ac01f19021f0c975962f05720514308818b293a1604102873905061054a09838d052a0434a48408b814e02ac00181f5003e084400b81e901ee07b43ce8047047a1d3c3a9875520861d9c3cd80cf02360ae40a2861101f6160406087392556022a059d45701e5022e20a80f328ae1e52001c00301ee07b43ce803f0e9e410c00f905911de05bc12191888007000c066846d0ce5000e11d92eb0006193404540b18026320409f40ab814e222400f40a7a40e071a052d63710e24b4c05e4095832a151c0d5403994d209ec53d401f8002007a015c039005501f60008ed280bf00046fe405980023b3a027c0011d19010e0008ec8805f000474e402b82460362012c50d0d26113a006d08d1bcd000601290970002010a004c05522bd001630296148003)))) (q (q (ReplayFast.packedGroup 6 0x4e5c0ab40439fde405c234801901aa3f42011c07304de2ae428e802317121564a66801b218a5bac67b8d551a2a029c664401b815604fc02181c70002008ca2b8415098e01bc00c8211001a00dc02f8581013a1d3c3aa90430f36012c0fa94550b9a4d4400d869f21c5017e00080190422003401b808707cd010e0008019015604fc0118211001a00dc04d807500be1d4c3a587cf01624f3c20c96fd2d2227148d1811b24ee081408f84a10b02010a058c091015700045c4914f260a044403282e71fea1564247841517123f647b480010032008c28e8211001a00dc04e95550e9e1d4c25087d50e96271408f9021014e577433d968e814f00042348211001a006420c805b006e0274aaa88e324ee1d3c3a987550c861f543a5879b296a577408189c5204615bc24896690c464172043c7d30eb2017e9cb801880470004011801d84ae071a00cc0010032095c13e401980be00747318019171209f202fc019212e006402f80871ca6028603984252a49021e02f80870032550c2a0904d08a611b421296eb2a22132472b8e1b1c7e16dc3618173079e490a043c0191ce22da472a405f9cda119c1e880191cd6114caa18c952dd615047108e6f0b6e05cc02f407d81da0002035c00104de2ae412e8647207a4e2cb4f806b0776096a011c001207a01ac12e864700e60014032804d0162044431b84410592008a039c00102f20d9202fc6c324850136000806504ba40f4883806b1669007684b8019800202841378ab90422003401680190042421ca6895af003a013402081d90212074c09684191085013600080652c1a47cc16983bb00f9007600080652c1a0f042f2933f043247ca00cc04d0032007c00094c100390136000807304de2ae42f5805e803b01341134019800201cc1378ab9260a044403282e7014e00640fa9631075e421c14c8301061a0074037884702f24b7c30c8625010e0ca42898cea803b000409f8211001a01d4b09814a8033000400f80a700ca01cc1378ab902224c14173832b003a013416482b72c0e0064899857925be017a053c00100e609bc55c85ea814b0dcc00040a1a11a00b204cc0f30d4a08fcad0408b908e0002033c0670001004601b801081034f3c048407d800258340504073800201049e788ab03a9019e02093cf03a9017e040800080bb068451a40599cc63d8c7e88fef2dfa3c6a027cf451ec63dac09390f080470004032825d207a013c14b80150046232c848404fa2c20002024ca2514420a0450b4043a45a038c05d402f800208fc0a6401f81320002004c173277100060b0801f0086016400080b50092114c1424001808601f400f85d7000251640278009126600ba004c01f0bae0004b80800880930bac00f4043803e159402c82392eb60002004c0090042013c021800d003e234c0044043801203fc00f94cd0156010c02f8455058e456a021c01f299a02acb7e8d3901b1002600480ab0086007c052805f009201740069459086208c4053801f086208c4094405d80860174052805f027a007c2b3823900ce03fa024c0a500be017409280db009202fc0064049803e516409280a500910176052805f003e10940218009015604f42b3824100b1010e004804301fe02ac052805f0002017420a804704364154049811f0115010e021800900e604a409d8001003e10c4a2c80a700be11540b590cd0ffe5d7c06440a7979204d2039c0a500be010c0048073020203ec086803f026d01ce052805f00e603bc07389bb0eae1d3c39d88df0b6e573411e91a680e7000400f843128b2029402f803d094e044a024c05f00e64e5a004c0430092002400f842b06d212840b081050ace09040539327025104160b6812f2a9a04120b6c54527a6448c0944049809200220b5c541091101260248161814a017a024c01f0092516400040498942012409a854727a604a2024c01f08a210ac024859307e1044e00f801102264f4c2a294e50209012602480008013007c2158008815305ec48080a8829f5cbc8ed413d809e010c5e480fe8003016400f800d016a029402f8001027a03644b2875920ed04f609e841f209904f648480aa818f115c2c9920723ca174a000c0590086007c01080a500be02d40638001009e04f4499807c823b57bc29093a481c31d3c3aa90430f124b82068c14f2d3d00360068de681634374032825d091a441ca9b8531166502861648298801b00346b580e11b5e02c405080d11b42000c499811d082a51746f5411d81a236840018b671b8208f43ce87570e76418c0e292770ae616046c79131294636da058c0d11b4205ac00140a181a2368400180e1016236bc229800d023a10540b08d6f1bc608f43ce80a103961d3c34f84a1240e10946e08dd124ee54e42c0976e82c303446d0800302e203846d7800d079e377cae6874f0f3a35aa08ec0d11b42000c07080b11b5e05848918dc101a23684001800d1ade378ca72811d1be105860688da1000603848918dc11b5e0034247816d1ad215940b0416d800600340da80fd0aca35c2070c0d11b42000c229848b02da05d49958dc1079e03446d08003082a1094070869f02ee5b3c0ba8dde82ef03446d0800308a600346b78de31ba200fc2a3969d100a1ffc2d8953881c303446d08003084a10540b6817526563704229800d0b9a17442c085b101c235bc6f18dd12eb2) (q (ReplayFast.packedGroup 6 0x350469e901505ca11b484b899b021f066406c806900d638840878e631cd6215c0da8e6e821f159c73682391cd501a603480211c41041e0aa80fc81f3081408f965080d3008469c8f5108325c7c069802100d608f44e695a70ea61f3c3a5874f0faa410c28e8f5100b627140ef8069006903de025806e81eb000c05fc123017d02360e390971cd608f405a404780c6023c0748047011a019a00fc01f025903ce56f8add05022b62078c00303c902b60108a15015a28d204bc2d1059e025a047c06300c9023604788ff001901de03b815080df01dc037400d811a0032047c08f0019024e049800c81d310c400640e5885e003206dc14500190366092800c808b01140064047808e0032031c0630019003e236800e80ab066402a40d181a200c2054c6e70151022608b8032804b00940444083810601d2004c5c70011035e3898914811b018c046408f80c6023a05fc03103b502de018818e816700c409540ab8062046a050c031020d02661be8091860e0202039c003032901ae02f80a100e9009601280e880c314b429880d900d5017e03a909700be01cc030809880e701cc04880210165024603a80730122114cadb80750ace215c07785450042114c00d803300764e9c25080ab0282057410080f501f22c941a98afc815702ac019409180e600cc04880ab805e03ca048c0ab028201d42b380211572057410080d1275a32bc05b93a301dd01ce05a807300ae00cc83b87530e965a44102807508a60244b7580ee816341dc3aa879b0e9e0bc4a9c40918066106493b8581012255f40794091a0ee1d543cd913880fb4fe4a84806a80c301f40398075006602fc96a909700c101f601080b300ea01f422a95b70066338ca67884301e60ee4077407d806601cc05f805e806701f426480748063071c018809100ba014401980130116039408980db021e5a4c06b40a38006032a019c033005a004c00bc075002e003401080c0810708f40f24033a11a020c09f96f5012200c6018908d038d00c60168033051e01d401880cb000600dc02d807707ee04fc20c8433013a55543a7875309421f543a587cf138a00d40fd811f09765d7c4998501019a156c0574033ae5a071a018c031002e003401081c7193e5cb405180b10286014c01940a380265cb407b403187ba020c078814107ba020c64f802107ee004c23b8017001a106401d805b0ad2465c0fa81330866140425d803107fa1f5c3a880a30c9a07b2099c017001a10642508083193e555401640f18042009c05740ad820603c2004c577189d000600480ad0001007e00f813281d303a4000413185120002097c0090cea0002068c0d1000104b6ada80008253059c0004031801200c2093c1310001009600f8024824b002409c4119803e0a1a08ac0092ca9022600f8088822700249d5800082230024127410fab1a0002086c009116904261b28000820b00244ac41038ede0002080c01f136d03fe004897e81fb092400040fb8f720002079c0091ee103c600490f281df00247ce40edad3e0002073c10f00010396838800081c74c1400040838002002404140dfabe6000206dc0092786000206cc01f0be9035e00f918a81ab523400040c9803e1e42063d38b000102e68a48000816f00247cf406d80da000205ac0091f3102ce0048f92816300240c240ab80123372053c01f01bd02660048eee812f00241324087816e0002040c009079501fe00483c480fb00247bd40758012035a039c0091f0901be004822080c7018c000406ba20e0002033c0b90001019683f800080c3002470c405f801238c202ec06f0001015e0048f3480ab00241e4887302d1013e00080092f22441433a404d8002002408a404b800201b40f9907e8083002416882dd079500760088e728037007c00086710166441a00cc009047a3e72004c0090036325400c804117620072020c0010012006c64a806500fa09bc55c94532ba1007600d8009192a008480a8009003632540359021000200741e780190422003401b96de803b002400d8c95281a3f6200dc001003a0004004801b04de2ae40209453167d010600081f500364e0412180010422003447880188037071c0048021019a002401084770032013c02b8001009e01340208211036e0024025801b02925d7c03088430f96178404b404f800208440db80090042006400681d5003603c404c854503ea012c07b8843165a046408d404b84de2ae402586ad018d013600085b7042206dc004802108ee006400d80af2a720a2c2a287ff03ea145425092072cde04fc42181da80370004004802104de2ae400c809b0ad20f04b5c807f267e0504109821928e10026004801b0195012e1378ab900aa481c84180e52149006e004804b0026006c0fd404b8012071a00dc04d00360604000401b8012175c033826f1572006c02580cc809b0004040800989920022025c0010032084400680370b6e053a011ca3d00ba2852004c0190012008c039804d1fb2405407e90208087151c80a40098002008c03980190422003412b84532dd6010c0048ff712123efa004c0010032095c82695430a82114c02184150422003423380091fb6593c93b83830b62160498840098002006412b904d008610540048f451eda013cbaf869f0f9606c2004c46700961d3c3ef805f00123f7202fc0fd0031012e00080190422) (ReplayFast.packedGroup 6 0x12c0148fdc809700047fc4029806e005401489c501f2468a024c001084a3fe2020c001000e006c005810d2c6239ba005c007001a5bb402f804104fe15941c6800b0cf6051c00d839101a6012451380f30602015450e404980360e4400380d30342013c1808abf00aa2a2a020c0070016051c00d8565144a068455e400b800e0034b76805f071a1594b5c800500360664020804900961cbc005806f00da0b8c0f880a500ae0134139806100b206845e5405980b22b5a030c4e909fa469429b4059814e2b7a026c01b17be06840264057803609fc13c8b9f0342015c0538ada8097001c02080490096006c00696ed00be0e442b2871300b2018413f8279173e001c069801b03422e8c56d805501d62e72030c00701a6016400d839100c20684031827317c22b8402a80eb17ad018e0698bd115be01540758baa80c32f7c1398bca80b3015c59782731639015e13f827916190156000863a8093044c0064041800e0034b76805f071a1594b5c8005003601543978041070e013c0d0805700c2021c02c804880c3006c0cf838d04e9016605381f9252d015e1c68b2680ab001c00696ed00be006c2b2838d00a9012e003800d2dda017c0258113071a1594398801b00ab013c0d0946709fa0122027c1e314c9013659780a715c1012e04780f700830e34b76808f03de017a00cc0b90365001e00385650036001c00c81250082012c7088769082a519a025c12500360664003801900d6010426495a70e9e1d4c3aa90430e961d9c3cd804b009a0164067801b071a3c244e2811f023a008a026cbc9195a32a40048f0880975bb4003404189921594aa18fd8807f0014264856501d2011c30a862109720d3a00cc00701d2519a003c0070032097c015c0011cdd0066000908d1cdd001e0008041003603bc0259019272e1d543cd87530ece1d3c821838f07220e5c00c804d1e4e000407793970ea61d9c3a5803f0536129c4ca81232dfa00ac06e80070186191403d82ad040e1e943a08d391a3101360678001000a32e4023404b8082006c0008bc91e4d0106264801b0332022200dc01b002e010400090de8083006c00b802f10ae13247ec403980023f7200bc017024a00b200bc0170036000401080130221005e00b801a8067030403a4027826e058a00dc0570196006c2b280248037000400d8f6c804b00047b6401b8036009408b848f227a01a47b18f6b1c42105411e89cd0946569c3a783cf2582388420a823d139a497432189a3198a51ea012c01b1ed2123c89e81171c4208f420a925d0b02049c35495a70ea61d2c4e684a100d203f4085971f0b6a3d444e2811f0175006e7b4801b004a413411e80a1230e1d3c8218063171e019a012d04d0049006e00d80e9004b42340f2401b803603a4072813e803708f420a954901d2028200ac09f2d21002e16e82cf00dd002683b87530f9e004401b84a3016200a2000c02500161b9c0048001011a114c00d810f00c2012c05e890f00660aea000c027007200540328001004a002c373808d08a6096400d809701a22b4201cc009000200940468259009e012c03040278012002c3738027121e02f2019c067000206bc0d48afc80130094046859100121b9c0058025011a114c00d800104b2012c33e812f00c603dc1838ad08013002c0008025011a096422986e7006604bc031913300d6243c004810305fe045403f8351041500263738009001500ce0058001004a023412c804d0dce114c00d859105a203ec1b5803300422b440a98ae68067164437382d106d6002c229801b0002010456840018dce00041688997007201040058025011a114c004c01b057500060058025011a114c373801b0072000404080328003002c012808d08a60324373806109920024328801b00720014a48805502020004081803280c3094c087812e80ab114c002825301fa041c2de81288073002c373803900aa057cabd40558016009401784c9192a0412022d259023100e664a86ba801b03a4006403380160254246400d81b601140064027800a199418780f7008d00960128a7f004e29c437c8a78804f009453f80270dce03441858a7b0de229e2012c00b0dce00cc00dc025003500ce53c800b08a600cc538870b0e0a29ec06b8a7c8067009c00586e701fe0264068830914f600cc384848514ed00ce50c8a5d14e601e40494025804a01842464027801600143738021005e00cc0138a7f0cce1dd403e801b018e03b4229936f14fa2ce41d8835b14e20c0418287010071009e360811b0ace002e02a80210016004c013831d010a02a202ac00b0062423403a86e700e6020c1cc816500aa28d419580d100e20bfc1858a2b1462269c52240738016423401893a08017097c03a81eb016e02ac039800b032902ae05b825f03d600f401081ab0a8a02348c3874f0ea6036453b8a2d111a03540d680c5175e016ca9c822f0e6d014e05980530155002e2a9800a824b423412f411d80420592040c2d505c2020208dca7714fe1bcc37d86ed14f629c44ba8a7c822f13247a2411383e601ba087c06d00c64e34882830100dd0346081808081233c9c737922b1ff101c60818090805f159ca7a80d90ace00842648113047240547fa82e500b6119c0178f2322a60474038402f8ace08e46a180052b5e0344087802f1f65044e0898c952041044e06c8021192a))) (q (q (ReplayFast.packedGroup 4 0xbc1e780132042003c23680b51a8234f47b495a7185a0042009c0031a724052007c003000a042425d8d3904fa002c017846d016a3da402195a72236003c3ab874f00f21e8c3ef813109e9002e7ec80078992000e0008031000e008400980170006006c092800b03c1006e07a80168027001c01080a3000e008406580bf0062001c010809b0026002e0b2800a80270004057400b800a28d400380e3004200c40568a15076601da003c1c7000e002c09f80e52245002e00381c7211a004c06c80f10006028403a81e9007a009a003c1c7211a00b40e3801300650016005908d003a001c002800b211a00b4002801b00ea002c009800300a6006c0028003003e0044066401f800a002c25084a7240e04fa00ec001000a02ba005c001000a02bc005801b0332001412f803102c9002e00580050036000c50a8123016d002e00d8005000601d41c880310332039c03b867b06060562003c001003600140018075072200c40cc838d01c6156c0b2802300ee0c0c33d8228800b0004003801b071a0034005810d2c62014415c804d00ba037c0848d39098a40640208037000a007404e854709420382002c00508a6007c35a8044803f0ae400f835a809b001c00d800b021a58c40158001000e006c005810d057203bc00684c9006e02743a9874b0f9e) (ReplayFast.packedGroup 3 0x9e846800a801f003c01340038092000a006c00d0005009eaa18002804700fc001400180020242010c02f0005007e0ad8047000500760b580028037000480c401988a6000a002c0050349005e0008d4a802b00046a74007800e00e2009c0011aa100462ac8002801f1594001400b8006001413e800f07ee017c005841900b600bc01b8f691a8234f4b7e80152b4e00247919555040e08243a787530faa1d2c3e7808d138a00d401481210d920aac15c87fd1f661ed418b95ba801f3fd40008003000a056c005802f04fa003c8118f69084a34e42b29731202a010c220801122360064250811f055d003e001827d0016)) (q (ReplayFast.packedGroup 2 0xc006802280070004009801e8003009c005801900d6003c0038021004a00acad387550f120004001804b003a022c0b780048003009c003802100d6002c007802b2b4e1d4c3e7874b0e9e1f5400a8017004a00ec1fb805b0832271400491a3000200d408f801b094200a425d801125f5001e005800f000d) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40628 : (runProg 6 (evenMask 217) (s40628,get4 s40628 0) p40628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h14 h21 h38 h46 h52 h54 h72 h77 h82 h85 h86 h103 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s40628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3743,(R (R Z7808 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z4712 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1789,Z5735,Z1789,Z1789⟩,⟨(R Z2858 u103 103),Z6899,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z3982 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1219,(R (R Z4815 u8 8) u72 72),Z1219,Z1219⟩,⟨(R (R Z2035 u8 8) u38 38),Z6098,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z3106 57),Z7048,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z512,(R Z4170 u14 14),Z512,Z512⟩,⟨(R u91 Z1422 91),(R Z5081 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2271 108),Z6568,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3277,Z7255,Z3277,Z3277⟩⟩,⟨⟨Z755,Z4502,Z755,Z755⟩,⟨(R u91 Z1591 91),(R (R Z5188 u14 14) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z6746,Z2541,Z2541⟩,⟨Z3447,Z7652,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R (R (R Z7849 u52 52) u54 54) u116 116),(R u65 Z25 65)⟩,⟨(R Z1040 u116 116),(R (R Z4740 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1846 108),(R Z5813 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2937 121),(R (R Z6942 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R Z4008 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4856 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,Z6188,Z2117,Z2117⟩,⟨(R u46 Z3161 46),Z7116,(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨Z570,Z4250,Z570,Z570⟩,⟨(R (R Z1494 u77 77) u85 85),(R (R Z5100 u14 14) u86 86),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2389,(R (R Z6615 u52 52) u116 116),Z2389,Z2389⟩,⟨Z3303,Z7286,Z3303,Z3303⟩⟩,⟨⟨Z796,Z4548,Z796,Z796⟩,⟨Z1631,(R (R Z5427 u86 86) u120 120),Z1631,Z1631⟩,⟨(R Z2619 u52 52),(R (R Z6789 u52 52) u116 116),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3546,(R Z7686 u54 54),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1109,(R (R (R Z4763 u8 8) u14 14) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1892 101),Z5994,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2953 57),Z6993,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z406,(R (R Z4044 u8 8) u72 72),Z406,Z406⟩,⟨Z1356,(R (R Z4887 u8 8) u72 72),Z1356,Z1356⟩,⟨(R Z2195 u44 44),(R (R Z6333 u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3211,(R (R Z7148 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4355 u86 86) u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1521 u14 14),(R Z5129 u14 14),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2435,(R (R (R Z6691 u52 52) u54 54) u116 116),Z2435,Z2435⟩,⟨Z3337,Z7445,Z3337,Z3337⟩⟩,⟨⟨(R Z828 u72 72),Z4610,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1652,(R Z5472 u86 86),Z1652,Z1652⟩,⟨(R u101 Z2734 101),(R (R Z6844 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3615,(R Z7738 u54 54),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1194,(R (R Z4788 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u37 Z1960 37),Z6068,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7015,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z488,Z4114,Z488,Z488⟩,⟨(R u91 Z1389 91),(R Z4975 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2255 108),Z6494,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3260,(R (R Z7198 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z714,Z4442,Z714,Z714⟩,⟨(R Z1552 u86 86),(R Z5162 u14 14),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2470,Z6720,Z2470,Z2470⟩,⟨Z3386,Z7467,Z3386,Z3386⟩⟩,⟨⟨(R (R u82 Z932 82) u86 86),Z4662,(R (R u82 Z932 82) u86 86),(R (R u82 Z932 82) u86 86)⟩,⟨Z1728,(R Z5581 u120 120),Z1728,Z1728⟩,⟨Z2813,(R Z6875 u54 54),Z2813,Z2813⟩,⟨Z3666,(R Z7767 u54 54),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R (R (R Z7812 u52 52) u54 54) u116 116),(R u1 Z10 1)⟩,⟨Z1006,(R Z4720 u120 120),Z1006,Z1006⟩,⟨Z1811,(R Z5748 u120 120),Z1811,Z1811⟩,⟨Z2879,Z6906,Z2879,Z2879⟩⟩,⟨⟨Z187,(R (R Z3988 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1226 u8 8),(R (R Z4828 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2059 u72 72) u103 103),Z6130,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u57 Z3123 57),Z7052,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4178 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),(R Z5086 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2275 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3281,(R (R Z7261 u52 52) u116 116),Z3281,Z3281⟩⟩,⟨⟨Z760,Z4518,Z760,Z760⟩,⟨(R u91 Z1598 91),(R Z5192 u14 14),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2573,Z6755,Z2573,Z2573⟩,⟨Z3472,Z7658,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1051 21),(R (R (R Z4751 u8 8) u14 14) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u108 Z1853 108),(R Z5849 u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2941 121),Z6972,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4016 u8 8) u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4863 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2141 u44 44),(R (R Z6217 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3186,Z7128,Z3186,Z3186⟩⟩,⟨⟨(R Z588 u44 44),Z4270,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1499 u77 77) u85 85),(R Z5108 u14 14),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R Z2404 u45 45),(R Z6620 u54 54),(R Z2404 u45 45),(R Z2404 u45 45)⟩,⟨(R Z3312 u120 120),(R Z7290 u54 54),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z806,Z4562,Z806,Z806⟩,⟨Z1640,(R Z5436 u86 86),Z1640,Z1640⟩,⟨(R Z2642 u116 116),Z6819,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3568,Z7695,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1157,(R (R (R Z4767 u8 8) u14 14) u72 72),Z1157,Z1157⟩,⟨(R u101 Z1901 101),Z6012,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2973 121),Z6999,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4060,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u27 Z1376 27),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2203 108),(R Z6340 u54 54),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3234,(R (R Z7163 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z608,Z4378,Z608,Z608⟩,⟨Z1529,(R Z5135 u14 14),Z1529,Z1529⟩,⟨Z2443,(R (R Z6696 u52 52) u116 116),Z2443,Z2443⟩,⟨Z3352,Z7451,Z3352,Z3352⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4620,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1656,(R Z5487 u86 86),Z1656,Z1656⟩,⟨Z2796,Z6848,Z2796,Z2796⟩,⟨Z3620,(R (R Z7744 u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u85 85),(R (R Z4796 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1970 37),Z6082,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7030,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z496,(R Z4126 u14 14),Z496,Z496⟩,⟨Z1394,(R Z5065 u14 14),Z1394,Z1394⟩,⟨(R u108 Z2259 108),(R (R Z6520 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3265,Z7228,Z3265,Z3265⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),(R Z4454 u120 120),(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨(R u27 Z1560 27),(R Z5169 u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2480 108),Z6726,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3417,(R (R (R Z7483 u52 52) u54 54) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z936,Z4670,Z936,Z936⟩,⟨(R Z1737 u38 38),(R Z5604 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2821,(R (R Z6879 u52 52) u116 116),Z2821,Z2821⟩,⟨Z3691,(R Z7773 u54 54),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7816 u54 54),(R u1 Z17 1)⟩,⟨(R Z1014 u52 52),Z4730,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1815,Z5752,Z1815,Z1815⟩,⟨(R u57 Z2926 57),(R (R Z6913 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z191,(R (R Z3994 u8 8) u72 72),Z191,Z191⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z4839 u8 8) u72 72),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u57 Z2067 57),Z6140,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3138 121),Z7080,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4210,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),(R (R Z5090 u14 14) u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2341 46),(R Z6590 u54 54),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3288,Z7267,Z3288,Z3288⟩⟩,⟨⟨(R Z772 u77 77),Z4527,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1620,Z5333,Z1620,Z1620⟩,⟨(R u82 Z2585 82),(R Z6761 u54 54),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3510,Z7665,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R (R Z4755 u8 8) u14 14) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z1862 108),(R Z5870 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2945 121),(R (R Z6978 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4024 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1331 u18 18),(R (R Z4867 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2157 108),(R Z6222 u54 54),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3197,Z7135,Z3197,Z3197⟩⟩,⟨⟨Z592,(R Z4298 u120 120),Z592,Z592⟩,⟨Z1504,(R Z5112 u14 14),Z1504,Z1504⟩,⟨Z2418,(R (R Z6674 u52 52) u116 116),Z2418,Z2418⟩,⟨(R Z3316 u120 120),Z7426,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z815,Z4578,Z815,Z815⟩,⟨Z1644,(R Z5452 u86 86),Z1644,Z1644⟩,⟨Z2700,(R Z6826 u54 54),Z2700,Z2700⟩,⟨Z3574,(R (R Z7723 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3862,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1164 21),(R (R Z4773 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1932 101),Z6022,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2977 121),(R (R Z7005 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z455 u77 77),Z4080,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u91 Z1380 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2211,Z6459,Z2211,Z2211⟩,⟨Z3245,(R (R Z7168 u52 52) u116 116),Z3245,Z3245⟩⟩,⟨⟨Z612,(R Z4407 u120 120),Z612,Z612⟩,⟨Z1538,(R (R Z5144 u14 14) u120 120),Z1538,Z1538⟩,⟨(R u46 Z2450 46),(R (R Z6700 u52 52) u116 116),(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3373,(R (R Z7457 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u82 Z913 82),(R Z4636 u120 120),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5503 u86 86) u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6854,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,⟨Z3637,(R (R Z7759 u52 52) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1202,(R (R (R Z4802 u8 8) u72 72) u86 86),Z1202,Z1202⟩,⟨(R u37 Z1974 37),(R (R Z6086 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z3074 u52 52),(R Z7034 u54 54),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z501,(R Z4136 u14 14),Z501,Z501⟩,⟨(R u27 Z1398 27),(R Z5071 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),Z6538,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3269,(R Z7235 u54 54),Z3269,Z3269⟩⟩,⟨⟨(R u13 Z726 13),Z4464,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨(R u27 Z1570 27),(R Z5175 u14 14),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2493 57),Z6730,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3434,(R (R Z7639 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u91 Z964 91),Z4688,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1761,Z5665,Z1761,Z1761⟩,⟨Z2831,Z6883,Z2831,Z2831⟩,⟨Z3708,(R Z7788 u54 54),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R (R Z7845 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u82 Z1026 82),(R (R (R Z4736 u8 8) u72 72) u86 86),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1822,Z5772,Z1822,Z1822⟩,⟨(R u121 Z2932 121),Z6934,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4000 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z4849 u8 8) u72 72),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R u121 Z2102 121),Z6162,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3149 121),Z7110,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4226,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z5096 u14 14) u86 86),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),Z6599,(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46)⟩,⟨Z3296,Z7271,Z3296,Z3296⟩⟩,⟨⟨Z777,(R Z4540 u120 120),Z777,Z777⟩,⟨Z1626,Z5401,Z1626,Z1626⟩,⟨Z2594,Z6783,Z2594,Z2594⟩,⟨Z3522,(R (R (R Z7682 u52 52) u54 54) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4759 u8 8) u14 14) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1883 37),Z5958,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2949 57),Z6983,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4036 u8 8) u72 72) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u82 Z1350 82),(R (R Z4882 u8 8) u72 72),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R Z2168 u110 110),Z6232,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R Z3207 u110 110),(R (R Z7141 u52 52) u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u108 Z598 108),Z4312,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1511,(R Z5116 u14 14),Z1511,Z1511⟩,⟨(R Z2430 u103 103),Z6682,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3322,Z7432,Z3322,Z3322⟩⟩,⟨⟨(R Z824 u72 72),Z4590,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1648,(R Z5462 u86 86),Z1648,Z1648⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6837,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3602,(R Z7730 u54 54),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1182,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1182,Z1182⟩,⟨(R u101 Z1938 101),Z6034,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2981 121),Z7011,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z481 u14 14),Z4102,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1384 91),(R Z4937 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2251 108),(R Z6482 u54 54),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3252,Z7172,Z3252,Z3252⟩⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),Z4428,(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨(R Z1547 u86 86),(R Z5154 u14 14),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u108 Z2466 108),Z6713,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3380,Z7463,Z3380,Z3380⟩⟩,⟨⟨(R u82 Z925 82),Z4646,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5535,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2807,(R Z6860 u54 54),Z2807,Z2807⟩,⟨Z3645,(R (R (R Z7763 u52 52) u54 54) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z161,(R (R Z3975 u8 8) u72 72),Z161,Z161⟩,⟨Z1210,(R (R (R (R Z4809 u8 8) u72 72) u86 86) u120 120),Z1210,Z1210⟩,⟨Z2028,(R Z6090 u54 54),Z2028,Z2028⟩,⟨(R u108 Z3094 108),Z7041,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z508,(R Z4154 u14 14),Z508,Z508⟩,⟨(R u27 Z1402 27),(R Z5076 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2267 108),(R Z6558 u54 54),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3273,Z7249,Z3273,Z3273⟩⟩,⟨⟨(R u13 Z735 13),Z4474,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u91 Z1584 91),(R Z5181 u14 14),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),Z6738,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3441,Z7647,Z3441,Z3441⟩⟩,⟨⟨(R u91 Z973 91),Z4700,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1773,Z5705,Z1773,Z1773⟩,⟨(R (R Z2853 u103 103) u120 120),Z6892,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,⟨Z3721,(R (R Z7793 u52 52) u116 116),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R Z7809 u54 54),(R u1 Z5 1)⟩,⟨Z985,(R Z4714 u120 120),Z985,Z985⟩,⟨Z1791,Z5736,Z1791,Z1791⟩,⟨Z2867,Z6900,Z2867,Z2867⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z3983 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1222 u8 8),(R (R (R Z4822 u8 8) u72 72) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6100,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z3110 57),(R (R Z7049 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4172 u14 14),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1423 91),(R Z5083 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2272 108),Z6570,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3278,Z7256,Z3278,Z3278⟩⟩,⟨⟨Z757,Z4510,Z757,Z757⟩,⟨(R u91 Z1592 91),(R (R Z5189 u14 14) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2563 u18 18) u52 52) u54 54),Z6749,(R (R (R Z2563 u18 18) u52 52) u54 54),(R (R (R Z2563 u18 18) u52 52) u54 54)⟩,⟨Z3449,Z7655,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R (R (R Z7850 u52 52) u54 54) u116 116),(R u65 Z26 65)⟩,⟨(R u21 Z1044 21),(R (R Z4741 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1848,(R Z5834 u120 120),Z1848,Z1848⟩,⟨(R u121 Z2938 121),(R Z6943 u54 54),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R (R Z4010 u8 8) u72 72),(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4857 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2122 46),Z6194,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u46 Z3170 46),Z7118,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z576,Z4260,Z576,Z576⟩,⟨(R Z1495 u85 85),(R (R Z5101 u14 14) u86 86),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2392,(R (R Z6616 u52 52) u116 116),Z2392,Z2392⟩,⟨Z3306,(R (R (R Z7287 u52 52) u54 54) u116 116),Z3306,Z3306⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4550,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1634,(R Z5428 u86 86),Z1634,Z1634⟩,⟨Z2632,(R Z6790 u54 54),Z2632,Z2632⟩,⟨Z3550,Z7688,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R (R (R (R Z4764 u8 8) u14 14) u72 72) u120 120),Z1148,Z1148⟩,⟨(R u101 Z1893 101),Z5996,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2954 57),Z6996,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4046 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1364 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2197 108),(R (R Z6334 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3219,(R Z7149 u54 54),Z3219,Z3219⟩⟩,⟨⟨Z605,(R (R Z4356 u86 86) u120 120),Z605,Z605⟩,⟨(R Z1524 u14 14),(R Z5131 u14 14),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u46 Z2437 46),(R (R (R Z6692 u52 52) u54 54) u116 116),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3339,Z7448,Z3339,Z3339⟩⟩,⟨⟨(R Z829 u72 72),Z4614,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1653,(R Z5473 u86 86),Z1653,Z1653⟩,⟨(R u101 Z2738 101),(R Z6845 u54 54),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3616,Z7739,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u85 85),(R (R Z4789 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1961 37),Z6070,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7027 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z491,Z4116,Z491,Z491⟩,⟨(R u91 Z1390 91),(R Z5038 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2256 108),(R (R Z6517 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3262,(R Z7199 u54 54),Z3262,Z3262⟩⟩,⟨⟨(R Z718 u77 77),Z4444,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u27 Z1554 27),(R Z5163 u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2471,Z6721,Z2471,Z2471⟩,⟨Z3390,(R (R Z7479 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u82 Z933 82),Z4664,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R Z1733 u38 38),(R Z5583 u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2815,Z6876,Z2815,Z2815⟩,⟨Z3670,Z7768,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R (R Z7813 u52 52) u116 116),(R u1 Z11 1)⟩,⟨(R Z1010 u18 18),Z4724,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1812 u103 103),(R Z5749 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2881 u52 52) u54 54),Z6908,(R (R Z2881 u52 52) u54 54),(R (R Z2881 u52 52) u54 54)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R Z3990 u8 8) u72 72) u86 86),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1227 u8 8),(R (R Z4831 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z6134,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z3132 121),Z7071,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4180 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),(R Z5087 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),(R (R Z6587 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3282,(R Z7262 u54 54),Z3282,Z3282⟩⟩,⟨⟨Z768,Z4520,Z768,Z768⟩,⟨Z1603,(R Z5214 u86 86),Z1603,Z1603⟩,⟨(R u82 Z2574 82),Z6756,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3475,Z7662,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1053 21),(R (R (R Z4752 u8 8) u14 14) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u108 Z1855 108),Z5850,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2942 121),Z6973,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z300,(R (R Z4020 u8 8) u72 72),Z300,Z300⟩,⟨Z1307,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1307,Z1307⟩,⟨(R u108 Z2145 108),(R (R Z6218 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3188,Z7129,Z3188,Z3188⟩⟩,⟨⟨(R Z589 u44 44),Z4272,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1500,(R Z5109 u14 14),Z1500,Z1500⟩,⟨(R Z2406 u45 45),Z6622,(R Z2406 u45 45),(R Z2406 u45 45)⟩,⟨Z3313,(R Z7291 u54 54),Z3313,Z3313⟩⟩,⟨⟨Z807,Z4564,Z807,Z807⟩,⟨Z1641,(R (R Z5439 u86 86) u120 120),Z1641,Z1641⟩,⟨(R Z2644 u116 116),Z6820,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3569,(R (R Z7701 u52 52) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,(R (R Z4768 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1902 101),(R (R Z6014 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2974 121),Z7000,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4070,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1377 27),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2205 108),Z6342,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3236,(R Z7164 u54 54),Z3236,Z3236⟩⟩,⟨⟨(R u108 Z609 108),Z4382,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1530,(R Z5136 u14 14),Z1530,Z1530⟩,⟨Z2444,(R (R Z6697 u52 52) u116 116),Z2444,Z2444⟩,⟨Z3353,Z7452,Z3353,Z3353⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4622,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1657,(R (R Z5490 u86 86) u120 120),Z1657,Z1657⟩,⟨(R Z2800 u120 120),Z6851,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3632,(R Z7745 u54 54),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1199,(R (R (R Z4799 u8 8) u72 72) u86 86),Z1199,Z1199⟩,⟨(R u37 Z1971 37),Z6083,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7031 u52 52) u54 54) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z497,(R Z4128 u14 14),Z497,Z497⟩,⟨(R u27 Z1395 27),(R Z5066 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),(R Z6522 u54 54),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3266,Z7230,Z3266,Z3266⟩⟩,⟨⟨(R (R Z722 u77 77) u110 110),(R Z4456 u120 120),(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨(R u27 Z1564 27),(R Z5170 u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2481,(R (R Z6727 u52 52) u116 116),Z2481,Z2481⟩,⟨Z3420,(R (R Z7484 u52 52) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u27 Z941 27),Z4671,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1751,Z5636,Z1751,Z1751⟩,⟨Z2824,(R (R Z6880 u52 52) u116 116),Z2824,Z2824⟩,⟨Z3692,Z7774,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,Z7817,(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z1016 82),Z4732,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1817 u103 103),Z5768,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2929 57),(R Z6914 u54 54),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3995 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z4842 u8 8) u72 72),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R u121 Z2093 121),(R (R Z6154 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3142 121),Z7081,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4214,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,(R (R Z5091 u14 14) u86 86),Z1446,Z1446⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R Z6591 u54 54),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,⟨Z3291,(R (R Z7268 u52 52) u116 116),Z3291,Z3291⟩⟩,⟨⟨(R Z773 u77 77),Z4528,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1621,Z5366,Z1621,Z1621⟩,⟨(R u82 Z2586 82),Z6762,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3512,(R (R Z7678 u52 52) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3822,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z4756 u8 8) u14 14) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1867 u116 116),(R Z5871 u120 120),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2946,(R Z6979 u54 54),Z2946,Z2946⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4028 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u82 Z1344 82),(R (R Z4869 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2158 108),(R Z6223 u54 54),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3199,Z7136,Z3199,Z3199⟩⟩,⟨⟨Z593,(R Z4300 u120 120),Z593,Z593⟩,⟨Z1505,(R Z5113 u14 14),Z1505,Z1505⟩,⟨Z2420,(R (R Z6676 u52 52) u116 116),Z2420,Z2420⟩,⟨Z3317,Z7429,Z3317,Z3317⟩⟩,⟨⟨Z816,Z4584,Z816,Z816⟩,⟨Z1645,(R Z5454 u86 86),Z1645,Z1645⟩,⟨(R u37 Z2712 37),Z6827,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3578,(R (R (R Z7727 u52 52) u54 54) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R (R Z4774 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1934 101),Z6024,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2978 121),(R Z7006 u54 54),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,⟨(R u91 Z1381 91),(R (R Z4906 u14 14) u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2214,Z6464,Z2214,Z2214⟩,⟨Z3246,(R (R Z7169 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45),(R Z4408 u120 120),(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45)⟩,⟨Z1539,(R Z5145 u14 14),Z1539,Z1539⟩,⟨(R u46 Z2451 46),(R Z6702 u54 54),(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3375,(R Z7458 u54 54),Z3375,Z3375⟩⟩,⟨⟨(R u82 Z918 82),Z4638,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5504 u86 86) u120 120),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2804 u86 86),Z6855,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3641,(R Z7760 u54 54),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,(R (R (R Z4803 u8 8) u72 72) u86 86),Z1203,Z1203⟩,⟨Z2011,(R (R Z6087 u52 52) u116 116),Z2011,Z2011⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7035 u54 54),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z504,(R Z4138 u14 14),Z504,Z504⟩,⟨(R u27 Z1399 27),(R Z5072 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),Z6540,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3270,Z7236,Z3270,Z3270⟩⟩,⟨⟨(R u13 Z728 13),Z4466,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨(R u27 Z1571 27),(R Z5176 u14 14),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2511,Z6731,Z2511,Z2511⟩,⟨Z3436,(R Z7640 u54 54),Z3436,Z3436⟩⟩,⟨⟨(R u91 Z967 91),Z4692,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1762,(R Z5668 u120 120),Z1762,Z1762⟩,⟨Z2845,Z6884,Z2845,Z2845⟩,⟨Z3716,Z7789,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R Z7846 u54 54),(R u65 Z22 65)⟩,⟨(R u82 Z1027 82),(R (R Z4737 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1825,(R Z5783 u120 120),Z1825,Z1825⟩,⟨(R u121 Z2933 121),Z6937,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z247,(R (R Z4002 u8 8) u72 72),Z247,Z247⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4851 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),Z6168,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3150 121),Z7113,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4234,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 (R u13 Z1461 13) 21),(R (R Z5097 u14 14) u86 86),(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),Z6610,(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,⟨Z3297,(R (R Z7283 u52 52) u116 116),Z3297,Z3297⟩⟩,⟨⟨Z783,Z4542,Z783,Z783⟩,⟨Z1627,Z5402,Z1627,Z1627⟩,⟨Z2606,Z6784,Z2606,Z2606⟩,⟨Z3524,(R (R Z7683 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1097 21),(R (R (R Z4760 u8 8) u14 14) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z5962,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨(R u57 Z2950 57),(R (R Z6988 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4038 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u82 Z1351 82),(R (R Z4884 u8 8) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2170,Z6310,Z2170,Z2170⟩,⟨(R Z3208 u110 110),(R Z7142 u54 54),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4326 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1513,(R Z5117 u14 14),Z1513,Z1513⟩,⟨(R Z2432 u103 103),Z6688,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3326,Z7439,Z3326,Z3326⟩⟩,⟨⟨(R Z825 u72 72),Z4594,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1649,(R Z5466 u86 86),Z1649,Z1649⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6839,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3603,Z7733,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1183,(R (R Z4783 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1941 101),Z6058,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2982 121),(R (R Z7012 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4106 u120 120),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1385 91),(R Z4952 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2252 108),(R Z6483 u54 54),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3257,Z7190,Z3257,Z3257⟩⟩,⟨⟨Z708,Z4430,Z708,Z708⟩,⟨(R Z1548 u86 86),(R Z5156 u14 14),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u108 Z2467 108),Z6714,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3382,(R (R Z7464 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u82 Z929 82),Z4648,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5538 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2808,Z6861,Z2808,Z2808⟩,⟨Z3651,(R (R Z7764 u52 52) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3976 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1212,(R (R (R Z4810 u8 8) u72 72) u86 86),Z1212,Z1212⟩,⟨(R Z2032 u38 38),(R Z6091 u54 54),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u108 Z3097 108),Z7042,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z509,(R Z4156 u14 14),Z509,Z509⟩,⟨(R u27 Z1403 27),(R Z5077 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2268 108),Z6562,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3274,Z7252,Z3274,Z3274⟩⟩,⟨⟨(R u13 Z737 13),Z4482,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u91 Z1585 91),(R Z5184 u14 14),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z6743,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3443,(R (R Z7648 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u91 Z977 91),Z4704,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1786,Z5710,Z1786,Z1786⟩,⟨(R (R Z2855 u103 103) u120 120),Z6893,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3722,(R Z7794 u54 54),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,Z7810,(R u1 Z6 1)⟩,⟨Z989,(R Z4716 u120 120),Z989,Z989⟩,⟨Z1799,Z5737,Z1799,Z1799⟩,⟨Z2868,Z6902,Z2868,Z2868⟩⟩,⟨⟨Z175,(R (R Z3984 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1224 u8 8),(R (R Z4826 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2048,Z6102,Z2048,Z2048⟩,⟨(R u57 Z3112 57),(R Z7050 u54 54),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4174 u14 14) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),(R (R Z5084 u14 14) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2273 108),Z6572,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3279,Z7257,Z3279,Z3279⟩⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨(R u91 Z1596 91),(R Z5190 u14 14),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R (R Z2564 u18 18) u52 52) u54 54),Z6752,(R (R (R Z2564 u18 18) u52 52) u54 54),(R (R (R Z2564 u18 18) u52 52) u54 54)⟩,⟨Z3469,(R (R Z7656 u52 52) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R (R Z7851 u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u21 Z1047 21),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u108 Z1849 108),(R Z5847 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2939 121),Z6944,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4012 u8 8) u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4858 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2134 46),Z6198,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u46 Z3174 46),(R (R Z7124 u52 52) u116 116),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z582,Z4262,Z582,Z582⟩,⟨(R Z1496 u77 77),(R Z5103 u14 14),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2401,(R Z6618 u54 54),Z2401,Z2401⟩,⟨Z3309,(R (R Z7288 u52 52) u116 116),Z3309,Z3309⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4552,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1635,(R Z5431 u86 86),Z1635,Z1635⟩,⟨Z2639,Z6791,Z2639,Z2639⟩,⟨Z3563,(R (R Z7693 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1151 21),(R (R (R Z4765 u8 8) u14 14) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1898 101),Z5998,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2955 57),(R (R Z6997 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z4048 u8 8) u72 72),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u27 Z1365 27),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2198 108),(R (R Z6335 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3225,Z7150,Z3225,Z3225⟩⟩,⟨⟨(R u108 Z606 108),(R Z4360 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1525 u14 14),(R Z5132 u14 14),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u46 Z2438 46),(R (R Z6693 u52 52) u116 116),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3341,(R (R Z7449 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z830,Z4616,Z830,Z830⟩,⟨Z1654,(R Z5481 u86 86),Z1654,Z1654⟩,⟨(R u101 Z2740 101),Z6846,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3618,Z7740,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u85 85),(R (R Z4792 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1962 37),Z6072,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7028 u54 54),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,⟨(R u91 Z1391 91),(R Z5053 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2257 108),(R (R Z6518 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3263,Z7200,Z3263,Z3263⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4446,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨(R u27 Z1558 27),(R Z5165 u14 14),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2478 108),Z6722,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3412,(R Z7480 u54 54),Z3412,Z3412⟩⟩,⟨⟨(R (R u82 Z934 82) u86 86),Z4666,(R (R u82 Z934 82) u86 86),(R (R u82 Z934 82) u86 86)⟩,⟨(R Z1734 u38 38),Z5596,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2817,Z6877,Z2817,Z2817⟩,⟨Z3689,Z7771,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R (R Z7814 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R (R Z1011 u18 18) u52 52),Z4726,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R Z1813 u103 103),Z5750,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2882 u52 52) u54 54),Z6909,(R (R Z2882 u52 52) u54 54),(R (R Z2882 u52 52) u54 54)⟩⟩,⟨⟨(R Z189 u72 72),(R (R (R Z3991 u8 8) u72 72) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1232,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1232,Z1232⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z6136,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z3136 121),(R (R Z7078 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4184 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),(R (R Z5088 u14 14) u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),(R (R Z6588 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3283,Z7263,Z3283,Z3283⟩⟩,⟨⟨Z770,Z4522,Z770,Z770⟩,⟨Z1606,(R Z5215 u86 86),Z1606,Z1606⟩,⟨(R u82 Z2577 82),Z6759,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3508,(R (R Z7663 u52 52) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1055 21),(R (R (R (R Z4753 u8 8) u14 14) u72 72) u86 86),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1857,Z5851,Z1857,Z1857⟩,⟨(R u121 Z2943 121),Z6974,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4022 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1329 u18 18),(R (R Z4865 u8 8) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2147 108),(R (R Z6219 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3193,(R (R Z7133 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R Z590 u44 44),Z4280,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1501,(R Z5110 u14 14),Z1501,Z1501⟩,⟨Z2411,Z6624,Z2411,Z2411⟩,⟨(R Z3314 u120 120),Z7424,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z809,Z4570,Z809,Z809⟩,⟨Z1642,(R Z5441 u86 86),Z1642,Z1642⟩,⟨(R Z2645 u116 116),Z6821,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3570,(R Z7702 u54 54),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3860,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 Z1160 21),(R (R (R Z4769 u8 8) u72 72) u86 86),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1903 101),(R (R Z6016 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2975 121),Z7001,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,Z6348,Z2207,Z2207⟩,⟨Z3239,Z7165,Z3239,Z3239⟩⟩,⟨⟨(R u108 Z610 108),Z4390,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1533,(R Z5137 u14 14),Z1533,Z1533⟩,⟨Z2445,(R (R Z6698 u52 52) u116 116),Z2445,Z2445⟩,⟨Z3359,Z7453,Z3359,Z3359⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4630,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1658,(R Z5492 u86 86),Z1658,Z1658⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z6852 u52 52) u116 116),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3633,Z7746,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1200 u85 85),(R (R (R Z4800 u8 8) u72 72) u86 86),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1972 37),Z6084,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3052,(R (R Z7032 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z498,(R (R Z4130 u14 14) u86 86),Z498,Z498⟩,⟨(R u27 Z1396 27),(R (R Z5069 u14 14) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),Z6534,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3267,Z7233,Z3267,Z3267⟩⟩,⟨⟨(R Z723 u110 110),Z4458,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u27 Z1565 27),(R Z5171 u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2485 u110 110),(R Z6728 u54 54),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3432,(R (R Z7485 u52 52) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u27 Z945 27),(R Z4680 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1755,(R Z5659 u120 120),Z1755,Z1755⟩,⟨Z2829,(R Z6881 u54 54),Z2829,Z2829⟩,⟨Z3694,Z7775,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R (R (R Z7843 u52 52) u54 54) u116 116),(R u65 Z19 65)⟩,⟨(R u82 Z1018 82),(R (R (R Z4733 u8 8) u14 14) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1818,(R Z5770 u120 120),Z1818,Z1818⟩,⟨(R u121 Z2930 121),Z6915,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3996 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z4845 u8 8) u72 72) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u121 Z2096 121),(R (R Z6155 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3143 121),Z7108,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4218,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R (R Z5093 u14 14) u86 86),Z1447,Z1447⟩,⟨(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),(R Z6592 u54 54),(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46)⟩,⟨Z3293,(R Z7269 u54 54),Z3293,Z3293⟩⟩,⟨⟨(R Z774 u77 77),Z4530,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1622,Z5375,Z1622,Z1622⟩,⟨(R u82 Z2587 82),Z6781,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3517,(R Z7679 u54 54),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z4757 u8 8) u14 14) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1878 37),Z5954,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2947 57),Z6980,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4032 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1345,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1345,Z1345⟩,⟨(R u108 Z2159 108),(R Z6224 u54 54),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3202,Z7137,Z3202,Z3202⟩⟩,⟨⟨(R u108 Z595 108),Z4304,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1507,(R Z5114 u14 14),Z1507,Z1507⟩,⟨Z2427,(R Z6678 u54 54),Z2427,Z2427⟩,⟨Z3319,(R (R Z7430 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z819,Z4586,Z819,Z819⟩,⟨Z1646,(R Z5457 u86 86),Z1646,Z1646⟩,⟨(R u37 Z2714 37),Z6829,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3579,(R (R Z7728 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3864,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1180,(R (R Z4776 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1935 101),Z6028,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2979 121),Z7007,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z475,Z4090,Z475,Z475⟩,⟨(R u91 Z1382 91),(R Z4909 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2222,(R (R Z6478 u52 52) u116 116),Z2222,Z2222⟩,⟨Z3247,(R Z7170 u54 54),Z3247,Z3247⟩⟩,⟨⟨(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45),Z4410,(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45)⟩,⟨Z1542,(R Z5146 u14 14),Z1542,Z1542⟩,⟨Z2455,(R Z6704 u54 54),Z2455,Z2455⟩,⟨Z3376,Z7459,Z3376,Z3376⟩⟩,⟨⟨(R u82 Z923 82),Z4642,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5505 u86 86) u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6858,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3642,Z7761,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,Z3891,Z139,Z139⟩,⟨Z1205,(R (R (R Z4805 u8 8) u72 72) u86 86),Z1205,Z1205⟩,⟨Z2017,(R (R Z6088 u52 52) u116 116),Z2017,Z2017⟩,⟨(R (R Z3077 u44 44) u52 52),Z7036,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z506,(R Z4142 u14 14),Z506,Z506⟩,⟨(R u27 Z1400 27),(R (R Z5073 u14 14) u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2265 108),(R (R Z6554 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3271,Z7239,Z3271,Z3271⟩⟩,⟨⟨Z729,Z4468,Z729,Z729⟩,⟨(R u27 Z1572 27),(R Z5177 u14 14),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z6733,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3437,Z7643,Z3437,Z3437⟩⟩,⟨⟨(R u91 Z970 91),(R Z4696 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1763,Z5691,Z1763,Z1763⟩,⟨Z2847,Z6889,Z2847,Z2847⟩,⟨Z3718,(R (R (R Z7791 u52 52) u54 54) u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R Z7847 u54 54),(R u65 Z23 65)⟩,⟨(R u82 Z1029 82),(R (R Z4738 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1831,(R Z5784 u120 120),Z1831,Z1831⟩,⟨(R u121 Z2934 121),Z6938,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R Z4004 u8 8) u72 72),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4852 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2109 121),Z6174,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3155,(R (R Z7114 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z560,Z4242,Z560,Z560⟩,⟨(R u21 (R u13 Z1467 13) 21),(R (R (R Z5098 u14 14) u86 86) u120 120),(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨Z2382,Z6612,Z2382,Z2382⟩,⟨Z3300,(R Z7284 u54 54),Z3300,Z3300⟩⟩,⟨⟨Z784,Z4544,Z784,Z784⟩,⟨Z1628,(R Z5418 u86 86),Z1628,Z1628⟩,⟨Z2613,Z6785,Z2613,Z2613⟩,⟨Z3525,(R (R Z7684 u52 52) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1098 21),(R (R (R Z4761 u8 8) u14 14) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1890 101),Z5990,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2951 57),Z6990,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4040 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1352,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1352,Z1352⟩,⟨(R Z2193 u44 44),Z6315,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3209 u110 110),Z7143,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z602,(R Z4328 u86 86),Z602,Z602⟩,⟨Z1515,(R Z5125 u14 14),Z1515,Z1515⟩,⟨(R Z2433 u103 103),(R (R (R Z6689 u52 52) u54 54) u116 116),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3327,(R (R Z7440 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z826,(R Z4606 u120 120),Z826,Z826⟩,⟨Z1650,(R (R Z5469 u86 86) u120 120),Z1650,Z1650⟩,⟨(R u101 Z2729 101),Z6840,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3613,Z7736,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1184,(R (R (R Z4784 u8 8) u72 72) u86 86),Z1184,Z1184⟩,⟨(R Z1957 u110 110),Z6064,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7013 u54 54),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4108 u120 120),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1387 91),(R Z4955 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),(R Z6484 u54 54),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3258,Z7194,Z3258,Z3258⟩⟩,⟨⟨Z709,Z4434,Z709,Z709⟩,⟨(R Z1550 u86 86),(R Z5158 u14 14),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u108 Z2468 108),Z6716,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3384,(R Z7465 u54 54),Z3384,Z3384⟩⟩,⟨⟨(R (R u82 Z930 82) u86 86),(R Z4658 u120 120),(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨Z1712,Z5544,Z1712,Z1712⟩,⟨Z2810,Z6862,Z2810,Z2810⟩,⟨Z3661,(R (R Z7765 u52 52) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z3978 u8 8) u14 14) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1214,(R (R (R Z4811 u8 8) u72 72) u86 86),Z1214,Z1214⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6092 u54 54),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z3100 u116 116),Z7043,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z510,(R Z4158 u14 14),Z510,Z510⟩,⟨(R u27 Z1404 27),(R Z5078 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2269 108),Z6564,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3275,(R (R Z7253 u52 52) u116 116),Z3275,Z3275⟩⟩,⟨⟨(R u13 Z739 13),(R Z4498 u120 120),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u91 Z1586 91),(R Z5185 u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),(R (R Z6744 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3445,(R Z7649 u54 54),Z3445,Z3445⟩⟩,⟨⟨(R u91 Z979 91),Z4708,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1787,(R Z5713 u120 120),Z1787,Z1787⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z6897 u52 52) u116 116),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,⟨Z3724,(R Z7795 u54 54),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3747,Z7811,(R u1 Z9 1)⟩,⟨Z995,(R Z4718 u120 120),Z995,Z995⟩,⟨Z1801,(R Z5747 u120 120),Z1801,Z1801⟩,⟨Z2869,Z6905,Z2869,Z2869⟩⟩,⟨⟨Z176,(R (R Z3986 u8 8) u72 72),Z176,Z176⟩,⟨(R Z1225 u8 8),(R (R Z4827 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2058 u103 103) u120 120),Z6126,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u57 Z3118 57),Z7051,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4176 u14 14) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),(R Z5085 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2274 108),Z6584,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3280,Z7260,Z3280,Z3280⟩⟩,⟨⟨Z759,Z4514,Z759,Z759⟩,⟨(R u91 Z1597 91),(R Z5191 u14 14),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2567 u18 18) u52 52) u54 54),Z6754,(R (R (R Z2567 u18 18) u52 52) u54 54),(R (R (R Z2567 u18 18) u52 52) u54 54)⟩,⟨Z3470,(R Z7657 u54 54),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1049 21),(R (R Z4748 u8 8) u72 72),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1851,(R Z5848 u120 120),Z1851,Z1851⟩,⟨(R u121 Z2940 121),Z6945,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4014 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4861 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2135 46),Z6204,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R Z3180 u54 54),Z7126,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z587 u44 44),Z4264,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1498 u77 77) u85 85),(R Z5105 u14 14),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R Z2403 u45 45),(R Z6619 u54 54),(R Z2403 u45 45),(R Z2403 u45 45)⟩,⟨(R Z3311 u120 120),(R (R Z7289 u52 52) u116 116),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4558,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1636,(R Z5432 u86 86),Z1636,Z1636⟩,⟨(R Z2641 u116 116),Z6792,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3564,(R Z7694 u54 54),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3854,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1152 21),(R (R (R Z4766 u8 8) u14 14) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1899 101),Z6000,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2956 57),(R Z6998 u54 54),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R Z4050 u14 14),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u27 Z1371 27),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2201 108),(R (R Z6336 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3233,Z7151,Z3233,Z3233⟩⟩,⟨⟨(R u108 Z607 108),(R Z4368 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1527,(R (R Z5134 u14 14) u120 120),Z1527,Z1527⟩,⟨(R u46 Z2439 46),(R (R Z6694 u52 52) u116 116),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3351,(R Z7450 u54 54),Z3351,Z3351⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4618,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1655,(R (R Z5484 u86 86) u120 120),Z1655,Z1655⟩,⟨Z2784,Z6847,Z2784,Z2784⟩,⟨Z3619,Z7743,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1197 u85 85),(R (R (R Z4795 u8 8) u72 72) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1969 37),Z6081,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7029,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z495,(R Z4122 u14 14),Z495,Z495⟩,⟨(R u91 Z1393 91),(R Z5061 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),(R (R Z6519 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3264,Z7201,Z3264,Z3264⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4450,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨(R u27 Z1559 27),(R (R Z5168 u14 14) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2479 108),Z6723,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3415,Z7482,Z3415,Z3415⟩⟩,⟨⟨(R (R u82 Z935 82) u86 86),Z4668,(R (R u82 Z935 82) u86 86),(R (R u82 Z935 82) u86 86)⟩,⟨(R Z1735 u38 38),Z5601,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2819,(R (R (R Z6878 u52 52) u54 54) u116 116),Z2819,Z2819⟩,⟨Z3690,(R (R Z7772 u52 52) u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R Z7815 u54 54),(R u1 Z16 1)⟩,⟨(R (R Z1013 u18 18) u52 52),Z4728,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R Z1814 u103 103),Z5751,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2916 57),Z6912,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z190 u72 72),(R (R (R Z3992 u8 8) u72 72) u86 86),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z4838 u8 8) u72 72),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6138,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z3137 121),(R Z7079 u54 54),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4202,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),(R (R Z5089 u14 14) u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2325 u77 77) u110 110),(R Z6589 u54 54),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,⟨Z3284,Z7264,Z3284,Z3284⟩⟩,⟨⟨(R Z771 u77 77),Z4526,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1614,(R Z5221 u86 86),Z1614,Z1614⟩,⟨Z2584,(R (R Z6760 u52 52) u116 116),Z2584,Z2584⟩,⟨Z3509,(R Z7664 u54 54),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1060 21),(R (R (R Z4754 u8 8) u14 14) u72 72),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u108 Z1859 108),(R Z5869 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2944 121),Z6977,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4023 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1330,(R (R Z4866 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2152,(R Z6221 u54 54),Z2152,Z2152⟩,⟨Z3195,(R Z7134 u54 54),Z3195,Z3195⟩⟩,⟨⟨(R Z591 u44 44),Z4286,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1502,(R (R Z5111 u14 14) u120 120),Z1502,Z1502⟩,⟨Z2414,Z6628,Z2414,Z2414⟩,⟨(R Z3315 u120 120),Z7425,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z813,(R Z4576 u120 120),Z813,Z813⟩,⟨Z1643,(R Z5443 u86 86),Z1643,Z1643⟩,⟨Z2646,(R (R Z6825 u52 52) u116 116),Z2646,Z2646⟩,⟨Z3572,(R (R Z7708 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1162 21),(R (R Z4772 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6018 u54 54),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 Z2976 121),Z7004,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1379 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2209,Z6454,Z2209,Z2209⟩,⟨Z3240,(R (R (R Z7167 u52 52) u54 54) u116 116),Z3240,Z3240⟩⟩,⟨⟨(R u108 Z611 108),(R Z4406 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1536,(R Z5141 u14 14),Z1536,Z1536⟩,⟨(R u46 Z2449 46),(R (R Z6699 u52 52) u116 116),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3372,Z7456,Z3372,Z3372⟩⟩,⟨⟨(R u82 Z911 82),(R Z4634 u120 120),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5493 u86 86),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z6853 u54 54),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3635,Z7747,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,(R (R (R Z4801 u8 8) u72 72) u86 86),Z1201,Z1201⟩,⟨(R u37 Z1973 37),(R (R Z6085 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7033 u52 52) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z499,(R Z4134 u14 14),Z499,Z499⟩,⟨(R u27 Z1397 27),(R Z5070 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),Z6536,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3268,(R (R Z7234 u52 52) u116 116),Z3268,Z3268⟩⟩,⟨⟨Z724,Z4462,Z724,Z724⟩,⟨(R u27 Z1566 27),(R (R Z5174 u14 14) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),Z6729,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3433,(R Z7486 u54 54),Z3433,Z3433⟩⟩,⟨⟨(R u27 Z954 27),Z4682,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1760,Z5661,Z1760,Z1760⟩,⟨Z2830,(R Z6882 u54 54),Z2830,Z2830⟩,⟨Z3696,(R (R Z7787 u52 52) u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R (R Z7844 u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z1021,(R (R Z4735 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1819,Z5771,Z1819,Z1819⟩,⟨(R u121 Z2931 121),Z6916,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3998 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4847 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u121 Z2100 121),(R (R Z6156 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3144 121),Z7109,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4222,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u13 Z1450 13),(R (R Z5095 u14 14) u86 86),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),Z6594,(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46)⟩,⟨Z3294,Z7270,Z3294,Z3294⟩⟩,⟨⟨(R Z776 u77 77),(R Z4538 u120 120),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1623,(R Z5399 u120 120),Z1623,Z1623⟩,⟨(R Z2588 u116 116),Z6782,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3519,Z7680,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z4758 u8 8) u14 14) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1880 37),Z5956,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2948 57),Z6982,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z343,(R (R (R Z4034 u8 8) u72 72) u120 120),Z343,Z343⟩,⟨(R u82 Z1347 82),(R (R Z4876 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2163,Z6226,Z2163,Z2163⟩,⟨(R Z3205 u110 110),Z7140,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z596,Z4308,Z596,Z596⟩,⟨Z1509,(R Z5115 u14 14),Z1509,Z1509⟩,⟨(R Z2429 u103 103),(R Z6680 u54 54),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3321,(R Z7431 u54 54),Z3321,Z3321⟩⟩,⟨⟨Z822,Z4588,Z822,Z822⟩,⟨Z1647,(R (R Z5460 u86 86) u120 120),Z1647,Z1647⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6835 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3598,(R (R Z7729 u52 52) u116 116),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1181,(R (R Z4777 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1937 101),Z6030,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2980 121),Z7008,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z480 u14 14),Z4094,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1383 91),(R (R Z4917 u14 14) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2250 108),(R Z6481 u54 54),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3251,(R Z7171 u54 54),Z3251,Z3251⟩⟩,⟨⟨(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45),Z4426,(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45)⟩,⟨Z1545,(R (R Z5153 u14 14) u120 120),Z1545,Z1545⟩,⟨(R Z2460 u44 44),Z6711,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3378,Z7460,Z3378,Z3378⟩⟩,⟨⟨(R u82 Z924 82),Z4644,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5517 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2806,(R (R Z6859 u52 52) u116 116),Z2806,Z2806⟩,⟨Z3644,Z7762,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3974 u8 8) u72 72),Z141,Z141⟩,⟨Z1208,(R (R (R Z4806 u8 8) u72 72) u86 86),Z1208,Z1208⟩,⟨Z2019,(R Z6089 u54 54),Z2019,Z2019⟩,⟨(R u108 Z3090 108),Z7038,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z507,(R Z4146 u14 14),Z507,Z507⟩,⟨(R u27 Z1401 27),(R Z5074 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2266 108),(R (R Z6556 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3272,(R (R Z7244 u52 52) u116 116),Z3272,Z3272⟩⟩,⟨⟨Z733,Z4470,Z733,Z733⟩,⟨(R u91 Z1580 91),(R Z5180 u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),Z6737,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3439,Z7644,Z3439,Z3439⟩⟩,⟨⟨(R u91 Z971 91),Z4698,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,(R Z5703 u120 120),Z1765,Z1765⟩,⟨Z2850,Z6890,Z2850,Z2850⟩,⟨Z3719,(R (R Z7792 u52 52) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,Z7848,(R u65 Z24 65)⟩,⟨Z1032,(R (R Z4739 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1845,(R Z5785 u120 120),Z1845,Z1845⟩,⟨(R u121 Z2935 121),Z6941,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4006 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2112,Z6186,Z2112,Z2112⟩,⟨Z3158,(R Z7115 u54 54),Z3158,Z3158⟩⟩,⟨⟨Z565,Z4246,Z565,Z565⟩,⟨Z1477,(R (R Z5099 u14 14) u86 86),Z1477,Z1477⟩,⟨Z2388,(R (R Z6614 u52 52) u116 116),Z2388,Z2388⟩,⟨Z3302,Z7285,Z3302,Z3302⟩⟩,⟨⟨Z787,Z4546,Z787,Z787⟩,⟨Z1629,(R Z5424 u86 86),Z1629,Z1629⟩,⟨(R Z2616 u52 52),Z6788,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3545,(R Z7685 u54 54),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1103 21),(R (R (R Z4762 u8 8) u14 14) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1891 101),Z5992,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2952 57),Z6992,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4042 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u82 Z1353 82),(R (R Z4886 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2194 u44 44),Z6316,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3210 u110 110),Z7144,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z603,(R (R Z4354 u86 86) u120 120),Z603,Z603⟩,⟨Z1518,(R Z5127 u14 14),Z1518,Z1518⟩,⟨(R Z2434 u103 103),(R (R (R Z6690 u52 52) u54 54) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3331,Z7444,Z3331,Z3331⟩⟩,⟨⟨(R Z827 u72 72),(R Z4608 u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1651,(R Z5470 u86 86),Z1651,Z1651⟩,⟨(R u101 Z2732 101),Z6843,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3614,(R (R Z7737 u52 52) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,(R (R Z4785 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u37 Z1959 37),Z6066,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7014,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z486,Z4110,Z486,Z486⟩,⟨(R u91 Z1388 91),(R (R Z4962 u86 86) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2254 108),Z6487,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3259,Z7197,Z3259,Z3259⟩⟩,⟨⟨Z711,Z4438,Z711,Z711⟩,⟨(R Z1551 u86 86),(R (R Z5161 u14 14) u120 120),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2469,Z6719,Z2469,Z2469⟩,⟨Z3385,Z7466,Z3385,Z3385⟩⟩,⟨⟨(R (R u82 Z931 82) u86 86),(R Z4660 u120 120),(R (R u82 Z931 82) u86 86),(R (R u82 Z931 82) u86 86)⟩,⟨Z1726,(R Z5568 u120 120),Z1726,Z1726⟩,⟨Z2811,(R (R Z6874 u52 52) u116 116),Z2811,Z2811⟩,⟨Z3663,(R Z7766 u54 54),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z3980 u8 8) u14 14) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1216,(R (R (R Z4812 u8 8) u72 72) u86 86),Z1216,Z1216⟩,⟨(R (R Z2034 u8 8) u38 38),Z6094,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z3105,Z7045,Z3105,Z3105⟩⟩,⟨⟨Z511,(R Z4162 u14 14),Z511,Z511⟩,⟨(R u91 Z1421 91),(R Z5079 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2270 108),Z6566,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3276,(R Z7254 u54 54),Z3276,Z3276⟩⟩,⟨⟨Z742,(R Z4500 u120 120),Z742,Z742⟩,⟨(R u91 Z1590 91),(R (R Z5187 u14 14) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,(R Z6745 u54 54),Z2537,Z2537⟩,⟨Z3446,Z7650,Z3446,Z3446⟩⟩,⟨⟨(R u91 Z980 91),(R Z4710 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1788,(R Z5734 u120 120),Z1788,Z1788⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6898 u54 54),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨Z3742,Z7796,Z3742,Z3742⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40628 ok40628)
